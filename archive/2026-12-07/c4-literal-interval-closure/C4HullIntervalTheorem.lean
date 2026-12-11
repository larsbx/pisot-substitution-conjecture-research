/- Actual legal hull reads, the actual finite path graph, and the
checked ordered polynomial algebra. This is the assembly interface
to the remaining concrete raw-cut graph construction. -/
import C4DecoratedTraces
import C4GraphSpectralTransfer
import C4DegreeOneBinding
import C4SingletonTransience

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4HullIntervalTheorem
open Function Set Polynomial Module Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.C4ActualLegalCollars Psc.C4CollaredSpectrum Psc.C4TensorSpectrum
open Psc.C4OrientedTrace Psc.H4OpenStars Psc.C4GraphPathCech
open Psc.C4DecoratedTraces Psc.C4GraphSpectralTransfer
open Psc.C4DegreeOneBinding Psc.C4StackPathBinding Psc.BDCohomology

variable (S : LengthSubst (Fin 3))
variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq E]
variable {s t : E→V} (P : PathMap s t)

/-- Only physical graph data and the actual stationary injection are
premises. In particular there is no assumed collar-path commutation,
spectral root bound, graded-label compatibility or interval rigidity. -/
structure Binding where
  point : V→K
  cell : E→I→K
  flow : LocalHull S→ℝ→K
  left : ∀ e,cell e zeroI=point (s e)
  right : ∀ e,cell e oneI=point (t e)
  point_inj : Injective point
  interior : ∀ e (u:I),0<(u:ℝ) → (u:ℝ)<1 → cell e u∉range point
  midpoint : Injective (fun e=>cell e ⟨(1/2:ℝ),by norm_num⟩)
  q : ↥(LegalTriple S)→List E
  qTrace : ∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ),
    Occurs S c.val T.toHull.1 a →
      ∃ v w : V,Trace s t point cell (flow T) a (a+S.ℓ (middle c.val)) v w (q c)
  bond : K→K
  edgeBond : E→ℝ→K
  vertexBond : ∀ v,bond (point v)=point (P.vertex v)
  edgeParam : ∀ e (u:I),edgeBond e (u:ℝ)=bond (cell e u)
  edgeTrace : ∀ e,Trace s t point cell (edgeBond e) 0 1
    (P.vertex (s e)) (P.vertex (t e)) (P.word e)
  flowBond : ∀ T a,flow (PeriodicPartnerLocalTopology.inflate S T) (S.β*a)=bond (flow T a)
  vectors : E→Fin 3→ℚ
  vectorBond : ∀ e,((P.word e).map vectors).sum=(wordMatrix S.σ)*ᵥ(vectors e)
  vectorWhole : ∀ c,((q c).map vectors).sum=letterVec (middle c.val)
  bd : Data (Fin 3)
  sameRaw : bd.σ=S.σ
  toBD : Lim P.h1→ₗ[ℚ]BDH1 bd
  toBD_inj : Injective toBD
  toBD_bond : ∀ x,toBD (Psc.C4GraphSpectralTransfer.shift P.h1 x)=
    Psc.C4GraphSpectralTransfer.shift (bdH1Map bd) (toBD x)

/-- The physical read carries its literal placement and actual
neighbors at the two ends, not only a balanced pair or a length. -/
structure BoundedRead (T : LocalHull S) (a b : ℝ) (w : List (Fin 3)) : Prop where
  length : a+(w.map S.ℓ).sum=b
  placed : ∀ z∈S.place w a,z∈T.toHull.1
  left : ∃ l,(l,a-S.ℓ l)∈T.toHull.1
  right : ∃ r,(r,b)∈T.toHull.1

variable {S P} (A : Binding (K:=K) S P)

theorem path_commutes (hβ : 0<S.β) (c : ↥(LegalTriple S)) :
    (legalWord S c).flatMap A.q=(A.q c).flatMap P.word :=
  actual_collared_commutes S A.left A.right A.point_inj A.flow A.q A.qTrace
    A.interior A.midpoint A.bond P.vertex P.word A.edgeBond
    A.vertexBond A.edgeParam A.edgeTrace hβ A.flowBond c

include A in
theorem stack_coprime
    (hi : Irreducible (wordMatrix S.σ).charpoly) (hn : 1 < |(wordMatrix S.σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (wordMatrix P.word).charpoly (tensorPower (wordMatrix S.σ) d).charpoly := by
  have hi' : Irreducible (wordMatrix A.bd.σ).charpoly := by rw [A.sameRaw];exact hi
  have hn' : 1 < |(wordMatrix A.bd.σ).det| := by rw [A.sameRaw];exact hn
  have h := finite_path_tensor_coprime P A.bd A.toBD A.toBD_inj A.toBD_bond hi' hn' d hd
  rw [A.sameRaw] at h
  exact h

theorem actual_read_path {T : LocalHull S} {a b : ℝ} {w : List (Fin 3)}
    (hab : a<b) (h : BoundedRead S T a b w) :
    ∃ L : List ↥(LegalTriple S),L.flatMap (fun c=>[middle c.val])=w ∧
      ∃ v z : V,Trace s t A.point A.cell (A.flow T) a b v z (L.flatMap A.q) := by
  have hw : w≠[] := by
    intro he
    have hh := h.length
    rw [he] at hh
    simp at hh
    exact hab.ne hh
  obtain ⟨l,hl⟩ := h.left
  obtain ⟨r,hr⟩ := h.right
  have hr' : (r,a+(w.map S.ℓ).sum)∈T.toHull.1 := by rw [h.length];exact hr
  obtain ⟨L,hL,v,z,ht⟩ := read_trace_of_boundaries S A.left A.right A.point_inj
    A.flow A.q A.qTrace T l r w a hw hl hr' h.placed
  rw [h.length] at ht
  exact ⟨L,hL,v,z,ht⟩

/-- Both actual reads of the same physical stack interval yield an
existing IntervalCertificate. No degree-one minimum image length,
arbitrary polynomial labels or path equality is a premise. -/
theorem interval_certificate
    (hβ : 1<S.β) (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hn : 1 < |(wordMatrix S.σ).det|)
    {T U : LocalHull S} {a b : ℝ} (hab : a<b)
    {u v : List (Fin 3)} (hu : BoundedRead S T a b u) (hv : BoundedRead S U a b v)
    (hflow : ∀ x∈Icc a b,A.flow T x=A.flow U x) :
    Nonempty (IntervalCertificate u v) := by
  classical
  obtain ⟨l,hl,v₀,v₁,ht⟩ := actual_read_path A hab hu
  obtain ⟨r,hr,w₀,w₁,hu'⟩ := actual_read_path A hab hv
  have hp : l.flatMap A.q=r.flatMap A.q :=
    Psc.C4LiteralTrace.unique A.left A.right A.interior A.midpoint ht
      (Psc.C4LiteralTrace.replace hu' hflow)
  exact certificate_of_literal_maps S.σ (legalWord S) P.word
    (fun c=>middle c.val) A.q A.vectors
    (legalWord_raw S) (path_commutes A (zero_lt_one.trans hβ))
    A.vectorBond A.vectorWhole hi hn
    (fun d hd=>Psc.C4SingletonTransience.actual_original_coprime S hβ hi hn d hd)
    (stack_coprime A hi hn) u v l r hl hr hp


theorem interval_word_eq
    (hβ : 1<S.β) (hi : Irreducible (wordMatrix S.σ).charpoly)
    (hn : 1 < |(wordMatrix S.σ).det|)
    {T U : LocalHull S} {a b : ℝ} (hab : a<b)
    {u v : List (Fin 3)} (hu : BoundedRead S T a b u) (hv : BoundedRead S U a b v)
    (hflow : ∀ x∈Icc a b,A.flow T x=A.flow U x) : u=v := by
  obtain ⟨c⟩ := interval_certificate A hβ hi hn hab hu hv hflow
  exact c.word_eq

end Psc.C4HullIntervalTheorem
