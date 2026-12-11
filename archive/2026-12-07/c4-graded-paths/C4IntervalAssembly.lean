/- Actual interval-certificate assembly. The remaining geometric
inflation commutation and graded label compatibility are explicit. -/
import C4WholeTilePaths
import C4StackPathBinding

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Psc.C4IntervalAssembly
open Function Set MonoidAlgebra
open Psc.C4OrientedTrace Psc.C4ActualBondPaths Psc.C4ActualFlowPaths
open Psc.C4AffineGraph Psc.C4RawCutBinding Psc.C4WholeTilePaths Psc.C4CollaredSpectrum
open Psc.C4StackRelation Psc.C4StackInverseLimit Psc.C4CollarStackLink
open Psc.C4CollarChainQuotient Psc.C4IntervalWords Psc.C4StackPathBinding
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerEvenTails Psc.H4CollarHull Psc.H4OpenStars
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity

variable {S : LengthSubst (Fin 3)} {P : PisotData S}
  {hR : Bijective (inflateH (S:=S))} {hβ : 1<S.β}
  {k : ℕ} {hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c k}
variable (A : RawCutBinding P hR hβ hprim)

def raw (c : ↥(LegalTriple S)) : List (Fin 3) := [middle c.val]

/-- A single literal stack path for each actual triple, with a witness
of that same path at every occurrence (not a per-word choice). -/
structure TilePathSystem where
  q : ↥(LegalTriple S) → List A.base.graph.E
  trace : ∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (a : ℝ), Occurs c.val T a →
    ∃ v w : A.base.graph.V,
      Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
        (rawFlow A T) a (a+S.ℓ (middle c.val)) v w (q c)
  length : ∀ c, ((q c).map (edgeLen A)).sum=S.ℓ (middle c.val)

theorem tilePathSystem_exists : Nonempty (TilePathSystem A) := by
  classical
  have hex (c : ↥(LegalTriple S)) :
      ∃ p : List A.base.graph.E,
        (∀ (T : LocalHull S) (a : ℝ), Occurs c.val T a →
          ∃ v w : A.base.graph.V,
            Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
              (rawFlow A T) a (a+S.ℓ (middle c.val)) v w p) ∧
        (p.map (edgeLen A)).sum=S.ℓ (middle c.val) := by
    obtain ⟨U,b,hb⟩ := c.property
    obtain ⟨v,w,p,hp,hlen⟩ := occurrence_path A hb
    refine ⟨p,?_,hlen⟩
    intro T a ha
    have hr := hp.reparam (b-a) 1 zero_lt_one
    rw [show (b-(b-a))/1=a by ring,
      show (b+S.ℓ (middle c.val)-(b-a))/1=a+S.ℓ (middle c.val) by ring] at hr
    refine ⟨v,w,trace_congr hr ?_⟩
    intro x hx
    have h := whole_tile_flow_same A ha hb (r:=x-a)
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    change rawFlow A T x=rawFlow A U (b-a+1*x)
    rw [show x=a+(x-a) by ring,show b-a+1*(a+(x-a))=b+(x-a) by ring]
    exact h
  choose q hq using hex
  exact ⟨⟨q,fun c=> (hq c).1,fun c=>(hq c).2⟩⟩

variable (Q : TilePathSystem A)

theorem vertex_left (f : A.base.graph.E) :
    A.base.graph.cell f zeroI=(A.base.graph.source f).val := rfl
theorem vertex_right (f : A.base.graph.E) :
    A.base.graph.cell f oneI=(A.base.graph.target f).val := rfl

/-- Concatenate actual whole-tile paths in literal read order. Empty
reads still need a true raw start; this is never inferred from length 0. -/
theorem read_paths (T : LocalHull S) {a b : ℝ} {u : List (Fin 3)}
    (ha : ∃ c,(c,a)∈T.toHull.1) (hu : Reads T.toHull a b u) :
    ∃ l : List ↥(LegalTriple S),
      l.flatMap raw=u ∧ ∃ v w : A.base.graph.V,
        Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
          (rawFlow A T) a b v w (l.flatMap Q.q) := by
  classical
  induction u generalizing a with
  | nil =>
    have he : a=b := by simpa [Reads] using hu.1
    subst b
    obtain ⟨c,hc⟩ := ha
    let v : A.base.graph.V := ⟨_,raw_start_vertex A T hc⟩
    exact ⟨[],rfl,v,v,.nil a v rfl⟩
  | cons c u ih =>
    have hc : (c,a)∈T.toHull.1 := hu.2 _ (by simp [place])
    let x := a+S.ℓ c
    obtain ⟨l,hl⟩ := endsAt_of_startsAt_finite (T:=T.toHull) (b:=c) hc
    obtain ⟨r,hr⟩ := start_after T.toHull.2.1 hc
    let e' : Triple (Fin 3) := (l,c,r)
    have he : Occurs e' T a := ⟨hl,hc,hr⟩
    let e : ↥(LegalTriple S) := ⟨e',⟨T,a,he⟩⟩
    obtain ⟨v,w,ht⟩ := Q.trace e T a he
    have hrest : Reads T.toHull x b u := by
      refine ⟨?_,fun p hp=>hu.2 p (List.mem_cons_of_mem _ hp)⟩
      change a+S.ℓ c+(u.map S.ℓ).sum=b
      have hh := hu.1
      simp only [List.map_cons,List.sum_cons] at hh
      linarith
    obtain ⟨es,hes,v',w',ht'⟩ := ih ⟨r,hr⟩ hrest
    have hww : w=v' := Subtype.ext
      (((ht.ends (vertex_left A) (vertex_right A)).2).symm.trans
        ((ht'.ends (vertex_left A) (vertex_right A)).1))
    subst v'
    refine ⟨e::es,?_,v,w',?_⟩
    · simp [raw,e,e',middle,hes]
    · simpa only [List.flatMap_cons] using trace_append ht ht'

/-- Same-fibre dense eventual coincidence is equality of the actual
physical flow in the stack, at every real coordinate. -/
theorem flow_eq_of_stack {T U : LocalHull S} (h : StackRel P hR T U) (x : ℝ) :
    rawFlow A T x=rawFlow A U x := by
  let T' := PeriodicPartnerLocalTopology.translate S x T
  let U' := PeriodicPartnerLocalTopology.translate S x U
  have h' : StackRel P hR T' U' := stack_translate P hR hβ x h
  change chainProject P hR A.base.ε T'=chainProject P hR A.base.ε U'
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨T',U',h',rfl,rfl⟩)

/-- The exact ordered paths coincide in the *same* actual quotient.
Endpoints are identified through their physical quotient coordinates. -/
theorem shared_trace {T U : LocalHull S} (h : StackRel P hR T U)
    {a b : ℝ} {v w v' w' : A.base.graph.V} {p p' : List A.base.graph.E}
    (hp : Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
      (rawFlow A T) a b v w p)
    (hp' : Trace A.base.graph.source A.base.graph.target Subtype.val A.base.graph.cell
      (rawFlow A U) a b v' w' p') : p=p' := by
  have ht := hp.ends (vertex_left A) (vertex_right A)
  have hu := hp'.ends (vertex_left A) (vertex_right A)
  have hv : v=v' := Subtype.ext (ht.1.symm.trans ((flow_eq_of_stack A h a).trans hu.1))
  have hw : w=w' := Subtype.ext (ht.2.symm.trans ((flow_eq_of_stack A h b).trans hu.2))
  subst v'
  subst w'
  apply trace_unique (vertex_left A) (vertex_right A)
  · intro e u h0 h1
    exact interior_not_vertex _ A.base.graph.binding e ⟨h0,h1⟩
  · intro e f hef
    apply Subtype.ext
    exact (representative_mid _ e).symm.trans (hef.trans (representative_mid _ f))
  · exact hp
  · exact trace_congr hp' (fun x _=>flow_eq_of_stack A h x)

/-- Actual interval paths produce the existing certificate as soon as
the finite-degree raw/stack label identities have been established. -/
theorem interval_cert {T U : LocalHull S} (h : StackRel P hR T U)
    {a b : ℝ} (hab : a<b) {u v : List (Fin 3)}
    (hu : Reads T.toHull a b u) (hv : Reads U.toHull a b v)
    (k : Fin 3→PolyWord)
    (hk : ∀ c, Above 2 (k c-single (FreeMonoid.of c) 1))
    (g : A.base.graph.E→PolyWord)
    (hlabel : ∀ e : ↥(LegalTriple S), Above (max u.length v.length+1)
      (pathProduct (fun c=>1+k c) (raw e)-pathProduct g (Q.q e))) :
    Nonempty (IntervalCertificate u v) := by
  have start (Z : LocalHull S) (w : List (Fin 3)) (hz : Reads Z.toHull a b w) :
      ∃ c,(c,a)∈Z.toHull.1 := by
    cases w with
    | nil => exact False.elim (hab.ne (by simpa [Reads] using hz.1))
    | cons c t => exact ⟨c,hz.2 _ (by simp [place])⟩
  obtain ⟨l,hl,l0,l1,ht⟩ := read_paths A Q T (start T u hu) hu
  obtain ⟨r,hr,r0,r1,hv'⟩ := read_paths A Q U (start U v hv) hv
  exact ⟨⟨↥(LegalTriple S),A.base.graph.E,raw,Q.q,l,r,hl,hr,
    shared_trace A h ht hv',k,hk,g,hlabel⟩⟩

end Psc.C4IntervalAssembly
