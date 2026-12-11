/- Construct the nonzero first ordered defect from a literal finite
balanced carrier. Instead of assuming an intertwiner, take the first
degree at which its two coherent raw label products differ. -/
import C4DegreeOneBinding
import C4StrictDefectWall

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Psc.C4StrictLeadingDefect
open Function Polynomial Module Matrix MonoidAlgebra
open Psc.C4CollaredSpectrum Psc.C4TensorSpectrum Psc.C4TruncatedTop
open Psc.C4TensorAction Psc.C4WordLift Psc.C4WordOperators
open Psc.C4DegreeOneBinding Psc.C4IntervalLabels
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity

noncomputable def rawBase (a : Fin 3) : C4TruncatedTop.Trunc 1 := labelOne (letterVec a)

theorem rawBase_good (σ : Fin 3→List (Fin 3)) :
    Good (wordMatrix σ) σ 1 rawBase :=
  good_of_additive (wordMatrix σ) σ letterVec (raw_additive σ)

theorem raw_coprime (σ : Fin 3→List (Fin 3))
    (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1< |(wordMatrix σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (edgeOp ℚ σ).charpoly (tensorPower (wordMatrix σ) d).charpoly := by
  rw [edgeOp_charpoly]
  apply tensor_coprime _ hi hn _ ?_ d hd
  intro L _ _ z hz
  exact Or.inl hz

variable (σ : Fin 3→List (Fin 3))
variable (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1< |(wordMatrix σ).det|)

noncomputable def rawLabels (n : ℕ) : Fin 3→C4TruncatedTop.Trunc (n+1) :=
  labels (wordMatrix σ) σ rawBase (rawBase_good σ) (raw_coprime σ hi hn) n

theorem rawLabels_good (n : ℕ) :
    Good (wordMatrix σ) σ (n+1) (rawLabels σ hi hn n) :=
  labels_good _ _ _ _ _ n

theorem rawLabels_drop (n : ℕ) (a : Fin 3) :
    drop (n+1) (rawLabels σ hi hn (n+1) a)=rawLabels σ hi hn n a :=
  labels_drop _ _ _ _ _ n a

theorem rawLabels_zero : rawLabels σ hi hn 0=rawBase := by
  funext a
  exact labels_degreeOne (wordMatrix σ) σ rawBase (rawBase_good σ)
    (raw_coprime σ hi hn) 0 a

/-- Exact finite word separation for the actual coherent raw labels,
not just for an assumed separating map. -/
theorem rawLabels_separate (n : ℕ) (u v : List (Fin 3))
    (hu : u.length≤n+1) (hv : v.length≤n+1)
    (he : pathProduct (rawLabels σ hi hn n) u=
      pathProduct (rawLabels σ hi hn n) v) : u=v := by
  classical
  choose p hp using fun a : Fin 3=>Ideal.Quotient.mk_surjective (rawLabels σ hi hn n a)
  have hp' (a : Fin 3) : q (n+1) (p a)=rawLabels σ hi hn n a := hp a
  let k : Fin 3→C4TruncatedTop.PolyWord := fun a=>p a-1
  have hk (a : Fin 3) : Above 2 (k a-MonoidAlgebra.single (FreeMonoid.of a) 1) := by
    have hh := label_representative_low (wordMatrix σ) σ rawBase
      (rawBase_good σ) (raw_coprime σ hi hn) n a (p a)
      (1+MonoidAlgebra.single (FreeMonoid.of a) 1) (hp' a) (raw_label a)
    simpa [k,sub_sub] using hh
  have hq (a : Fin 3) : q (n+1) (1+k a)=rawLabels σ hi hn n a := by
    rw [show 1+k a=p a by dsimp [k];abel]
    exact hp' a
  have hEq : q (n+1) (pathProduct (fun a=>1+k a) u)=
      q (n+1) (pathProduct (fun a=>1+k a) v) := by
    rw [product_q,product_q,funext hq]
    exact he
  have hA := (q_eq_iff (n+1) _ _).mp hEq
  apply word_separation k hk u v (n+1) hu hv
  intro w hw
  have hh := hA (FreeMonoid.ofList w) (by rw [FreeMonoid.toList_ofList];omega)
  simpa only [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] using hh

/-- Balance kills degree one, with every letter coordinate retained. -/
theorem balanced_degreeOne (u v : List (Fin 3))
    (hb : ∀ a,u.count a=v.count a) :
    pathProduct (rawLabels σ hi hn 0) u=pathProduct (rawLabels σ hi hn 0) v := by
  rw [rawLabels_zero]
  change pathProduct (fun a=>labelOne (letterVec a)) u=
    pathProduct (fun a=>labelOne (letterVec a)) v
  rw [path_labelOne,path_labelOne]
  congr 1
  funext a
  rw [sum_letterVec,sum_letterVec,hb a]

theorem product_map_ring {A R R' : Type*} [Ring R] [Ring R']
    (F : R→+*R') (g : A→R) (w : List A) :
    F (pathProduct g w)=pathProduct (fun a=>F (g a)) w := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    simp only [pathProduct,List.map_cons,List.prod_cons,map_mul] at ih ⊢
    rw [ih]

theorem rawProduct_drop (n : ℕ) (w : List (Fin 3)) :
    drop (n+1) (pathProduct (rawLabels σ hi hn (n+1)) w)=
      pathProduct (rawLabels σ hi hn n) w := by
  rw [product_map_ring,funext (rawLabels_drop σ hi hn n)]

section FiniteCarrier
variable {C : Type} [Fintype C] [DecidableEq C]
variable (f : C→List C) (left right : C→List (Fin 3))

/-- Products of constant-one raw labels act as the identity on the
highest degree, from either side. -/
theorem path_top_left {n : ℕ} (g : Fin 3→C4TruncatedTop.Trunc n)
    (hg : ∀ a,ConstantOne n (g a)) (w : List (Fin 3)) (u : TensorIndex n→ℚ) :
    pathProduct g w*top n u=top n u := by
  induction w with
  | nil => simp [pathProduct]
  | cons a w ih =>
    change (g a*pathProduct g w)*top n u=top n u
    rw [mul_assoc,ih,constantOne_left (hg a)]

theorem path_top_right {n : ℕ} (g : Fin 3→C4TruncatedTop.Trunc n)
    (hg : ∀ a,ConstantOne n (g a)) (w : List (Fin 3)) (u : TensorIndex n→ℚ) :
    top n u*pathProduct g w=top n u := by
  induction w with
  | nil => simp [pathProduct]
  | cons a w ih =>
    change top n u*(g a*pathProduct g w)=top n u
    rw [← mul_assoc,constantOne_right (hg a),ih]

/-- A first visible difference is additive on the *literal* reduction
children because all lower degrees coincide. Higher corrections
cannot enter the square-zero top layer. -/
theorem leading_columns {n : ℕ} (hpos : 0<n)
    (g : Fin 3→C4TruncatedTop.Trunc n) (hg : Good (wordMatrix σ) σ n g)
    (hl : ∀ c,(f c).flatMap left=(left c).flatMap σ)
    (hr : ∀ c,(f c).flatMap right=(right c).flatMap σ)
    (δ : C→TensorIndex n→ℚ)
    (hδ : ∀ c,top n (δ c)=pathProduct g (left c)-pathProduct g (right c)) :
    ∀ c,((f c).map δ).sum=(tensorPower (wordMatrix σ) n).toLin' (δ c) := by
  let a : C→C4TruncatedTop.Trunc n := fun e=>pathProduct g (left e)
  let b : C→C4TruncatedTop.Trunc n := fun e=>pathProduct g (right e)
  have he : a=(fun e=>b e+top n (δ e)) := by
    funext e
    change pathProduct g (left e)=pathProduct g (right e)+top n (δ e)
    rw [hδ e];abel
  intro c
  apply top_injective n
  have hadd := pathProduct_add_correction b δ (top n)
    (fun e u=>path_top_left g hg.1 (right e) u)
    (fun e u=>path_top_right g hg.1 (right e) u)
    (top_square_zero n hpos) (f c)
  rw [← he] at hadd
  have hA := pullback_equivariant f σ left (truncSubst (wordMatrix σ) n).toMonoidHom
    g hl hg.2 c
  have hB := pullback_equivariant f σ right (truncSubst (wordMatrix σ) n).toMonoidHom
    g hr hg.2 c
  change pathProduct a (f c)=truncSubst (wordMatrix σ) n (a c) at hA
  change pathProduct b (f c)=truncSubst (wordMatrix σ) n (b c) at hB
  calc
    top n (((f c).map δ).sum)=pathProduct a (f c)-pathProduct b (f c) := by
      rw [hadd];abel
    _=truncSubst (wordMatrix σ) n (a c-b c) := by rw [hA,hB,map_sub]
    _=top n ((tensorPower (wordMatrix σ) n).toLin' (δ c)) := by
      change truncSubst (wordMatrix σ) n (pathProduct g (left c)-pathProduct g (right c))=_
      rw [← hδ,truncSubst_top]

noncomputable def columnMap {n : ℕ} (δ : C→TensorIndex n→ℚ) :
    (C→ℚ)→ₗ[ℚ](TensorIndex n→ℚ) :=
  (Pi.basisFun ℚ C).constr ℚ δ

theorem columnMap_basis {n : ℕ} (δ : C→TensorIndex n→ℚ) (c : C) :
    columnMap δ (Pi.basisFun ℚ C c)=δ c :=
  Module.Basis.constr_basis (Pi.basisFun ℚ C) ℚ δ c

theorem columnMap_intertwines {n : ℕ} (δ : C→TensorIndex n→ℚ)
    (hδ : ∀ c,((f c).map δ).sum=(tensorPower (wordMatrix σ) n).toLin' (δ c)) :
    ∀ x,columnMap δ (edgeOp ℚ f x)=
      (tensorPower (wordMatrix σ) n).toLin' (columnMap δ x) := by
  let D := (tensorPower (wordMatrix σ) n).toLin'
  let Q := columnMap δ
  have hs (w : List C) :
      Q ((w.map (fun a=>Pi.basisFun ℚ C a)).sum)=(w.map δ).sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons,List.sum_cons,map_add,ih,Q,columnMap_basis]
  have he : Q.comp (edgeOp ℚ f)=D.comp Q := by
    apply (Pi.basisFun ℚ C).ext
    intro c
    change Q (edgeOp ℚ f (Pi.basisFun ℚ C c))=D (Q (Pi.basisFun ℚ C c))
    rw [edgeOp,Module.Basis.constr_basis,hs]
    change ((f c).map δ).sum=D (columnMap δ (Pi.basisFun ℚ C c))
    rw [columnMap_basis]
    exact hδ c
  intro x
  exact LinearMap.congr_fun he x

/-- Without a noncoincident state there is no nonzero first defect
to feed the spectral obstruction. -/
theorem equal_track_columns_zero {n : ℕ} (g : Fin 3→C4TruncatedTop.Trunc n)
    (h : ∀ c,left c=right c) (δ : C→TensorIndex n→ℚ)
    (he : ∀ c,top n (δ c)=pathProduct g (left c)-pathProduct g (right c)) :
    columnMap δ=0 := by
  have hzero (c : C) : δ c=0 := by
    apply top_injective n
    rw [he,h c,sub_self,map_zero]
  apply (Pi.basisFun ℚ C).ext
  intro c
  rw [columnMap_basis,hzero]
  rfl

include hi hn

/-- Construct the all-degree obstruction for a finite balanced
carrier without a prescribed defect degree, a Lie-sector assumption
or a guessed nonzero matrix. The cutoff is finite for every pair. -/
theorem first_defect
    (hl : ∀ c,(f c).flatMap left=(left c).flatMap σ)
    (hr : ∀ c,(f c).flatMap right=(right c).flatMap σ)
    (hb : ∀ c a,(left c).count a=(right c).count a)
    (hne : ∃ c,left c≠right c) :
    ∃ (d : ℕ),2≤d ∧ ∃ (Q : (C→ℚ)→ₗ[ℚ](TensorIndex d→ℚ)),
      Q≠0 ∧ ∀ x,Q (edgeOp ℚ f x)=(tensorPower (wordMatrix σ) d).toLin' (Q x) := by
  classical
  let Visible (n : ℕ) : Prop := ∃ c,
    pathProduct (rawLabels σ hi hn n) (left c)≠
      pathProduct (rawLabels σ hi hn n) (right c)
  have hex : ∃ n,Visible n := by
    obtain ⟨c,hc⟩ := hne
    let n := max (left c).length (right c).length
    exact ⟨n,c,fun h=>hc (rawLabels_separate σ hi hn n _ _
      (le_trans (le_max_left _ _) (Nat.le_succ _))
      (le_trans (le_max_right _ _) (Nat.le_succ _)) h)⟩
  have hmin : Visible (Nat.find hex) := Nat.find_spec hex
  cases hN : Nat.find hex with
  | zero =>
    rw [hN] at hmin
    obtain ⟨c,hc⟩ := hmin
    exact False.elim (hc (balanced_degreeOne σ hi hn _ _ (hb c)))
  | succ n =>
    have hlo (c : C) :
        pathProduct (rawLabels σ hi hn n) (left c)=
          pathProduct (rawLabels σ hi hn n) (right c) := by
      by_contra h
      exact Nat.find_min hex (show n<Nat.find hex by rw [hN];omega) ⟨c,h⟩
    let g := rawLabels σ hi hn (n+1)
    have hker (c : C) : drop (n+1) (pathProduct g (left c)-pathProduct g (right c))=0 := by
      change drop (n+1) (pathProduct (rawLabels σ hi hn (n+1)) (left c)-
        pathProduct (rawLabels σ hi hn (n+1)) (right c))=0
      rw [map_sub,rawProduct_drop,rawProduct_drop,hlo,sub_self]
    choose δ hδ using fun c=>top_kernel (n+1) _ (hker c)
    have hcolumns := leading_columns σ f left right (by omega : 0<n+2)
      g (rawLabels_good σ hi hn (n+1)) hl hr δ hδ
    refine ⟨n+2,by omega,columnMap δ,?_,columnMap_intertwines σ f δ hcolumns⟩
    intro hzero
    rw [hN] at hmin
    obtain ⟨c,hc⟩ := hmin
    have hc' : δ c=0 := by
      have he := congrArg (fun L : (C→ℚ)→ₗ[ℚ](TensorIndex (n+2)→ℚ)=>
        L (Pi.basisFun ℚ C c)) hzero
      simpa only [columnMap_basis,LinearMap.zero_apply] using he
    have hd := hδ c
    rw [hc',map_zero] at hd
    exact hc (sub_eq_zero.mp hd.symm)

/-- The nonunit spectral wall now applies to the literal carrier
without an assumed nonzero intertwiner. -/
theorem strict_refutes_support
    (hl : ∀ c,(f c).flatMap left=(left c).flatMap σ)
    (hr : ∀ c,(f c).flatMap right=(right c).flatMap σ)
    (hb : ∀ c a,(left c).count a=(right c).count a)
    (hne : ∃ c,left c≠right c) :
    ¬ (∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
      aeval z (edgeOp ℚ f).charpoly=0 →
      aeval z (wordMatrix σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1) := by
  obtain ⟨d,hd,Q,hQ,hcomm⟩ := first_defect σ hi hn f left right hl hr hb hne
  exact Psc.C4StrictDefectWall.defect_refutes_support (edgeOp ℚ f) (wordMatrix σ)
    hi hn d hd Q hQ hcomm

end FiniteCarrier
end Psc.C4StrictLeadingDefect
