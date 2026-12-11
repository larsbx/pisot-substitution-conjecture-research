/- Algebraic comparison between a cover nerve with only graph simplices and
   the cellular cochain quotient. The open-star incidence and cofinality of
   the concrete graph covers are the remaining topological binding. -/
import H4CechDegreeOne
import H4Subdivision

set_option autoImplicit false

namespace Psc.H4NerveGraph
open Function Set Module Psc.H4Cech.Cover Psc.GraphCohomology
open Psc.H4Cech

variable {X E : Type*} [TopologicalSpace X] (U : Cover X)
variable (src tgt : E → Fin U.n)
variable (hloop : ∀ e, src e ≠ tgt e)
variable (hunique : ∀ e e', ((src e = src e' ∧ tgt e = tgt e') ∨
    (src e = tgt e' ∧ tgt e = src e')) → e = e')
variable (hedges : ∀ i j, i ≠ j → (U.overlap i j ↔ ∃ e,
    (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i)))
variable (htriple : ∀ i j k x, x ∈ U.sets i → x ∈ U.sets j → x ∈ U.sets k →
    i = j ∨ j = k ∨ i = k)

theorem diagonal (c : U.Z1) (i : Fin U.n) : c.val i i = 0 := by
  by_cases h : U.overlap i i
  · obtain ⟨x,hi,_⟩ := h
    linarith [triple c i i i x hi hi hi]
  · exact off_overlap c i i h

theorem antisymm (c : U.Z1) (i j : Fin U.n) : c.val i j = -c.val j i := by
  by_cases h : U.overlap i j
  · obtain ⟨x,hi,hj⟩ := h
    linarith [triple c i j i x hi hj hi,diagonal U c i]
  · have h' : ¬ U.overlap j i := fun ⟨x,hj,hi⟩ => h ⟨x,hi,hj⟩
    simp [off_overlap c i j h,off_overlap c j i h']

def evalEdge : U.Z1 →ₗ[ℚ] (E → ℚ) where
  toFun c e := c.val (src e) (tgt e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hedges in
theorem evalEdge_injective : Injective (evalEdge U src tgt) := by
  intro c d h
  apply Subtype.ext; funext i j
  by_cases hij : i = j
  · subst j; rw [diagonal U c i,diagonal U d i]
  · by_cases ho : U.overlap i j
    · obtain ⟨e,he|he⟩ := (hedges i j hij).mp ho
      · exact he.1 ▸ he.2 ▸ congrFun h e
      · rw [antisymm U c i j,antisymm U d i j]
        exact congrArg Neg.neg (he.1 ▸ he.2 ▸ congrFun h e)
    · rw [off_overlap c i j ho,off_overlap d i j ho]

noncomputable def liftEdge (φ : E → ℚ) (i j : Fin U.n) : ℚ := by
  classical
  exact if h : ∃ e, src e = i ∧ tgt e = j then φ h.choose
    else if h' : ∃ e, src e = j ∧ tgt e = i then -φ h'.choose else 0

include hunique in
theorem lift_forward (φ : E → ℚ) (e : E) : liftEdge U src tgt φ (src e) (tgt e) = φ e := by
  classical
  unfold liftEdge
  split_ifs with h h'
  · exact congrArg φ (hunique _ e (Or.inl h.choose_spec))
  · exact False.elim (h ⟨e,rfl,rfl⟩)
  · exact False.elim (h ⟨e,rfl,rfl⟩)

include hloop hunique in
theorem lift_backward (φ : E → ℚ) (e : E) : liftEdge U src tgt φ (tgt e) (src e) = -φ e := by
  classical
  have hn : ¬ ∃ e', src e' = tgt e ∧ tgt e' = src e := by
    rintro ⟨e',h'⟩
    have he := hunique e' e (Or.inr h')
    subst e'
    exact hloop e h'.1
  unfold liftEdge
  rw [dif_neg hn]
  split_ifs with h
  · rw [hunique _ e (Or.inl h.choose_spec)]
  · exact False.elim (h ⟨e,rfl,rfl⟩)

include hloop in
theorem lift_diagonal (φ : E → ℚ) (i : Fin U.n) : liftEdge U src tgt φ i i = 0 := by
  have hn : ¬ ∃ e, src e = i ∧ tgt e = i := fun ⟨e,h⟩ => hloop e (h.1.trans h.2.symm)
  simp [liftEdge,hn]

include hedges hloop in
theorem lift_absent (φ : E → ℚ) (i j : Fin U.n) (h : ¬ U.overlap i j) :
    liftEdge U src tgt φ i j = 0 := by
  by_cases h' : i = j
  · subst j; exact lift_diagonal U src tgt hloop φ i
  · have hn : ¬ ∃ e, (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i) :=
      fun he => h ((hedges i j h').mpr he)
    simp [liftEdge,show ¬ ∃ e, src e = i ∧ tgt e = j from fun ⟨e,he⟩ => hn ⟨e,Or.inl he⟩,
      show ¬ ∃ e, src e = j ∧ tgt e = i from fun ⟨e,he⟩ => hn ⟨e,Or.inr he⟩]

include hloop hunique hedges in
theorem lift_antisymm (φ : E → ℚ) (i j : Fin U.n) :
    liftEdge U src tgt φ i j = -liftEdge U src tgt φ j i := by
  by_cases h : i = j
  · subst j; simp [lift_diagonal U src tgt hloop φ i]
  · by_cases ho : U.overlap i j
    · obtain ⟨e,he|he⟩ := (hedges i j h).mp ho
      · rw [← he.1,← he.2,lift_forward U src tgt hunique,lift_backward U src tgt hloop hunique,neg_neg]
      · rw [← he.1,← he.2,lift_backward U src tgt hloop hunique,lift_forward U src tgt hunique]
    · have ho' : ¬ U.overlap j i := fun ⟨x,hj,hi⟩ => ho ⟨x,hi,hj⟩
      simp [lift_absent U src tgt hloop hedges φ i j ho,lift_absent U src tgt hloop hedges φ j i ho']

include hloop hunique hedges htriple in
theorem evalEdge_surjective : Surjective (evalEdge U src tgt) := by
  intro φ
  let c : U.Z1 := ⟨liftEdge U src tgt φ,by
    constructor
    · exact lift_absent U src tgt hloop hedges φ
    · intro i j k x hi hj hk
      rcases htriple i j k x hi hj hk with h|h|h
      · subst j; simp [lift_diagonal U src tgt hloop φ i]
      · subst k; simp [lift_diagonal U src tgt hloop φ j]
      · subst k
        rw [lift_diagonal U src tgt hloop φ i,lift_antisymm U src tgt hloop hunique hedges φ i j]
        ring⟩
  exact ⟨c,funext fun e => lift_forward U src tgt hunique φ e⟩

include hedges hloop in
theorem eval_delta (b : Fin U.n → ℚ) : evalEdge U src tgt (U.delta b) = coboundary src tgt b := by
  funext e
  change U.mask (fun i j => b j - b i) (src e) (tgt e) = _
  simp [mask,(hedges _ _ (hloop e)).mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩,coboundary]

set_option maxHeartbeats 1000000 in
noncomputable def nerveCellEquiv : U.H1 ≃ₗ[ℚ] H1 src tgt := by
  let f := LinearEquiv.ofBijective (evalEdge U src tgt) ⟨evalEdge_injective U src tgt hedges,
    evalEdge_surjective U src tgt hloop hunique hedges htriple⟩
  refine Submodule.Quotient.equiv (P := LinearMap.range U.delta)
    (Q := LinearMap.range (coboundary src tgt)) f ?_
  ext z
  constructor
  · rintro ⟨c,⟨b,rfl⟩,rfl⟩
    exact ⟨b,(eval_delta U src tgt hloop hedges b).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨U.delta b,⟨b,rfl⟩,eval_delta U src tgt hloop hedges b⟩

end Psc.H4NerveGraph

namespace Psc.H4Cech.Cover
open Function Module

variable {X : Type*} [TopologicalSpace X]

/-- A stabilized cofinal family of covers computes actual Čech H¹ from
one stage. For every cover there must be a refining stage with a bijective
map from the fixed cover; checking only some finite refinements is not enough. -/
theorem include_bijective_of_cofinal_stable (U : Cover X)
    (hstable : ∀ V : Cover X, ∃ (W : Cover X) (_ : V ≤ W) (h : U ≤ W), Bijective (step U W h)) :
    Bijective (includeCover U) := by
  constructor
  · intro x y he
    obtain ⟨V,hUV,hV⟩ := Module.DirectLimit.exists_eq_of_of_eq he
    obtain ⟨W,hVW,hUW,hbij⟩ := hstable V
    apply hbij.1
    have hxy := congrArg (step V W hVW) hV
    have hc : (step V W hVW).comp (step U V hUV) = step U W hUW := by
      change (pullH1 hVW.some).comp (pullH1 hUV.some) = pullH1 hUW.some
      rw [pullH1_comp,pullH1_choice (hUV.some.comp hVW.some) hUW.some]
    change ((step V W hVW).comp (step U V hUV)) x =
      ((step V W hVW).comp (step U V hUV)) y at hxy
    rwa [hc] at hxy
  · intro z
    obtain ⟨V,x,rfl⟩ := Module.DirectLimit.exists_of z
    obtain ⟨W,hVW,hUW,hbij⟩ := hstable V
    obtain ⟨y,hy⟩ := hbij.2 (step V W hVW x)
    refine ⟨y,?_⟩
    calc
      includeCover U y = includeCover W (step U W hUW y) := (Module.DirectLimit.of_f).symm
      _ = includeCover W (step V W hVW x) := by rw [hy]
      _ = includeCover V x := Module.DirectLimit.of_f

end Psc.H4Cech.Cover
