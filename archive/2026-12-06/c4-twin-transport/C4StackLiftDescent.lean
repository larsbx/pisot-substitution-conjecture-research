import C4ActualAffineGraph
import C4CircleKernel

namespace Psc.C4StackLiftDescent
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4PartnerTransport Psc.C4PhaseClassRank
open Psc.C4CircleCharts Psc.C4CircleClass Psc.C4CircleKernel
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

def stackProjection : C(LocalHull S, StackHull P hR) :=
  ⟨Quotient.mk (stackSetoid P hR), continuous_quot_mk⟩

/-- A real lift of a circle function on the stack has a constant real
difference along each common translate of a stack-related pair. -/
theorem lift_difference_translate (hβ : 1<S.β) (z : C(StackHull P hR,PhaseCircle))
    (φ : C(LocalHull S,ℝ))
    (hφ : ∀ T, z (stackProjection P hR T) = (φ T : PhaseCircle))
    {A B : LocalHull S} (hAB : StackRel P hR A B) (t : ℝ) :
    φ (translate S t B) - φ (translate S t A) = φ B - φ A := by
  have hZ (u : ℝ) : ∃ n : ℤ, φ (translate S u B) - φ (translate S u A) = n := by
    have hq : stackProjection P hR (translate S u A) =
        stackProjection P hR (translate S u B) :=
      Quotient.sound (stack_translate P hR hβ u hAB)
    have he := congrArg z hq
    rw [hφ,hφ] at he
    have hz : ((φ (translate S u B) - φ (translate S u A) : ℝ) : PhaseCircle) = 0 := by
      rw [AddCircle.coe_sub,he,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    rw [zsmul_eq_mul,mul_one] at hn
    exact ⟨n,hn.symm⟩
  let d : ℝ → ℝ := fun u => φ (translate S u B) - φ (translate S u A) - (φ B-φ A)
  have hd : Continuous d :=
    ((φ.continuous.comp ((continuous_translate S).comp (continuous_id.prodMk continuous_const))).sub
      (φ.continuous.comp ((continuous_translate S).comp (continuous_id.prodMk continuous_const)))).sub continuous_const
  have h0 : d 0 = 0 := by simp [d]
  have hInt (u : ℝ) : ∃ n : ℤ, d u = n := by
    obtain ⟨n,hn⟩ := hZ u
    obtain ⟨m,hm⟩ := hZ 0
    simp only [PeriodicPartnerLocalTopology.translate_zero] at hm
    refine ⟨n-m,?_⟩
    simp [d,hn,hm]
  have h := integer_path_zero d hd h0 hInt t
  dsimp [d] at h
  linarith

/-- Compactness and primitive minimality force every such difference to vanish:
the fixed-difference closed relation projects onto the entire hull, including
a maximizer and a minimizer of the lift. -/
theorem lift_constant_on_stack (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (z : C(StackHull P hR,PhaseCircle))
    (φ : C(LocalHull S,ℝ))
    (hφ : ∀ T, z (stackProjection P hR T) = (φ T : PhaseCircle))
    {A B : LocalHull S} (hAB : StackRel P hR A B) : φ A = φ B := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let c := φ B - φ A
  let R : Set (LocalHull S × LocalHull S) :=
    {p | StackRel P hR p.1 p.2 ∧ φ p.2 - φ p.1 = c}
  have hc : IsClosed R := (stack_closed P hR hβ).inter
    (isClosed_eq ((φ.continuous.comp continuous_snd).sub
      (φ.continuous.comp continuous_fst)) continuous_const)
  have hAll (T : LocalHull S) : ∃ U, φ U - φ T = c := by
    have hclosed : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace _ hc
    have hT : T ∈ Prod.fst '' R := by
      apply hclosed.closure_subset_iff.mpr ?_ (dense_translate hβ hprim A T)
      rintro _ ⟨t,rfl⟩
      exact ⟨(translate S t A,translate S t B),
        ⟨stack_translate P hR hβ t hAB,lift_difference_translate P hR hβ z φ hφ hAB t⟩,rfl⟩
    obtain ⟨p,hp,he⟩ := hT
    exact ⟨p.2,he ▸ hp.2⟩
  obtain ⟨T,_,hT⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set (LocalHull S)).Nonempty from ⟨A,mem_univ A⟩) φ.continuous.continuousOn
  obtain ⟨U,hU⟩ := hAll T
  have hle : φ U ≤ φ T := hT (mem_univ U)
  obtain ⟨V,_,hV⟩ := isCompact_univ.exists_isMinOn (show (univ : Set (LocalHull S)).Nonempty from ⟨A,mem_univ A⟩) φ.continuous.continuousOn
  obtain ⟨W,hW⟩ := hAll V
  have hge : φ V ≤ φ W := hV (mem_univ W)
  dsimp [c] at hU hW
  linarith

/-- Real-lift descent is unconditional on a finite graph model. -/
theorem stack_real_lift (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (z : C(StackHull P hR,PhaseCircle))
    (φ : C(LocalHull S,ℝ))
    (hφ : ∀ T, z (stackProjection P hR T) = (φ T : PhaseCircle)) :
    ∃ ψ : C(StackHull P hR,ℝ), ∀ x, z x = (ψ x : PhaseCircle) := by
  let g : StackHull P hR → ℝ := Quotient.lift φ
    (fun _ _ h => lift_constant_on_stack P hR hβ hprim z φ hφ h)
  have hg : Continuous g := (isQuotientMap_quotient_mk' (s:=stackSetoid P hR)).continuous_iff.mpr φ.continuous
  refine ⟨⟨g,hg⟩,?_⟩
  intro x
  obtain ⟨T,rfl⟩ := Quotient.exists_rep x
  exact hφ T

/-- Pullback reflects the zero rational Cech class of every represented
circle function. Arbitrary rational classes still require representation. -/
theorem stack_phaseClass_zero_reflect (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (z : C(StackHull P hR,PhaseCircle)) :
    letI : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
    letI : CompactSpace (StackHull P hR) := stackCompact P hR
    phaseClass (z.comp (stackProjection P hR)) = 0 → phaseClass z = 0 := by
  intro hz
  letI : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  letI : CompactSpace (StackHull P hR) := stackCompact P hR
  obtain ⟨φ,hφ⟩ := phaseClass_kernelLift _ hz
  obtain ⟨ψ,hψ⟩ := stack_real_lift P hR hβ hprim z φ hφ
  exact phaseClass_zero_of_lift z ψ hψ
end Psc.C4StackLiftDescent
