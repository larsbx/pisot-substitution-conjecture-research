import PaperLibG1Native
import NativeEnumeration

/-! Compose the accepted native G1 endpoint with the literal executable
enumerator. The existential Pisot witness is a proof input, not a runtime
real-number or length-envelope input. -/
namespace Psc.G1Renewal
open Psc.Descendants Psc.RenewalReflection Psc.RenewalEnumeration Psc.ExternalG1

/-- No supplied finite graph, numeric bound, or Perron length is needed. -/
def enumeratePIP (s : Sigma) (h : ∃ β : ℝ, NativePIP s β) :
    {C : Carrier // (↑C : Set Pair) = bpaStatesNC s} :=
  enumerateNative s (by
    obtain ⟨β, hβ⟩ := h
    exact (native_stationary_G1 s β hβ).1)

theorem enumeratePIP_exact (s : Sigma) (h : ∃ β : ℝ, NativePIP s β) :
    (↑(enumeratePIP s h).val : Set Pair) = bpaStatesNC s :=
  (enumeratePIP s h).property

/-- Proof irrelevance identifies the executable result with the existing
finite-carrier reference, regardless of the mathematical proof of finiteness. -/
theorem enumeratePIP_agrees (s : Sigma) (h : ∃ β : ℝ, NativePIP s β)
    (hf : (bpaStatesNC s).Finite) :
    (enumeratePIP s h).val = (enumerateNative s hf).val := rfl

theorem reached_productive (s : Sigma) (h : ∃ β : ℝ, NativePIP s β)
    (p : Pair) (hp : p ∈ bpaStatesNC s) : Psc.StrictSystem.Productive s p := by
  obtain ⟨β, hβ⟩ := h
  obtain ⟨T, hT, hpath⟩ := hp
  exact ((native_stationary_G1 s β hβ).2.2 T (seeds_isBlock T hT)).2 p hpath

/-- Actual discovered cardinality, not an externally guessed envelope. -/
theorem enumeratePIP_selected_hit (s : Sigma) (h : ∃ β : ℝ, NativePIP s β)
    (p : Pair) (hp : p ∈ bpaStatesNC s) :
    ∃ q, q.1 = q.2 ∧ ∃ k ≤ (enumeratePIP s h).val.card - 1, PathN s k p q := by
  have hD : bpaStatesNC s ⊆ (↑(enumeratePIP s h).val : Set Pair) := by
    rw [enumeratePIP_exact s h]
  exact productive_hit_card_bound s _ hD p hp (reached_productive s h p hp)

theorem enumeratePIP_capped_complete (s : Sigma) (h : ∃ β : ℝ, NativePIP s β) :
    ∃ C, scan s ((enumeratePIP s h).val.card - (seeds : Carrier).card) seeds = some C ∧
      (↑C : Set Pair) = bpaStatesNC s := by
  have hD : bpaStatesNC s ⊆ (↑(enumeratePIP s h).val : Set Pair) := by
    rw [enumeratePIP_exact s h]
  exact scan_native_complete s _ hD

end Psc.G1Renewal

#print axioms Psc.G1Renewal.enumeratePIP
#print axioms Psc.G1Renewal.enumeratePIP_exact
#print axioms Psc.G1Renewal.enumeratePIP_agrees
#print axioms Psc.G1Renewal.reached_productive
#print axioms Psc.G1Renewal.enumeratePIP_selected_hit
#print axioms Psc.G1Renewal.enumeratePIP_capped_complete
