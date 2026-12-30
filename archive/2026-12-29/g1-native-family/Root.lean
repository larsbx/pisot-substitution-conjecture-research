import Signs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Psc.G1Family

def cubic (k : ℕ) (x : ℝ) := x^3 - k*x^2 - 2*x - 2
def Root (k : ℕ) (x : ℝ) := 1 < x ∧ cubic k x = 0 ∧ Family.Domain (min k 4) x

theorem between {k : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : cubic k a < 0)
    (hb : 0 < cubic k b) : ∃ x ∈ Set.Ioo a b, cubic k x = 0 := by
  have h : Continuous (cubic k) := by unfold cubic; fun_prop
  exact intermediate_value_Ioo hab h.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨ha,hb⟩)

theorem root_exists {k : ℕ} (hk : 1 ≤ k) : ∃ x, Root k x := by
  by_cases ht : 4 ≤ k
  · have h : (4:ℝ) ≤ k := by exact_mod_cast ht
    obtain ⟨x,⟨hx,_⟩,he⟩ := between (k:=k) (a:=k) (b:=(k:ℝ)+2)
      (by linarith) (by unfold cubic; nlinarith) (by unfold cubic; nlinarith)
    refine ⟨x,by linarith,he,?_⟩
    rw [Nat.min_eq_right ht]
    simp [Family.Domain, Family.uWeight, Family.vWeight]
    linarith
  · have : k ≤ 3 := by omega
    interval_cases k
    · obtain ⟨x,⟨hl,hr⟩,he⟩ := between (k:=1) (a:=2269530/1000000) (b:=2269531/1000000)
        (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
      exact ⟨x,by linarith,he,by norm_num [Family.Domain,Family.uWeight,Family.vWeight,Family.den,Family.lower]; constructor <;> linarith⟩
    · obtain ⟨x,⟨hl,hr⟩,he⟩ := between (k:=2) (a:=2919639/1000000) (b:=2919640/1000000)
        (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
      exact ⟨x,by linarith,he,by norm_num [Family.Domain,Family.uWeight,Family.vWeight,Family.den,Family.lower]; constructor <;> linarith⟩
    · obtain ⟨x,⟨hl,hr⟩,he⟩ := between (k:=3) (a:=3689095/1000000) (b:=3689096/1000000)
        (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
      exact ⟨x,by linarith,he,by norm_num [Family.Domain,Family.uWeight,Family.vWeight,Family.den,Family.lower]; constructor <;> linarith⟩
end Psc.G1Family
#print axioms Psc.G1Family.root_exists
