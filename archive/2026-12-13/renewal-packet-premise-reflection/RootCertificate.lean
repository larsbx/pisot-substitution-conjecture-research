import ScalingBinding
import Composition
import Mathlib.Topology.Order.IntermediateValue

namespace Psc.RenewalPacketReflection
open Psc.Incidence Psc.Binomial Psc.Reduction Psc.OccurrenceTransport Psc.OccurrenceNewborn Psc.Descendants
open Psc.RenewalPacketBound Psc.RenewalEnumeration

def cubic (c : Fin 3 → Int) (x : ℝ) : ℝ :=
  x^3 + c 2*x^2 + c 1*x + c 0

theorem root_exists (c : Fin 3 → Int) (lo hi : Rat)
    (hle : lo ≤ hi) (hl : cubic c lo ≤ 0) (hh : 0 ≤ cubic c hi) :
    ∃ x : ℝ, (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) ∧ cubic c x = 0 := by
  have hc : Continuous (cubic c) := by unfold cubic; fun_prop
  have hs := intermediate_value_Icc (show (lo : ℝ) ≤ hi by exact_mod_cast hle) hc.continuousOn
  obtain ⟨x,hx,he⟩ := hs (show 0 ∈ Set.Icc (cubic c lo) (cubic c hi) from ⟨hl,hh⟩)
  exact ⟨x,hx.1,hx.2,he⟩

/-- Intended proof-bearing consumer. All premises are finite arithmetic or
the finite literal checker; no external real-valued assumption is needed. -/
theorem finite_certificate_length (s : Sigma) (ps : List Packet) (rank : Packet → Nat)
    (ell : Fin 3 → Fin 3 → Int) (c : Fin 3 → Int) (lo hi : Rat) (K : Nat)
    (hone : 1 ≤ lo) (hle : lo ≤ hi) (hl : cubic c lo ≤ 0) (hh : 0 ≤ cubic c hi)
    (hpos : ∀ a, sign (ell a 0) (ell a 1) (ell a 2) lo hi = some 1)
    (hscale : ∀ a i, ((s a).map fun b => ell b i).sum = mulBetaCoeffs c (ell a) i)
    (hcov : check s (classify ell lo hi) ps rank = true)
    (hk : primitiveCheck s K = true) (U : WordPair) (hu : U ∈ bpaStatesNC s) :
    U.1.length ≤ lengthBudget s K ps.toFinset rank ∧
    U.2.length ≤ lengthBudget s K ps.toFinset rank := by
  obtain ⟨x,hxl,hxh,hroot⟩ := root_exists c lo hi hle hl hh
  have h0 : 0 ≤ lo := le_trans (by norm_num) hone
  have hp : ∀ a, 0 < evalCoeffs x (ell a) :=
    fun a => (sign_pos_iff (ell a) lo hi x h0 hxl hxh 1 (hpos a)).mp rfl
  have hβ : 1 ≤ x := (show (1 : ℝ) ≤ lo by exact_mod_cast hone).trans hxl
  exact reflected_length s (classify ell lo hi) ps rank _ x K
    (classify_sound ell lo hi x h0 hxl hxh hp) hcov hp hβ
    (exact_scaling s ell c x hroot hscale) hk U hu

theorem finite_certificate_enumeration (s : Sigma) (ps : List Packet) (rank : Packet → Nat)
    (ell : Fin 3 → Fin 3 → Int) (c : Fin 3 → Int) (lo hi : Rat) (K : Nat)
    (hone : 1 ≤ lo) (hle : lo ≤ hi) (hl : cubic c lo ≤ 0) (hh : 0 ≤ cubic c hi)
    (hpos : ∀ a, sign (ell a 0) (ell a 1) (ell a 2) lo hi = some 1)
    (hscale : ∀ a i, ((s a).map fun b => ell b i).sum = mulBetaCoeffs c (ell a) i)
    (hcov : check s (classify ell lo hi) ps rank = true)
    (hk : primitiveCheck s K = true)    :
    let L := lengthBudget s K ps.toFinset rank
    ∃ A, scan s (wordCount L * wordCount L - 6) seeds = some A ∧
      (↑A : Set WordPair) = bpaStatesNC s := by
  obtain ⟨x,hxl,hxh,hroot⟩ := root_exists c lo hi hle hl hh
  have h0 : 0 ≤ lo := le_trans (by norm_num) hone
  have hp : ∀ a, 0 < evalCoeffs x (ell a) :=
    fun a => (sign_pos_iff (ell a) lo hi x h0 hxl hxh 1 (hpos a)).mp rfl
  have hβ : 1 ≤ x := (show (1 : ℝ) ≤ lo by exact_mod_cast hone).trans hxl
  exact reflected_enumeration s (classify ell lo hi) ps rank _ x K
    (classify_sound ell lo hi x h0 hxl hxh hp) hcov hp hβ
    (exact_scaling s ell c x hroot hscale) hk

theorem finite_certificate_selected_hit (s : Sigma) (ps : List Packet) (rank : Packet → Nat)
    (ell : Fin 3 → Fin 3 → Int) (c : Fin 3 → Int) (lo hi : Rat) (K : Nat)
    (hone : 1 ≤ lo) (hle : lo ≤ hi) (hl : cubic c lo ≤ 0) (hh : 0 ≤ cubic c hi)
    (hpos : ∀ a, sign (ell a 0) (ell a 1) (ell a 2) lo hi = some 1)
    (hscale : ∀ a i, ((s a).map fun b => ell b i).sum = mulBetaCoeffs c (ell a) i)
    (hcov : check s (classify ell lo hi) ps rank = true)
    (hk : primitiveCheck s K = true)    (U : WordPair) (hu : U ∈ bpaStatesNC s) :
    let L := lengthBudget s K ps.toFinset rank
    ∃ q : WordPair, q.1 = q.2 ∧ ∃ k ≤ wordCount L * wordCount L - 1,
      Psc.RenewalReflection.PathN s k U q := by
  obtain ⟨x,hxl,hxh,hroot⟩ := root_exists c lo hi hle hl hh
  have h0 : 0 ≤ lo := le_trans (by norm_num) hone
  have hp : ∀ a, 0 < evalCoeffs x (ell a) :=
    fun a => (sign_pos_iff (ell a) lo hi x h0 hxl hxh 1 (hpos a)).mp rfl
  have hβ : 1 ≤ x := (show (1 : ℝ) ≤ lo by exact_mod_cast hone).trans hxl
  exact reflected_selected_hit s (classify ell lo hi) ps rank _ x K
    (classify_sound ell lo hi x h0 hxl hxh hp) hcov hp hβ
    (exact_scaling s ell c x hroot hscale) hk U hu

#print axioms finite_certificate_enumeration
#print axioms finite_certificate_selected_hit
#print axioms root_exists
#print axioms finite_certificate_length
end Psc.RenewalPacketReflection
