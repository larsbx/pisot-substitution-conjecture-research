import FieldInterval
import PacketPremiseReflection

namespace Psc.RenewalPacketReflection
open Psc.OccurrenceTransport
open scoped BigOperators

def evalCoeffs (x : ℝ) (f : Fin 3 → Int) : ℝ :=
  f 0 + f 1*x + f 2*x^2

def coefficients (ell : Fin 3 → Fin 3 → Int) (p : Packet) : Fin 3 → Int :=
  fun i => p.delta 0 * ell 0 i + p.delta 1 * ell 1 i + p.delta 2 * ell 2 i

theorem coeff_offset (ell : Fin 3 → Fin 3 → Int) (p : Packet) (x : ℝ) :
    evalCoeffs x (coefficients ell p) = offset (fun a => evalCoeffs x (ell a)) p.delta := by
  unfold offset dotProduct evalCoeffs coefficients
  simp [Fin.sum_univ_succ, Int.cast_add, Int.cast_mul]
  ring

def classify (ell : Fin 3 → Fin 3 → Int) (lo hi : Rat) (p : Packet) : Option Bool := do
  let z := coefficients ell p
  let a := fun i => z i + ell p.top i
  let b := fun i => ell p.bottom i - z i
  let sa ← sign (a 0) (a 1) (a 2) lo hi
  let sb ← sign (b 0) (b 1) (b 2) lo hi
  return sa == 1 && sb == 1

theorem sign_pos_iff (f : Fin 3 → Int) (lo hi : Rat) (x : ℝ)
    (h0 : 0 ≤ lo) (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ))
    (z : Int) (h : sign (f 0) (f 1) (f 2) lo hi = some z) :
    z = 1 ↔ 0 < evalCoeffs x f := by
  rcases sign_sound (f 0) (f 1) (f 2) lo hi x h0 hl hh z h with h | h | h
  · obtain ⟨hz,he⟩ := h
    subst z
    simp [evalCoeffs,he]
  · obtain ⟨hz,he⟩ := h
    subst z
    simp [evalCoeffs,he]
  · obtain ⟨hz,he⟩ := h
    subst z
    simp [evalCoeffs,not_lt_of_ge (le_of_lt he)]

-- The only remaining real premises are the root bracket and positive lengths.
theorem classify_sound (ell : Fin 3 → Fin 3 → Int) (lo hi : Rat) (x : ℝ)
    (h0 : 0 ≤ lo) (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ))
    (hp : ∀ a, 0 < evalCoeffs x (ell a)) (p : Packet) (b : Bool)
    (h : classify ell lo hi p = some b) :
    b = true ↔ p.Interior (fun a => evalCoeffs x (ell a)) := by
  unfold classify at h
  cases ha : sign (coefficients ell p 0 + ell p.top 0)
      (coefficients ell p 1 + ell p.top 1) (coefficients ell p 2 + ell p.top 2) lo hi with
  | none => simp [ha] at h
  | some a =>
    cases hb : sign (ell p.bottom 0 - coefficients ell p 0)
        (ell p.bottom 1 - coefficients ell p 1) (ell p.bottom 2 - coefficients ell p 2) lo hi with
    | none => simp [ha,hb] at h
    | some c =>
      simp [ha,hb] at h
      subst b
      rw [Packet.interior_iff_bounds _ hp]
      simp only [Bool.and_eq_true, beq_iff_eq]
      rw [sign_pos_iff (fun i => coefficients ell p i + ell p.top i) lo hi x h0 hl hh a ha,
          sign_pos_iff (fun i => ell p.bottom i - coefficients ell p i) lo hi x h0 hl hh c hb]
      have h₁ : evalCoeffs x (fun i => coefficients ell p i + ell p.top i) =
          evalCoeffs x (coefficients ell p) + evalCoeffs x (ell p.top) := by
        simp [evalCoeffs, Int.cast_add]; ring
      have h₂ : evalCoeffs x (fun i => ell p.bottom i - coefficients ell p i) =
          evalCoeffs x (ell p.bottom) - evalCoeffs x (coefficients ell p) := by
        simp [evalCoeffs, Int.cast_sub]; ring
      rw [h₁,h₂,coeff_offset]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

#print axioms classify_sound
end Psc.RenewalPacketReflection
