/-
Candidate only, outside the governed proof bank.
Geometry-to-RectangleOrigin and the conditional complete seam-square exclusion
over #689's original-incidence spectral hypothesis. No nilpotence premise.
-/
import PaddedRectangleDraft
import RectangleGeometryBridgeDraft

set_option autoImplicit false

namespace Psc.RectangleOriginDraft
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.PeriodicPartnerDynamics Psc.PeriodicPartnerReflection
open Psc.PeriodicPartnerSelection Psc.PeriodicPartnerFixedPointHull
open Psc.PeriodicPartnerFixedPointClassification Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerHull.TwinRectangleEndpointDraft
open Psc.PaddedRectangleDraft Psc.RectangleGeometryBridgeDraft
variable {S : LengthSubst (Fin 3)}

/-- The literal factorization endpoint of #689, in exactly its hull
incidence convention. The irreducibility and norm hypotheses are on S,
not on S.pow n. -/
theorem padded_rectangle_factors_hull
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    {n : ℕ} (hn : 0 < n) {u : Fin 2 → Fin 2 → List (Fin 3)}
    (l r : Fin 2 → List (Fin 3))
    (hpad : ∀ i j, (u i j).flatMap (S.iterWord n) = l i ++ u i j ++ r j) :
    ∃ p q : Fin 2 → List (Fin 3), ∀ i j, u i j = p i ++ q j := by
  have e : S.incidence.map (Nat.cast : ℕ → ℚ) = incQ S.σ := by
    ext b a
    simp [incQ, LengthSubst.incidence]
  rw [e] at hM hdet
  exact padded_rectangle_factors S.σ hM hdet hn l r
    (fun i j => by rw [iter, ← flatMap_iterWord, hpad])

/-- The exact abstract factorization interface is inhabited by the
proved #689 algebraic endpoint, with no additional premise. -/
theorem literal_padding_factorization_nonunit
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) :
    LiteralPaddingFactorization S :=
  fun _ hn _ l r hpad => padded_rectangle_factors_hull hM hdet hn l r hpad

/-- A genuinely extracted padded rectangle cannot be branch-normalized.
This is the direct composition of the geometric packet with #689's
`no_branched_padded_rectangle_hull`. -/
theorem no_branched_extraction
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    {n : ℕ} (hn : 0 < n) {T : Fin 2 → Fin 2 → Set (Fin 3 × ℝ)}
    (R : PaddedWords (S.pow n) T) : ¬ Branched R.u :=
  no_branched_padded_rectangle_hull S hM hdet hn R.l R.r R.padding

/-- At a common positive hull period, the four actual tile sets give a
factored, non-branch-normalized extraction packet. The two tail conditions
are directional and must refer to the same row/column indexing. -/
theorem extract_factored_hull_rectangle (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (U : Fin 2 → Fin 2 → S.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := S)))
    (hl : ∀ i, LeftAsymptotic AgreeLeft (U i 0) (U i 1))
    (hr : ∀ j, RightAsymptotic AgreeRight (U 0 j) (U 1 j)) :
    ∃ n > 0, (∀ i j, (S.pow n).inflate (U i j).1 = (U i j).1) ∧
      ∃ R : PaddedWords (S.pow n) (fun i j => (U i j).1),
        (¬ Branched R.u) ∧
        ∃ p q : Fin 2 → List (Fin 3), ∀ i j, R.u i j = p i ++ q j := by
  obtain ⟨n, hn, hfix, ⟨R⟩⟩ := extract_hull_rectangle hβ U hp hl hr
  exact ⟨n, hn, hfix, R, no_branched_extraction hM hdet hn R,
    padded_rectangle_factors_hull hM hdet hn R.l R.r R.padding⟩

/-- The origin is a shared separator for every periodic asymptotic rectangle
under the original nonunit incidence hypotheses. Any other shared separator
is zero as well. In particular, all four cells have origin vertices. -/
theorem origin_cut_nonunit (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (U : Fin 2 → Fin 2 → S.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := S)))
    (hl : ∀ i, LeftAsymptotic AgreeLeft (U i 0) (U i 1))
    (hr : ∀ j, RightAsymptotic AgreeRight (U 0 j) (U 1 j))
    (hdl : U 0 0 ≠ U 0 1) (hdr : U 0 0 ≠ U 1 0) :
    SharedSeparator S (fun i j => (U i j).1) 0 ∧
      ∀ z, SharedSeparator S (fun i j => (U i j).1) z → z = 0 := by
  exact origin_cut_of_factorization hβ (literal_padding_factorization_nonunit hM hdet)
    U hp hl hr hdl hdr

/-- Discharge the exact `RectangleOrigin` contract left by #675. The
start-vertex supplied by the factorization is converted to an end-vertex
in the same tiling, as required by the Twin interface. -/
theorem rectangleOrigin_nonunit (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) :
    RectangleOrigin S := by
  exact rectangleOrigin_of_factorization hβ (literal_padding_factorization_nonunit hM hdet)

/-- The actual seam-twin application of #675, now with its geometric premise
discharged conditionally on the original incidence. -/
theorem no_complete_twin_rectangle_nonunit (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (tw : Twin S) (a b : Fin 2 → Fin 3) (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1)
    (he : ∀ i j, (b i, a j) ∈ eventualEdges S.lastLetter S.firstLetter (legalSeams S)) : False :=
  no_complete_twin_rectangle hβ tw (rectangleOrigin_nonunit hβ hM hdet) a b ha hb he

/-- Conditional direct nonunit endpoint: Theorem R(1) supplies the complete
square from the existing Twin and EventualRange inputs. Neither named input
is constructed by this theorem; no H4, C4, or universal PSC closure follows. -/
theorem no_twin_eventualRange_nonunit (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (tw : Twin S) (hER : EventualRange S) : False := by
  exact no_twin_eventualRange_of_rectangleOrigin hβ tw hER
    (rectangleOrigin_nonunit hβ hM hdet)

end Psc.RectangleOriginDraft
