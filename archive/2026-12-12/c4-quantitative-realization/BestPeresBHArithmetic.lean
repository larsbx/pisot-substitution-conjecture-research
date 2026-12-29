/-
Arithmetic specialization of the selected first-hit and swap-prefix
bridge. The actual seed carrier follows from existing Pisot contraction;
no finite catalogue premise or second independent eigenrow is imposed.
-/
import BestPeresBHBounds
import PscVerif.BHPisotFiniteBPA

namespace Psc.BestPeresBHBounds

open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceFinite
open Psc.BHFiniteReachability Psc.BHFiniteCarrier Psc.BHBoundedFactors
open Psc.BHPisotFiniteBPA Psc.BestPeresTransfer
open Matrix Polynomial

/-- The canonical arithmetic cover supplies finiteness for the exact
complete actual seed domain, not just an arbitrary supplied finite set.
All-child closure proves coverage at every literal generation. -/
theorem seed_packets_finite_of_pisot (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hpisot : ∀ z : ℂ, aeval z ((inc s).map (Nat.castRingHom ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1)
    (T : WordPair) : (seedPackets s ℓ T).Finite := by
  obtain ⟨C,hseed,hclosed,_⟩ := finite_closed_packet_cover_of_pisot s ℓ β
    hpos hscale hM hpisot T
  have hall := covers_seed_iterates_of_closed s ℓ β hpos (zero_lt_one.trans hβ)
    hscale T C hseed hclosed
  apply C.finite_toSet.subset
  rintro p ⟨k,top,bot,hov,rfl⟩
  exact hall k top bot hov

/-- The source length-scaling equation, not a caller-supplied second
eigenrow, fixes the rational-incidence to real-length orientation. -/
theorem rational_left_eigen_of_scaling (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a) :
    ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ := by
  have hm : (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) =
      (inc s).map (Nat.cast : ℕ → ℝ) := by
    ext i j
    simp [Matrix.map_apply]
  rw [hm]
  exact left_eigen_of_scaling s ℓ β hscale

/-- Single endpoint: the Pisot arithmetic hypotheses construct the actual
finite carrier; the estimate supplies selected full diagonal witnesses
of bounded length for all actual packet states. This yields BH but also
retains label equality, required for strong coincidence. -/
theorem all_actual_bounded_of_pisot_estimate
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (hpisot : ∀ z : ℂ, aeval z ((inc s).map (Nat.castRingHom ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1)
    (T : WordPair) (he : BestPeresEstimate s ℓ β T) :
    ∃ hfin : (seedPackets s ℓ T).Finite,
      ∀ p ∈ seedPackets s ℓ T, ∃ n < hfin.toFinset.card,
        ∃ q, Steps (InteriorStep s ℓ) p q n ∧ q.Diagonal := by
  let hfin := seed_packets_finite_of_pisot s ℓ β hpos hβ hscale hM hpisot T
  exact ⟨hfin, fun _ hp => seed_diagonal_bounded_of_estimate
    s ℓ β hpos hβ hscale hM (rational_left_eigen_of_scaling s ℓ β hscale) T he hfin hp⟩

/-- Conditional C4 exclusion with the Perron row derived from exact
physical scaling. No finite-seed cover or strict realization assumption
is added to this canonical strict-system exclusion. -/
theorem no_strictSystem_of_swap_estimates_scaling
    (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
    (he : ∀ a b : Fin 3, a ≠ b → BestPeresEstimate s ℓ β ([a,b],[b,a]))
    (C : Finset WordPair) : ¬ Psc.StrictSystem.StrictSystem s C :=
  no_strictSystem_of_swap_estimates s ℓ β hpos hβ hscale hM
    (rational_left_eigen_of_scaling s ℓ β hscale) he C

end Psc.BestPeresBHBounds
