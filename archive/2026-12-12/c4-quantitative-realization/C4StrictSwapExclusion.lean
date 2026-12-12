/- Exact composition of the literal swap estimate with strict exclusion. -/
import C4StrictQuantitative
import BestPeresBalancedExtension

namespace Psc.C4StrictSwapExclusion

open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport
open Psc.BestPeresBalancedExtension Psc.C4StrictQuantitative Matrix

section
variable (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β K ε : ℝ)
  (hpos : ∀ a, 0 < ℓ a) (hβ : 1 < β) (hK : 0 ≤ K)
  (he : 0 < ε) (he1 : ε < 1)
  (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
  (hM : Irreducible ((inc s).map (Nat.castRingHom ℚ)).charpoly)
  (hℓ : ℓ ᵥ* (((inc s).map (Nat.castRingHom ℚ)).map (algebraMap ℚ ℝ)) = β • ℓ)
  (h : SwapBound s ℓ β K ε)

include hpos hβ hK he he1 hscale hM hℓ h

/-- Every actual irreducible balanced block is productive from the
literal all-swap estimate, not only those reachable from an original swap. -/
theorem productive_of_swap_bound (T : WordPair) (hT : IsBlock T) :
    Psc.StrictSystem.Productive s T :=
  productive_of_block_estimate s ℓ β hpos hβ hscale hM hℓ T hT
    (all_balanced_estimate s ℓ β K ε hpos hβ hK he he1 hscale h T hT.2.1)

/-- No literal finite strict system can satisfy the standing native data
and the all-swap estimate. This does not use a carrier-realization premise. -/
theorem no_strictSystem_of_swap_bound (C : Finset WordPair) :
    ¬ Psc.StrictSystem.StrictSystem s C :=
  no_strictSystem_of_all_balanced_estimate s ℓ β hpos hβ hscale hM hℓ
    (all_balanced_estimate s ℓ β K ε hpos hβ hK he he1 hscale h) C

/-- The same exclusion for arbitrary nonempty closed sets of actual
irreducible balanced noncoincident word pairs, even if infinite. -/
theorem no_closed_strict_set_of_swap_bound
    (C : Set WordPair) (hnc : ∀ T ∈ C, T.1 ≠ T.2)
    (hb : ∀ T ∈ C, IsBlock T)
    (hclosed : ∀ T ∈ C, ∀ U, Child s T U → U ∈ C) :
    ¬ C.Nonempty :=
  no_closed_strict_set_of_all_balanced_estimate s ℓ β hpos hβ hscale hM hℓ
    (all_balanced_estimate s ℓ β K ε hpos hβ hK he he1 hscale h)
    C hnc hb hclosed

end

end Psc.C4StrictSwapExclusion
