/-
Composition with the exact previously extracted positive-rank small-cycle
construction. This is not a G1 endpoint or an invocation of a spectral
theorem. The replay must audit the actual small-cycle parcel.
-/
import LiteralRecurrentExclusion
import PaperLibG1SmallCycle

namespace Psc.LaurentStrictObstruction
open PaperLib.Pisot.Native PaperLib.Pisot.Strip
open Psc.StrictSystem (StrictSystem)
local instance : AlphabetSize 3 := ⟨by decide⟩
local instance : Nat.AtLeastTwo 3 := ⟨by decide⟩
local notation "W" => List (Fin 3)

theorem no_strictSystem_from_pinned_small_cycle (s : Fin 3 → W) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : IsPrimitive s) (hP : IsIrreduciblePisot s β) (hl : IsPerronLength s β ℓ)
    (C : Finset (W × W)) :
    ¬ StrictSystem s C := by
  obtain ⟨A,hne,hA,hsmall⟩ := psc_native_small_cycle s β ℓ hp hP hl
  exact no_strictSystem_of_small_closed_chain s β ℓ hP hl A hne hA hsmall C

end Psc.LaurentStrictObstruction
#print axioms Psc.LaurentStrictObstruction.no_strictSystem_from_pinned_small_cycle
