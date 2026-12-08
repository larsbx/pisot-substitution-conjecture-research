/- Candidate only, outside the governed proof bank. Two links from #702's rank-two constructors to
   #692's rectangle origin: the incidence conventions agree, and any premise yielding both Twin
   and EventualRange is refuted (via the determinant discharge, so no |det| premise). -/
import ResidueAssemblyDraft
import C4CollaredSpectrum

namespace Psc.NonunitRankTwoBridge
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst Psc.ResidueAssemblyDraft

/-- #702's column-count matrix is the hull incidence, cast to `ℚ`. -/
theorem wordMatrix_eq_incidence (S : LengthSubst (Fin 3)) :
    Psc.C4CollaredSpectrum.wordMatrix S.σ = S.incidence.map (Nat.cast : ℕ → ℚ) := by
  ext b a
  simp [Psc.C4CollaredSpectrum.wordMatrix, LengthSubst.incidence]

/-- Any premise from which `Twin S` and `EventualRange S` are both derived is refuted, given
`β > 1` and #702's irreducibility convention. -/
theorem not_of_twin_eventualRange {S : LengthSubst (Fin 3)} (hβ : 1 < S.β)
    (hi : Irreducible (Psc.C4CollaredSpectrum.wordMatrix S.σ).charpoly) {P : Prop}
    (tw : P → Twin S) (er : P → EventualRange S) : ¬ P := fun h =>
  no_rank_two_residue hβ (by rwa [← wordMatrix_eq_incidence]) (tw h) (er h)

end Psc.NonunitRankTwoBridge
