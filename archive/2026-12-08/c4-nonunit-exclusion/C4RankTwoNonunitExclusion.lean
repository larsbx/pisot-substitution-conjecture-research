/- Scoped direct exclusion: compose the actual rank-two witnesses with the
merged rectangle-origin endpoint. No rank-two, C4 or PSC assertion
outside the explicit hypotheses of this theorem is made. -/
import C4RankTwoNonunitAssembly
import RectangleOriginDraft
import PscVerif.Cyclicity

set_option autoImplicit false
namespace Psc.C4RankTwoNonunitExclusion

open Function Set Polynomial Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization
open Psc.C4CollaredSpectrum Psc.C4RankTwoNonunitAssembly

variable (S : LengthSubst (Fin 3))

/-- Both upstream routes use the same unpowered, literal incidence matrix. -/
theorem incidence_eq_wordMatrix :
    S.incidence.map (Nat.cast : ℕ → ℚ) = wordMatrix S.σ := by
  ext i j
  simp [LengthSubst.incidence, wordMatrix]

/-- The integral determinant of the original incidence is the rational
word-matrix determinant. -/
theorem det_wordMatrix_eq_intCast :
    (wordMatrix S.σ).det = ((S.incidence.map (Nat.castRingHom ℤ)).det : ℚ) := by
  rw [← incidence_eq_wordMatrix]
  change (S.incidence.map (Nat.cast : ℕ → ℚ)).det =
    (Int.castRingHom ℚ) ((S.incidence.map (Nat.castRingHom ℤ)).det)
  calc
    _ = ((Int.castRingHom ℚ).mapMatrix
        (S.incidence.map (Nat.castRingHom ℤ))).det := by
      rfl
    _ = _ := (RingHom.map_det _ _).symm

variable (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
variable (hβ : 1 < S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
variable (hi : Irreducible (wordMatrix S.σ).charpoly)

include hβ hprim hi in
/-- Exclude actual ternary rank two at every nonunit determinant,
including the even determinant residues. Both Twin and EventualRange
are constructed by the merged actual assembly. -/
theorem not_rankTwo_of_nonunit (hn : 1 < |(wordMatrix S.σ).det|) :
    ¬ RankTwo S data hR := by
  intro hrank
  have hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly := by
    rwa [incidence_eq_wordMatrix]
  have hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖ := by
    rw [incidence_eq_wordMatrix, Complex.norm_ratCast, ← Rat.cast_abs]
    exact_mod_cast hn
  exact Psc.RectangleOriginDraft.no_twin_eventualRange_nonunit hβ hM hdet
    (twin_rankTwo_nonunit S data hR hβ hprim hi hn hrank)
    (rankTwo_eventualRange S data hR hβ hprim hi hn hrank)

include hβ hprim hi in
/-- Under the same explicit expansion, primitivity, realization and
irreducible characteristic-polynomial hypotheses, any remaining actual
rank-two case has an integral determinant of absolute value one. -/
theorem rankTwo_absDet_eq_one (hrank : RankTwo S data hR) :
    |(S.incidence.map (Nat.castRingHom ℤ)).det| = 1 := by
  have hle : |(wordMatrix S.σ).det| ≤ 1 := by
    by_contra! hn
    exact not_rankTwo_of_nonunit S data hR hβ hprim hi hn hrank
  have hne : (wordMatrix S.σ).det ≠ 0 :=
    Psc.Cyclicity.det_ne_zero_of_irreducible _ hi
  rw [det_wordMatrix_eq_intCast] at hle hne
  have hleZ : |(S.incidence.map (Nat.castRingHom ℤ)).det| ≤ 1 := by
    exact_mod_cast hle
  have hneZ : (S.incidence.map (Nat.castRingHom ℤ)).det ≠ 0 := by
    exact_mod_cast hne
  have hp := abs_pos.mpr hneZ
  omega

end Psc.C4RankTwoNonunitExclusion
