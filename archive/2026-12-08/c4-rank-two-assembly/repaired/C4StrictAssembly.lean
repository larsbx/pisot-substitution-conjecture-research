/- Final conditional Twin/ER assembly. The geometric periodic-fork
extraction is not an imported or hidden theorem. -/
import C4TwinAssembly
import C4StackPathBinding
import C4StrictDefectWall

set_option autoImplicit false
namespace Psc.C4StrictAssembly
open Function Set Matrix Polynomial
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerFixedPointHull
open Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerEventualCoincidence Psc.CoincidenceRank
open Psc.C4RankTwoAnchor Psc.C4StackPathBinding Psc.C4IntervalWords
open Psc.C4ActualEigenphases Psc.C4TwinAssembly
open Psc.StrictSystem

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))

/-- Two distinct actual stable companions of the same tiling. These
companions are not asserted to be densely coincident with the tiling. -/
def StableFork : Prop :=
  ∃ T U V : LocalHull S, StableRel P hR T U ∧ StableRel P hR T V ∧ U≠V

theorem no_fork (h : UniquePartner (StableRel P hR)) :
    ¬ StableFork P hR := by
  rintro ⟨T,U,V,hU,hV,hne⟩
  obtain ⟨W,_,hu⟩ := h T
  exact hne ((hu U hU).trans (hu V hV).symm)

theorem no_strict_of_fork (h : UniquePartner (StableRel P hR))
    (hfork : ∀ C, StrictSystem S.σ C → StableFork P hR) :
    ∀ C, ¬ StrictSystem S.σ C :=
  fun C hC => no_fork P hR h (hfork C hC)

variable (hβ : 1<S.β) (hi : Irreducible (incidenceQ S).charpoly)
variable {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

/-- With actual finite interval certificates and actual stable fork
extraction, the required Twin is an output, not a separate hypothesis. -/
noncomputable def twin_of_intervals_fork
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (hcert : ∀ T U : S.Hull, realize P hR T=realize P hR U →
      Dense (eventual S T.1 U.1) → ∀ a b : ℝ, a<b →
      ∀ u v, Reads T a b u → Reads U a b v →
      Nonempty (IntervalCertificate u v))
    (hfork : ∀ C, StrictSystem S.σ C → StableFork P hR) : Twin S :=
  let h := stable_unique_of_stack_paths hR P hβ hprim hrank hcert
  twinOfUniqueNoStrict P hR hβ hi hprim h (no_strict_of_fork P hR h hfork)

include hβ hi hprim in
/-- Preserve the actual eventual-range input. It is not supplied by
spectral separation or by the existence of the stable Twin. -/
theorem theoremR_of_intervals_fork
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (hcert : ∀ T U : S.Hull, realize P hR T=realize P hR U →
      Dense (eventual S T.1 U.1) → ∀ a b : ℝ, a<b →
      ∀ u v, Reads T a b u → Reads U a b v →
      Nonempty (IntervalCertificate u v))
    (hfork : ∀ C, StrictSystem S.σ C → StableFork P hR)
    (hER : EventualRange S) :
    ¬ Injective S.lastLetter ∧ ¬ Injective S.firstLetter ∧
      (periodicLetters S.lastLetter).card=2 ∧
      (periodicLetters S.firstLetter).card=2 ∧
      (periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter) ⊆ legalSeams S ∧
      let M := S.incidence.map (Nat.castRingHom ℤ)
      (∀ n : ℕ, 0<n → Even ((S.incidence^n).trace)) ∧ Even M.det ∧
        (M.charpoly.map (Int.castRingHom F₂) = Polynomial.X^3 ∨
          M.charpoly.map (Int.castRingHom F₂) = Polynomial.X*(Polynomial.X+1)^2) :=
  theoremR hβ (twin_of_intervals_fork P hR hβ hi hprim hrank hcert hfork) hER

end Psc.C4StrictAssembly
