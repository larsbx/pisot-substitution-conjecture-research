/- Bind the final stable fork to the exact archived relation and the
   actual ordinary hull. The alternative TwinRel bridge explicitly
   retains the independent regional-proximality interface. -/
import C4FinalPeriodicFork
import C4StrictAssembly
import PscVerif.CoincidenceRankFoundations

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4FinalForkBinding

open Function Set Polynomial Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealization
open Psc.C4ClosedFibre Psc.C4RankTwoAnchor Psc.C4StrictAssembly
open Psc.C4FinalPeriodicFork Psc.C4LiteralTrackLegality Psc.C4LiteralTrackPlacement
open Psc.C4CollaredSpectrum Psc.StrictSystem Psc.CoincidenceRank

variable (S : LengthSubst (Fin 3))

/-- A word occurring as an actual placed patch in a legal raw tiling
has a seed occurrence in one actual raw supertile. -/
theorem seedLegal_of_placed_hull {w : List (Fin 3)} {x : ℝ}
    (T : S.Hull) (h : ∀ q∈S.place w x, q∈T.val) :
    seedLegal S w := by
  let R := |x|+(w.map S.ℓ).sum+1
  obtain ⟨a,n,t,hL⟩ := T.property.2 R
  refine ⟨a,n,x+t,?_⟩
  intro q hq
  let r : Fin 3 × ℝ := (q.1,q.2+x)
  have hr : r ∈ S.place w x := by
    have he := S.place_add w 0 x
    rw [zero_add] at he
    rw [he,List.mem_map]
    exact ⟨q,hq,rfl⟩
  have hbound := S.place_mem_bounds hr
  have hsum := S.sum_nonneg w
  have hz : r.2 ∈ Ioo (-R) R := by
    constructor <;> dsimp [R] <;>
      linarith [neg_abs_le x,le_abs_self x,hbound.1,hbound.2,S.ℓ_pos r.1]
  have hrs : r.2 ∈ S.supp r := ⟨le_rfl,lt_add_of_pos_right _ (S.ℓ_pos r.1)⟩
  have he := hL r (h r hr) ⟨r.2,hrs,hz⟩
  simpa only [r,add_assoc] using he

/-- The exact actual-word legality interface for records read from
the earlier common-cut/twin carrier. -/
def PlacedWord (w : List (Fin 3)) : Prop :=
  ∃ (T : S.Hull) (x : ℝ), ∀ q∈S.place w x, q∈T.val

theorem seedLegal_of_placedWord {w : List (Fin 3)} (hw : PlacedWord S w) :
    seedLegal S w := by
  obtain ⟨T,x,h⟩ := hw
  exact seedLegal_of_placed_hull S T h

variable (data : PisotData S) (hR : Bijective (inflateH (S:=S)))

/-- This is an equivalence to the precise archived stable relation,
not an invented substitute for it. It holds at every raw iterate. -/
theorem rawStable_iff_stableRel (A B : S.Hull) :
    RawStable S data hR A B ↔
      StableRel data hR (⟨A⟩ : LocalHull S) (⟨B⟩ : LocalHull S) := by
  unfold RawStable StableRel Psc.C4ClosedFibre.Rel realizeLocal
  simp only [toHull_iterate, Set.disjoint_left]

/-- The actual ordinary-hull fork consumed by C4StrictAssembly. -/
theorem stable_fork_of_literal_words (P : ℕ) {C : Finset (List (Fin 3) × List (Fin 3))}
    (strict : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hP : 0<P) (hβ : 1<S.β) (hnonunit : 1< |(wordMatrix S.σ).det|)
    (ht : ∀ c : StateSet C, seedLegal S (topWord c))
    (hb : ∀ c : StateSet C, seedLegal S (bottomWord c)) :
    StableFork data hR := by
  obtain ⟨_,_,A,B,E,hne,_,_,_,hAB,hAE⟩ :=
    final_periodic_fork S P strict hi ht hb data hR hP hβ hnonunit
  refine ⟨⟨A⟩,⟨B⟩,⟨E⟩,(rawStable_iff_stableRel S data hR A B).mp hAB,
    (rawStable_iff_stableRel S data hR A E).mp hAE,?_⟩
  exact fun he=>hne (congrArg LocalHull.toHull he)

/-- Reject any actual legal strict carrier if unique stable companions
have been independently constructed. No pair relation is assumed. -/
theorem no_legal_strict_of_stable_unique (P : ℕ) {C : Finset (List (Fin 3) × List (Fin 3))}
    (strict : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hP : 0<P) (hβ : 1<S.β) (hnonunit : 1< |(wordMatrix S.σ).det|)
    (ht : ∀ c : StateSet C, seedLegal S (topWord c))
    (hb : ∀ c : StateSet C, seedLegal S (bottomWord c))
    (hu : UniquePartner (StableRel data hR)) : False :=
  no_fork data hR hu (stable_fork_of_literal_words S data hR P strict hi hP hβ hnonunit ht hb)

/-- For the geometric carrier, raw word legality follows from the two
actual read witnesses. No separate seed-legality premise remains. -/
theorem stable_fork_of_placed_words (P : ℕ) {C : Finset (List (Fin 3) × List (Fin 3))}
    (strict : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hP : 0<P) (hβ : 1<S.β) (hnonunit : 1< |(wordMatrix S.σ).det|)
    (hwords : ∀ c : StateSet C, PlacedWord S (topWord c) ∧ PlacedWord S (bottomWord c)) :
    StableFork data hR :=
  stable_fork_of_literal_words S data hR P strict hi hP hβ hnonunit
    (fun c=>seedLegal_of_placedWord S (hwords c).1)
    (fun c=>seedLegal_of_placedWord S (hwords c).2)

/-- The one external interface needed to read a raw stable pair as
Barge's exact regional-proximal twin. It is deliberately not claimed
that realization equality alone has supplied the RP step. -/
theorem twinRel_of_rawStable
    (hRP : ∀ A B : S.Hull, realize data hR A = realize data hR B →
      @RegionallyProximal (LocalHull S) (hullUniformity S)
        (PeriodicPartnerLocalTopology.translate S) ⟨A⟩ ⟨B⟩)
    {A B : S.Hull} (h : RawStable S data hR A B) : TwinRel S A B := by
  have hf : realize data hR A = realize data hR B := by simpa using (h 0).1
  have hd : Disjoint A.val B.val := by simpa using (h 0).2
  exact ⟨hRP A B hf,fun q hq=>Set.disjoint_left.mp hd hq⟩

theorem no_legal_strict_of_twin_unique (P : ℕ) {C : Finset (List (Fin 3) × List (Fin 3))}
    (strict : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hP : 0<P) (hβ : 1<S.β) (hnonunit : 1< |(wordMatrix S.σ).det|)
    (ht : ∀ c : StateSet C, seedLegal S (topWord c))
    (hb : ∀ c : StateSet C, seedLegal S (bottomWord c))
    (hRP : ∀ A B : S.Hull, realize data hR A = realize data hR B →
      @RegionallyProximal (LocalHull S) (hullUniformity S)
        (PeriodicPartnerLocalTopology.translate S) ⟨A⟩ ⟨B⟩)
    (hu : UniquePartner (TwinRel S)) : False := by
  obtain ⟨_,_,A,B,E,hne,_,_,_,hAB,hAE⟩ :=
    final_periodic_fork S P strict hi ht hb data hR hP hβ hnonunit
  obtain ⟨W,_,huniq⟩ := hu A
  exact hne ((huniq B (twinRel_of_rawStable S data hR hRP hAB)).trans
    (huniq E (twinRel_of_rawStable S data hR hRP hAE)).symm)

end Psc.C4FinalForkBinding
