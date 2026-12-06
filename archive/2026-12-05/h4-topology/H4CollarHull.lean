/- H4 candidate: the actual ordinary legal hull, not the exact-agreement
   metric, as a stationary limit of its open-collar quotient. -/
import H4StationaryTopology
import BargeDiamondCollarSeparation
import PscVerif.BargeDiamondConnected
import PscVerif.PeriodicPartnerHullPatches

set_option autoImplicit false

namespace Psc.H4CollarHull
open Function Set Topology Psc.PeriodicPartnerHull
open Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerFixedPointHull
open Psc.BDInverseLimit

variable {α : Type*} {S : LengthSubst α}

/-! ## Closed agreement in the ordinary topology -/

/-- Agreement is preserved by an ordinary local limit of a pair. For a tile
meeting the open collar, a nearby point strictly inside it remains in the
collar after a sufficiently small translation. The matched tile is then in
the other limiting tiling by `mem_of_approx`. -/
theorem mem_of_agree_approximations {R : ℝ} {T U : LocalHull S}
    (h : ∀ δ > 0, ∀ n : ℕ, ∃ T' U' : LocalHull S,
      T' ∈ patch S T δ n ∧ U' ∈ patch S U δ n ∧ Agree R T'.toHull U'.toHull)
    {a : α} {x : ℝ} (hp : (a,x) ∈ T.toHull.1)
    (hw : (S.supp (a,x) ∩ Ioo (-R) R).Nonempty) : (a,x) ∈ U.toHull.1 := by
  obtain ⟨z,hzp,hzw⟩ := hw
  change x ≤ z ∧ z < x + S.ℓ a at hzp
  change -R < z ∧ z < R at hzw
  let z' : ℝ := (z + min (x + S.ℓ a) R) / 2
  have hz'min : z < min (x + S.ℓ a) R := lt_min hzp.2 hzw.2
  have hz'left : x < z' := by dsimp [z']; linarith [hzp.1]
  have hz'right : z' < x + S.ℓ a := by
    dsimp [z']; linarith [min_le_left (x + S.ℓ a) R]
  have hz'window : z' ∈ Ioo (-R) R := by
    constructor
    · dsimp [z']; linarith [hzw.1]
    · dsimp [z']; linarith [min_le_right (x + S.ℓ a) R]
  apply mem_of_approx U.toHull.2.1
  intro ε hε
  let δ := min (ε / 2) (min 1 (min (z' - x) (x + S.ℓ a - z')))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min one_pos
    (lt_min (sub_pos.mpr hz'left) (sub_pos.mpr hz'right)))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδone : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδleft : δ ≤ z' - x := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδright : δ ≤ x + S.ℓ a - z' := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨n,hn⟩ := exists_nat_gt (|x| + 3)
  obtain ⟨T',U',⟨t,ht,hT⟩,⟨s,hs,hU⟩,hA⟩ := h δ hδ n
  have ht' := abs_lt.mp ht
  have hs' := abs_lt.mp hs
  have hwin (y : ℝ) (hy : |y-x| < 3) : (S.supp (a,y) ∩ Ioo (-(n:ℝ)) n).Nonempty := by
    have hy' := abs_lt.mp hy
    refine ⟨y,⟨le_rfl,?_⟩,?_⟩
    · dsimp; linarith [S.ℓ_pos a]
    · constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hp' : (a,x-t) ∈ T'.toHull.1 := by
    have hh := (hT (a,x) (hwin x (by simp))).mp hp
    change (a,x + -t) ∈ T'.toHull.1 at hh
    simpa only [sub_eq_add_neg] using hh
  have hw' : (S.supp (a,x-t) ∩ Ioo (-R) R).Nonempty := by
    refine ⟨z',⟨?_,?_⟩,hz'window⟩
    · dsimp; linarith [ht'.1, hδleft]
    · dsimp; linarith [ht'.2, hδright]
  have hpU' := (hA (a,x-t) hw').mp hp'
  have hdiff : |s-t| < ε := by
    rw [abs_lt]
    constructor <;> linarith [hs'.1,hs'.2,ht'.1,ht'.2,hδε]
  have hwin' : (S.supp (a,x+(s-t)) ∩ Ioo (-(n:ℝ)) n).Nonempty := by
    apply hwin
    rw [abs_lt]
    constructor <;> linarith [hs'.1,hs'.2,ht'.1,ht'.2,hδone]
  refine ⟨s-t,hdiff,(hU (a,x+(s-t)) hwin').mpr ?_⟩
  change (a,x+(s-t) + -s) ∈ U'.toHull.1
  convert hpU' using 2 <;> ring

theorem agree_closed (S : LengthSubst α) (R : ℝ) :
    IsClosed {TU : LocalHull S × LocalHull S | Agree R TU.1.toHull TU.2.toHull} := by
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  intro T U hbad
  by_contra hno
  have h (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ∃ T' U' : LocalHull S,
      T' ∈ patch S T δ n ∧ U' ∈ patch S U δ n ∧ Agree R T'.toHull U'.toHull := by
    by_contra hn
    apply hno
    refine ⟨patch S T δ n,patch S U δ n,isOpen_patch S T δ n,isOpen_patch S U δ n,
      mem_patch_self T hδ n,mem_patch_self U hδ n,?_⟩
    rintro ⟨T',U'⟩ ⟨hT',hU'⟩ hA
    exact hn ⟨T',U',hT',hU',hA⟩
  have hswap (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ∃ U' T' : LocalHull S,
      U' ∈ patch S U δ n ∧ T' ∈ patch S T δ n ∧ Agree R U'.toHull T'.toHull := by
    obtain ⟨T',U',hT',hU',hA⟩ := h δ hδ n
    exact ⟨U',T',hU',hT',hA.symm⟩
  apply hbad
  rintro ⟨a,x⟩ hw
  exact ⟨fun hp => mem_of_agree_approximations h hp hw,
    fun hp => mem_of_agree_approximations hswap hp hw⟩

/-! ## The collar quotient and actual inflation -/

def collarSetoid (S : LengthSubst α) (ε : ℝ) : Setoid (LocalHull S) where
  r T U := Agree ε T.toHull U.toHull
  iseqv := ⟨fun T => Agree.refl ε T.toHull, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- An approximant is the quotient by equality on the positive open collar.
The endpoint convention is built into the half-open tile supports. -/
abbrev Collar (S : LengthSubst α) (ε : ℝ) := Quotient (collarSetoid S ε)

def project (S : LengthSubst α) (ε : ℝ) : LocalHull S → Collar S ε := Quotient.mk _

theorem project_continuous (S : LengthSubst α) (ε : ℝ) : Continuous (project S ε) :=
  continuous_quotient_mk'

theorem project_surjective (S : LengthSubst α) (ε : ℝ) : Surjective (project S ε) :=
  Quotient.exists_rep

theorem project_eq_iff {ε : ℝ} {T U : LocalHull S} :
    project S ε T = project S ε U ↔ Agree ε T.toHull U.toHull := by
  change Quotient.mk (collarSetoid S ε) T = Quotient.mk (collarSetoid S ε) U ↔
    (collarSetoid S ε).r T U
  exact ⟨Quotient.exact, Quotient.sound⟩

variable [Fintype α] [DecidableEq α] [Nonempty α]

local instance compactHull (S : LengthSubst α) : CompactSpace (LocalHull S) :=
  Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace

instance collarT2 (S : LengthSubst α) (ε : ℝ) : T2Space (Collar S ε) :=
  quotient_t2Space (collarSetoid S ε) (agree_closed S ε)

theorem inflate_agree {ε : ℝ} (hε : 0 ≤ ε) (hβ : 1 ≤ S.β)
    {T U : LocalHull S} (h : Agree ε T.toHull U.toHull) :
    Agree ε (inflate S T).toHull (inflate S U).toHull :=
  agree_mono h.inflate (by nlinarith)

/-- The geometric bonding map is induced by actual one-step inflation. -/
def bond (S : LengthSubst α) {ε : ℝ} (hε : 0 ≤ ε) (hβ : 1 ≤ S.β) :
    Collar S ε → Collar S ε :=
  Quotient.map' (inflate S) fun _ _ h => inflate_agree hε hβ h

theorem bond_project (S : LengthSubst α) {ε : ℝ} (hε : 0 ≤ ε) (hβ : 1 ≤ S.β)
    (T : LocalHull S) : bond S hε hβ (project S ε T) = project S ε (inflate S T) := rfl

theorem bond_continuous (S : LengthSubst α) {ε : ℝ} (hε : 0 ≤ ε) (hβ : 1 ≤ S.β) :
    Continuous (bond S hε hβ) := (continuous_inflate S).quotient_map' (fun _ _ h =>
      inflate_agree hε hβ h)

theorem bond_surjective (S : LengthSubst α) {ε : ℝ} (hε : 0 ≤ ε) (hβ : 1 ≤ S.β)
    (hR : Bijective (inflateH (S := S))) : Surjective (bond S hε hβ) := by
  intro z
  obtain ⟨T,rfl⟩ := project_surjective S ε z
  obtain ⟨U,hU⟩ := (inflate_bijective S hR).2 T
  exact ⟨project S ε U, by rw [bond_project,hU]⟩

theorem hull_stages_separate (S : LengthSubst α) {ε : ℝ} (hε : 0 < ε) (hβ : 1 < S.β)
    (hR : Bijective (inflateH (S := S))) (T U : LocalHull S)
    (h : ∀ n, stage (inflateHomeomorph S hR) (project S ε) n T =
      stage (inflateHomeomorph S hR) (project S ε) n U) : T = U := by
  let e := inflateHomeomorph S hR
  let A (V : LocalHull S) (n : ℕ) := ((e.symm : LocalHull S → LocalHull S)^[n] V).toHull
  have hcomp (V : LocalHull S) (n : ℕ) : inflateH (A V (n+1)) = A V n := by
    change (e ((e.symm : LocalHull S → LocalHull S)^[n+1] V)).toHull = _
    rw [iterate_succ_apply',e.apply_symm_apply]
  have hA (n : ℕ) : Agree ε (A T n) (A U n) := project_eq_iff.mp (h n)
  exact LocalHull.ext (collar_history_separates hε hβ (A T) (A U) (hcomp T) (hcomp U) hA)

/-- The actual ordinary hull is homeomorphic to the stationary inverse limit
of the geometric collar quotient. Neither the cellular map nor the exact
agreement metric is used for this homeomorphism. -/
noncomputable def hullHistoryHomeomorph (S : LengthSubst α) {ε : ℝ}
    (hε : 0 < ε) (hβ : 1 < S.β) (hR : Bijective (inflateH (S := S))) :
    LocalHull S ≃ₜ InverseLimit (bond S hε.le hβ.le) :=
  historyHomeomorph (bond S hε.le hβ.le) (inflateHomeomorph S hR) (project S ε)
    (bond_project S hε.le hβ.le) (project_continuous S ε) (project_surjective S ε)
    (hull_stages_separate S hε hβ hR)

theorem hullHistoryHomeomorph_equivariant (S : LengthSubst α) {ε : ℝ}
    (hε : 0 < ε) (hβ : 1 < S.β) (hR : Bijective (inflateH (S := S))) (T : LocalHull S) :
    hullHistoryHomeomorph S hε hβ hR (inflate S T) =
      shift (bond S hε.le hβ.le) (hullHistoryHomeomorph S hε hβ hR T) :=
  historyHomeomorph_equivariant _ _ _ _ _ _ _ T

/-! ## Realization of all the model's legal edges -/

/-- Under a common all-letter level, every prescribed supertile occurs in
each hull tiling. This removes the artificial language-superset risk. -/
theorem all_supertile_occurs (S : LengthSubst α) (hβ : 1 ≤ S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (T : S.Hull) (a : α) (n : ℕ) :
    ∃ s, LengthSubst.shift (-s) (S.supertile a n) ⊆ T.1 := by
  obtain ⟨c,x,hc⟩ := S.contains_supertile_of_level hβ T (e+n)
  obtain ⟨t,ht⟩ := hprim a c
  refine ⟨x + S.β^n*t, fun q hq => ?_⟩
  apply hc
  change (q.1,q.2 + -x) ∈ S.supertile c (e+n)
  apply S.shifted_supertile_subset ht n
  change (q.1,q.2 + -x + -(S.β^n*t)) ∈ S.supertile a n
  change (q.1,q.2 + -(x + S.β^n*t)) ∈ S.supertile a n at hq
  convert hq using 2 <;> ring

theorem tile_realized (S : LengthSubst α) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (a : α) :
    ∃ T : S.Hull, (a,0) ∈ T.1 := by
  obtain ⟨T⟩ := S.hull_nonempty hβ
  obtain ⟨s,hs⟩ := all_supertile_occurs S hβ.le hprim T a 0
  refine ⟨LengthSubst.translate s T,?_⟩
  change (a,0+s) ∈ T.1
  apply hs
  change (a,0+s + -s) ∈ S.supertile a 0
  simp [LengthSubst.supertile]

theorem seam_realized (S : LengthSubst α) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) {b a : α}
    (hba : (b,a) ∈ legalSeams S) :
    ∃ T : S.Hull, (b,-S.ℓ b) ∈ T.1 ∧ (a,0) ∈ T.1 := by
  classical
  simp only [legalSeams, Finset.mem_filter, Finset.mem_univ, true_and] at hba
  obtain ⟨c,m,y,hb,ha⟩ := hba
  obtain ⟨T⟩ := S.hull_nonempty hβ
  obtain ⟨s,hs⟩ := all_supertile_occurs S hβ.le hprim T c m
  refine ⟨LengthSubst.translate (s+y) T, ?_, ?_⟩
  · change (b,-S.ℓ b+(s+y)) ∈ T.1
    apply hs
    change (b,-S.ℓ b+(s+y) + -s) ∈ S.supertile c m
    convert hb using 2 <;> ring
  · change (a,0+(s+y)) ∈ T.1
    apply hs
    change (a,0+(s+y) + -s) ∈ S.supertile c m
    convert ha using 2 <;> ring

theorem legalSeam_iff_realized (S : LengthSubst α) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e) (b a : α) :
    (b,a) ∈ legalSeams S ↔ ∃ T : S.Hull, (b,-S.ℓ b) ∈ T.1 ∧ (a,0) ∈ T.1 :=
  ⟨seam_realized S hβ hprim, fun ⟨_,hb,ha⟩ => mem_legalSeams_of_origin S hb ha⟩

end Psc.H4CollarHull
