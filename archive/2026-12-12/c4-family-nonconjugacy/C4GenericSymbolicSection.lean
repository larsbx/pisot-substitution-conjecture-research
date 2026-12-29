/- Generic legal-hull transversal and positive tile-roof coordinates.
   This is the geometric part of C4FamilySymbolicSection generalized to
   an arbitrary finite nonempty alphabet, with no spectral assumptions. -/
import PscVerif.PeriodicPartnerOriginContinuity
import PscVerif.PeriodicPartnerLocalHausdorff
import PscVerif.PeriodicPartnerHullCompact
import PscVerif.PeriodicPartnerLocalAction

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Psc.GenericSymbolicSection

open Function Filter Set
open scoped Topology
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull ofExact translate translate_translate)
open Psc.PeriodicPartnerRealization

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {S : LengthSubst α}
local notation "G" => S

/-- The right-hand tile starts at the origin on the canonical transversal. -/
abbrev Transversal (S : LengthSubst α) :=
  {T : S.Hull // (origin T).2 = 0}

noncomputable def roof (B : Transversal S) : ℝ := (G).ℓ (origin B.1).1

theorem roof_pos (B : Transversal S) : 0 < roof B := (G).ℓ_pos _

/-- The origin after reanchoring at a tile start is that tile, translated to zero. -/
theorem origin_reanchor {T : (G).Hull} {q : α × ℝ} (hq : q ∈ T.1) :
    origin (LengthSubst.translate q.2 T) = (q.1, 0) := by
  have htile : tileAt T q.2 = q :=
    tileAt_eq hq ⟨le_rfl, lt_add_of_pos_right _ ((G).ℓ_pos _)⟩
  rw [origin_translate, htile, sub_self]

noncomputable def reanchor (T : (G).Hull) (q : α × ℝ) (hq : q ∈ T.1) :
    Transversal S :=
  ⟨LengthSubst.translate q.2 T, congrArg Prod.snd (origin_reanchor hq)⟩

/-- The next boundary to the right lies at the full length of the origin tile. -/
noncomputable def next (B : Transversal S) : Transversal S :=
  ⟨LengthSubst.translate (roof B) B.1, by
    have h := tileAt_next (tileAt_spec B.1 0).1
    change (tileAt B.1 ((origin B.1).2 + roof B)).2 = (origin B.1).2 + roof B at h
    rw [B.2, zero_add] at h
    rw [origin_translate, h, sub_self]⟩

theorem continuous_next : Continuous (next (S := S)) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro B
  have h := (Psc.PeriodicPartnerOriginContinuity.isLocallyConstant_origin
    (S := G)).eventually_eq B.1
  have hh := (continuous_subtype_val.tendsto B).eventually h
  refine ((LengthSubst.continuous_translate (roof B)).comp
    continuous_subtype_val).continuousAt.congr ?_
  filter_upwards [hh] with B' hB'
  change origin B'.1 = origin B.1 at hB'
  change LengthSubst.translate (roof B) B'.1 = LengthSubst.translate (roof B') B'.1
  simp [roof, hB']

theorem continuous_roof : Continuous (roof (S := S)) :=
  ((Psc.PeriodicPartnerOriginContinuity.isLocallyConstant_origin (S := G)).comp
    (fun p => (G).ℓ p.1)).continuous.comp continuous_subtype_val

/-- A physical strip at the original tile starts, using the half-open convention. -/
def PhysicalStrip (S : LengthSubst α) : Set (Transversal S × ℝ) :=
  {p | p.2 ∈ Ico 0 (roof p.1)}

noncomputable def physical (p : Transversal S × ℝ) : LocalHull G :=
  translate G p.2 (ofExact G p.1.1)

private theorem origin_physical {p : Transversal S × ℝ} (hp : p ∈ PhysicalStrip S) :
    origin (physical p).toHull = ((origin p.1.1).1, -p.2) := by
  change origin (LengthSubst.translate p.2 p.1.1) = _
  have htile : tileAt p.1.1 p.2 = origin p.1.1 := by
    apply tileAt_eq (tileAt_spec p.1.1 0).1
    change (origin p.1.1).2 ≤ p.2 ∧ p.2 < (origin p.1.1).2 + roof p.1
    rw [p.1.2, zero_add]
    exact ⟨hp.1, hp.2⟩
  rw [origin_translate, htile, p.1.2, zero_sub]

/-- There is no earlier positive return to the original tile-start section. -/
theorem no_boundary_before_roof (B : Transversal S) {s : ℝ}
    (hs : 0 < s) (hr : s < roof B) :
    (origin (LengthSubst.translate s B.1)).2 ≠ 0 := by
  have h := congrArg (fun q : α × ℝ => q.2) (origin_physical
    (show (B, s) ∈ PhysicalStrip S from ⟨hs.le, hr⟩))
  change (origin (LengthSubst.translate s B.1)).2 = -s at h
  rw [h]
  exact neg_ne_zero.mpr hs.ne'

theorem physical_injOn : InjOn (physical (S := S)) (PhysicalStrip S) := by
  intro p hp q hq h
  have htime := congrArg (fun T : LocalHull G => (origin T.toHull).2) h
  rw [origin_physical hp, origin_physical hq] at htime
  have hs : p.2 = q.2 := neg_injective htime
  have he := congrArg LocalHull.toHull h
  change LengthSubst.translate p.2 p.1.1 = LengthSubst.translate q.2 q.1.1 at he
  rw [← hs] at he
  exact Prod.ext (Subtype.ext (LengthSubst.translate_injective _ he)) hs

theorem exists_physical (T : LocalHull G) :
    ∃ p ∈ PhysicalStrip S, physical p = T := by
  let q := origin T.toHull
  have hq := tileAt_spec T.toHull 0
  let B := reanchor T.toHull q hq.1
  refine ⟨(B, -q.2), ?_, ?_⟩
  · have ha : origin B.1 = (q.1, 0) := origin_reanchor hq.1
    have hs : q.2 ≤ 0 ∧ 0 < q.2 + (G).ℓ q.1 := hq.2
    change 0 ≤ -q.2 ∧ -q.2 < (G).ℓ (origin B.1).1
    rw [ha]
    constructor <;> linarith [hs.1, hs.2]
  · change translate G (-q.2) (translate G q.2 (ofExact G T.toHull)) = T
    rw [translate_translate, neg_add_cancel, Psc.PeriodicPartnerLocalTopology.translate_zero]
    cases T
    rfl

open Psc.PeriodicPartnerHullCompact (rightTile leftTile rightTile_mem leftTile_mem
  rightTile_start_succ leftTile_end_succ rightTile_start_lower leftTile_start_upper
  rightTile_cover leftTile_cover)

private theorem next_reanchor {T : (G).Hull} {q r : α × ℝ} (hq : q ∈ T.1)
    (hr : r ∈ T.1) (h : r.2 = q.2 + (G).ℓ q.1) :
    next (reanchor T q hq) = reanchor T r hr := by
  have hroof : roof (reanchor T q hq) = (G).ℓ q.1 := by
    unfold roof
    rw [show origin (reanchor T q hq).1 = (q.1, 0) from origin_reanchor hq]
  apply Subtype.ext
  change LengthSubst.translate (roof (reanchor T q hq)) (LengthSubst.translate q.2 T) =
    LengthSubst.translate r.2 T
  rw [LengthSubst.translate_translate, hroof, h, add_comm]

private noncomputable def right (T : (G).Hull) (n : ℕ) :=
  reanchor T (rightTile T n) (rightTile_mem T n)

private noncomputable def left (T : (G).Hull) (n : ℕ) :=
  reanchor T (leftTile T n) (leftTile_mem T n)

private theorem right_succ (T : (G).Hull) (n : ℕ) :
    next (right T n) = right T (n + 1) :=
  next_reanchor _ _ (rightTile_start_succ T n)

private theorem left_succ (T : (G).Hull) (n : ℕ) :
    next (left T (n + 1)) = left T n :=
  next_reanchor _ _ (leftTile_end_succ T n).symm

private theorem right_zero (B : Transversal S) : right B.1 0 = B := by
  apply Subtype.ext
  change LengthSubst.translate (origin B.1).2 B.1 = B.1
  rw [B.2, LengthSubst.translate_zero]

private theorem left_zero (B : Transversal S) : left B.1 0 = B := by
  apply Subtype.ext
  change LengthSubst.translate (origin B.1).2 B.1 = B.1
  rw [B.2, LengthSubst.translate_zero]

/-- Adjacent steps in both directions enumerate every tile. -/
theorem exists_right_or_left {T : (G).Hull} {q : α × ℝ} (hq : q ∈ T.1) :
    ∃ n, q = rightTile T n ∨ q = leftTile T n := by
  have hm := minLen_pos (S := G)
  have hqs : q.2 ∈ (G).supp q :=
    ⟨le_rfl, lt_add_of_pos_right _ ((G).ℓ_pos _)⟩
  by_cases hside : (origin T).2 ≤ q.2
  · obtain ⟨N, hN⟩ := exists_nat_gt ((q.2 - (origin T).2) / minLen G)
    have hb := rightTile_start_lower T N
    have hlt : q.2 < (rightTile T N).2 := by
      linarith [(div_lt_iff₀ hm).mp hN]
    obtain ⟨i, _, hi⟩ := rightTile_cover T N hside hlt
    exact ⟨i, Or.inl ((T.2.1 _).unique ⟨hq, hqs⟩ ⟨rightTile_mem T i, hi⟩)⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (((origin T).2 - q.2) / minLen G)
    have hb := leftTile_start_upper T N
    have hlo : (leftTile T N).2 ≤ q.2 := by
      linarith [(div_lt_iff₀ hm).mp hN]
    obtain ⟨i, _, hi⟩ := leftTile_cover T N hlo (lt_of_not_ge hside)
    exact ⟨i, Or.inr ((T.2.1 _).unique ⟨hq, hqs⟩ ⟨leftTile_mem T i, hi⟩)⟩

theorem continuous_physical : Continuous (physical (S := S)) :=
  (Psc.PeriodicPartnerLocalTopology.continuous_translate G).comp
    (continuous_snd.prodMk ((Psc.PeriodicPartnerLocalTopology.continuous_ofExact G).comp
      (continuous_subtype_val.comp continuous_fst)))

theorem isCompact_transversal : IsCompact {T : (G).Hull | (origin T).2 = 0} := by
  have h : {T : (G).Hull | (origin T).2 = 0} =
      ⋃ a : α, {T : (G).Hull | origin T = (a, 0)} := by
    ext T
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun he => ⟨(origin T).1, Prod.ext rfl he⟩, fun ⟨_, he⟩ => congrArg Prod.snd he⟩
  rw [h]
  exact isCompact_iUnion fun a => Psc.PeriodicPartnerHullCompact.isCompact_origin_fibre (a, 0)

instance : CompactSpace (Transversal S) := isCompact_iff_compactSpace.mp isCompact_transversal

/-- The next-tile map is bijective without a spectral or aperiodicity
assumption. The tile just to the left of the new origin recovers the
previous origin tile and thus its return length. -/
theorem next_bijective : Bijective (next (S := S)) := by
  constructor
  · intro B D h
    have hB : ((origin B.1).1, -roof B) ∈ (next B).1.1 := by
      change ((origin B.1).1, -roof B + roof B) ∈ B.1.1
      rw [neg_add_cancel]
      have he : ((origin B.1).1, (0 : ℝ)) = origin B.1 := Prod.ext rfl B.2.symm
      rw [he]
      exact (tileAt_spec B.1 0).1
    have hD : ((origin D.1).1, -roof D) ∈ (next D).1.1 := by
      change ((origin D.1).1, -roof D + roof D) ∈ D.1.1
      rw [neg_add_cancel]
      have he : ((origin D.1).1, (0 : ℝ)) = origin D.1 := Prod.ext rfl D.2.symm
      rw [he]
      exact (tileAt_spec D.1 0).1
    rw [h] at hB
    let x := max (-roof B) (-roof D)
    have hx : x < 0 := max_lt (neg_lt_zero.mpr (roof_pos B)) (neg_lt_zero.mpr (roof_pos D))
    have hb : x ∈ S.supp ((origin B.1).1, -roof B) := by
      refine ⟨le_max_left _ _, ?_⟩
      change x < -roof B + roof B
      simpa using hx
    have hd : x ∈ S.supp ((origin D.1).1, -roof D) := by
      refine ⟨le_max_right _ _, ?_⟩
      change x < -roof D + roof D
      simpa using hx
    have he := ((next D).1.2.1 x).unique ⟨hB, hb⟩ ⟨hD, hd⟩
    have hr : roof B = roof D := neg_injective (congrArg Prod.snd he)
    apply Subtype.ext
    have ht := congrArg Subtype.val h
    change LengthSubst.translate (roof B) B.1 = LengthSubst.translate (roof D) D.1 at ht
    rw [← hr] at ht
    exact LengthSubst.translate_injective _ ht
  · intro B
    exact ⟨left B.1 1, (left_succ B.1 0).trans (left_zero B)⟩

/-- The next-tile map is the forward shift on the anchored legal tilings. -/
noncomputable def nextHomeomorph : Transversal S ≃ₜ Transversal S :=
  (Equiv.ofBijective next next_bijective).toHomeomorphOfContinuousClosed continuous_next continuous_next.isClosedMap


private theorem next_pow_eq_right (B : Transversal S) (n : ℕ) :
    (nextHomeomorph ^ n) B = right B.1 n := by
  induction n with
  | zero => simpa using (right_zero B).symm
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih]
    exact right_succ B.1 n

private theorem prev_pow_eq_left (B : Transversal S) (n : ℕ) :
    (nextHomeomorph⁻¹ ^ n) B = left B.1 n := by
  induction n with
  | zero => simpa using (left_zero B).symm
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih]
    apply (nextHomeomorph (S := S)).injective
    rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply]
    exact (left_succ B.1 n).symm

theorem origin_pow_label (B : Transversal S) (n : ℕ) :
    (origin ((nextHomeomorph ^ (n : ℤ)) B).1).1 = (rightTile B.1 n).1 := by
  rw [zpow_natCast, next_pow_eq_right]
  rw [show origin (right B.1 n).1 = ((rightTile B.1 n).1, 0) from
    origin_reanchor (rightTile_mem B.1 n)]

theorem origin_neg_pow_label (B : Transversal S) (n : ℕ) :
    (origin ((nextHomeomorph ^ (-(n : ℤ))) B).1).1 = (leftTile B.1 n).1 := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, prev_pow_eq_left]
  rw [show origin (left B.1 n).1 = ((leftTile B.1 n).1, 0) from
    origin_reanchor (leftTile_mem B.1 n)]


end Psc.GenericSymbolicSection
