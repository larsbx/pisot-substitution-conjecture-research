import BestPeresTransfer
import Mathlib.Data.List.Perm.Basic

/-! Extend the uniform adjacent-swap estimate to every balanced literal word
pair, including illegal finite seeds, without a separate seed-reachability
assumption. Physical tags, not unlocated letters, are compared. -/
namespace Psc.BestPeresBalancedExtension
open Psc.Binomial Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.BestPeresTransfer

noncomputable def tagSet (ℓ : Fin 3 → ℝ) (w : Word) : Finset (Fin 3 × ℝ) := by
  classical
  exact Finset.univ.image (tileTag ℓ w)

/-- Literal physical prefix starts strictly increase. This is the same
prefix argument as the archived reverse metric comparison, isolated here
so the forward bridge does not require its full mass recurrence. -/
theorem strict_prefix_start (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (w : Word)
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    physicalLength ℓ (w.take i) < physicalLength ℓ (w.take j) := by
  have step (n : ℕ) (hn : n < w.length) :
      physicalLength ℓ (w.take n) < physicalLength ℓ (w.take (n+1)) := by
    rw [List.take_succ_eq_append_getElem hn, physicalLength_append, physicalLength_singleton]
    linarith [hp w[n]]
  have h : ∀ k, i+1 ≤ k → k ≤ w.length →
      physicalLength ℓ (w.take i) < physicalLength ℓ (w.take k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro hbound; exact step i (by omega)
    | succ k hle ih =>
      intro hbound
      exact (ih (by omega)).trans (step k (by omega))
  exact h j (by omega) hj

theorem tileTag_injective (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (w : Word) :
    Function.Injective (tileTag ℓ w) := by
  intro i j h
  have hs := congrArg Prod.snd h
  change physicalLength ℓ (w.take i.val) = physicalLength ℓ (w.take j.val) at hs
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (strict_prefix_start ℓ hp w hlt j.isLt.le)) hs
  · exact (ne_of_lt (strict_prefix_start ℓ hp w hgt i.isLt.le)) hs.symm

theorem mem_tagSet (ℓ : Fin 3 → ℝ) (w : Word) (x : Fin 3 × ℝ) :
    x ∈ tagSet ℓ w ↔ ∃ i : Fin w.length, tileTag ℓ w i = x := by
  classical
  simp [tagSet]

theorem unmatched_card_sdiff (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (u v : Word) :
    unmatchedCount ℓ u v = (tagSet ℓ u \ tagSet ℓ v).card := by
  classical
  have he : (unmatched ℓ u v).image (tileTag ℓ u) = tagSet ℓ u \ tagSet ℓ v := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, mem_tagSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      intro h
      obtain ⟨j, hj⟩ := h
      exact (Finset.mem_filter.mp hi).2 ⟨j, hj.symm⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨j, hj⟩ => hi ⟨j, hj.symm⟩⟩, rfl⟩
  rw [← he, Finset.card_image_of_injective _ (tileTag_injective ℓ hp u)]
  rfl

theorem unmatched_triangle (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (u v w : Word) :
    unmatchedCount ℓ u w ≤ unmatchedCount ℓ u v + unmatchedCount ℓ v w := by
  classical
  simp only [unmatched_card_sdiff ℓ hp]
  have h : tagSet ℓ u \ tagSet ℓ w ⊆
      (tagSet ℓ u \ tagSet ℓ v) ∪ (tagSet ℓ v \ tagSet ℓ w) := by
    intro a ha
    obtain ⟨hu, hw⟩ := Finset.mem_sdiff.mp ha
    by_cases hv : a ∈ tagSet ℓ v
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hw⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hv⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem unmatched_self (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (w : Word) :
    unmatchedCount ℓ w w = 0 := by
  classical
  simp [unmatched_card_sdiff ℓ hp]

def tagsFrom (ℓ : Fin 3 → ℝ) : ℝ → Word → List (Fin 3 × ℝ)
  | _, [] => []
  | x, a :: w => (a, x) :: tagsFrom ℓ (x + ℓ a) w

@[simp] theorem tagsFrom_length (ℓ : Fin 3 → ℝ) (x : ℝ) (w : Word) :
    (tagsFrom ℓ x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [tagsFrom, ih]

theorem tagsFrom_get (ℓ : Fin 3 → ℝ) (x : ℝ) (w : Word) (n : ℕ)
    (hn : n < w.length) :
    (tagsFrom ℓ x w)[n]'(by simpa using hn) =
      (w[n], x + physicalLength ℓ (w.take n)) := by
  induction w generalizing x n with
  | nil => simp at hn
  | cons a w ih =>
    cases n with
    | zero => simp [tagsFrom]
    | succ n =>
      have hn' : n < w.length := by simpa using hn
      simp only [tagsFrom, List.getElem_cons_succ, List.take_succ_cons, physicalLength_cons]
      rw [ih (x + ℓ a) n hn', add_assoc]

theorem tagSet_eq_tagsFrom (ℓ : Fin 3 → ℝ) (w : Word) :
    tagSet ℓ w = (tagsFrom ℓ 0 w).toFinset := by
  classical
  ext x
  rw [mem_tagSet, List.mem_toFinset]
  constructor
  · rintro ⟨i, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by simp [i.isLt], ?_⟩
    rw [tagsFrom_get ℓ 0 w i.val i.isLt]
    simp [tileTag]
  · intro hx
    obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp hx
    have hn' : n < w.length := by simpa using hn
    refine ⟨⟨n, hn'⟩, ?_⟩
    rw [tagsFrom_get ℓ 0 w n hn'] at hget
    simpa [tileTag] using hget

theorem tagsFrom_append (ℓ : Fin 3 → ℝ) (x : ℝ) (u v : Word) :
    tagsFrom ℓ x (u ++ v) =
      tagsFrom ℓ x u ++ tagsFrom ℓ (x + physicalLength ℓ u) v := by
  induction u generalizing x with
  | nil => simp [tagsFrom]
  | cons a u ih =>
    simp only [List.cons_append, tagsFrom, physicalLength_cons, ih]
    rw [add_assoc]

def shiftTag (x : ℝ) (p : Fin 3 × ℝ) : Fin 3 × ℝ := (p.1, x + p.2)

theorem shiftTag_injective (x : ℝ) : Function.Injective (shiftTag x) := by
  intro a b he
  apply Prod.ext
  · have h := congrArg (fun p : Fin 3 × ℝ => p.1) he
    exact h
  · have h := congrArg (fun p : Fin 3 × ℝ => p.2) he
    change x + a.2 = x + b.2 at h
    exact add_left_cancel h

theorem tagsFrom_shift (ℓ : Fin 3 → ℝ) (x y : ℝ) (u : Word) :
    tagsFrom ℓ (x+y) u = (tagsFrom ℓ y u).map (shiftTag x) := by
  induction u generalizing y with
  | nil => rfl
  | cons a u ih =>
    simp only [tagsFrom, List.map_cons, shiftTag, ← ih]
    rw [add_assoc]

theorem tagSet_append (ℓ : Fin 3 → ℝ) (u v : Word) :
    tagSet ℓ (u ++ v) =
      tagSet ℓ u ∪ (tagSet ℓ v).image (shiftTag (physicalLength ℓ u)) := by
  classical
  simp only [tagSet_eq_tagsFrom, tagsFrom_append, zero_add, List.toFinset_append]
  have h := tagsFrom_shift ℓ (physicalLength ℓ u) 0 v
  rw [add_zero] at h
  rw [h]
  ext z
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image, List.mem_map]

/-- The same suffix is unchanged only when the replaced block lengths agree. -/
theorem unmatched_context (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a)
    (p u v q : Word) (hlen : physicalLength ℓ u = physicalLength ℓ v) :
    unmatchedCount ℓ (p ++ u ++ q) (p ++ v ++ q) ≤ unmatchedCount ℓ u v := by
  classical
  simp only [unmatched_card_sdiff ℓ hp, tagSet_append, physicalLength_append, hlen]
  let f := shiftTag (physicalLength ℓ p)
  have hs : ((tagSet ℓ p ∪ (tagSet ℓ u).image f) ∪
      (tagSet ℓ q).image (shiftTag (physicalLength ℓ p + physicalLength ℓ v))) \
      ((tagSet ℓ p ∪ (tagSet ℓ v).image f) ∪
      (tagSet ℓ q).image (shiftTag (physicalLength ℓ p + physicalLength ℓ v))) ⊆
      ((tagSet ℓ u \ tagSet ℓ v).image f) := by
    intro x hx
    obtain ⟨hx, hnot⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hx with hpre | hpost
    · rcases Finset.mem_union.mp hpre with hp' | hu
      · exact (hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hp'))).elim
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        apply Finset.mem_image.mpr
        refine ⟨a, Finset.mem_sdiff.mpr ⟨ha, ?_⟩, rfl⟩
        intro hv
        apply hnot
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, hv, rfl⟩))
    · exact (hnot (Finset.mem_union_right _ hpost)).elim
  exact (Finset.card_le_card hs).trans_eq
    (Finset.card_image_of_injective _ (shiftTag_injective _))

/-- Constants precede both letters and depth, as in the exact upstream statement. -/
def SwapBound (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β C ε : ℝ) : Prop :=
  ∀ a b : Fin 3, a ≠ b → ∀ k : ℕ,
    2 * (unmatchedCount ℓ ((subst s)^[k] [a,b]) ((subst s)^[k] [b,a]) : ℝ) ≤
      C * β ^ ((1 - ε) * (k : ℝ))

theorem iterate_length_eq (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a) (k : ℕ) (w : Word) :
    physicalLength ℓ ((subst s)^[k] w) = β ^ k * physicalLength ℓ w := by
  have h1 : ∀ v : Word, physicalLength ℓ (subst s v) = β * physicalLength ℓ v := by
    intro v
    induction v with
    | nil => simp [subst]
    | cons a v ih =>
      change physicalLength ℓ (s a ++ subst s v) = _
      rw [physicalLength_append, hscale, ih, physicalLength_cons, mul_add]
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', h1, ih, pow_succ']; ring

theorem swap_with_context (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β C ε : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 0 < β) (hC : 0 ≤ C)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (h : SwapBound s ℓ β C ε) (p q : Word) (a b : Fin 3) (k : ℕ) :
    2 * (unmatchedCount ℓ ((subst s)^[k] (p ++ [a,b] ++ q))
      ((subst s)^[k] (p ++ [b,a] ++ q)) : ℝ) ≤
      C * β ^ ((1 - ε) * (k : ℝ)) := by
  by_cases hab : a = b
  · subst b
    rw [unmatched_self ℓ hp]
    simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg hC (Real.rpow_nonneg hβ.le _)
  · simp only [iterate_subst_append]
    have hc := unmatched_context ℓ hp ((subst s)^[k] p)
      ((subst s)^[k] [a,b]) ((subst s)^[k] [b,a]) ((subst s)^[k] q) (by
        rw [iterate_length_eq s ℓ β hscale, iterate_length_eq s ℓ β hscale]
        simp only [physicalLength_cons, physicalLength_nil, add_zero]
        rw [add_comm (ℓ a)])
    have hc' : ((unmatchedCount ℓ (((subst s)^[k] p ++ (subst s)^[k] [a,b]) ++ (subst s)^[k] q)
        (((subst s)^[k] p ++ (subst s)^[k] [b,a]) ++ (subst s)^[k] q)) : ℝ) ≤
          (unmatchedCount ℓ ((subst s)^[k] [a,b]) ((subst s)^[k] [b,a]) : ℝ) := by exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_left hc' (by norm_num)).trans (h a b hab k)

theorem perm_bound (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β C ε : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 0 < β) (hC : 0 ≤ C)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (h : SwapBound s ℓ β C ε) {u v : Word} (hperm : u.Perm v) :
    ∃ m : ℕ, ∀ p q : Word, ∀ k : ℕ,
      2 * (unmatchedCount ℓ ((subst s)^[k] (p ++ u ++ q))
        ((subst s)^[k] (p ++ v ++ q)) : ℝ) ≤
        ((m : ℝ) * C) * β ^ ((1 - ε) * (k : ℝ)) := by
  induction hperm with
  | nil =>
    refine ⟨0, fun p q k => ?_⟩
    simp [unmatched_self ℓ hp]
  | cons a hperm ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m, fun p q k => ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using hm (p ++ [a]) q k
  | swap a b l =>
    refine ⟨1, fun p q k => ?_⟩
    simpa only [Nat.cast_one, one_mul, List.append_assoc, List.cons_append, List.nil_append] using
      swap_with_context s ℓ β C ε hp hβ hC hscale h p (l ++ q) b a k
  | @trans x y z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁⟩ := ih₁
    obtain ⟨m₂, hm₂⟩ := ih₂
    refine ⟨m₁ + m₂, fun p q k => ?_⟩
    have hb₁ := hm₁ p q k
    have hb₂ := hm₂ p q k
    let U := (subst s)^[k] (p ++ x ++ q)
    let V := (subst s)^[k] (p ++ y ++ q)
    let W := (subst s)^[k] (p ++ z ++ q)
    have ht : (unmatchedCount ℓ U W : ℝ) ≤
        (unmatchedCount ℓ U V : ℝ) + (unmatchedCount ℓ V W : ℝ) := by
      exact_mod_cast unmatched_triangle ℓ hp U V W
    change 2 * (unmatchedCount ℓ U W : ℝ) ≤ _
    calc
      _ ≤ 2 * (unmatchedCount ℓ U V : ℝ) + 2 * (unmatchedCount ℓ V W : ℝ) := by linarith
      _ ≤ _ := add_le_add hb₁ hb₂
      _ = _ := by push_cast; ring

/-- Same exponent, finite pair-dependent constant. No legality assumption. -/
theorem all_balanced_estimate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β C ε : ℝ)
    (hp : ∀ a, 0 < ℓ a) (hβ : 1 < β) (hC : 0 ≤ C)
    (he : 0 < ε) (he1 : ε < 1)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (h : SwapBound s ℓ β C ε) (T : WordPair) (hbal : Equiv1 T.1 T.2) :
    BestPeresEstimate s ℓ β T := by
  have hperm : T.1.Perm T.2 := List.perm_iff_count.mpr hbal
  obtain ⟨m, hm⟩ := perm_bound s ℓ β C ε hp (zero_lt_one.trans hβ) hC hscale h hperm
  refine ⟨(m : ℝ) * C, ε, mul_nonneg (Nat.cast_nonneg _) hC, he, he1, ?_⟩
  intro k
  simpa using hm [] [] k

end Psc.BestPeresBalancedExtension
