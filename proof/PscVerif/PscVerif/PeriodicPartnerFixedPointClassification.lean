/-
# Classification of fixed tilings by origin seeds

`PeriodicPartnerFixedPointHull.hull_parity_of_classification` takes, at every positive power `n`,
an equivalence between the tilings fixed by `inflateHⁿ` and the finite type `FixedSeed S n`.
The [parity review](../../../docs/c4-nonunit-parity-lean-review-2026-11-21.md) names its
construction as the next formalization: extract the seed at the origin, and prove uniqueness of
its nested legal extension, with the existing growing-seed lemma for existence.  This module
constructs that equivalence.

* **Vertex origin.**  A fixed tiling with a tile starting at `0` is determined by its origin seam
  `(b, a)`.  That seam is legal, and fixed by the `n`-th powers of both endpoint maps.
* **Interior origin.**  If `0` lies inside the tile `(a, x)`, that tile reappears in its own
  `σⁿ`-image at an interior occurrence `i` of `a`, with `x = βⁿ x + off i`.  The tiling is
  determined by the tile.
* **Existence** in both cases is `periodic_hull_of_seed`.

Uniqueness is the nested-union argument: a tiling fixed by inflation that contains a seed tiling
an interval around `0` equals the union of the seed's inflations (`eq_of_seed`).

Source decision: `docs/c4-fixed-point-classification-stop-go-2026-11-29.md`.
-/
import PscVerif.PeriodicPartnerFixedPointHull
import PscVerif.PeriodicPartnerHullLeft

namespace Psc.PeriodicPartnerFixedPointClassification

open Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst

variable {α : Type*} (L : LengthSubst α)

/-! ## Positions in a placed word -/

/-- The offset of position `i` in `w`: the total length of the first `i` letters. -/
def off (w : List α) (i : ℕ) : ℝ := ((w.take i).map L.ℓ).sum

theorem off_zero (w : List α) : off L w 0 = 0 := by simp [off]

theorem off_succ {w : List α} {i : ℕ} (h : i < w.length) :
    off L w (i + 1) = off L w i + L.ℓ w[i] := by
  simp [off, List.take_add_one, List.getElem?_eq_getElem h]

theorem off_length (w : List α) : off L w w.length = (w.map L.ℓ).sum := by
  simp [off]

theorem off_lt {w : List α} {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    off L w i < off L w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [off_succ L (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · linarith [ih h (by omega), L.ℓ_pos w[j]]
    · subst h; linarith [L.ℓ_pos w[i]]

theorem off_injective {w : List α} {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length)
    (h : off L w i = off L w j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (off_lt L hlt hj).ne
  · exact heq
  · exact absurd h (off_lt L hgt hi).ne'

theorem mem_place_iff {w : List α} {x : ℝ} {q : α × ℝ} :
    q ∈ L.place w x ↔ ∃ i : Fin w.length, q = (w[i], x + off L w i) := by
  induction w generalizing x with
  | nil => simp [LengthSubst.place]
  | cons a w ih =>
    simp only [LengthSubst.place, List.mem_cons, ih, Fin.exists_fin_succ, Fin.val_zero,
      off_zero, add_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have hoff : ∀ i : ℕ, off L (a :: w) (i + 1) = L.ℓ a + off L w i := by
      intro i; simp [off, List.take_succ_cons]
    simp only [hoff, add_assoc]

/-! ## Uniqueness from a seed -/

theorem exhaust {β x y : ℝ} (hβ : 1 < β) (hx : x < 0) (hy : 0 < y) (z : ℝ) :
    ∃ k : ℕ, z ∈ Ico (β ^ k * x) (β ^ k * y) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (|z| / -x) (|z| / y) + 1) hβ
  refine ⟨k, ?_, ?_⟩
  · have h1 : |z| / -x < β ^ k := by linarith [le_max_left (|z| / -x) (|z| / y)]
    rw [div_lt_iff₀ (by linarith)] at h1
    nlinarith [neg_abs_le z]
  · have h2 : |z| / y < β ^ k := by linarith [le_max_right (|z| / -x) (|z| / y)]
    rw [div_lt_iff₀ hy] at h2
    nlinarith [le_abs_self z]

/-- A tiling fixed by inflation is the union of the inflations of any seed it contains that
tiles an interval around the origin; two such tilings with a common seed are equal. -/
theorem eq_of_seed [Nonempty α] (hβ : 1 < L.β) {T U : Set (α × ℝ)} (hT : L.IsTiling T)
    (hfT : L.inflate T = T) (hfU : L.inflate U = U) {P : Set (α × ℝ)} {x y : ℝ}
    (hx : x < 0) (hy : 0 < y) (hP : L.TilesOn (Ico x y) P) (hPT : P ⊆ T) (hPU : P ⊆ U) :
    T ⊆ U := by
  intro p hp
  have hz : p.2 ∈ L.supp p := ⟨le_rfl, by linarith [L.ℓ_pos p.1]⟩
  obtain ⟨k, hk⟩ := exhaust hβ hx hy p.2
  have hiter : ∀ {V : Set (α × ℝ)}, L.inflate V = V → L.inflate^[k] V = V :=
    fun hV => Function.iterate_fixed hV k
  obtain ⟨q, ⟨hq, hzq⟩, -⟩ := (L.tilesOn_inflate_iterate hP k).2 p.2 hk
  have hqT : q ∈ T := hiter hfT ▸ L.inflate_iterate_mono hPT k hq
  have hqU : q ∈ U := hiter hfU ▸ L.inflate_iterate_mono hPU k hq
  exact ((hT p.2).unique ⟨hp, hz⟩ ⟨hqT, hzq⟩) ▸ hqU

theorem eq_of_seed' [Nonempty α] (hβ : 1 < L.β) {T U : Set (α × ℝ)} (hT : L.IsTiling T)
    (hU : L.IsTiling U) (hfT : L.inflate T = T) (hfU : L.inflate U = U) {P : Set (α × ℝ)}
    {x y : ℝ} (hx : x < 0) (hy : 0 < y) (hP : L.TilesOn (Ico x y) P) (hPT : P ⊆ T)
    (hPU : P ⊆ U) : T = U :=
  (eq_of_seed L hβ hT hfT hfU hx hy hP hPT hPU).antisymm
    (eq_of_seed L hβ hU hfU hfT hx hy hP hPU hPT)

/-! ## Seeds tiling intervals -/

theorem single_tilesOn (a : α) (x : ℝ) :
    L.TilesOn (Ico x (x + L.ℓ a)) {(a, x)} := by
  refine ⟨fun p hp => by rw [mem_singleton_iff.mp hp]; exact subset_rfl, fun z hz => ?_⟩
  exact ⟨(a, x), ⟨rfl, hz⟩, fun p hp => hp.1⟩

theorem pair_tilesOn (b a : α) :
    L.TilesOn (Ico (-L.ℓ b) (L.ℓ a)) {(b, -L.ℓ b), (a, 0)} := by
  have hℓa := L.ℓ_pos a
  have hℓb := L.ℓ_pos b
  refine ⟨?_, fun z hz => ?_⟩
  · rintro p (rfl | rfl) z ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · by_cases hneg : z < 0
    · refine ⟨(b, -L.ℓ b), ⟨Or.inl rfl, hz.1, by simpa using hneg⟩, ?_⟩
      rintro p ⟨hp | hp, hzp⟩
      · exact hp
      · subst hp; exact absurd hzp.1 (by simpa using hneg)
    · refine ⟨(a, 0), ⟨Or.inr rfl, not_lt.mp hneg, by simpa using hz.2⟩, ?_⟩
      rintro p ⟨hp | hp, hzp⟩
      · subst hp; exact absurd hzp.2 (by simpa using hneg)
      · exact hp

/-! ## Local facts about a fixed tiling -/

theorem start_unique {T : Set (α × ℝ)} (hT : L.IsTiling T) {b c : α} {y : ℝ}
    (hb : (b, y) ∈ T) (hc : (c, y) ∈ T) : b = c :=
  congrArg Prod.fst ((hT y).unique ⟨hb, le_rfl, by simpa using L.ℓ_pos b⟩
    ⟨hc, le_rfl, by simpa using L.ℓ_pos c⟩)

theorem end_unique {T : Set (α × ℝ)} (hT : L.IsTiling T) {b c : α} {y : ℝ}
    (hb : (b, y - L.ℓ b) ∈ T) (hc : (c, y - L.ℓ c) ∈ T) : b = c := by
  have hm := lt_min (L.ℓ_pos b) (L.ℓ_pos c)
  have hz := fun d (hd : min (L.ℓ b) (L.ℓ c) ≤ L.ℓ d) =>
    L.mem_supp_endpoint (b := d) (y := y) (z := y - min (L.ℓ b) (L.ℓ c))
      (by linarith) (by linarith)
  exact congrArg Prod.fst ((hT _).unique ⟨hb, hz b (min_le_left _ _)⟩
    ⟨hc, hz c (min_le_right _ _)⟩)

/-- At a vertex origin of a fixed tiling, the tile starting at `0` is fixed by the first-letter
map and the tile ending at `0` by the last-letter map. -/
theorem first_fixed {T : Set (α × ℝ)} (hT : L.IsTiling T) (hfT : L.inflate T = T) {a : α}
    (ha : (a, 0) ∈ T) : (L.σ a).head (L.ne_nil a) = a := by
  have hmem : ((L.σ a).head (L.ne_nil a), 0) ∈ L.inflate T := by
    refine ⟨(a, 0), ha, ?_⟩
    have hcons := List.cons_head_tail (L.ne_nil a)
    rw [← hcons]
    simp [LengthSubst.place]
  rw [hfT] at hmem
  exact start_unique L hT hmem ha

theorem last_fixed {T : Set (α × ℝ)} (hT : L.IsTiling T) (hfT : L.inflate T = T) {b : α}
    (hb : (b, -L.ℓ b) ∈ T) : L.lastLetter b = b := by
  have hmem : (L.lastLetter b, 0 - L.ℓ (L.lastLetter b)) ∈ L.inflate T := by
    refine ⟨(b, -L.ℓ b), hb, ?_⟩
    have := L.place_last (L.ne_nil b) (L.β * -L.ℓ b)
    rw [L.eigen] at this
    convert this using 2
    simp only [lastLetter]
    ring
  rw [hfT] at hmem
  exact end_unique L hT (y := 0) hmem (by simpa using hb)

/-- If `0` lies strictly inside the tile `(a, x)` of a fixed tiling, that tile is an interior
occurrence `i` of `a` in its own image, with `x = β x + off i`. -/
theorem interior_occurrence [Nonempty α] (hβ : 1 < L.β) {T : Set (α × ℝ)} (hT : L.IsTiling T)
    (hfT : L.inflate T = T) {a : α} {x : ℝ} (hp : (a, x) ∈ T) (hx : x < 0)
    (hxa : 0 < x + L.ℓ a) :
    ∃ i : Fin (L.σ a).length, 0 < i.1 ∧ i.1 + 1 < (L.σ a).length ∧ (L.σ a)[i] = a ∧
      x = L.β * x + off L (L.σ a) i := by
  have h0 : (0 : ℝ) ∈ L.supp (a, x) := ⟨hx.le, hxa⟩
  have hp' : (a, x) ∈ L.inflate T := hfT ▸ hp
  obtain ⟨r, hr, hq⟩ := hp'
  have hr0 : (0 : ℝ) / L.β ∈ L.supp r := L.mem_supp_parent hq h0
  rw [zero_div] at hr0
  obtain rfl : r = (a, x) := (hT 0).unique ⟨hr, hr0⟩ ⟨hp, h0⟩
  obtain ⟨i, hi⟩ := (mem_place_iff L).mp hq
  simp only [Prod.mk.injEq] at hi
  obtain ⟨hai, hxi⟩ := hi
  refine ⟨i, ?_, ?_, hai.symm, hxi⟩
  · by_contra h0i
    have hi0 : i.1 = 0 := by omega
    rw [hi0, off_zero, add_zero] at hxi
    have : x * (L.β - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · by_contra hlast
    have hil : i.1 + 1 = (L.σ a).length := by omega
    have htot := off_succ L (w := L.σ a) i.2
    rw [hil, off_length, L.eigen, ← hai] at htot
    have : (x + L.ℓ a) * (L.β - 1) = 0 := by
      dsimp only at htot hxi
      linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith

end Psc.PeriodicPartnerFixedPointClassification
