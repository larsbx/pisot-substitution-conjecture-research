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
  unfold off
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.sum_append]
  simp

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
    have hoff : ∀ i : ℕ, off L (a :: w) (i + 1) = L.ℓ a + off L w i := by
      intro i; simp [off, List.take_succ_cons]
    simp only [LengthSubst.place, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, by simp⟩, by simp [off_zero]⟩
      · exact ⟨⟨i.1 + 1, by simp⟩, by simp [hoff, add_assoc]⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      cases i with
      | zero => left; simp [off_zero]
      | succ i =>
        right
        exact ⟨⟨i, by simpa using hi⟩, by simp [hoff, add_assoc]⟩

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
    refine ⟨(a, 0), ha, (mem_place_iff L).mpr
      ⟨⟨0, List.length_pos_of_ne_nil (L.ne_nil a)⟩, Prod.ext ?_ ?_⟩⟩
    · exact List.head_eq_getElem _
    · simp [off_zero]
  rw [hfT] at hmem
  exact start_unique L hT hmem ha

theorem last_fixed {T : Set (α × ℝ)} (hT : L.IsTiling T) (hfT : L.inflate T = T) {b : α}
    (hb : (b, -L.ℓ b) ∈ T) : L.lastLetter b = b := by
  have hmem : (L.lastLetter b, 0 - L.ℓ (L.lastLetter b)) ∈ L.inflate T := by
    refine ⟨(b, -L.ℓ b), hb, ?_⟩
    have := L.place_last (L.ne_nil b) (L.β * -L.ℓ b)
    rw [L.eigen] at this
    unfold lastLetter
    convert this using 2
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
  have hp' : (a, x) ∈ L.inflate T := by rw [hfT]; exact hp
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
    rw [hil, off_length, L.eigen] at htot
    have hℓ : L.ℓ (L.σ a)[(i : ℕ)] = L.ℓ a := by
      have h := congrArg L.ℓ hai
      simp only [Fin.getElem_fin] at h
      exact h.symm
    have : (x + L.ℓ a) * (L.β - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith

/-! ## The classification at a positive power -/

section Classification

open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerEvenTails (inflate_pow hull_iterate_val iterWord_ne_nil)

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (S : LengthSubst α)

/-- The tilings fixed by the `n`-th power of inflation. -/
abbrev Fix (n : ℕ) := ↥(fixedPoints ((inflateH (S := S))^[n]))

/-- Interior occurrences of `a` in its own `σⁿ`-image. -/
def IntPos (n : ℕ) (a : α) : Type _ :=
  {i : Fin (S.iterWord n a).length //
    0 < i.1 ∧ i.1 + 1 < (S.iterWord n a).length ∧ (S.iterWord n a)[i] = a}

noncomputable instance (n : ℕ) (a : α) : Fintype (IntPos S n a) := by
  unfold IntPos; infer_instance

/-- Seeds indexed by positions: interior occurrences, or fixed legal seams. -/
abbrev PosSeed (n : ℕ) :=
  (Σ a : α, IntPos S n a) ⊕ ↥(fixedSeams S.lastLetter (PeriodicPartnerFixedPointHull.firstLetter S) (legalSeams S) n)

/-- The start of the fixed tile at an interior occurrence. -/
noncomputable def xOf (n : ℕ) (a : α) (i : ℕ) : ℝ :=
  off S (S.iterWord n a) i / (1 - S.β ^ n)

variable {S}

omit [Fintype α] [DecidableEq α] in
theorem fix_inflate {n : ℕ} (T : Fix S n) : (S.pow n).inflate T.1.1 = T.1.1 := by
  rw [inflate_pow, ← hull_iterate_val, T.2]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem pow_lastLetter (n : ℕ) (b : α) : (S.pow n).lastLetter b = S.lastLetter^[n] b := by
  have h := last_iterWord S n b
  rw [List.getLast?_eq_some_getLast (iterWord_ne_nil n b)] at h
  exact Option.some.inj h

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem pow_head (n : ℕ) (a : α) :
    (S.iterWord n a).head (iterWord_ne_nil n a) = (PeriodicPartnerFixedPointHull.firstLetter S)^[n] a := by
  have h := first_iterWord S n a
  rw [List.head?_eq_some_head (iterWord_ne_nil n a)] at h
  exact Option.some.inj h

variable (hβ : 1 < S.β) {n : ℕ} (hn : 0 < n)
include hβ hn

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem pow_one_lt : 1 < (S.pow n).β := one_lt_pow₀ hβ hn.ne'

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem xOf_eq {a : α} (i : IntPos S n a) :
    xOf S n a i.1 = S.β ^ n * xOf S n a i.1 + off S (S.iterWord n a) i.1 := by
  have hb : 1 < S.β ^ n := pow_one_lt hβ hn (S := S)
  have h : 1 - S.β ^ n ≠ 0 := by linarith
  unfold xOf
  field_simp
  ring

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem xOf_bounds {a : α} (i : IntPos S n a) :
    xOf S n a i.1 < 0 ∧ 0 < xOf S n a i.1 + S.ℓ a := by
  have hb := pow_one_lt hβ hn (S := S)
  change 1 < S.β ^ n at hb
  obtain ⟨⟨i, hi⟩, h0, hlast, hai⟩ := i
  have hneg : 1 - S.β ^ n < 0 := by linarith
  have hoff : 0 < off S (S.iterWord n a) i := by
    have := off_lt S (w := S.iterWord n a) h0 hi.le
    rwa [off_zero] at this
  have hsucc := off_succ S (w := S.iterWord n a) hi
  have hrest := off_lt S (w := S.iterWord n a) (Nat.lt_succ_self (i + 1)) hlast
  have hℓ : S.ℓ (S.iterWord n a)[i] = S.ℓ a := congrArg S.ℓ hai
  have htot : off S (S.iterWord n a) (S.iterWord n a).length = S.β ^ n * S.ℓ a := by
    rw [off_length]; exact (S.pow n).eigen a
  unfold xOf
  refine ⟨div_neg_of_pos_of_neg hoff hneg, ?_⟩
  have hle : off S (S.iterWord n a) (i + 1 + 1) ≤
      off S (S.iterWord n a) (S.iterWord n a).length := by
    rcases (Nat.succ_le_of_lt hlast).lt_or_eq with h | h
    · exact (off_lt S h le_rfl).le
    · exact (congrArg (off S (S.iterWord n a)) h).le
  rw [div_add' _ _ _ hneg.ne, lt_div_iff_of_neg hneg]
  rw [zero_mul]
  nlinarith [hsucc, hℓ, hrest, hle, htot]

/-- `s` is the origin seed of `T`. -/
def Rel (T : Fix S n) : PosSeed S n → Prop
  | .inl ⟨a, i⟩ => (a, xOf S n a i.1) ∈ T.1.1
  | .inr s => (s.1.1, -S.ℓ s.1.1) ∈ T.1.1 ∧ (s.1.2, 0) ∈ T.1.1

theorem rel_exists (T : Fix S n) : ∃ s, Rel T s := by
  have hfix := fix_inflate T
  by_cases hv : ∃ a, (a, (0 : ℝ)) ∈ T.1.1
  · obtain ⟨a, ha⟩ := hv
    obtain ⟨c, hc⟩ := endsAt_of_startsAt_finite (T := T.1) (y := 0) (b := a) ha
    have hc' : (c, -S.ℓ c) ∈ T.1.1 := by simpa [EndsAt] using hc
    refine ⟨.inr ⟨(c, a), Finset.mem_filter.mpr ⟨mem_legalSeams_of_origin S hc' ha, ?_, ?_⟩⟩,
      hc', ha⟩
    · exact (pow_lastLetter n c).symm.trans (last_fixed (S.pow n) T.1.2.1 hfix hc')
    · exact (pow_head n a).symm.trans (first_fixed (S.pow n) T.1.2.1 hfix ha)
  · obtain ⟨⟨a, x⟩, ⟨hp, hz⟩, -⟩ := T.1.2.1 0
    have hx : x < 0 := lt_of_le_of_ne hz.1 fun h => hv ⟨a, h ▸ hp⟩
    have hxa : 0 < x + S.ℓ a := hz.2
    obtain ⟨i, h0, hl, hai, hxi⟩ :=
      interior_occurrence (S.pow n) (pow_one_lt hβ hn) T.1.2.1 hfix hp hx hxa
    refine ⟨.inl ⟨a, ⟨i, h0, hl, hai⟩⟩, ?_⟩
    have hb : 1 < S.β ^ n := pow_one_lt hβ hn (S := S)
    have hxe : xOf S n a i = x := by
      unfold xOf
      rw [div_eq_iff (by linarith)]
      change x = S.β ^ n * x + off S (S.iterWord n a) i at hxi
      linarith
    change (a, xOf S n a i) ∈ T.1.1
    rw [hxe]; exact hp

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem zero_mem_interior {a : α} (i : IntPos S n a) :
    (0 : ℝ) ∈ S.supp (a, xOf S n a i.1) :=
  ⟨(xOf_bounds hβ hn i).1.le, (xOf_bounds hβ hn i).2⟩

theorem rel_unique (T : Fix S n) {s s' : PosSeed S n} (h : Rel T s)
    (h' : Rel T s') : s = s' := by
  have hT := T.1.2.1
  rcases s with ⟨a, i⟩ | ⟨⟨c, a⟩, hs⟩ <;> rcases s' with ⟨a', i'⟩ | ⟨⟨c', a'⟩, hs'⟩
  · have he := (hT 0).unique ⟨h, zero_mem_interior hβ hn i⟩ ⟨h', zero_mem_interior hβ hn i'⟩
    obtain ⟨rfl, hx⟩ := Prod.mk.inj he
    have hb : 1 < S.β ^ n := pow_one_lt hβ hn (S := S)
    have hoff : off S (S.iterWord n a) i.1 = off S (S.iterWord n a) i'.1 := by
      unfold xOf at hx
      rwa [div_left_inj' (by linarith)] at hx
    have hii := off_injective S i.1.2.le i'.1.2.le hoff
    exact congrArg _ (Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext hii))))
  · exfalso
    have he := (hT 0).unique (y₂ := (a', 0)) ⟨h, zero_mem_interior hβ hn i⟩
      ⟨h'.2, le_rfl, by simpa using S.ℓ_pos a'⟩
    have := congrArg Prod.snd he
    linarith [(xOf_bounds hβ hn i).1]
  · exfalso
    have he := (hT 0).unique (y₂ := (a, 0)) ⟨h', zero_mem_interior hβ hn i'⟩
      ⟨h.2, le_rfl, by simpa using S.ℓ_pos a⟩
    have := congrArg Prod.snd he
    linarith [(xOf_bounds hβ hn i').1]
  · obtain rfl : a = a' := start_unique S hT h.2 h'.2
    obtain rfl : c = c' := end_unique S hT (y := 0) (by simpa using h.1) (by simpa using h'.1)
    rfl

theorem rel_inj {T U : Fix S n} {s : PosSeed S n} (hT : Rel T s) (hU : Rel U s) :
    T = U := by
  apply Subtype.ext; apply Subtype.ext
  rcases s with ⟨a, i⟩ | ⟨⟨c, a⟩, hs⟩
  · exact eq_of_seed' (S.pow n) (pow_one_lt hβ hn) T.1.2.1 U.1.2.1 (fix_inflate T)
      (fix_inflate U) (xOf_bounds hβ hn i).1 (xOf_bounds hβ hn i).2
      (single_tilesOn (S.pow n) a _) (singleton_subset_iff.mpr hT)
      (singleton_subset_iff.mpr hU)
  · have hsub : ∀ V : Fix S n, Rel V (.inr ⟨(c, a), hs⟩) →
        ({(c, -S.ℓ c), (a, 0)} : Set (α × ℝ)) ⊆ V.1.1 := by
      rintro V hV p (rfl | rfl)
      · exact hV.1
      · exact hV.2
    exact eq_of_seed' (S.pow n) (pow_one_lt hβ hn) T.1.2.1 U.1.2.1 (fix_inflate T)
      (fix_inflate U) (neg_neg_of_pos ((S.pow n).ℓ_pos c)) ((S.pow n).ℓ_pos a) (pair_tilesOn (S.pow n) c a)
      (hsub T hT) (hsub U hU)

theorem rel_surj (s : PosSeed S n) : ∃ T, Rel T s := by
  rcases s with ⟨a, ⟨i, h0, hl, hai⟩⟩ | ⟨⟨c, a⟩, hs⟩
  · set x := xOf S n a i
    have hb := xOf_bounds hβ hn ⟨i, h0, hl, hai⟩
    have hgrow : ({(a, x)} : Set (α × ℝ)) ⊆ S.inflate^[n] {(a, x)} := by
      rw [← inflate_pow]
      rintro p rfl
      exact ⟨(a, x), rfl, (mem_place_iff (S.pow n)).mpr
        ⟨i, Prod.ext hai.symm (xOf_eq hβ hn ⟨i, h0, hl, hai⟩)⟩⟩
    have hlegal : ({(a, x)} : Set (α × ℝ)) ⊆ shift (-x) (S.supertile a 0) := by
      rintro p rfl
      show (a, x + -x) ∈ S.supertile a 0
      simp [LengthSubst.supertile]
    obtain ⟨T, hPT, hfix⟩ := S.periodic_hull_of_seed hβ hn hb.1 hb.2
      (single_tilesOn S a x) hgrow ⟨a, 0, -x, hlegal⟩
    exact ⟨⟨T, hfix⟩, hPT rfl⟩
  · classical
    obtain ⟨hleg, hc, ha⟩ := Finset.mem_filter.mp hs
    have hleg' : ∃ (c' : α) (m : ℕ) (t : ℝ),
        (c, t - S.ℓ c) ∈ S.supertile c' m ∧ (a, t) ∈ S.supertile c' m := by
      simpa [legalSeams] using hleg
    obtain ⟨c', m, t, h1, h2⟩ := hleg'
    have hgrow : ({(c, -S.ℓ c), (a, 0)} : Set (α × ℝ)) ⊆
        S.inflate^[n] {(c, -S.ℓ c), (a, 0)} := by
      rw [← inflate_pow]
      rintro p (rfl | rfl)
      · refine ⟨(c, -S.ℓ c), Or.inl rfl, ?_⟩
        have hl := (S.pow n).place_last ((S.pow n).ne_nil c) ((S.pow n).β * -S.ℓ c)
        rw [(S.pow n).eigen] at hl
        have hg : ((S.pow n).σ c).getLast ((S.pow n).ne_nil c) = c :=
          (pow_lastLetter n c).trans hc
        rw [hg] at hl
        convert hl using 2
        change -S.ℓ c = S.β ^ n * -S.ℓ c + S.β ^ n * S.ℓ c - S.ℓ c
        ring
      · refine ⟨(a, 0), Or.inr rfl, (mem_place_iff (S.pow n)).mpr
          ⟨⟨0, List.length_pos_of_ne_nil ((S.pow n).ne_nil a)⟩, Prod.ext ?_ ?_⟩⟩
        · have := (pow_head n a).trans ha
          rw [List.head_eq_getElem] at this
          exact this.symm
        · simp [off_zero]
    have hlegal : ({(c, -S.ℓ c), (a, 0)} : Set (α × ℝ)) ⊆ shift t (S.supertile c' m) := by
      rintro p (rfl | rfl)
      · show (c, -S.ℓ c + t) ∈ S.supertile c' m
        rwa [neg_add_eq_sub]
      · show (a, 0 + t) ∈ S.supertile c' m
        rwa [zero_add]
    obtain ⟨T, hPT, hfix⟩ := S.periodic_hull_of_seed hβ hn (neg_neg_of_pos (S.ℓ_pos c))
      (S.ℓ_pos a) (pair_tilesOn S c a) hgrow ⟨c', m, t, hlegal⟩
    exact ⟨⟨T, hfix⟩, hPT (Or.inl rfl), hPT (Or.inr rfl)⟩

/-- The origin seed of a fixed tiling. -/
noncomputable def toSeed (T : Fix S n) : PosSeed S n := Classical.choose (rel_exists hβ hn T)

theorem toSeed_bijective : Bijective (toSeed hβ hn (S := S)) := by
  refine ⟨fun T U h => ?_, fun s => ?_⟩
  · have hT := Classical.choose_spec (rel_exists hβ hn T)
    have hU := Classical.choose_spec (rel_exists hβ hn U)
    change Rel T (toSeed hβ hn T) at hT
    change Rel U (toSeed hβ hn U) at hU
    rw [h] at hT
    exact rel_inj hβ hn hT hU
  · obtain ⟨T, hT⟩ := rel_surj hβ hn s
    exact ⟨T, rel_unique hβ hn T (Classical.choose_spec (rel_exists hβ hn T)) hT⟩

end Classification

/-! ## Counting interior positions -/

section Count

variable {α : Type*} [DecidableEq α]

/-- Interior positions of `a` in `w` are counted by `count a` on `w.tail.dropLast`. -/
theorem card_interior (w : List α) (a : α) :
    Fintype.card {i : Fin w.length // 0 < i.1 ∧ i.1 + 1 < w.length ∧ w[i] = a} =
      (w.tail.dropLast).count a := by
  set l := w.tail.dropLast with hl
  have hlen : l.length = w.length - 1 - 1 := by simp [hl]
  have hget : ∀ (j : ℕ) (hj : j < l.length), l[j] = w[j + 1]'(by omega) := by
    intro j hj
    simp [hl, List.getElem_dropLast, List.getElem_tail]
  have hc := Fin.card_filter_univ_eq_vector_get_eq_count a (⟨l, rfl⟩ : List.Vector α l.length)
  change _ = l.count a at hc
  rw [← hc, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun i => ⟨⟨i.1.1 - 1, by have := i.2.1; have := i.2.2.1; omega⟩, ?_⟩
      invFun := fun j => ⟨⟨j.1.1 + 1, by have := j.1.2; omega⟩, by simp,
        by have := j.1.2; simp only; omega, ?_⟩
      left_inv := fun i => ?_
      right_inv := fun j => ?_ }
  · obtain ⟨⟨i, hi⟩, h0, hlast, hai⟩ := i
    simp only at h0 hlast
    have hb : i - 1 < l.length := by omega
    show l[i - 1]'hb = a
    rw [hget (i - 1) hb]
    simpa [Nat.sub_add_cancel h0] using hai
  · obtain ⟨⟨j, hj⟩, hja⟩ := j
    change l[j] = a at hja
    rw [hget j hj] at hja
    exact hja
  · apply Subtype.ext; apply Fin.ext
    simp only
    have := i.2.1
    omega
  · apply Subtype.ext; apply Fin.ext
    simp

end Count

section Equivalence

open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {S : LengthSubst α}

/-- Position seeds and the counted seeds of `PeriodicPartnerFixedPointHull` are equivalent. -/
noncomputable def posSeedEquiv (n : ℕ) : PosSeed S n ≃ FixedSeed S n :=
  Equiv.sumCongr
    (Equiv.sigmaCongrRight fun a =>
      Fintype.equivFinOfCardEq (card_interior (S.iterWord n a) a))
    (Equiv.refl _)

/-- **The classification.**  Tilings fixed by `inflateHⁿ` correspond to their origin seeds. -/
noncomputable def classify (hβ : 1 < S.β) {n : ℕ} (hn : 0 < n) :
    ↥(fixedPoints ((inflateH (S := S))^[n])) ≃ FixedSeed S n :=
  (Equiv.ofBijective _ (toSeed_bijective hβ hn)).trans (posSeedEquiv n)

/-- The fixed-tiling count of the hull, with no classification premise. -/
theorem hull_count (hβ : 1 < S.β) {n : ℕ} (hn : 0 < n) :
    Nat.card (fixedPoints ((inflateH (S := S))^[n])) +
      (fixedLetters (PeriodicPartnerFixedPointHull.firstLetter S) n).card + (fixedLetters S.lastLetter n).card =
      (S.incidence ^ n).trace +
        (fixedSeams S.lastLetter (PeriodicPartnerFixedPointHull.firstLetter S) (legalSeams S) n).card :=
  hull_count_of_classification S hβ hn (classify hβ hn)

end Equivalence

open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity in
/-- The parity conclusion on the original ternary hull with the origin-seed classification
discharged.  The complete periodic range and the commuting free twin remain hypotheses. -/
theorem hull_parity (S : LengthSubst (Fin 3)) (hβ : 1 < S.β)
    (hleft : (periodicLetters S.lastLetter).card = 2)
    (hright : (periodicLetters (PeriodicPartnerFixedPointHull.firstLetter S)).card = 2)
    (hcomplete : (periodicLetters S.lastLetter ×ˢ periodicLetters (PeriodicPartnerFixedPointHull.firstLetter S)) ⊆
      legalSeams S)
    (twin : S.Hull → S.Hull)
    (hcomm : Function.Commute (inflateH (S := S)) twin)
    (hinv : Involutive twin) (hfree : ∀ x, twin x ≠ x) :
    let M := S.incidence.map (Nat.castRingHom ℤ)
    (∀ n : ℕ, 0 < n → Even ((S.incidence ^ n).trace)) ∧ Even M.det ∧
      (M.charpoly.map (Int.castRingHom F₂) = Polynomial.X ^ 3 ∨
        M.charpoly.map (Int.castRingHom F₂) = Polynomial.X * (Polynomial.X + 1) ^ 2) :=
  hull_parity_of_classification S hβ (fun _ hn => classify hβ hn) hleft hright hcomplete
    twin hcomm hinv hfree

end Psc.PeriodicPartnerFixedPointClassification
