import PscVerif.BetaFamilyBalancedPairs

/-!
# Indexed balanced-pair certificates

The checkers of `PscVerif.BetaFamilyBalancedPairs` test closure by membership, which costs a
scan of `Γ` for every child. For large closures (`k = 1` has 515 pairs and components of length
up to 4872) this module checks a certificate given by indices instead:

* `closedIdxB`: the children of pair `i` are exactly the pairs listed at `C[i]`, in order, so
  closure costs one computation of the children and one comparison;
* `rankIdxB`: a pair of rank `r + 1` has a listed child of rank `r`, and rank `0` is a
  coincidence;
* `depthIdxB`, `seedIdxB`: a pair of depth `e + 1` is a listed child of a pair of depth `e`, and
  the pairs of depth `0` are the seed's factors.

The lifting condition is not recomputed: it follows from `split_flatten` and `img_bal`
(`σ_k²` preserves balance of words over `{0, 1, 2}`). `certificate_of_idx` assembles a
`Certificate`.

Source decision: `docs/beta-klosw-balanced-pairs-stop-go-2026-11-29.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyBalancedPairs

/-! ## `σ_k²` preserves balance -/

theorem sum_map_letters (f : Nat → Nat) : ∀ w : W, Letters w →
    (w.map f).sum = w.count 0 * f 0 + w.count 1 * f 1 + w.count 2 * f 2
  | [], _ => by simp
  | a :: w, h => by
    have ha : a < 3 := h a (by simp)
    have ih := sum_map_letters f w (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> simp <;> ring

theorem count_img (k a : Nat) (w : W) (h : Letters w) :
    (img k w).count a = w.count 0 * (sq k 0).count a + w.count 1 * (sq k 1).count a +
      w.count 2 * (sq k 2).count a := by
  rw [img, List.count_flatten, List.map_map]
  exact sum_map_letters (fun b => (sq k b).count a) w h

theorem img_bal (k : Nat) {u v : W} (hu : Letters u) (hv : Letters v) (h : bal u v = true) :
    bal (img k u) (img k v) = true := by
  simp only [bal, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [count_img k _ u hu, count_img k _ v hv, h0, h1, h2]

theorem length_eq_counts (w : W) (h : Letters w) : w.length = w.count 0 + w.count 1 + w.count 2 := by
  have := sum_map_letters (fun _ => 1) w h
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
  exact this

theorem length_eq_of_bal {u v : W} (hu : Letters u) (hv : Letters v) (h : bal u v = true) :
    u.length = v.length := by
  simp only [bal, Bool.and_eq_true, beq_iff_eq] at h
  rw [length_eq_counts u hu, length_eq_counts v hv, h.1.1, h.1.2, h.2]

theorem letters_sq (k b : Nat) : Letters (sq k b) := by
  intro a ha
  simp only [sq, List.mem_flatten, List.mem_map] at ha
  obtain ⟨_, ⟨c, hc, rfl⟩, ha⟩ := ha
  have key : ∀ x, Letters (s1 k x) := by
    intro x y hy
    rcases x with _ | _ | x <;> simp [s1] at hy <;> omega
  exact key c a ha

theorem letters_img (k : Nat) (w : W) : Letters (img k w) := by
  intro a ha
  simp only [img, List.mem_flatten, List.mem_map] at ha
  obtain ⟨_, ⟨b, _, rfl⟩, ha⟩ := ha
  exact letters_sq k b a ha

/-! ## Indexed checkers -/

/-- The `i`-th pair, with a default outside the range. -/
def at' (G : List (W × W)) (i : Nat) : W × W := G.getD i ([], [])

theorem at'_mem {G : List (W × W)} {i : Nat} (h : i < G.length) : at' G i ∈ G := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem exists_at' {G : List (W × W)} {p : W × W} (h : p ∈ G) : ∃ i < G.length, at' G i = p := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩

/-- The children of pair `i` are the pairs listed at `C[i]`, in order. -/
def closedIdxB (k : Nat) (G : List (W × W)) (C : List (List Nat)) : Bool :=
  (List.range G.length).all fun i =>
    (C.getD i []).all (· < G.length) && children k (at' G i) == (C.getD i []).map (at' G)

/-- Rank `0` is a coincidence; rank `r + 1` has a listed child of rank `r`. -/
def rankIdxB (G : List (W × W)) (C : List (List Nat)) (R Wt : List Nat) : Bool :=
  (List.range G.length).all fun i =>
    match R.getD i 0 with
    | 0 => (at' G i).1 == (at' G i).2
    | r + 1 => Wt.getD i 0 < G.length && (C.getD i []).contains (Wt.getD i 0) &&
        R.getD (Wt.getD i 0) 0 == r

/-- Depth `0` is a factor of the seed; depth `e + 1` is a listed child of a pair of depth `e`. -/
def depthIdxB (G : List (W × W)) (C : List (List Nat)) (S D P : List Nat) : Bool :=
  (List.range G.length).all fun i =>
    match D.getD i 0 with
    | 0 => S.contains i
    | e + 1 => P.getD i 0 < G.length && D.getD (P.getD i 0) 0 == e && (C.getD (P.getD i 0) []).contains i

/-- The seed's factors are the pairs listed at `S`, in order. -/
def seedIdxB (seed : W × W) (G : List (W × W)) (S : List Nat) : Bool :=
  S.all (· < G.length) && split seed == S.map (at' G)

/-- Every pair is a pair of words over `{0, 1, 2}`. -/
def lettersB (G : List (W × W)) : Bool := G.all fun p => p.1.all (· < 3) && p.2.all (· < 3)

section Sound

variable {k : Nat} {G : List (W × W)} {C : List (List Nat)}

theorem children_idx (h : closedIdxB k G C = true) {i : Nat} (hi : i < G.length) :
    (∀ j ∈ C.getD i [], j < G.length) ∧ children k (at' G i) = (C.getD i []).map (at' G) := by
  simp only [closedIdxB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  simpa using h i hi

theorem closed_of_idx (h : closedIdxB k G C = true) : Closed k G := by
  intro p hp c hc
  obtain ⟨i, hi, rfl⟩ := exists_at' hp
  obtain ⟨hlt, he⟩ := children_idx h hi
  rw [he, List.mem_map] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  exact at'_mem (hlt j hj)

theorem reach_of_idx (h : closedIdxB k G C = true) {R Wt : List Nat}
    (hr : rankIdxB G C R Wt = true) : ∀ p ∈ G, Reach k p := by
  have key : ∀ r i, i < G.length → R.getD i 0 = r → Reach k (at' G i) := by
    intro r
    induction r with
    | zero =>
      intro i hi he
      simp only [rankIdxB, List.all_eq_true, List.mem_range] at hr
      have := hr i hi
      rw [he] at this
      simp only [beq_iff_eq] at this
      exact Reach.coin this
    | succ r ih =>
      intro i hi he
      simp only [rankIdxB, List.all_eq_true, List.mem_range] at hr
      have := hr i hi
      rw [he] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at this
      obtain ⟨⟨hw, hc⟩, hrw⟩ := this
      apply Reach.step (c := at' G (Wt.getD i 0))
      · rw [(children_idx h hi).2]
        exact List.mem_map_of_mem hc
      · exact ih _ hw hrw
  intro p hp
  obtain ⟨i, hi, rfl⟩ := exists_at' hp
  exact key _ i hi rfl

theorem gen_of_idx (h : closedIdxB k G C = true) {seed : W × W} {S D P : List Nat}
    (hs : seedIdxB seed G S = true) (hd : depthIdxB G C S D P = true) :
    ∀ p ∈ G, Gen k seed p := by
  simp only [seedIdxB, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨_, hseed⟩ := hs
  have key : ∀ e i, i < G.length → D.getD i 0 = e → Gen k seed (at' G i) := by
    intro e
    induction e with
    | zero =>
      intro i hi he
      simp only [depthIdxB, List.all_eq_true, List.mem_range] at hd
      have := hd i hi
      rw [he] at this
      simp only [List.contains_iff_mem] at this
      apply Gen.base
      rw [hseed]
      exact List.mem_map_of_mem this
    | succ e ih =>
      intro i hi he
      simp only [depthIdxB, List.all_eq_true, List.mem_range] at hd
      have := hd i hi
      rw [he] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at this
      obtain ⟨⟨hp, hpe⟩, hc⟩ := this
      apply Gen.step (ih _ hp hpe)
      rw [(children_idx h hp).2]
      exact List.mem_map_of_mem hc
  intro p hp
  obtain ⟨i, hi, rfl⟩ := exists_at' hp
  exact key _ i hi rfl

theorem lifted_of_idx (hl : lettersB G = true) (hgen : ∀ p ∈ G, bal p.1 p.2 = true) :
    ∀ p ∈ G, ((children k p).map Prod.fst).flatten = img k p.1 ∧
      ((children k p).map Prod.snd).flatten = img k p.2 := by
  intro p hp
  simp only [lettersB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  have hu : Letters p.1 := (hl p hp).1
  have hv : Letters p.2 := (hl p hp).2
  have hb := img_bal k hu hv (hgen p hp)
  exact split_flatten (img k p.1, img k p.2)
    (length_eq_of_bal (letters_img k _) (letters_img k _) hb) (letters_img k _) (letters_img k _) hb

end Sound

/-- Assemble a certificate from indexed checks. -/
theorem certificate_of_idx {k : Nat} {y : W} {G : List (W × W)} {C : List (List Nat)}
    {R Wt S D P : List Nat}
    (hpre : (img k (img k [0])).take (y.length + 2) = [0] ++ y ++ [0])
    (hlen : y.length + 2 ≤ (img k (img k [0])).length)
    (hc : closedIdxB k G C = true) (hl : lettersB G = true)
    (hr : rankIdxB G C R Wt = true) (hs : seedIdxB ([0] ++ y, y ++ [0]) G S = true)
    (hd : depthIdxB G C S D P = true) :
    Certificate k ([0] ++ y, y ++ [0]) G := by
  have hgen := gen_of_idx hc hs hd
  have hbal : ∀ p ∈ G, bal p.1 p.2 = true := fun p hp => bal_of_gen (hgen p hp)
  refine ⟨⟨y, rfl⟩, ?_, ?_, closed_of_idx hc, lifted_of_idx hl hbal, hbal,
    reach_of_idx hc hr, hgen⟩
  · have e : ([0] ++ y).length + 1 = y.length + 2 := by simp
    rw [e, pref_eq k _ hlen, hpre]
  · intro c hc'
    have hs' := hs
    simp only [seedIdxB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨hlt, he⟩ := hs'
    rw [he, List.mem_map] at hc'
    obtain ⟨j, hj, rfl⟩ := hc'
    exact at'_mem (hlt j hj)

end Psc.BetaFamilyBalancedPairs
