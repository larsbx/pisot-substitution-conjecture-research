import PscVerif.BetaFamilyBalancedPairs

/-!
# The return words of `0` in the fixed word of `σ_k²`

A return word of `0` in a list `l` is a `0`-free `y` with `0 y 0` a factor of `l` (`Ret`). For
`φ = σ_k²` every image `φ(a)` contains `0`, so a return word of `φ(u)` is either internal to one
block `φ(a)` or the `0`-free tail of one block followed by the `0`-free head of the next
(`ret_append`). The tails are `1^k 2` and `1`, the heads `ε`, `1` and `11`, and the only internal
return words are `1^k 2` and `ε`. Hence every return word of `0` in `w` lies in

  `cand k = {ε, 1, 11, 111, 1^k 2, 1^k 2 1, 1^k 2 1 1}`

(`isReturn_mem_cand`), for every `k`. This is the completeness half of the return hypothesis of
KLOSW Lemma 8; `1^k 2 1 1` does not occur in `w`, and including it is harmless.

Source decision: `docs/beta-klosw-conditional-2026-11-30.md`.
-/

set_option autoImplicit false

namespace Psc.BetaFamilyReturns

open Psc.BetaFamilyBalancedPairs (W s1 sq img bal bal_iff split splitAux split_spec)

/-! ## Return words of a list -/

/-- `y` is a return word of `0` in `l`. -/
def Ret (l y : W) : Prop := 0 ∉ y ∧ [0] ++ y ++ [0] <:+: l

/-- The `0`-free prefix. -/
def firstGap (l : W) : W := l.takeWhile (· ≠ 0)

/-- The `0`-free suffix. -/
def lastGap (l : W) : W := (l.reverse.takeWhile (· ≠ 0)).reverse

theorem takeWhile_zero (a r : W) (ha : 0 ∉ a) : (a ++ 0 :: r).takeWhile (· ≠ 0) = a := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx : x ≠ 0 := fun h => ha (h ▸ List.mem_cons_self ..)
    simp only [List.cons_append, List.takeWhile_cons, ne_eq, hx, not_false_eq_true,
      decide_true, ↓reduceIte]
    rw [ih (fun h => ha (List.mem_cons_of_mem _ h))]

theorem firstGap_eq (a r : W) (ha : 0 ∉ a) : firstGap (a ++ 0 :: r) = a := takeWhile_zero a r ha

theorem lastGap_eq (s a : W) (ha : 0 ∉ a) : lastGap (s ++ 0 :: a) = a := by
  have : (s ++ 0 :: a).reverse = a.reverse ++ 0 :: s.reverse := by simp
  rw [lastGap, this, takeWhile_zero _ _ (by simpa using ha), List.reverse_reverse]

/-- Split at the first `0`. -/
theorem exists_first_zero : ∀ l : W, 0 ∈ l → ∃ a r, l = a ++ 0 :: r ∧ 0 ∉ a
  | [], h => absurd h (List.not_mem_nil)
  | x :: l, h => by
    by_cases hx : x = 0
    · exact ⟨[], l, by simp [hx], List.not_mem_nil⟩
    · obtain ⟨a, r, rfl, ha⟩ := exists_first_zero l ((List.mem_cons.1 h).resolve_left (Ne.symm hx))
      exact ⟨x :: a, r, rfl, by simp [Ne.symm hx, ha]⟩

theorem exists_last_zero (l : W) (h : 0 ∈ l) : ∃ s a, l = s ++ 0 :: a ∧ 0 ∉ a := by
  obtain ⟨a, r, hl, ha⟩ := exists_first_zero l.reverse (List.mem_reverse.2 h)
  refine ⟨r.reverse, a.reverse, ?_, by simpa using ha⟩
  rw [← List.reverse_reverse l, hl]
  simp

theorem firstGap_append (l₁ l₂ : W) (h : 0 ∈ l₁) : firstGap (l₁ ++ l₂) = firstGap l₁ := by
  obtain ⟨a, r, rfl, ha⟩ := exists_first_zero l₁ h
  rw [List.append_assoc, List.cons_append, firstGap_eq _ _ ha, firstGap_eq _ _ ha]

theorem lastGap_append (l₁ l₂ : W) (h : 0 ∈ l₂) : lastGap (l₁ ++ l₂) = lastGap l₂ := by
  obtain ⟨s, a, rfl, ha⟩ := exists_last_zero l₂ h
  rw [← List.append_assoc, lastGap_eq _ _ ha, lastGap_eq _ _ ha]

/-- A return word needs two zeros. -/
theorem two_le_count (l y : W) (h : Ret l y) : 2 ≤ l.count 0 := by
  have := h.2.sublist.count_le 0
  simp only [List.append_assoc, List.count_append, List.count_singleton_self] at this
  omega

/-- **Return words of a concatenation.** -/
theorem ret_append (l₁ l₂ y : W) (h : Ret (l₁ ++ l₂) y) :
    Ret l₁ y ∨ Ret l₂ y ∨ (0 ∈ l₁ ∧ 0 ∈ l₂ ∧ y = lastGap l₁ ++ firstGap l₂) := by
  obtain ⟨hy, s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.1 hst with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rcases List.append_eq_append_iff.1 h2 with ⟨a'', h3, h4⟩ | ⟨c'', h3, h4⟩
    · exact Or.inl ⟨hy, s, a'', by rw [h1, h3, List.append_assoc]⟩
    · -- the factor straddles the boundary: `[0] ++ y ++ [0] = a' ++ c''`
      rcases a' with _ | ⟨x, a₁⟩
      · simp only [List.nil_append] at h3
        exact Or.inr (Or.inl ⟨hy, [], t, by rw [h4, ← h3]; simp⟩)
      rcases c'' with _ | ⟨z, c₁⟩
      · have e : x :: a₁ = [0] ++ y ++ [0] := by simpa using h3.symm
        exact Or.inl ⟨hy, s, [], by rw [h1, e]; simp⟩
      simp only [List.singleton_append, List.cons_append, List.nil_append, List.cons.injEq] at h3
      obtain ⟨rfl, h3⟩ := h3
      rcases List.append_eq_append_iff.1 h3.symm with ⟨b, h5, h6⟩ | ⟨b, h5, h6⟩
      · -- `y = a₁ ++ b`, `z :: c₁ = b ++ [0]`
        have ha₁ : 0 ∉ a₁ := fun hm => hy (h5 ▸ List.mem_append_left _ hm)
        have hb : 0 ∉ b := fun hm => hy (h5 ▸ List.mem_append_right _ hm)
        refine Or.inr (Or.inr ⟨by simp [h1], by simp [h4, h6], ?_⟩)
        rw [h1, lastGap_eq _ _ ha₁, h4, h6, List.append_assoc, List.singleton_append,
          firstGap_eq _ _ hb, h5]
      · -- `a₁ = y ++ b` and `[0] = b ++ z :: c₁`: then `b = []`
        rcases b with _ | ⟨u, b⟩
        · simp only [List.nil_append, List.cons.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          simp only [List.append_nil] at h5
          subst h5
          refine Or.inr (Or.inr ⟨by simp [h1], by simp [h4], ?_⟩)
          rw [h1, lastGap_eq _ _ hy, h4]
          simp [firstGap]
        · simp at h6
  · exact Or.inr (Or.inl ⟨hy, c', t, by rw [h2, List.append_assoc]⟩)

theorem not_ret_of_count (l y : W) (h : l.count 0 < 2) : ¬ Ret l y :=
  fun hr => absurd (two_le_count l y hr) (by omega)

/-! ## The blocks of `σ_k²` -/

/-- The candidate return words. -/
def cand (k : Nat) : List W :=
  [[], [1], [1, 1], [1, 1, 1], List.replicate k 1 ++ [2], List.replicate k 1 ++ [2, 1],
    List.replicate k 1 ++ [2, 1, 1]]

/-- The `0`-free tails and heads of the blocks. -/
def sufs (k : Nat) : List W := [List.replicate k 1 ++ [2], [1]]
def pres : List W := [[], [1], [1, 1]]

theorem suf_pre_mem (k : Nat) {a b : W} (ha : a ∈ sufs k) (hb : b ∈ pres) : a ++ b ∈ cand k := by
  simp only [sufs, pres, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [cand]

/-- The block `0 1^k 2`. -/
def blk (k : Nat) : W := 0 :: (List.replicate k 1 ++ [2])

theorem zero_free_rep (k : Nat) : 0 ∉ List.replicate k 1 ++ [2] := by simp

theorem sq_zero (k : Nat) : Psc.BetaFamilyBalancedPairs.sq k 0 = blk k := by
  simp [Psc.BetaFamilyBalancedPairs.sq, s1, blk]

theorem sq_one (k : Nat) :
    Psc.BetaFamilyBalancedPairs.sq k 1 = [1] ++ (List.replicate k (blk k)).flatten ++ [0, 0, 1] := by
  simp [Psc.BetaFamilyBalancedPairs.sq, s1, blk, List.map_replicate]

theorem sq_two (k a : Nat) (ha : 2 ≤ a) : Psc.BetaFamilyBalancedPairs.sq k a = [1, 1] ++ blk k := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  simp [Psc.BetaFamilyBalancedPairs.sq, s1, blk]

theorem count_blk (k : Nat) (s : W) (hs : 0 ∉ s) : (s ++ blk k).count 0 = 1 := by
  simp [blk, List.count_eq_zero_of_not_mem hs, List.count_replicate]

theorem lastGap_blk (k : Nat) (s : W) : lastGap (s ++ blk k) = List.replicate k 1 ++ [2] :=
  lastGap_eq s _ (zero_free_rep k)

theorem firstGap_blk (k : Nat) (r : W) : firstGap (blk k ++ r) = [] := by
  simp [firstGap, blk]

theorem zero_mem_flat (k n : Nat) (hn : 0 < n) : 0 ∈ (List.replicate n (blk k)).flatten := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.replicate_succ, blk]

theorem lastGap_flat (k n : Nat) (hn : 0 < n) (s : W) :
    lastGap (s ++ (List.replicate n (blk k)).flatten) = List.replicate k 1 ++ [2] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc,
    lastGap_blk]

theorem firstGap_flat (k n : Nat) (r : W) (h : firstGap r = []) :
    firstGap ((List.replicate n (blk k)).flatten ++ r) = [] := by
  rcases n with _ | m
  · simpa using h
  · rw [List.replicate_succ, List.flatten_cons, List.append_assoc, firstGap_blk]

/-- Block facts: return words, a zero, the head and the tail. -/
structure Block (k : Nat) (l : W) : Prop where
  ret : ∀ y, Ret l y → y ∈ cand k
  zero : 0 ∈ l
  head : firstGap l ∈ pres
  tail : lastGap l ∈ sufs k

theorem block_flat (k : Nat) :
    ∀ n, ∀ y, Ret (List.replicate n (blk k)).flatten y → y = List.replicate k 1 ++ [2]
  | 0, y, h => absurd h (not_ret_of_count _ _ (by simp))
  | n + 1, y, h => by
    rw [List.replicate_succ, List.flatten_cons] at h
    rcases ret_append _ _ _ h with h | h | ⟨_, h0, rfl⟩
    · exact absurd h (not_ret_of_count _ _ (by rw [← List.nil_append (blk k), count_blk k [] (by simp)]; omega))
    · exact block_flat k n y h
    · have e := lastGap_blk k []
      rw [List.nil_append] at e
      rw [e]
      rcases n with _ | m
      · simp at h0
      · rw [List.replicate_succ, List.flatten_cons, firstGap_blk, List.append_nil]

theorem block (k a : Nat) : Block k (Psc.BetaFamilyBalancedPairs.sq k a) := by
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha
  · rw [sq_zero]
    refine ⟨fun y h => absurd h (not_ret_of_count _ _ ?_), by simp [blk], ?_, ?_⟩
    · rw [← List.nil_append (blk k), count_blk k [] (by simp)]; omega
    · rw [← List.append_nil (blk k), firstGap_blk]; simp [pres]
    · rw [← List.nil_append (blk k), lastGap_blk]; simp [sufs]
  · rw [sq_one]
    have h001 : firstGap [0, 0, 1] = [] := by simp [firstGap]
    refine ⟨fun y h => ?_, by simp, ?_, ?_⟩
    · rcases ret_append _ _ _ h with h | h | ⟨h1, _, rfl⟩
      · rcases ret_append _ _ _ h with h | h | ⟨h1, _, _⟩
        · exact absurd h (not_ret_of_count _ _ (by simp))
        · rw [block_flat k k y h]; simp [cand]
        · simp at h1
      · rcases ret_append [0] [0, 1] y (by simpa using h) with h | h | ⟨_, _, rfl⟩
        · exact absurd h (not_ret_of_count _ _ (by simp))
        · exact absurd h (not_ret_of_count _ _ (by simp))
        · simp [cand, lastGap, firstGap]
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h1
        · rw [lastGap_flat k k hk, h001]; simp [cand]
    · rw [List.append_assoc, List.singleton_append]
      simp only [firstGap, List.takeWhile_cons, ne_eq, one_ne_zero, not_false_eq_true,
        decide_true, ↓reduceIte]
      rw [show List.takeWhile (fun x => decide (x ≠ 0)) _ = firstGap _ from rfl,
        firstGap_flat k k _ h001]
      simp [pres]
    · rw [show [1] ++ (List.replicate k (blk k)).flatten ++ [0, 0, 1] =
          ([1] ++ (List.replicate k (blk k)).flatten ++ [0]) ++ 0 :: [1] by simp,
        lastGap_eq _ _ (by simp)]
      simp [sufs]
  · rw [sq_two k a ha]
    refine ⟨fun y h => absurd h (not_ret_of_count _ _ ?_), by simp [blk], ?_, ?_⟩
    · rw [count_blk k [1, 1] (by simp)]; omega
    · rw [show [1, 1] ++ blk k = [1, 1] ++ 0 :: (List.replicate k 1 ++ [2]) from rfl,
        firstGap_eq _ _ (by simp)]; simp [pres]
    · rw [lastGap_blk]; simp [sufs]

/-- **Return words of any image.** -/
theorem img_ret (k : Nat) : ∀ (u : W) (y : W), Ret (img k u) y → y ∈ cand k
  | [], y, h => absurd h (not_ret_of_count _ _ (by simp [img]))
  | a :: u, y, h => by
    have hu : ∀ u : W, u ≠ [] → Block k (img k u) := by
      intro u
      induction u with
      | nil => intro h; exact absurd rfl h
      | cons b u ih =>
        intro _
        have hb := block k b
        rw [show img k (b :: u) = Psc.BetaFamilyBalancedPairs.sq k b ++ img k u by simp [img]]
        by_cases hn : u = []
        · subst hn; simpa [img] using hb
        have iu := ih hn
        refine ⟨fun y h => ?_, List.mem_append_left _ hb.zero, ?_, ?_⟩
        · rcases ret_append _ _ _ h with h | h | ⟨_, _, rfl⟩
          · exact hb.ret y h
          · exact iu.ret y h
          · exact suf_pre_mem k hb.tail iu.head
        · rw [firstGap_append _ _ hb.zero]; exact hb.head
        · rw [lastGap_append _ _ iu.zero]; exact iu.tail
    exact (hu (a :: u) (List.cons_ne_nil _ _)).ret y h

/-! ## Return pairs are irreducible -/

theorem bal_rotate (y : W) : bal ([0] ++ y) (y ++ [0]) = true := by
  have hp : ([0] ++ y).Perm (y ++ [0]) := List.perm_append_comm
  rw [bal_iff]
  exact ⟨hp.count_eq 0, hp.count_eq 1, hp.count_eq 2⟩

theorem splitAux_return : ∀ (u z accu accv : W), u.length = z.length + 1 → 0 ∉ u → 0 ∉ z →
    accu.count 0 = accv.count 0 + 1 → bal (accu ++ u) (accv ++ z ++ [0]) = true →
    splitAux u.length u (z ++ [0]) accu accv = [(accu ++ u, accv ++ z ++ [0])]
  | [], _, _, _, h, _, _, _, _ => by simp at h
  | [a], [], accu, accv, _, _, _, _, hb => by
    simp only [List.append_nil] at hb
    simp [splitAux, hb]
  | a :: b' :: u', [], _, _, h, _, _, _, _ => by simp at h
  | [a], b :: z', _, _, h, _, _, _, _ => by simp at h
  | a :: b' :: u', b :: z', accu, accv, hl, hu, hz, hc, hb => by
    have ha : a ≠ 0 := fun h => hu (h ▸ List.mem_cons_self ..)
    have hbz : b ≠ 0 := fun h => hz (h ▸ List.mem_cons_self ..)
    have hnb : bal (accu ++ [a]) (accv ++ [b]) = false := by
      rw [Bool.eq_false_iff, ne_eq, bal_iff]
      rintro ⟨h0, -⟩
      simp [List.count_append, List.count_singleton', ha, hbz] at h0
      omega
    have ih := splitAux_return (b' :: u') z' (accu ++ [a]) (accv ++ [b]) (by simpa using hl)
      (fun h => hu (List.mem_cons_of_mem _ h)) (fun h => hz (List.mem_cons_of_mem _ h))
      (by simp [List.count_append, List.count_singleton', ha, hbz, hc])
      (by simpa [List.append_assoc] using hb)
    rw [show (a :: b' :: u').length = (b' :: u').length + 1 from rfl]
    simp only [List.cons_append, splitAux, hnb, Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    simp [List.append_assoc]

theorem splitAux_cons (n a b : Nat) (u v accu accv : W) :
    splitAux (n + 1) (a :: u) (b :: v) accu accv =
      if bal (accu ++ [a]) (accv ++ [b]) then (accu ++ [a], accv ++ [b]) :: splitAux n u v [] []
      else splitAux n u v (accu ++ [a]) (accv ++ [b]) := rfl

/-- **`(0 y, y 0)` is irreducible** when `y` has no `0`. -/
theorem split_return (y : W) (hy : 0 ∉ y) : split ([0] ++ y, y ++ [0]) = [([0] ++ y, y ++ [0])] := by
  rw [split_spec]
  rcases y with _ | ⟨b, y'⟩
  · simp [splitAux, bal]
  · have hb : b ≠ 0 := fun h => hy (h ▸ List.mem_cons_self ..)
    have hnb : bal [0] [b] = false := by
      rw [Bool.eq_false_iff, ne_eq, bal_iff]
      rintro ⟨h0, -⟩
      simp [List.count_singleton', hb] at h0
    have := splitAux_return (b :: y') y' [0] [b] (by simp)
      hy (fun h => hy (List.mem_cons_of_mem _ h)) (by simp [List.count_singleton', hb])
      (by simpa using bal_rotate (b :: y'))
    show splitAux ((y'.length + 1) + 1) (0 :: b :: y') (b :: (y' ++ [0])) [] [] = _
    rw [splitAux_cons, List.nil_append, List.nil_append, hnb]
    simpa using this

/-! ## The fixed word -/

open Psc.Binomial (subst)
open Psc.ParameterFamilyRows (substitution)
open Psc.BetaFamilyFixedWord (word pref word_prefix growth)

/-- **Every return word of `0` in `w` is a candidate.** -/
theorem occurs_mem_cand (k : Nat) (y : W) (hy : 0 ∉ y)
    (h : ∃ i, ∀ j < y.length + 2, (word k (i + j) : Nat) = ([0] ++ y ++ [0]).getD j 0) :
    y ∈ cand k := by
  obtain ⟨i, hi⟩ := h
  set B : W := [0] ++ y ++ [0] with hB
  have hBl : B.length = y.length + 2 := by simp [hB]
  obtain ⟨n, hn⟩ := growth k (i + y.length + 2)
  set L := (subst (substitution k))^[2 * n] [0] with hLdef
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    rcases n with _ | n'
    · simp [hLdef] at hn
    · exact ⟨n', rfl⟩
  have hLimg : L.map Fin.val =
      img k (((subst (substitution k))^[2 * n'] [0]).map Fin.val) := by
    rw [← Psc.BetaFamilyBalancedPairs.img_val, hLdef, show 2 * (n' + 1) = 2 + 2 * n' by ring,
      Function.iterate_add_apply]
  have hpref : pref k L.length = L := word_prefix k (n' + 1)
  have hget : ∀ t, t < L.length → (L.map Fin.val)[t]? = some (word k t : Nat) := by
    intro t ht
    rw [List.getElem?_map, ← hpref]
    simp [pref, ht]
  refine img_ret k (((subst (substitution k))^[2 * n'] [0]).map Fin.val) y ⟨hy, ?_⟩
  rw [← hLimg]
  have heq : B = ((L.map Fin.val).drop i).take B.length := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_drop]
    by_cases hj : j < B.length
    · rw [if_pos hj, hget (i + j) (by omega)]
      have := hi j (by omega)
      rw [List.getElem?_eq_getElem hj, this]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · rw [if_neg hj, List.getElem?_eq_none (by omega)]
  rw [← hB, heq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

end Psc.BetaFamilyReturns
