import PscVerif.BHCompanionPeriodicExit
import PscVerif.BHCompanionNetThree

/-!
# Uniform interval selection for the nine-deficit net-two and net-three cells

The companion long image is `B (C A^{a₁} B^{b₁}) ⋯ (C A^{a_L} B^{b_L}) C`. Its
`L` noninitial ranks carry the weights `bᵢ - 1 ≥ -1` and the mark counts `aᵢ`.
At the chart `Q₁(2,s)` an omission of width `j = s - 1` is a prefix and a suffix
of total width `j`; its complement is the window between two actual C marks.

The selection theorem below quantifies over every rank list. If the two end
omissions of width `j` have least net at most three, then either some width-`j`
omission has net at most one, or an end omission of net `e ∈ {2, 3}` is followed
by a return gap of `s + e - 2` ranks with net at most `2 - e`. The proof is one
rotation argument on residues modulo the gap length; it does not split on the
centre length and uses no mark tie-break. A decide-checked list with least end
net four has no exit of either kind, so the bound three is sharp for these moves.

The literal half writes both exits as cuts at actual C marks of the long image.
The selected target has strictly overlapping tiles for the companion lengths, so
the whole literal path is strict.
-/
namespace Psc.BHNineDeficitSelection

open Matrix Psc.Incidence Psc.GeometricF
open Psc.BHCompanionNetThree (qRank)
open Psc.BHCompanionPeriodicExit (companionLength exists_companion_lengths_of_incidence)

/-! ## The rotation lemma -/

/-- A walk cannot have `K`-windows that never increase from every start `x ≤ M`,
`G`-windows that gain at least `d ≥ 0` throughout `[0, L]` with `K + M ≤ L`,
a value at most `c` at `K ≥ 1`, values above `c` at every residue in `(M, G)`,
and `S 0 + d > c`.

Lowness (`S ≤ c`) at `K` passes to `K mod G` by the `G`-windows. A low residue
lies in `[0, M]`, so it passes to `(r + K) mod G` by both window families. The
residues `(i + 1) K mod G` therefore stay low. At `i = G - 1` the residue is `0`,
reached from `K + r ≥ G` through at least one `G`-window, so `S 0 ≤ c - d`. -/
theorem no_two_window_walk (S : ℕ → ℤ) (K G L M : ℕ) (c d : ℤ) (hG : 2 ≤ G) (hK : 1 ≤ K)
    (hL : K + M ≤ L) (hd : 0 ≤ d)
    (h0 : c < S 0 + d) (hKc : S K ≤ c)
    (hhigh : ∀ r, M < r → r < G → c < S r)
    (homit : ∀ x, x ≤ M → S (K + x) ≤ S x)
    (hgap : ∀ x, x + G ≤ L → S x + d ≤ S (x + G)) : False := by
  have down : ∀ y, y ≤ L → S y ≤ c → S (y % G) ≤ c ∧ (G ≤ y → S (y % G) ≤ c - d) := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro hy hlow
      by_cases hlt : y < G
      · rw [Nat.mod_eq_of_lt hlt]
        exact ⟨hlow, fun h => absurd h (by omega)⟩
      · have hle : G ≤ y := not_lt.mp hlt
        have hstep := hgap (y - G) (by omega)
        rw [Nat.sub_add_cancel hle] at hstep
        rw [Nat.mod_eq_sub_mod hle]
        obtain ⟨h₁, h₂⟩ := ih (y - G) (by omega) (by omega) (by linarith)
        refine ⟨h₁, fun _ => ?_⟩
        by_cases h' : G ≤ y - G
        · exact h₂ h'
        · rw [Nat.mod_eq_of_lt (by omega)]
          linarith
  have orbit : ∀ i : ℕ, S ((i + 1) * K % G) ≤ c := by
    intro i
    induction i with
    | zero => simpa using (down K (by omega) hKc).1
    | succ i ih =>
      have hr : (i + 1) * K % G < G := Nat.mod_lt _ (by omega)
      have hle : (i + 1) * K % G ≤ M := by
        by_contra h
        linarith [hhigh _ (by omega) hr]
      have h₁ := homit ((i + 1) * K % G) hle
      have h₂ := (down (K + (i + 1) * K % G) (by omega) (by linarith)).1
      rwa [Nat.add_mod_mod, show K + (i + 1) * K = (i + 1 + 1) * K by ring] at h₂
  have ih := orbit (G - 2)
  have hr : (G - 2 + 1) * K % G < G := Nat.mod_lt _ (by omega)
  have hle : (G - 2 + 1) * K % G ≤ M := by
    by_contra h
    linarith [hhigh _ (by omega) hr]
  have h₁ := homit ((G - 2 + 1) * K % G) hle
  obtain ⟨y, hy⟩ : ∃ y, y = K + (G - 2 + 1) * K % G := ⟨_, rfl⟩
  have hperiod : K + (G - 2 + 1) * K = G * K := by
    have hG' : G - 2 + 1 + 1 = G := by omega
    calc K + (G - 2 + 1) * K = (G - 2 + 1 + 1) * K := by ring
      _ = G * K := by rw [hG']
  have hzero : y % G = 0 := by rw [hy, Nat.add_mod_mod, hperiod, Nat.mul_mod_right]
  have hGy : G ≤ y := by
    by_contra h
    rw [Nat.mod_eq_of_lt (by omega)] at hzero
    omega
  have h₂ := (down y (by omega) (by rw [hy]; linarith)).2 hGy
  rw [hzero] at h₂
  linarith

/-! ## Rank lists and their prefix counts -/

/-- A noninitial rank `C A^marks B^bees`; its weight is `bees - 1`. -/
structure Rank where
  marks : ℕ
  bees : ℕ

/-- One indicator per B-free rank. -/
def deficit (k : Rank) : ℕ := if k.bees = 0 then 1 else 0

/-- Prefix sum of a rank statistic over the first `k` ranks. -/
def pre (f : Rank → ℕ) (R : List Rank) (k : ℕ) : ℤ := (((R.take k).map f).sum : ℕ)

/-- Net of the first `k` ranks. -/
def net (R : List Rank) (k : ℕ) : ℤ := pre Rank.bees R k - min k R.length

/-- Net of the window of `k` ranks after the first `v`. -/
def gapNet (R : List Rank) (v k : ℕ) : ℤ := net R (v + k) - net R v

/-- A marks in the window of `k` ranks after the first `v`. -/
def gapMarks (R : List Rank) (v k : ℕ) : ℤ := pre Rank.marks R (v + k) - pre Rank.marks R v

/-- Net of the width-`(s - 1)` omission made of the first `p` ranks and a suffix. -/
def omittedNet (R : List Rank) (s p : ℕ) : ℤ :=
  net R p + net R R.length - net R (R.length - (s - 1) + p)

/-- A marks in the same omission. -/
def omittedMarks (R : List Rank) (s p : ℕ) : ℤ :=
  pre Rank.marks R p + pre Rank.marks R R.length - pre Rank.marks R (R.length - (s - 1) + p)

/-- The standing nine-deficit companion data: two A letters, net two, at most nine
B-free ranks, and at least `s` ranks, so every width-`(s - 1)` omission leaves a gap. -/
structure Standing (R : List Rank) (s : ℕ) : Prop where
  counter : 12 ≤ s
  length : s ≤ R.length
  marks : pre Rank.marks R R.length = 2
  net : net R R.length = 2
  deficits : pre deficit R R.length ≤ 9

lemma pre_succ (f : Rank → ℕ) (R : List Rank) (k : ℕ) :
    pre f R (k + 1) = pre f R k + (((R[k]?).map f).getD 0 : ℕ) := by
  unfold pre
  rw [List.take_add_one, List.map_append, List.sum_append]
  cases R[k]? <;> simp

lemma pre_zero (f : Rank → ℕ) (R : List Rank) : pre f R 0 = 0 := by simp [pre]

lemma pre_mono (f : Rank → ℕ) (R : List Rank) : Monotone (pre f R) :=
  monotone_nat_of_le_succ fun k => by rw [pre_succ]; omega

lemma pre_le_total (f : Rank → ℕ) (R : List Rank) (k : ℕ) :
    pre f R k ≤ pre f R R.length := by
  have h := pre_mono f R (le_max_left k R.length)
  simpa [pre, List.take_of_length_le (le_max_right k R.length)] using h

/-- Weight bounds of one rank step. -/
lemma net_step (R : List Rank) (k : ℕ) :
    net R k - 1 ≤ net R (k + 1) ∧
      net R k + pre deficit R k ≤ net R (k + 1) + pre deficit R (k + 1) := by
  unfold net
  rw [pre_succ, pre_succ]
  by_cases hk : k < R.length
  · rw [List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some, deficit]
    split_ifs <;> omega
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.map_none, Option.getD_none, Nat.cast_zero]
    omega

/-- The net plus the deficit count never decreases. -/
lemma net_add_deficit_mono (R : List Rank) :
    Monotone fun k => net R k + pre deficit R k :=
  monotone_nat_of_le_succ fun k => (net_step R k).2

lemma net_zero (R : List Rank) : net R 0 = 0 := by simp [net, pre_zero]

lemma net_eq (R : List Rank) {k : ℕ} (hk : k ≤ R.length) : net R k = pre Rank.bees R k - k := by
  simp [net, hk]

/-- A window loses at most its deficit count. -/
lemma window_lower (R : List Rank) {a b : ℕ} (hab : a ≤ b) :
    pre deficit R a - pre deficit R b ≤ net R b - net R a := by
  have := net_add_deficit_mono R hab
  simp only at this
  omega

/-- A window of `b - a` ranks loses at most `b - a`. -/
lemma net_lower (R : List Rank) {a b : ℕ} (hab : a ≤ b) : net R a - ((b : ℤ) - a) ≤ net R b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have := (net_step R b).1
    push_cast
    linarith

/-! ## Exits from `Q₁(2,s)` -/

/-- The selected routes. `direct p` omits a width-`(s - 1)` prefix–suffix pair
with prefix `p`. `viaReturn e p v` takes such an omission of net `e ≥ 2` and
then the return gap of `s + e - 2` ranks after the first `v`. -/
inductive Exit where
  | direct (p : ℕ)
  | viaReturn (e p v : ℕ)

namespace Exit

/-- The rank-lowering conditions on the selected windows. -/
def Admissible (R : List Rank) (s : ℕ) : Exit → Prop
  | direct p => p ≤ s - 1 ∧ omittedNet R s p ≤ 1
  | viaReturn e p v =>
      2 ≤ e ∧ p ≤ s - 1 ∧ omittedNet R s p = e ∧ v + (s + e - 2) ≤ R.length ∧
        gapNet R v (s + e - 2) + e ≤ 2

/-- Counter of the exit chart. -/
def counter (R : List Rank) (s : ℕ) : Exit → ℤ
  | direct p => s - 1 + omittedNet R s p
  | viaReturn e p v => ((s + e - 2 : ℕ) : ℤ) - 1 - omittedMarks R s p + gapNet R v (s + e - 2)

/-- Excess coefficient of the exit chart. -/
def excess (R : List Rank) (s : ℕ) : Exit → ℤ
  | direct p => omittedMarks R s p
  | viaReturn e _ v => gapMarks R v (s + e - 2)

/-- The rank `10 t + 5 f + 4 - a`, with `f = 0` on `T₁` and `f = 1` on `Q₁`. -/
def rank (R : List Rank) (s : ℕ) (e : Exit) : ℤ :=
  match e with
  | direct _ => 10 * e.counter R s + 4 - e.excess R s
  | viaReturn _ _ _ => qRank (e.counter R s) (e.excess R s)

end Exit

/-- **Tilted rotation.** Let `p` attain the least net `e ≥ 2` among the
width-`(s - 1)` omissions, and put `K = L - (s - 1)`, `G = s + e - 2`. If
`K (e - 3) < (e - 2) G`, a return gap of `G` ranks with net at most `2 - e`
exists. The rotation lemma runs on `T x = K · S x + (e - 2) x`: the omissions
make the `K`-windows of `T` non-increasing, a gap-free `G`-window would gain
`K (3 - e) + (e - 2) G > 0`, and the `e - 2` ranks after `s - 1` stay high.
For `e ≤ 3` the size condition always holds. -/
theorem exists_return_of_least {R : List Rank} {s : ℕ} (hR : Standing R s) {p e : ℕ}
    (hp : p ≤ s - 1) (hent : omittedNet R s p = e) (he : 2 ≤ e)
    (hleast : ∀ q ≤ s - 1, (e : ℤ) ≤ omittedNet R s q)
    (hsize : ((R.length - (s - 1) : ℕ) : ℤ) * ((e : ℤ) - 3) <
      ((e : ℤ) - 2) * ((s + e - 2 : ℕ) : ℤ)) :
    ∃ v, (Exit.viaReturn e p v).Admissible R s := by
  by_contra hno
  push Not at hno
  have hs := hR.counter
  have hlen := hR.length
  have htot := hR.net
  have hgap : ∀ v, v + (s + e - 2) ≤ R.length → 3 - (e : ℤ) ≤ gapNet R v (s + e - 2) :=
    fun v hv => by
      by_contra h
      exact hno v ⟨he, hp, hent, hv, by omega⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = R.length - (s - 1) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = s + e - 2 := ⟨_, rfl⟩
  rw [← hKdef, ← hGdef] at hsize
  rw [← hGdef] at hgap
  have hfull : K + (s - 1) = R.length := by omega
  have hsuffix := hleast 0 (Nat.zero_le _)
  have hprefix := hleast (s - 1) le_rfl
  simp only [omittedNet, net_zero, zero_add, add_zero, ← hKdef] at hsuffix
  simp only [omittedNet, ← hKdef, hfull] at hprefix
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hK1 : (1 : ℤ) ≤ K := by omega
  have hG0 : (0 : ℤ) ≤ G := by positivity
  have hδ : (0 : ℤ) ≤ (e : ℤ) - 2 := by omega
  have hd : 0 < (K : ℤ) * (3 - e) + ((e : ℤ) - 2) * G := by
    have : (K : ℤ) * (3 - e) = -((K : ℤ) * ((e : ℤ) - 3)) := by ring
    linarith
  refine no_two_window_walk (fun x => (K : ℤ) * net R x + ((e : ℤ) - 2) * x) K G R.length
    (s - 1) 0 ((K : ℤ) * (3 - e) + ((e : ℤ) - 2) * G) (by omega) (by omega) (by omega)
    hd.le ?_ ?_ ?_ ?_ ?_
  · simp [net_zero, hd]
  · -- `S K ≤ 2 - e`, so `T K = K (S K + e - 2) ≤ 0`.
    have h : net R K + ((e : ℤ) - 2) ≤ 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h hK0]
  · -- The `e - 2` ranks after `s - 1` keep `S ≥ 2`.
    intro r hr₁ hr₂
    have hlow := net_lower R (show s - 1 ≤ r by omega)
    have hcast : (r : ℤ) - ((s - 1 : ℕ) : ℤ) ≤ (e : ℤ) - 2 := by omega
    have hr : (2 : ℤ) ≤ net R r := by linarith
    have hr0 : (0 : ℤ) ≤ r := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr hK0, mul_nonneg hδ hr0]
  · intro x hx
    have h := hleast x (by omega)
    simp only [omittedNet, ← hKdef] at h
    have h' : net R (K + x) - net R x + ((e : ℤ) - 2) ≤ 0 := by linarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h' hK0]
  · intro x hx
    have h := hgap x hx
    simp only [gapNet] at h
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hK0]

/-- **Interval selection.** For every rank list in the nine-deficit standing scope
with some width-`(s - 1)` omission of net at most three, an admissible exit exists.
The least omission net `e` is at most three, and either it is at most one (a direct
exit) or `exists_return_of_least` applies with its size condition automatic. -/
theorem exists_admissible_exit {R : List Rank} {s : ℕ} (hR : Standing R s)
    (hlow : ∃ p ≤ s - 1, omittedNet R s p ≤ 3) :
    ∃ e : Exit, e.Admissible R s := by
  have hs := hR.counter
  have hlen := hR.length
  obtain ⟨p, hpmem, hpmin⟩ := Finset.exists_min_image (Finset.range s)
    (fun q => omittedNet R s q) ⟨0, by simp; omega⟩
  have hp : p ≤ s - 1 := by simp at hpmem; omega
  have hleast : ∀ q ≤ s - 1, omittedNet R s p ≤ omittedNet R s q :=
    fun q hq => hpmin q (by simp; omega)
  by_cases h₁ : omittedNet R s p ≤ 1
  · exact ⟨.direct p, hp, h₁⟩
  obtain ⟨q, hq, hq₃⟩ := hlow
  have h₃ := (hleast q hq).trans hq₃
  obtain ⟨e, he⟩ : ∃ e : ℕ, omittedNet R s p = e := ⟨(omittedNet R s p).toNat, by omega⟩
  obtain ⟨v, hv⟩ := exists_return_of_least hR hp he (by omega) (fun q hq => he ▸ hleast q hq)
    (by
      rcases (show e = 2 ∨ e = 3 by omega) with rfl | rfl
      · norm_num
        omega
      · norm_num)
  exact ⟨_, hv⟩

/-- The end-omission cell form: a least end net at most three supplies the entry. -/
theorem low_entry_of_cell {R : List Rank} {s : ℕ}
    (hcell : min (omittedNet R s 0) (omittedNet R s (s - 1)) ≤ 3) :
    ∃ p ≤ s - 1, omittedNet R s p ≤ 3 := by
  rcases min_le_iff.mp hcell with h | h
  · exact ⟨0, Nat.zero_le _, h⟩
  · exact ⟨s - 1, le_rfl, h⟩

/-! ## Rank bounds of the selected exits -/

private lemma marks_bounds {R : List Rank} {s : ℕ} (hR : Standing R s) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ pre Rank.marks R a ∧ pre Rank.marks R a ≤ pre Rank.marks R b ∧
      pre Rank.marks R b ≤ 2 := by
  have h₀ := pre_mono Rank.marks R (Nat.zero_le a)
  rw [pre_zero] at h₀
  exact ⟨h₀, pre_mono Rank.marks R hab, hR.marks ▸ pre_le_total Rank.marks R b⟩

private lemma deficit_bounds {R : List Rank} {s : ℕ} (hR : Standing R s) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ pre deficit R a ∧ pre deficit R a ≤ pre deficit R b ∧ pre deficit R b ≤ 9 := by
  have h₀ := pre_mono deficit R (Nat.zero_le a)
  rw [pre_zero] at h₀
  exact ⟨h₀, pre_mono deficit R hab, (pre_le_total deficit R b).trans hR.deficits⟩

/-- An omission of width `s - 1` omits at most two A letters and has net at least `-9`. -/
private lemma omission_bounds {R : List Rank} {s : ℕ} (hR : Standing R s) {p : ℕ}
    (hp : p ≤ s - 1) :
    0 ≤ omittedMarks R s p ∧ omittedMarks R s p ≤ 2 ∧ -9 ≤ omittedNet R s p := by
  have hlen := hR.length
  simp only [omittedMarks, omittedNet, hR.marks]
  obtain ⟨i, hi⟩ : ∃ i, i = R.length - (s - 1) + p := ⟨_, rfl⟩
  rw [← hi]
  have hm₁ := marks_bounds hR (show p ≤ i by omega)
  have hm₂ := marks_bounds hR (show i ≤ R.length by omega)
  have hd₁ := deficit_bounds hR (show p ≤ i by omega)
  have hd₂ := deficit_bounds hR (show i ≤ R.length by omega)
  have hw₁ := window_lower R (Nat.zero_le p)
  have hw₂ := window_lower R (show i ≤ R.length by omega)
  rw [pre_zero, net_zero] at hw₁
  omega

/-- Every admissible exit lowers the rank, with an excess in `[0, 2]` and a counter in `[0, s]`. -/
theorem Exit.bounds {R : List Rank} {s : ℕ} (hR : Standing R s) {e : Exit}
    (he : e.Admissible R s) :
    0 ≤ e.excess R s ∧ e.excess R s ≤ 2 ∧ 0 ≤ e.counter R s ∧ e.counter R s ≤ s ∧
      e.rank R s < qRank s 0 := by
  have hs := hR.counter
  cases e with
  | direct p =>
    obtain ⟨hp, hnet⟩ := he
    have := omission_bounds hR hp
    simp only [Exit.excess, Exit.counter, Exit.rank, qRank]
    omega
  | viaReturn e p v =>
    obtain ⟨he', hp, -, hv, hw⟩ := he
    have := omission_bounds hR hp
    have hm := marks_bounds hR (show v ≤ v + (s + e - 2) by omega)
    have hd := deficit_bounds hR (show v ≤ v + (s + e - 2) by omega)
    have hwl := window_lower R (show v ≤ v + (s + e - 2) by omega)
    simp only [gapNet] at hw
    simp only [Exit.excess, Exit.counter, Exit.rank, gapMarks, gapNet, qRank]
    omega

/-! ## The literal long image -/

private abbrev Letter := Fin 3

private def vec (x y z : ℤ) : Letter → ℤ := ![x, y, z]

/-- The rank `C A^marks B^bees`, starting at its C mark. -/
def chunk (k : Rank) : List Letter :=
  2 :: (List.replicate k.marks 0 ++ List.replicate k.bees 1)

/-- The long image `B (C A^{a₁} B^{b₁}) ⋯ (C A^{a_L} B^{b_L}) C`. -/
def longImage (R : List Rank) : List Letter := 1 :: ((R.map chunk).flatten ++ [2])

/-- The companion substitution `A ↦ B`, `B ↦ C`, `C ↦ longImage R`. -/
def substitution (R : List Rank) (a : Letter) : List Letter :=
  if a = 0 then [1] else if a = 1 then [2] else longImage R

/-- The prefix of the long image before C mark `k`; mark `0` is the initial C. -/
def markPrefix (R : List Rank) (k : ℕ) : List Letter := 1 :: ((R.take k).map chunk).flatten

private lemma pvec_chunks (l : List Rank) :
    pvec (l.map chunk).flatten =
      vec ((l.map Rank.marks).sum : ℕ) ((l.map Rank.bees).sum : ℕ) l.length := by
  induction l with
  | nil =>
    funext a
    fin_cases a <;> simp [vec]
  | cons x l ih =>
    rw [List.map_cons, List.flatten_cons, pvec_append, ih]
    funext a
    fin_cases a <;> simp [chunk, vec, pvec, List.count_replicate]
    all_goals omega

private lemma pvec_markPrefix (R : List Rank) {k : ℕ} (hk : k ≤ R.length) :
    pvec (markPrefix R k) = vec (pre Rank.marks R k) (1 + pre Rank.bees R k) k := by
  rw [markPrefix, pvec_cons, pvec_chunks, List.length_take, min_eq_left hk]
  funext a
  fin_cases a <;> simp [vec, pvec, pre]

private lemma longImage_split (R : List Rank) (k : ℕ) :
    ∃ Q, longImage R = markPrefix R k ++ 2 :: Q := by
  have hR : R = R.take k ++ R.drop k := (List.take_append_drop k R).symm
  cases hd : R.drop k with
  | nil =>
    refine ⟨[], ?_⟩
    conv_lhs => rw [hR]
    simp [longImage, markPrefix, hd]
  | cons x t =>
    refine ⟨List.replicate x.marks 0 ++ List.replicate x.bees 1 ++
      ((t.map chunk).flatten ++ [2]), ?_⟩
    conv_lhs => rw [hR]
    simp [longImage, markPrefix, hd, chunk]

private lemma incidence_vec {R : List Rank} {s : ℕ} (hR : Standing R s) (x y z : ℤ) :
    incZ (substitution R) *ᵥ vec x y z =
      vec (2 * z) (x + (R.length + 3 : ℤ) * z) (y + (R.length + 1 : ℤ) * z) := by
  have hb : pre Rank.bees R R.length = R.length + 2 := by
    have := hR.net
    simp only [net, min_self] at this
    omega
  have hlong : pvec (substitution R 2) = vec 2 (R.length + 3) (R.length + 1) := by
    have hfull : markPrefix R R.length ++ [2] = longImage R := by
      simp [markPrefix, longImage, List.take_length]
    simp only [substitution, show (2 : Letter) ≠ 0 by decide,
      show (2 : Letter) ≠ 1 by decide, ite_false, ← hfull, pvec_append,
      pvec_markPrefix R le_rfl, hR.marks, hb]
    funext a
    fin_cases a <;> simp [vec, pvec]
    ring
  funext a
  fin_cases a <;>
    simp [incZ, inc, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec,
      show substitution R 0 = [1] by simp [substitution],
      show substitution R 1 = [2] by simp [substitution],
      show ((substitution R 2).count 0 : ℤ) = 2 from congrFun hlong 0,
      show ((substitution R 2).count 1 : ℤ) = R.length + 3 from congrFun hlong 1,
      show ((substitution R 2).count 2 : ℤ) = R.length + 1 from congrFun hlong 2]

private def packet (x y z : ℤ) : OverlapCoordinates Letter := ⟨2, 2, vec x y z⟩

/-- Cutting both long images at actual C marks `i` (top) and `k` (bottom). -/
private lemma literal_cut {R : List Rank} {s : ℕ} (hR : Standing R s) {i k : ℕ}
    (hi : i ≤ R.length) (hk : k ≤ R.length) {x y z x' y' z' : ℤ}
    (hx : x' = 2 * z + pre Rank.marks R k - pre Rank.marks R i)
    (hy : y' = x + (R.length + 3 : ℤ) * z + pre Rank.bees R k - pre Rank.bees R i)
    (hz : z' = y + (R.length + 1 : ℤ) * z + k - i) :
    LiteralOverlapChild (substitution R) (packet x y z) (packet x' y' z') := by
  obtain ⟨P, hP⟩ := longImage_split R i
  obtain ⟨Q, hQ⟩ := longImage_split R k
  refine ⟨markPrefix R i, P, markPrefix R k, Q, by simpa [packet, substitution] using hP,
    by simpa [packet, substitution] using hQ, ?_⟩
  change vec x' y' z' = incZ (substitution R) *ᵥ vec x y z +
    pvec (markPrefix R k) - pvec (markPrefix R i)
  rw [incidence_vec hR, pvec_markPrefix R hk, pvec_markPrefix R hi, hx, hy, hz]
  funext a
  fin_cases a <;> simp [vec]
  ring

/-- `T₁(x,t)`, with C-coordinate `-1`. -/
def tPacket (R : List Rank) (x t : ℤ) : OverlapCoordinates Letter :=
  packet x (R.length + 2 + t) (-1)

/-- `Q₁(x,t)`, with C-coordinate `2`. -/
def qPacket (R : List Rank) (x t : ℤ) : OverlapCoordinates Letter :=
  packet (-x) (-(R.length + 2 + t)) 2

/-- The chart packet reached by an exit. -/
def Exit.target (R : List Rank) (s : ℕ) (e : Exit) : OverlapCoordinates Letter :=
  match e with
  | .direct _ => tPacket R (2 + e.excess R s) (e.counter R s)
  | .viaReturn _ _ _ => qPacket R (2 + e.excess R s) (e.counter R s)

/-- The width-`(s - 1)` omission with prefix `p` cuts the top at mark
`L - (s - 1) + p` and the bottom at mark `p`. -/
private lemma omission_cut {R : List Rank} {s : ℕ} (hR : Standing R s) {p : ℕ}
    (hp : p ≤ s - 1) :
    LiteralOverlapChild (substitution R) (qPacket R 2 s)
      (tPacket R (2 + omittedMarks R s p) (s - 1 + omittedNet R s p)) := by
  have hs := hR.counter
  have hlen := hR.length
  have hm := hR.marks
  have hn := hR.net
  rw [net_eq R le_rfl] at hn
  simp only [qPacket, tPacket, omittedMarks, omittedNet]
  rw [net_eq R (show p ≤ R.length by omega), net_eq R le_rfl,
    net_eq R (show R.length - (s - 1) + p ≤ R.length by omega)]
  apply literal_cut hR (i := R.length - (s - 1) + p) (k := p) (by omega) (by omega) <;> omega

/-- The return gap of `len` ranks after the first `v` cuts the top at mark
`v + len` and the bottom at mark `v`, from the `T₁` counter `len + 1`. -/
private lemma gap_cut {R : List Rank} {s : ℕ} (hR : Standing R s) {v len : ℕ} {a : ℤ}
    (hv : v + len ≤ R.length) :
    LiteralOverlapChild (substitution R) (tPacket R (2 + a) (len + 1))
      (qPacket R (2 + gapMarks R v len) (len - 1 - a + gapNet R v len)) := by
  simp only [qPacket, tPacket, gapMarks, gapNet]
  rw [net_eq R hv, net_eq R (show v ≤ R.length by omega)]
  apply literal_cut hR (i := v + len) (k := v) hv (by omega) <;> push_cast <;> omega

/-- Each admissible exit is a literal path of one or two actual C-mark cuts. -/
theorem Exit.literal_path {R : List Rank} {s : ℕ} (hR : Standing R s) {e : Exit}
    (he : e.Admissible R s) :
    Relation.ReflTransGen (LiteralOverlapChild (substitution R)) (qPacket R 2 s)
      (e.target R s) := by
  cases e with
  | direct p => exact .single (omission_cut hR he.1)
  | viaReturn e p v =>
    obtain ⟨he', hp, hent, hv, -⟩ := he
    have hs := hR.counter
    have h₁ := omission_cut hR hp
    rw [hent, show (s : ℤ) - 1 + (e : ℤ) = ((s + e - 2 : ℕ) : ℤ) + 1 by omega] at h₁
    exact (Relation.ReflTransGen.single h₁).tail (gap_cut hR hv)

/-! ## Companion lengths and strict targets -/

/-- The companion cubic of trace `L + 1` supplies `β > L + 2` and length data. -/
theorem exists_lengths {R : List Rank} {s : ℕ} (hR : Standing R s) :
    ∃ β : ℝ, (R.length + 2 : ℝ) < β ∧
      β ^ 3 = (R.length + 1) * β ^ 2 + (R.length + 3) * β + 2 ∧
      LengthData (substitution R) (companionLength β) β := by
  obtain ⟨β, hβ, hcubic, hL⟩ := exists_companion_lengths_of_incidence (R.length + 1)
    fun x y z => by simpa [vec, add_assoc] using incidence_vec hR x y z
  push_cast at hβ hcubic
  exact ⟨β, by linarith, by linear_combination hcubic, hL⟩

private lemma length_packet (β : ℝ) (x y z : ℤ) :
    companionLength β (vec x y z) = x + β * y + β ^ 2 * z := by
  simp [companionLength, vec]

private lemma length_C (β : ℝ) : companionLength β (pvec [(2 : Letter)]) = β ^ 2 := by
  simp [companionLength, pvec]

/-- `T₁(x,t)` is strict for `2 ≤ x ≤ 4` and `0 ≤ t ≤ L + 1`. -/
private lemma tPacket_interior {R : List Rank} {β : ℝ} (hβ : (R.length + 2 : ℝ) < β)
    (h13 : (13 : ℝ) ≤ R.length + 2) {x t : ℤ} (hx : 2 ≤ x ∧ x ≤ 4)
    (ht : 0 ≤ t ∧ t ≤ R.length + 1) :
    (tPacket R x t).Interior (companionLength β) := by
  have hx' : (2 : ℝ) ≤ x ∧ (x : ℝ) ≤ 4 := ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
  have ht' : (0 : ℝ) ≤ t ∧ (t : ℝ) ≤ R.length + 1 :=
    ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  have hb : (0 : ℝ) < β := by linarith
  simp only [OverlapCoordinates.Interior, tPacket, packet, length_packet, length_C]
  push_cast
  constructor
  · nlinarith [mul_nonneg hb.le ht'.1]
  · nlinarith [mul_nonneg hb.le (sub_nonneg.mpr ht'.2), mul_pos hb (sub_pos.mpr hβ)]

/-- `Q₁(x,t)` is strict for `2 ≤ x ≤ 4` and `0 ≤ t ≤ L + 1`. -/
private lemma qPacket_interior {R : List Rank} {β : ℝ} (hβ : (R.length + 2 : ℝ) < β)
    (h13 : (13 : ℝ) ≤ R.length + 2)
    (hcubic : β ^ 3 = (R.length + 1) * β ^ 2 + (R.length + 3) * β + 2) {x t : ℤ}
    (hx : 2 ≤ x ∧ x ≤ 4) (ht : 0 ≤ t ∧ t ≤ R.length + 1) :
    (qPacket R x t).Interior (companionLength β) := by
  have hx' : (2 : ℝ) ≤ x ∧ (x : ℝ) ≤ 4 := ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
  have ht' : (0 : ℝ) ≤ t ∧ (t : ℝ) ≤ R.length + 1 :=
    ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  have hb : (0 : ℝ) < β := by linarith
  -- `γ = β² - (L + 2)β - 1` satisfies `γ (β + 1) = 1`, hence `γ < 1`.
  have hγ : (β ^ 2 - (R.length + 2) * β - 1) * (β + 1) = 1 := by
    linear_combination hcubic
  have hγ₁ : β ^ 2 < (R.length + 2) * β + 2 := by nlinarith
  simp only [OverlapCoordinates.Interior, qPacket, packet, length_packet, length_C]
  push_cast
  constructor
  · nlinarith [mul_nonneg hb.le (sub_nonneg.mpr ht'.2), mul_pos hb (sub_pos.mpr hβ)]
  · nlinarith [mul_nonneg hb.le ht'.1]

/-- Every admissible exit lowers the rank and is a strict literal path from
`Q₁(2,s)` for the companion lengths. -/
theorem Exit.strict_rank_lowering {R : List Rank} {s : ℕ} (hR : Standing R s) {e : Exit}
    (he : e.Admissible R s) :
    0 ≤ e.counter R s ∧ e.rank R s < qRank s 0 ∧
      ∃ β : ℝ, 1 < β ∧ LengthData (substitution R) (companionLength β) β ∧
        ∃ (hu : (qPacket R 2 s).Interior (companionLength β))
          (hv : (e.target R s).Interior (companionLength β)),
          OverlapReach (substitution R) (companionLength β) ⟨qPacket R 2 s, hu⟩
            ⟨e.target R s, hv⟩ := by
  obtain ⟨hx₀, hx₂, ht₀, hts, hrank⟩ := e.bounds hR he
  obtain ⟨β, hβ, hcubic, hL⟩ := exists_lengths hR
  have hs := hR.counter
  have hlen := hR.length
  have h13 : (13 : ℝ) ≤ R.length + 2 := by
    have : (13 : ℕ) ≤ R.length + 2 := by omega
    exact_mod_cast this
  have hx : 2 ≤ 2 + e.excess R s ∧ 2 + e.excess R s ≤ 4 := by omega
  have ht : 0 ≤ e.counter R s ∧ e.counter R s ≤ R.length + 1 := by omega
  have hv : (e.target R s).Interior (companionLength β) := by
    cases e with
    | direct p => exact tPacket_interior hβ h13 hx ht
    | viaReturn _ _ _ => exact qPacket_interior hβ h13 hcubic hx ht
  obtain ⟨hu, hreach⟩ := overlap_reach_of_literal_path hL (e.literal_path hR he) hv
  exact ⟨ht₀, hrank, β, by linarith, hL, hu, hv, hreach⟩

/-- **Uniform nine-deficit exit.** For every rank list in the standing scope with
some width-`(s - 1)` omission of net at most three, some admissible exit lowers the
rank, and its literal C-mark path from `Q₁(2,s)` is strict throughout. -/
theorem exists_strict_rank_lowering_exit {R : List Rank} {s : ℕ} (hR : Standing R s)
    (hlow : ∃ p ≤ s - 1, omittedNet R s p ≤ 3) :
    ∃ e : Exit, e.Admissible R s ∧ 0 ≤ e.counter R s ∧ e.rank R s < qRank s 0 ∧
      ∃ β : ℝ, 1 < β ∧ LengthData (substitution R) (companionLength β) β ∧
        ∃ (hu : (qPacket R 2 s).Interior (companionLength β))
          (hv : (e.target R s).Interior (companionLength β)),
          OverlapReach (substitution R) (companionLength β) ⟨qPacket R 2 s, hu⟩
            ⟨e.target R s, hv⟩ := by
  obtain ⟨e, he⟩ := exists_admissible_exit hR hlow
  exact ⟨e, he, e.strict_rank_lowering hR he⟩

/-! ## Calibration: a cell without direct exits -/

/-- Weights `(0,0,1,3,2,0,-1,-1,-1,0,0,-1,-1,0,-1,-1,-1,0,0,0,1,4,0,0,0,-1,0,0)`, with both
A letters in rank 25. Here `s = 12` and the centre length is `8`. -/
def calibration : List Rank :=
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 5⟩,
    ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩]

theorem calibration_standing : Standing calibration 12 :=
  ⟨by norm_num, by decide, by decide, by decide, by decide⟩

theorem calibration_cell :
    min (omittedNet calibration 12 0) (omittedNet calibration 12 (12 - 1)) = 3 := by decide

/-- No width-11 omission has net at most one, so the selection must return through a gap. -/
theorem calibration_no_direct (p : ℕ) : ¬ (Exit.direct p).Admissible calibration 12 := by
  rintro ⟨hp, h⟩
  interval_cases p <;> revert h <;> decide

/-- The prefix end omission has net three and the gap after rank three has net `-2`. -/
theorem calibration_return : (Exit.viaReturn 3 11 3).Admissible calibration 12 :=
  ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩

/-! ## The residual class: every omission has net at least four -/

/-- Weights `(0,2,0,0,3,0,0,0,-1,0,0,-1,0,-1,-1,-1,-1,-1,-1,-1,0,2,1,1,1,0,1,0,0,0)`,
with A letters in ranks 15 and 29. Here `s = 12` and the centre length is `10`. -/
def residual : List Rank :=
  [⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩,
    ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩,
    ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩]

theorem residual_standing : Standing residual 12 :=
  ⟨by norm_num, by decide, by decide, by decide, by decide⟩

/-- Every width-11 omission has net at least four, so the hypothesis of
`exists_admissible_exit` fails and no exit has entry net at most three. -/
theorem residual_no_low_entry : ∀ p ≤ 12 - 1, 4 ≤ omittedNet residual 12 p := by
  intro p hp
  interval_cases p <;> decide

/-- The residual list still exits: the suffix end omission has net five, and the gap
of `15` ranks after rank two has net `-3`. -/
theorem residual_return : (Exit.viaReturn 5 0 2).Admissible residual 12 :=
  ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩

/-- The residual list is also inside the tilted range: the least net is four at
`p = 9`, and `K (e - 3) = 19 < 28 = (e - 2) G`. -/
theorem residual_return_of_least : ∃ v, (Exit.viaReturn 4 9 v).Admissible residual 12 :=
  exists_return_of_least residual_standing (by norm_num) (by decide) (by norm_num)
    (fun q hq => by exact_mod_cast residual_no_low_entry q hq) (by decide)

end Psc.BHNineDeficitSelection
