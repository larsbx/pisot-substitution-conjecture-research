import BestPeresTransfer
import PscVerif.OccurrenceMass
import PscVerif.PhysicalMass
import PscVerif.OccurrenceMassStrict
import PscVerif.OccurrencePhysicalBudget
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

/-!
# Reverse quantitative bridge, first source-bound layer

The common-sublist result uses strictly ordered tags. The finite mass theorem
uses the native row-parent convention. It is a conditional certificate
consumer, not an assertion of all-seed productivity or a realized carrier.
-/
namespace Psc.BestPeresReverse

open Psc.Binomial Psc.OccurrenceNewborn Psc.OccurrenceTransport
open PscVerif.PhysicalMass
open scoped BigOperators

section Tags

variable {α : Type*}

/-- The same bounded maximum over common sublists as the external LCS source. -/
noncomputable def lcs (u v : List α) : ℕ := by
  classical
  exact (Finset.range (u.length + 1)).sup fun n =>
    if ∃ t : List α, t.length = n ∧ t.Sublist u ∧ t.Sublist v then n else 0

noncomputable def common (u v : List α) : List α := by
  classical
  exact u.filter fun a => decide (a ∈ v)

/-- If starts strictly order both lists, all common tags appear in the
same order. In particular no repeated-label deletion metric is used. -/
theorem common_eq_swap (key : α → ℝ) (u v : List α)
    (hu : u.Pairwise (fun a b => key a < key b))
    (hv : v.Pairwise (fun a b => key a < key b)) :
    common u v = common v u := by
  classical
  let _ : Std.Irrefl (fun a b : α => key a < key b) := ⟨fun a => lt_irrefl _⟩
  let _ : Std.Antisymm (fun a b : α => key a < key b) :=
    ⟨fun a b hab hba => False.elim (lt_asymm hab hba)⟩
  have h1 : (common u v).Pairwise (fun a b => key a < key b) :=
    hu.sublist List.filter_sublist
  have h2 : (common v u).Pairwise (fun a b => key a < key b) :=
    hv.sublist List.filter_sublist
  apply h1.eq_of_mem_iff h2
  intro a
  simp [common, and_comm]

/-- The filtered common list is an optimal common sublist, not just a
lower bound on the external metric. -/
theorem lcs_eq_common_length (key : α → ℝ) (u v : List α)
    (hu : u.Pairwise (fun a b => key a < key b))
    (hv : v.Pairwise (fun a b => key a < key b)) :
    lcs u v = (common u v).length := by
  classical
  let _ : Std.Irrefl (fun a b : α => key a < key b) := ⟨fun a => lt_irrefl _⟩
  have hc : (common u v).Sublist u := List.filter_sublist
  have hcv : (common u v).Sublist v := by
    rw [common_eq_swap key u v hu hv]
    exact List.filter_sublist
  have hlen : (common u v).length ∈ Finset.range (u.length + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc.length_le)
  unfold lcs
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    split_ifs with h
    · obtain ⟨t, rfl, htu, htv⟩ := h
      have htnd := htu.nodup hu.nodup
      have hcnd := hc.nodup hu.nodup
      have hsub : t.toFinset ⊆ (common u v).toFinset := by
        intro a ha
        have ha' : a ∈ t := List.mem_toFinset.mp ha
        exact List.mem_toFinset.mpr (by simp [common, htu.subset ha', htv.subset ha'])
      simpa only [List.toFinset_card_of_nodup htnd, List.toFinset_card_of_nodup hcnd]
        using Finset.card_le_card hsub
    · exact Nat.zero_le _
  · have h := Finset.le_sup (f := fun n =>
      if ∃ t : List α, t.length = n ∧ t.Sublist u ∧ t.Sublist v then n else 0) hlen
    have hex : ∃ t : List α,
        t.length = (common u v).length ∧ t.Sublist u ∧ t.Sublist v :=
      ⟨common u v, rfl, hc, hcv⟩
    simpa [hex] using h

/-- Count complementary top occurrences (positions, not deduplicated
letters). The definition uses the original finite index of the list. -/
noncomputable def unmatchedIndices (u v : List α) : Finset (Fin u.length) := by
  classical
  exact Finset.univ.filter fun i => u[i.val] ∉ v

theorem mem_unmatchedIndices (u v : List α) (i : Fin u.length) :
    i ∈ unmatchedIndices u v ↔ u[i.val] ∉ v := by
  classical
  simp [unmatchedIndices]

/-- The length of the filtered common tags plus the indexed unmatched
count equals the original top length. -/
theorem common_length_add_unmatched (u v : List α) :
    (common u v).length + (unmatchedIndices u v).card = u.length := by
  classical
  have hm : ((List.finRange u.length).map (fun i => u[i.val])) = u := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  let f : Fin u.length → Bool := fun i => decide (u[i.val] ∈ v)
  have hmap : common u v = ((List.finRange u.length).filter f).map
      (fun i => u[i.val]) := by
    calc
      common u v = ((List.finRange u.length).map (fun i => u[i.val])).filter
          (fun a => decide (a ∈ v)) :=
        congrArg (fun w : List α => w.filter (fun a => decide (a ∈ v))) hm.symm
      _ = _ := List.filter_map
  rw [hmap, List.length_map]
  have hnd : ((List.finRange u.length).filter f).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange _)
  have hfin : ((List.finRange u.length).filter f).toFinset =
      Finset.univ.filter (fun i : Fin u.length => u[i.val] ∈ v) := by
    ext i
    simp [f]
  rw [← List.toFinset_card_of_nodup hnd, hfin]
  unfold unmatchedIndices
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin u.length)))
      (fun i => u[i.val] ∈ v)

/-- Exact source metric identity for two equal-size ordered tagged tracks. -/
theorem tagged_edit_eq_unmatched (key : α → ℝ) (u v : List α)
    (hu : u.Pairwise (fun a b => key a < key b))
    (hv : v.Pairwise (fun a b => key a < key b)) (hlen : u.length = v.length) :
    (((u.length : ℝ) + v.length) / 2 - lcs u v) =
      ((unmatchedIndices u v).card : ℝ) := by
  rw [lcs_eq_common_length key u v hu hv, ← hlen]
  have h := common_length_add_unmatched u v
  have hr : ((common u v).length : ℝ) + ((unmatchedIndices u v).card : ℝ) =
      (u.length : ℝ) := by exact_mod_cast h
  linarith

end Tags

section ActualTags

/-- The next literal prefix adds precisely the tile at that index. -/
theorem prefix_step (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (w : Word)
    (n : ℕ) (hn : n < w.length) :
    physicalLength ℓ (w.take n) < physicalLength ℓ (w.take (n+1)) := by
  rw [List.take_succ_eq_append_getElem hn, physicalLength_append, physicalLength_singleton]
  linarith [hp w[n]]

theorem prefix_strict (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (w : Word)
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    physicalLength ℓ (w.take i) < physicalLength ℓ (w.take j) := by
  have h : ∀ k, i+1 ≤ k → k ≤ w.length →
      physicalLength ℓ (w.take i) < physicalLength ℓ (w.take k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hbound
      exact prefix_step ℓ hp w i (by omega)
    | succ k hle ih =>
      intro hbound
      exact (ih (by omega)).trans (prefix_step ℓ hp w k (by omega))
  exact h j (by omega) hj

/-- Literal native indexed tag list, in increasing proper-prefix position. -/
def nativeTags (ℓ : Fin 3 → ℝ) (w : Word) : List (Fin 3 × ℝ) :=
  List.ofFn (fun i : Fin w.length => (w[i.val], physicalLength ℓ (w.take i.val)))

theorem nativeTags_ordered (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a) (w : Word) :
    (nativeTags ℓ w).Pairwise (fun a b => a.2 < b.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [nativeTags, List.length_ofFn] at hi hj
  simp only [nativeTags, List.getElem_ofFn]
  exact prefix_strict ℓ hp w hij hj.le

theorem actual_tagged_edit (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a)
    (u v : Word) (hlen : u.length = v.length) :
    (((u.length : ℝ) + v.length) / 2 - lcs (nativeTags ℓ u) (nativeTags ℓ v)) =
      ((unmatchedIndices (nativeTags ℓ u) (nativeTags ℓ v)).card : ℝ) := by
  have h := tagged_edit_eq_unmatched Prod.snd (nativeTags ℓ u) (nativeTags ℓ v)
    (nativeTags_ordered ℓ hp u) (nativeTags_ordered ℓ hp v) (by simp [nativeTags, hlen])
  simpa only [nativeTags, List.length_ofFn] using h

/-- Same top-index predicate as the separate forward adapter. -/
noncomputable def nativeUnmatched (ℓ : Fin 3 → ℝ) (u v : Word) : Finset (Fin u.length) := by
  classical
  exact Finset.univ.filter fun i => ¬ ∃ j : Fin v.length,
    (u[i.val], physicalLength ℓ (u.take i.val)) =
      (v[j.val], physicalLength ℓ (v.take j.val))

theorem mem_nativeUnmatched (ℓ : Fin 3 → ℝ) (u v : Word) (i : Fin u.length) :
    i ∈ nativeUnmatched ℓ u v ↔ ¬ ∃ j : Fin v.length,
      (u[i.val], physicalLength ℓ (u.take i.val)) =
        (v[j.val], physicalLength ℓ (v.take j.val)) := by
  classical
  simp only [nativeUnmatched, Finset.mem_filter, Finset.mem_univ, true_and]

theorem native_unmatched_card (ℓ : Fin 3 → ℝ) (u v : Word) :
    (unmatchedIndices (nativeTags ℓ u) (nativeTags ℓ v)).card =
      (nativeUnmatched ℓ u v).card := by
  classical
  let toWord (i : Fin (nativeTags ℓ u).length) : Fin u.length :=
    ⟨i.val, by simpa only [nativeTags, List.length_ofFn] using i.isLt⟩
  let toTags (i : Fin u.length) : Fin (nativeTags ℓ u).length :=
    ⟨i.val, by simpa only [nativeTags, List.length_ofFn] using i.isLt⟩
  have hget (i : Fin (nativeTags ℓ u).length) :
      (nativeTags ℓ u)[i.val] =
        (u[(toWord i).val], physicalLength ℓ (u.take (toWord i).val)) := by
    simp only [nativeTags, List.getElem_ofFn, toWord]
  refine Finset.card_bij' (fun i _ => toWord i) (fun i _ => toTags i) ?_ ?_ ?_ ?_
  · intro i hi
    apply (mem_nativeUnmatched ℓ u v (toWord i)).mpr
    intro hex
    obtain ⟨j, hj⟩ := hex
    apply (mem_unmatchedIndices _ _ i).mp hi
    apply List.mem_ofFn.mpr
    exact ⟨j, hj.symm.trans (hget i).symm⟩
  · intro i hi
    apply (mem_unmatchedIndices _ _ (toTags i)).mpr
    intro hmem
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    apply (mem_nativeUnmatched ℓ u v i).mp hi
    refine ⟨j, ?_⟩
    rw [hget] at hj
    exact hj.symm
  · intros
    apply Fin.ext
    rfl
  · intros
    apply Fin.ext
    rfl

theorem native_edit_eq_unmatched (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a)
    (u v : Word) (hlen : u.length = v.length) :
    (((u.length : ℝ) + v.length) / 2 - lcs (nativeTags ℓ u) (nativeTags ℓ v)) =
      ((nativeUnmatched ℓ u v).card : ℝ) := by
  rw [actual_tagged_edit ℓ hp u v hlen, native_unmatched_card]

end ActualTags

section Mass

variable {S : Type*} [Fintype S]

/-- Normalized finite row evolution, preserving multiplicity in the row. -/
def evolve (A : S → S → ℝ) (h : S → ℝ) : ℕ → S → ℝ
  | 0 => h
  | n + 1 => action A (evolve A h n)

theorem action_mono (A : S → S → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    {f g : S → ℝ} (h : ∀ i, f i ≤ g i) (i : S) :
    action A f i ≤ action A g i := by
  unfold action
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hn i j))

theorem action_scale (A : S → S → ℝ) (r : ℝ) (f : S → ℝ) (i : S) :
    action A (fun j => r * f j) i = r * action A f i := by
  unfold action
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem evolve_succ (A : S → S → ℝ) (h : S → ℝ) (n : ℕ) :
    evolve A h (n + 1) = action A (evolve A h n) := rfl

/-- A complete strict-mass budget gives decreasing normalized mass. -/
theorem evolve_step_le (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, action A h i ≤ h i) :
    ∀ n i, evolve A h (n + 1) i ≤ evolve A h n i := by
  intro n
  induction n with
  | zero => exact hb
  | succ n ih => exact fun i => action_mono A hn ih i

theorem evolve_antitone (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, action A h i ≤ h i) (i : S) :
    Antitone (fun n => evolve A h n i) :=
  antitone_nat_of_succ_le (fun n => evolve_step_le A h hn hb n i)

theorem evolve_nonneg (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hh : ∀ i, 0 ≤ h i) :
    ∀ n i, 0 ≤ evolve A h n i := by
  intro n
  induction n with
  | zero => exact hh
  | succ n ih =>
    intro i
    change 0 ≤ ∑ j, A i j * evolve A h n j
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hn i j) (ih j))

/-- A strictly losing descendant propagates its strict inequality back
along a positive edge. The full row budget, not only graph reachability,
is essential. -/
theorem loss_propagates (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, action A h i ≤ h i)
    {i j : S} (hedge : 0 < A i j) {n : ℕ} (hloss : evolve A h n j < h j) :
    evolve A h (n + 1) i < h i := by
  have hall : ∀ k, evolve A h n k ≤ h k := fun k =>
    evolve_antitone A h hn hb k (Nat.zero_le n)
  have hlt : action A (evolve A h n) i < action A h i := by
    unfold action
    exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hall k) (hn i k))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hloss hedge⟩
  exact hlt.trans_le (hb i)

/-- Reach a row with genuine positive loss: a strict mass deficit
occurs at some finite depth from the root. -/
theorem reachable_loss (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, action A h i ≤ h i)
    {i j : S} (path : Relation.ReflTransGen (fun a b => 0 < A a b) i j)
    (hloss : action A h j < h j) : ∃ n, evolve A h n i < h i := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, hloss⟩
  | head edge _ ih =>
    obtain ⟨n, hn'⟩ := ih
    exact ⟨n + 1, loss_propagates A h hn hb edge hn'⟩

/-- For the finite strict matrix, a loss-reachable row budget provides
one common block length at which all rows lose mass. -/
theorem uniform_loss_depth (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, action A h i ≤ h i)
    (reach : ∀ i, ∃ j, Relation.ReflTransGen (fun a b => 0 < A a b) i j ∧
      action A h j < h j) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, evolve A h D i < h i := by
  classical
  have hit : ∀ i, ∃ n, evolve A h n i < h i := by
    intro i
    obtain ⟨j, hj, hl⟩ := reach i
    exact reachable_loss A h hn hb hj hl
  choose d hd using hit
  let D := Finset.univ.sup d + 1
  refine ⟨D, by dsimp [D]; omega, fun i => ?_⟩
  have hi : d i ≤ D := (Finset.le_sup (f := d) (Finset.mem_univ i)).trans
    (Nat.le_succ _)
  exact (evolve_antitone A h hn hb i hi).trans_lt (hd i)

/-- A certificate with a fixed rational/algebraic contraction q can be
checked by one finite block inequality and reused at every depth. -/
theorem block_shift (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (q : ℝ) (D : ℕ)
    (hblock : ∀ i, evolve A h D i ≤ q * h i) :
    ∀ n i, evolve A h (D + n) i ≤ q * evolve A h n i := by
  intro n
  induction n with
  | zero => simpa only [Nat.add_zero, evolve] using hblock
  | succ n ih =>
    intro i
    change action A (evolve A h (D + n)) i ≤ q * action A (evolve A h n) i
    rw [← action_scale A q (evolve A h n) i]
    exact action_mono A hn ih i

/-- Explicit block rate, with no eigenvalue approximation. -/
theorem block_decay (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i, action A h i ≤ h i)
    (q : ℝ) (hq : 0 ≤ q) (D : ℕ)
    (hblock : ∀ i, evolve A h D i ≤ q * h i) (k : ℕ) (i : S) :
    evolve A h k i ≤ q ^ (k / D) * h i := by
  have hk : ∀ m : ℕ, evolve A h (D * m) i ≤ q ^ m * h i := by
    intro m
    induction m with
    | zero => simp [evolve]
    | succ m ih =>
      have ht := block_shift A h hn q D hblock (D*m) i
      rw [show D + D*m = D*(m+1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]] at ht
      calc
        _ ≤ q * evolve A h (D*m) i := ht
        _ ≤ q * (q^m * h i) := mul_le_mul_of_nonneg_left ih hq
        _ = _ := by rw [pow_succ]; ring
  exact (evolve_antitone A h hn hb i (Nat.mul_div_le k D)).trans (hk (k / D))

/-- A finite nonempty strict carrier with every row loss-reachable
admits an explicit common block and a rational contraction bound.
The rational bound is a certificate parameter, not a floating estimate. -/
theorem rational_block_certificate [Nonempty S] (A : S → S → ℝ) (h : S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 < h i)
    (hb : ∀ i, action A h i ≤ h i)
    (reach : ∀ i, ∃ j, Relation.ReflTransGen (fun a b => 0 < A a b) i j ∧
      action A h j < h j) :
    ∃ (D : ℕ) (q : ℚ), 0 < D ∧ 0 < q ∧ q < 1 ∧
      ∀ k i, evolve A h k i ≤ (q : ℝ) ^ (k / D) * h i := by
  classical
  obtain ⟨D, hd, hstrict⟩ := uniform_loss_depth A h hn hb reach
  let r := Finset.univ.sup' Finset.univ_nonempty (fun i => evolve A h D i / h i)
  have hr : r < 1 := by
    dsimp [r]
    rw [Finset.sup'_lt_iff]
    intro i _
    exact (div_lt_iff₀ (hp i)).mpr (by simpa using hstrict i)
  have hr0 : 0 ≤ r := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact (div_nonneg (evolve_nonneg A h hn (fun i => (hp i).le) D i)
      (hp i).le).trans (Finset.le_sup' (fun j : S => evolve A h D j / h j) (Finset.mem_univ i))
  obtain ⟨q, hqr, hq1⟩ := exists_rat_btwn hr
  have hq0 : (0 : ℝ) < q := hr0.trans_lt hqr
  refine ⟨D, q, hd, by exact_mod_cast hq0, by exact_mod_cast hq1, ?_⟩
  apply block_decay A h hn hb (q : ℝ) hq0.le D
  intro i
  have hi : evolve A h D i / h i ≤ r :=
    Finset.le_sup' (fun j : S => evolve A h D j / h j) (Finset.mem_univ i)
  exact (div_le_iff₀ (hp i)).mp (hi.trans hqr.le)

end Mass

section Literal

open Psc.OccurrenceMass
open Psc.OccurrenceMassStrict (forwardCounts)
open Psc.OccurrencePhysicalBudget (inverseCounts transpose_budget deficit_pos_iff)

abbrev PacketState (S : Finset Packet) := {p : Packet // p ∈ S}

noncomputable def normalizedCounts (s : Fin 3 → Word) (S : Finset Packet) (β : ℝ)
    (p q : PacketState S) : ℝ := forwardCounts s S p q / β

theorem normalized_action (s : Fin 3 → Word) (S : Finset Packet) (β : ℝ)
    (m : PacketState S → ℝ) (p : PacketState S) :
    action (normalizedCounts s S β) m p = action (forwardCounts s S) m p / β := by
  unfold action normalizedCounts
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A complete strict carrier omits precisely diagonal positive children,
not a missing positive strict occurrence. -/
theorem omitted_positive_iff_diagonal (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ)
    (S : Finset Packet) (hstrict : ∀ p ∈ S, ¬p.Diagonal)
    (hclosed : ∀ p ∈ S, ∀ (i : Fin (s p.top).length) (j : Fin (s p.bottom).length),
      0 < packetMass ℓ (digitPacket s p i j) →
      ¬(digitPacket s p i j).Diagonal → digitPacket s p i j ∈ S)
    (p : PacketState S) (i : Fin (s p.val.top).length) (j : Fin (s p.val.bottom).length)
    (hpositive : 0 < packetMass ℓ (digitPacket s p.val i j)) :
    digitPacket s p.val i j ∉ S ↔ (digitPacket s p.val i j).Diagonal := by
  constructor
  · intro hout
    by_contra hn
    exact hout (hclosed p.val p.property i j hpositive hn)
  · intro hd hin
    exact hstrict _ hin hd

/-- The certificate consumer uses the existing literal multiplicity
matrix on an explicit strict packet support. A row escape is a positive
actual diagonal digit pair, not an abstract edge or boundary contact.
Global seed completeness is a separate whole-word obligation. -/
theorem literal_strict_block_certificate (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (S : Finset Packet) [Nonempty (PacketState S)]
    (hℓ : ∀ a, 0 ≤ ℓ a) (hβ : 0 < β)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hstrict : ∀ p ∈ S, ¬p.Diagonal)
    (hmass : ∀ p : PacketState S, 0 < packetMass ℓ p.val)
    (reach : ∀ p : PacketState S, ∃ q : PacketState S,
      Relation.ReflTransGen (fun a b => 0 < normalizedCounts s S β a b) p q ∧
        ∃ i : Fin (s q.val.top).length, ∃ j : Fin (s q.val.bottom).length,
          (digitPacket s q.val i j).Diagonal ∧
          0 < packetMass ℓ (digitPacket s q.val i j)) :
    ∃ (D : ℕ) (q : ℚ), 0 < D ∧ 0 < q ∧ q < 1 ∧
      ∀ k (p : PacketState S),
        evolve (normalizedCounts s S β) (fun r => packetMass ℓ r.val) k p ≤
          (q : ℝ) ^ (k / D) * packetMass ℓ p.val := by
  apply rational_block_certificate (normalizedCounts s S β)
    (fun p => packetMass ℓ p.val)
  · intro i j
    exact div_nonneg (Psc.OccurrenceMassStrict.forwardCounts_nonneg s S i j) hβ.le
  · exact hmass
  · intro p
    rw [normalized_action]
    have hb := transpose_budget s S ℓ β hℓ hβ.le hscale p
    change action (forwardCounts s S) (fun q => packetMass ℓ q.val) p ≤
      β * packetMass ℓ p.val at hb
    exact (div_le_iff₀ hβ).mpr (by simpa only [mul_comm] using hb)
  · intro p
    obtain ⟨q, path, i, j, hd, hp⟩ := reach p
    refine ⟨q, path, ?_⟩
    have hout : digitPacket s q.val i j ∉ S := fun hin => hstrict _ hin hd
    have hloss := (deficit_pos_iff s S ℓ β hℓ hβ.le hscale q).mpr
      ⟨(i,j), hout, hp⟩
    change 0 < β * packetMass ℓ q.val -
      action (forwardCounts s S) (fun r => packetMass ℓ r.val) q at hloss
    rw [normalized_action]
    exact (div_lt_iff₀ hβ).mpr (by linarith)

end Literal

/-! ## Binding to the actual merged forward count and physical mass -/
section WholeWord

open Psc.BestPeresTransfer (tileTag unmatched unmatchedCount)
open Psc.OccurrenceMass Psc.OccurrenceFinite Psc.OccurrenceInverse
open Psc.OccurrenceAncestry Psc.BHBoundedFactors Psc.Reduction Psc.Descendants
open Psc.OccurrenceMassStrict (forwardCounts)
open Matrix

/-- Compare the transcribed indexed count with the actual merged adapter,
not merely a similarly named mathematical quantity. -/
theorem nativeUnmatched_eq_forward (ℓ : Fin 3 → ℝ) (u v : Word) :
    nativeUnmatched ℓ u v = unmatched ℓ u v := by
  unfold nativeUnmatched unmatched tileTag
  rfl

theorem edit_eq_forward_count (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 < ℓ a)
    (u v : Word) (hlen : u.length = v.length) :
    (((u.length : ℝ) + v.length) / 2 - lcs (nativeTags ℓ u) (nativeTags ℓ v)) =
      (unmatchedCount ℓ u v : ℝ) := by
  simpa only [unmatchedCount, nativeUnmatched_eq_forward] using native_edit_eq_unmatched ℓ hp u v hlen

/-- Actual positional packet; neither row labels nor occurrences are
deduplicated. -/
def pairAt (u v : Word) (i : Fin u.length) (j : Fin v.length) : Packet :=
  (MarkedPair.mk (u,v) (markAt u i) (markAt v j)).packet

theorem pairAt_mass (ℓ : Fin 3 → ℝ) (u v : Word)
    (i : Fin u.length) (j : Fin v.length) :
    packetMass ℓ (pairAt u v i j) =
      intervalMass (physicalLength ℓ (u.take i.val))
        (physicalLength ℓ (u.take i.val) + ℓ u[i.val])
        (physicalLength ℓ (v.take j.val))
        (physicalLength ℓ (v.take j.val) + ℓ v[j.val]) := by
  simp only [pairAt, MarkedPair.packet, packetMass, offset_residual, markAt_before, markAt_letter]
  convert (intervalMass_translate 0 (ℓ u[i.val])
    (-(physicalLength ℓ (u.take i.val) - physicalLength ℓ (v.take j.val)))
    (ℓ v[j.val] - (physicalLength ℓ (u.take i.val) - physicalLength ℓ (v.take j.val)))
    (physicalLength ℓ (u.take i.val))).symm using 1 <;> ring

theorem pairAt_diagonal_iff_tag (ℓ : Fin 3 → ℝ) (u v : Word)
    (hprefix : ∀ x y : Word, physicalLength ℓ x = physicalLength ℓ y → Equiv1 x y)
    (i : Fin u.length) (j : Fin v.length) :
    (pairAt u v i j).Diagonal ↔ tileTag ℓ u i = tileTag ℓ v j := by
  constructor
  · rintro ⟨hl, hd⟩
    have ho := congrArg (offset ℓ) hd
    change offset ℓ (residual (markAt u i).before (markAt v j).before) = offset ℓ 0 at ho
    rw [offset_residual] at ho
    have hz : offset ℓ 0 = 0 := by simp [offset, dotProduct]
    rw [hz] at ho
    exact Prod.ext hl (sub_eq_zero.mp ho)
  · exact Psc.BestPeresTransfer.tag_diagonal ℓ u v hprefix i j

noncomputable def strictWeight (ℓ : Fin 3 → ℝ) (p : Packet) : ℝ := by
  classical
  exact if p.Diagonal then 0 else packetMass ℓ p

noncomputable def wordStrictMass (ℓ : Fin 3 → ℝ) (u v : Word) : ℝ :=
  ∑ i : Fin u.length, ∑ j : Fin v.length, strictWeight ℓ (pairAt u v i j)

/-- Whole equal-length tracks partition the entire top tile's mass. -/
theorem row_mass_eq_tile (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 ≤ ℓ a) (u v : Word)
    (hlen : physicalLength ℓ u = physicalLength ℓ v) (i : Fin u.length) :
    (∑ j : Fin v.length, packetMass ℓ (pairAt u v i j)) = ℓ u[i.val] := by
  simp_rw [pairAt_mass]
  have h := sum_intervalMass_word ℓ hp v (physicalLength ℓ (u.take i.val))
    (physicalLength ℓ (u.take i.val) + ℓ u[i.val]) 0 (le_add_of_nonneg_right (hp _))
  simp only [zero_add] at h
  rw [h]
  have hi := mark_prefix_bounds ℓ hp (markAt u i)
  simp only [markAt_before, markAt_letter] at hi
  rw [hlen] at hi
  unfold intervalMass
  rw [min_eq_left hi.2, max_eq_left hi.1]
  have hsub : physicalLength ℓ (u.take i.val) + ℓ u[i.val] -
      physicalLength ℓ (u.take i.val) = ℓ u[i.val] := by ring
  rw [hsub, max_eq_right (hp _)]

/-- A matched top tile contributes zero strict mass, even before
projecting the actual bottom occurrences to packet labels. -/
theorem matched_row_zero (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 ≤ ℓ a) (u v : Word)
    (hprefix : ∀ x y : Word, physicalLength ℓ x = physicalLength ℓ y → Equiv1 x y)
    (i : Fin u.length) (j₀ : Fin v.length) (htag : tileTag ℓ u i = tileTag ℓ v j₀) :
    (∑ j : Fin v.length, strictWeight ℓ (pairAt u v i j)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  classical
  by_cases hd : (pairAt u v i j).Diagonal
  · simp [strictWeight, hd]
  · simp only [strictWeight, hd, ↓reduceIte]
    apply le_antisymm _ (packetMass_nonneg ℓ _)
    apply le_of_not_gt
    intro hpositive
    have hi := (packetMass_pos_iff_interior ℓ _).mp hpositive
    have hmark := (MarkedPair.overlaps_iff ℓ (MarkedPair.mk (u,v) (markAt u i) (markAt v j))).mpr hi
    obtain ⟨x, hxt, htx, hxb, hbx⟩ := hmark
    have hl : u[i.val] = v[j₀.val] := congrArg Prod.fst htag
    have hs : physicalLength ℓ (u.take i.val) = physicalLength ℓ (v.take j₀.val) :=
      congrArg Prod.snd htag
    have hj0lo : physicalLength ℓ (markAt v j₀).before < x := by
      rw [markAt_before, ← hs]
      exact hxt
    have hj0hi : x < physicalLength ℓ (markAt v j₀).before + ℓ (markAt v j₀).letter := by
      rw [markAt_before, markAt_letter, ← hs, ← hl]
      exact htx
    have hm := marks_eq_of_overlap ℓ hp (markAt v j) (markAt v j₀) x hxb hbx hj0lo hj0hi
    have hj : j = j₀ := Fin.ext (by simpa only [markAt_index] using congrArg (fun m => m.index) hm)
    subst j
    exact hd ((pairAt_diagonal_iff_tag ℓ u v hprefix i j₀).mpr htag)

/-- Literal strict overlap mass equals the sum of full lengths of the
original unmatched top positions. This is exact, not a density inequality. -/
theorem wordStrictMass_eq_unmatched (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 ≤ ℓ a)
    (u v : Word) (hlen : physicalLength ℓ u = physicalLength ℓ v)
    (hprefix : ∀ x y : Word, physicalLength ℓ x = physicalLength ℓ y → Equiv1 x y) :
    wordStrictMass ℓ u v = ∑ i ∈ unmatched ℓ u v, ℓ u[i.val] := by
  classical
  unfold wordStrictMass unmatched
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hex : ∃ j : Fin v.length, tileTag ℓ u i = tileTag ℓ v j
  · obtain ⟨j, hj⟩ := hex
    simp only [show ¬ (¬ ∃ j : Fin v.length, tileTag ℓ u i = tileTag ℓ v j) from not_not.mpr ⟨j,hj⟩, ↓reduceIte]
    exact matched_row_zero ℓ hp u v hprefix i j hj
  · simp only [hex, ↓reduceIte]
    calc
      _ = ∑ j : Fin v.length, packetMass ℓ (pairAt u v i j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hd : ¬(pairAt u v i j).Diagonal := fun h =>
          hex ⟨j,(pairAt_diagonal_iff_tag ℓ u v hprefix i j).mp h⟩
        simp [strictWeight, hd]
      _ = _ := row_mass_eq_tile ℓ hp u v hlen i

theorem unmatched_count_le_word_mass (ℓ : Fin 3 → ℝ) (hp : ∀ a, 0 ≤ ℓ a)
    (u v : Word) (hlen : physicalLength ℓ u = physicalLength ℓ v)
    (hprefix : ∀ x y : Word, physicalLength ℓ x = physicalLength ℓ y → Equiv1 x y)
    (L : ℝ) (hL : ∀ a, L ≤ ℓ a) :
    L * (unmatchedCount ℓ u v : ℝ) ≤ wordStrictMass ℓ u v := by
  rw [wordStrictMass_eq_unmatched ℓ hp u v hlen hprefix]
  calc
    _ = ∑ i ∈ unmatched ℓ u v, L := by simp [unmatchedCount, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hL _)

/-- From a literal native first-hit path, the final strict row admits
an actual positive diagonal digit exit, and all earlier strict edges
have positive retained multiplicity. -/
theorem first_hit_strict_escape (s : Fin 3 → Word) (ℓ : Fin 3 → ℝ) (β : ℝ)
    (hβ : 0 < β) (T : WordPair) (S : Finset Packet)
    (hS : ∀ p, p ∈ S ↔ p ∈ seedPackets s ℓ T ∧ ¬p.Diagonal)
    {p q : Packet} (path : Relation.ReflTransGen (InteriorStep s ℓ) p q)
    (hd : q.Diagonal) (hp : p ∈ S) :
    ∃ r : PacketState S,
      Relation.ReflTransGen (fun a b => 0 < normalizedCounts s S β a b) ⟨p,hp⟩ r ∧
      ∃ i : Fin (s r.val.top).length, ∃ j : Fin (s r.val.bottom).length,
        (digitPacket s r.val i j).Diagonal ∧ 0 < packetMass ℓ (digitPacket s r.val i j) := by
  revert hp
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hp
    exact False.elim (((hS _).mp hp).2 hd)
  | @head a b hab hpath ih =>
    intro ha
    by_cases hbd : b.Diagonal
    · obtain ⟨dt, db, he⟩ := hab.1
      have heq : digitPacket s a (markIndex dt) (markIndex db) = b := by
        simp only [digitPacket, markAt_markIndex]
        exact he.symm
      refine ⟨⟨a,ha⟩, .refl, markIndex dt, markIndex db, ?_, ?_⟩
      · rw [heq]; exact hbd
      · rw [heq]; exact (packetMass_pos_iff_interior ℓ b).mpr hab.2
    · have hb : b ∈ S := (hS b).mpr ⟨seedPackets_closed ((hS a).mp ha).1 hab, hbd⟩
      obtain ⟨r, hr, i, j, hdiag, hmass⟩ := ih hb
      have hcount : 0 < forwardCounts s S ⟨a,ha⟩ ⟨b,hb⟩ :=
        (Psc.OccurrencePhysicalBudget.inverseCounts_pos_iff s S ⟨b,hb⟩ ⟨a,ha⟩).mpr
          ((nonempty_inverse_iff_digitStep s b a).mpr hab.1)
      exact ⟨r, .head (div_pos hcount hβ) hr, i,j,hdiag,hmass⟩

end WholeWord

/-- The labels agree as a multiset, but no equal label sits at the same
physical start after the transposition. -/
theorem swapped_tags_control :
    lcs ([(0,0),(1,1)] : List (Fin 3 × ℝ)) [(1,0),(0,1)] = 0 := by
  rw [lcs_eq_common_length Prod.snd _ _]
  · norm_num [common]
  · norm_num [List.pairwise_cons]
  · norm_num [List.pairwise_cons]

/-- A closed strict carrier with no leaking row keeps all normalized mass.
This prevents conflation of finite carrier with decay. -/
theorem closed_singleton_control (k : ℕ) :
    evolve (fun _ _ : Unit => (1 : ℝ)) (fun _ => 1) k () = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [evolve, action, ih]

end Psc.BestPeresReverse

#print axioms Psc.BestPeresReverse.common_eq_swap
#print axioms Psc.BestPeresReverse.lcs_eq_common_length
#print axioms Psc.BestPeresReverse.common_length_add_unmatched
#print axioms Psc.BestPeresReverse.tagged_edit_eq_unmatched
#print axioms Psc.BestPeresReverse.prefix_strict
#print axioms Psc.BestPeresReverse.nativeTags_ordered
#print axioms Psc.BestPeresReverse.actual_tagged_edit
#print axioms Psc.BestPeresReverse.evolve_step_le
#print axioms Psc.BestPeresReverse.loss_propagates
#print axioms Psc.BestPeresReverse.reachable_loss
#print axioms Psc.BestPeresReverse.uniform_loss_depth
#print axioms Psc.BestPeresReverse.block_decay
#print axioms Psc.BestPeresReverse.rational_block_certificate
#print axioms Psc.BestPeresReverse.omitted_positive_iff_diagonal
#print axioms Psc.BestPeresReverse.literal_strict_block_certificate
#print axioms Psc.BestPeresReverse.native_unmatched_card
#print axioms Psc.BestPeresReverse.native_edit_eq_unmatched
#print axioms Psc.BestPeresReverse.swapped_tags_control
#print axioms Psc.BestPeresReverse.closed_singleton_control
#print axioms Psc.BestPeresReverse.nativeUnmatched_eq_forward
#print axioms Psc.BestPeresReverse.edit_eq_forward_count
#print axioms Psc.BestPeresReverse.pairAt_mass
#print axioms Psc.BestPeresReverse.pairAt_diagonal_iff_tag
#print axioms Psc.BestPeresReverse.row_mass_eq_tile
#print axioms Psc.BestPeresReverse.matched_row_zero
#print axioms Psc.BestPeresReverse.wordStrictMass_eq_unmatched
#print axioms Psc.BestPeresReverse.unmatched_count_le_word_mass
#print axioms Psc.BestPeresReverse.first_hit_strict_escape
