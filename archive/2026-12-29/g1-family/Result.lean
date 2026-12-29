import Words
import K1
import K2
import K3
import K4
namespace Family

def carrier : Nat → Tree
  | 1 => K1.table
  | 2 => K2.table
  | 3 => K3.table
  | _ => K4.table
def depth (k : Nat) := if k == 1 then 14 else if k == 2 then 6 else if k == 3 then 5 else 4
def maxRank (t : Tree) := (t.rows.map Row.rank).foldl max 0

theorem certified (k : Nat) (hk : 1 ≤ k) :
    check (min k 4) (carrier k) = true ∧ maxRank (carrier k) = depth k := by
  have proj (t : Tree) (n a b c d e f : Nat)
      (h : totals n t.rows = (a,b,c,d,e,f)) : maxRank t = c :=
    congrArg (fun s => s.2.2.1) h
  match k with
  | 0 => omega
  | 1 => exact ⟨K1.accepted,proj _ _ _ _ _ _ _ _ K1.counts⟩
  | 2 => exact ⟨K2.accepted,proj _ _ _ _ _ _ _ _ K2.counts⟩
  | 3 => exact ⟨K3.accepted,proj _ _ _ _ _ _ _ _ K3.counts⟩
  | n+4 =>
    rw [Nat.min_eq_right (show 4 ≤ n+4 by omega)]
    have hd : depth (n+4) = 4 := by simp [depth]
    rw [hd]
    exact ⟨K4.accepted,proj _ _ _ _ _ _ _ _ K4.counts⟩

theorem seed_cover {k : Nat} (hk : 1 ≤ k) {p : P}
    (hp : p ∈ seedMarks) (hi : interior (min k 4) p = .pos) :
    ∃ r ∈ (carrier k).rows, p = r.p := by
  have h := (certified k hk).1
  simp only [check, Bool.and_eq_true_iff, seedsOK, List.all_eq_true] at h
  have he := h.1.2.2 p hp
  rw [hi] at he
  cases hl : (carrier k).lookup p with
  | none => simp [hl] at he
  | some r => exact ⟨r,lookup_mem hl⟩

theorem below {n : Nat} {l : List Nat} (h : n ∈ l) (m : Nat) :
    n ≤ l.foldl max m := by
  have init (s : List Nat) (j : Nat) : j ≤ s.foldl max j := by
    induction s generalizing j with
    | nil => exact Nat.le_refl _
    | cons a s ih => exact Nat.le_trans (Nat.le_max_left j a) (ih _)
  induction l generalizing m with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right m _) (init l _)
    · exact ih hm _

def strictChild (k : Nat) (p q : P) :=
  interior (min k 4) q = .pos ∧ q ∈ literal k p

inductive LiteralHit (k : Nat) : P → Nat → Prop where
  | finish {p} (h : p.diag = true) : LiteralHit k p 0
  | next {p q n} (he : strictChild k p q) (hh : LiteralHit k q n) : LiteralHit k p (n+1)

theorem literal_closed {k : Nat} (hk : 1 ≤ k) {r : Row} (hr : r ∈ (carrier k).rows)
    {q : P} (he : strictChild k r.p q) :
    ∃ v ∈ (carrier k).rows, q = v.p ∧ r.rank ≤ v.rank + 1 :=
  closed (certified k hk).1 hr ((literal_iff (certified k hk).1 hr q).mpr he)

theorem convert_hit {k : Nat} (hk : 1 ≤ k) {r : Row} (hr : r ∈ (carrier k).rows)
    (n : Nat) : Hit k r.p n ↔ LiteralHit k r.p n := by
  have ok := (certified k hk).1
  induction n generalizing r with
  | zero =>
    constructor
    · intro h; cases h with | finish h => exact .finish h
    · intro h; cases h with | finish h => exact .finish h
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | next he hh =>
        obtain ⟨v,hv,rfl,_⟩ := closed ok hr he
        exact .next ((literal_iff ok hr _).mp he) ((ih hv).mp hh)
    · intro h
      cases h with
      | next he hh =>
        obtain ⟨v,hv,rfl,_⟩ := literal_closed hk hr he
        exact .next ((literal_iff ok hr _).mpr he) ((ih hv).mpr hh)

theorem literal_rank {k : Nat} (hk : 1 ≤ k) {r : Row} (hr : r ∈ (carrier k).rows) :
    r.rank ≤ depth k ∧ LiteralHit k r.p r.rank ∧ ∀ n, LiteralHit k r.p n → r.rank ≤ n := by
  obtain ⟨ok,hd⟩ := certified k hk
  obtain ⟨ha,hb⟩ := least ok hr
  refine ⟨?_,(convert_hit hk hr _).mp ha,fun n h => hb n ((convert_hit hk hr n).mpr h)⟩
  rw [← hd]
  exact below (List.mem_map.mpr ⟨_,hr,rfl⟩) _

def inc (k a b : Nat) := (word k b).count a
def square (k a b : Nat) :=
  inc k a 0 * inc k 0 b + inc k a 1 * inc k 1 b + inc k a 2 * inc k 2 b
theorem primitiveSquare {k : Nat} (hk : 1 ≤ k) (a b : Fin 3) : 0 < square k a b := by
  have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    simp [ha,hb,square,inc,word,List.count_replicate] <;> omega

def imageMax (k : Nat) :=
  max 1 (max (word k 0).length (max (word k 1).length (word k 2).length))
theorem imageMax_eq {k : Nat} (hk : 1 ≤ k) : imageMax k = k+2 := by
  simp [imageMax,word]
  omega

-- The numeric expression consumed by #726. The real-valued track theorem
-- is in that source and is not imported into this Std-only development.
def budget (k : Nat) := 2 * imageMax k ^ (maxRank (carrier k) + 2)
theorem budget_eq {k : Nat} (hk : 1 ≤ k) :
    budget k = 2 * (k+2) ^ (depth k + 2) := by
  rw [budget,imageMax_eq hk,(certified k hk).2]
theorem uniform_budget {k : Nat} (hk : 4 ≤ k) : budget k = 2 * (k+2)^6 := by
  rw [budget_eq (by omega)]
  have he : depth k = 4 := by
    simp [depth,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega]
  rw [he]
theorem small_budgets : budget 1 = 86093442 ∧ budget 2 = 131072 ∧ budget 3 = 156250 := by
  rw [budget_eq (k:=1) (by decide),budget_eq (k:=2) (by decide),budget_eq (k:=3) (by decide)]
  decide +kernel
end Family
#print axioms Family.certified
#print axioms Family.seed_cover
#print axioms Family.literal_closed
#print axioms Family.literal_rank
#print axioms Family.primitiveSquare
#print axioms Family.uniform_budget
#print axioms Family.small_budgets
