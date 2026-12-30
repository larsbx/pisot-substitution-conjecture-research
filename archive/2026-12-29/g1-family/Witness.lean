import Geometry
import Controls
namespace Family

-- The run of ones begins at index 1. These addresses retain the two
-- distinct zero positions of image 2 and the final 2 of image 1.
def address (k a i : Nat) : Option Mark :=
  if a == 1 then
    if i == 0 then some (letter 0)
    else if i ≤ k then some ⟨1,1,(i:Int)-1,0⟩
    else if i == k+1 then some ⟨2,1,k,0⟩ else none
  else (marks (word k a))[i]?

theorem run_index (k i : Nat) :
    (marks (List.replicate k 1 ++ [2]))[i]? =
      if i < k then some (⟨1,0,i,0⟩ : Mark)
      else if i = k then some ⟨2,0,k,0⟩ else none := by
  induction k generalizing i with
  | zero => cases i <;> simp [marks,letter]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,marks]
    cases i with
    | zero => simp [letter]
    | succ i =>
      simp only [List.getElem?_cons_succ,List.getElem?_map,ih]
      split
      next h => simp [h,advance]
      next h => split <;> simp_all [advance]

theorem address_eq (k a i : Nat) : address k a i = (marks (word k a))[i]? := by
  unfold address
  split
  next h =>
    have ha : a = 1 := by simpa using h
    subst a
    change _ = (marks ((0 :: List.replicate k 1) ++ [2]))[i]?
    rw [List.cons_append,marks]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ,List.getElem?_map,run_index]
      by_cases hl : i < k
      · simp [hl,advance]; omega
      by_cases he : i = k
      · subst i; simp [advance]
      simp [hl,he]; omega
  next => rfl

def p0 : P := ⟨2,2,1,0,0⟩
def p1 : P := ⟨0,1,-2,1,0⟩
def p2 : P := ⟨1,1,0,0,1⟩
def p3 : P := ⟨1,1,2,0,0⟩
def p4 : P := ⟨1,1,0,0,0⟩
def atPair (k : Nat) (p : P) (i j : Nat) : Option P := do
  let u ← address k p.a i
  let v ← address k p.b j
  return move k p u v

theorem witness (k : Nat) (hk : 4 ≤ k) :
    atPair k p0 0 2 = some p1 ∧ atPair k p1 0 (k-1) = some p2 ∧
    atPair k p2 1 2 = some p3 ∧ atPair k p3 1 3 = some p4 := by
  have hn : k-1 ≠ 0 := by omega
  have he : k-1 ≤ k := by omega
  simp [atPair,address,p0,p1,p2,p3,p4,hn,he,show 1 ≤ k by omega,
    show 2 ≤ k by omega,show 3 ≤ k by omega,move,offset,marks,word,advance,letter]
  <;> omega

theorem path_ranks :
    [p0,p1,p2,p3,p4].map (fun p => (K4.table.lookup p).map Row.rank) =
      [some 4,some 3,some 2,some 1,some 0] ∧ p4.diag = true ∧
      [p0,p1,p2,p3,p4].all (fun p => interior 4 p == .pos) = true := by decide +kernel
end Family
#print axioms Family.address_eq
#print axioms Family.witness
#print axioms Family.path_ranks
