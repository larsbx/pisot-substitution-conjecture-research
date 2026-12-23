import RenewalReflection
import FastRenewal

/-! Index-based reflection of the actual ordered terminal graph.
An arbitrary inverse lookup is accepted only after its left-inverse
equations have been checked at every state. No hash axiom is needed. -/
namespace Psc.IndexedRenewal
open Psc.RenewalReflection Psc.Descendants Psc.Binomial

structure Row (n : Nat) where
  value : Pair
  children : List (Fin n)
  depth : Nat
  parent : Option (Fin n × Nat)
  seed : Fin n
  hit : Option Nat

def fastRow (s : Sigma) (p : Pair) : List Pair :=
  if p.1 = p.2 then [] else Psc.FastRenewal.fastRed (subst s p.1) (subst s p.2)

theorem fastRow_eq (s : Sigma) (p : Pair) : fastRow s p = terminalRow s p := by
  simp only [fastRow, terminalRow, Psc.FastRenewal.fastRed_eq]

def parentOK {n : Nat} (t : Fin n → Row n) (i : Fin n) : Prop :=
  match (t i).parent with
  | none => (t i).depth = 0 ∧ (t i).seed = i
  | some (p,j) => (t p).children[j]? = some i ∧
      j ∈ List.range (t p).children.length ∧ (t p).depth + 1 = (t i).depth ∧
      (t p).seed = (t i).seed

instance {n : Nat} (t : Fin n → Row n) (i : Fin n) : Decidable (parentOK t i) := by
  unfold parentOK
  split <;> infer_instance

def hitOK {n : Nat} (t : Fin n → Row n) (i : Fin n) : Prop :=
  match (t i).hit with
  | none => (t i).value.1 ≠ (t i).value.2 ∧
      ∀ j ∈ (t i).children, (t j).hit = none
  | some 0 => (t i).value.1 = (t i).value.2
  | some (k+1) => (t i).value.1 ≠ (t i).value.2 ∧
      ∃ j ∈ (t i).children, (t j).hit = some k

instance {n : Nat} (t : Fin n → Row n) (i : Fin n) : Decidable (hitOK t i) := by
  unfold hitOK
  split <;> infer_instance

def entry {n : Nat} (t : Fin n → Row n) (i : Fin n) : Entry :=
  ⟨(t i).value, (t i).children.map (fun j => (t j).value), (t i).depth,
    (t i).parent.map (fun p => ((t p.1).value,p.2)), (t (t i).seed).value, (t i).hit⟩

def entries {n : Nat} (t : Fin n → Row n) : List Entry :=
  (List.finRange n).map (entry t)

theorem mem_entries {n : Nat} (t : Fin n → Row n) (e : Entry) :
    e ∈ entries t ↔ ∃ i, entry t i = e := by
  simp [entries]

def localOK {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (i : Fin n) : Prop :=
  (t i).children.map (fun j => (t j).value) = fastRow s (t i).value ∧
  (t i).seed ∈ roots ∧
  (∀ j ∈ (t i).children, (t j).depth ≤ (t i).depth + 1) ∧
  parentOK t i ∧
  (i ∈ roots ↔ (t i).depth = 0) ∧
  hitOK t i ∧
  (∀ j ∈ (t i).children, EdgeRank (entry t i) (entry t j))

instance {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (i : Fin n) : Decidable (localOK s t roots i) := by
  unfold localOK
  infer_instance

def IndexedValid {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (idx : Pair → Option (Fin n)) : Prop :=
  roots.map (fun i => (t i).value) = seedList ∧
  (∀ i, idx (t i).value = some i) ∧
  (∀ i, localOK s t roots i)

instance {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (idx : Pair → Option (Fin n)) : Decidable (IndexedValid s t roots idx) := by
  unfold IndexedValid
  infer_instance

def checkIndexed {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (idx : Pair → Option (Fin n)) : Bool := decide (IndexedValid s t roots idx)

theorem index_injective {n : Nat} (t : Fin n → Row n) (idx : Pair → Option (Fin n))
    (h : ∀ i, idx (t i).value = some i) :
    Function.Injective (fun i => (t i).value) := by
  intro i j he
  apply Option.some.inj
  exact (h i).symm.trans ((congrArg idx he).trans (h j))

theorem indexed_valid {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (idx : Pair → Option (Fin n)) (h : IndexedValid s t roots idx) : Valid s (entries t) := by
  have hinj := index_injective t idx h.2.1
  have hroot : ∀ i, (t i).value ∈ (seeds : Finset Pair) ↔ i ∈ roots := by
    intro i
    rw [← seedList_iff, ← h.1, List.mem_map]
    constructor
    · rintro ⟨j,hj,he⟩
      rwa [hinj he] at hj
    · intro hi
      exact ⟨i,hi,rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [entries, List.map_map, Function.comp_def, entry]
    exact List.Nodup.map hinj (List.nodup_finRange n)
  · intro r hr
    rw [← h.1, List.mem_map] at hr
    obtain ⟨i,_,rfl⟩ := hr
    exact List.mem_map.mpr ⟨entry t i, (mem_entries t _).mpr ⟨i,rfl⟩, rfl⟩
  · intro e he
    obtain ⟨i,rfl⟩ := (mem_entries t e).mp he
    obtain ⟨hrow,hseed,hdepth,hpar,hsd,hhit,hedge⟩ := h.2.2 i
    refine ⟨hrow.trans (fastRow_eq s _), (hroot _).mpr hseed, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      change q ∈ (t i).children.map (fun j => (t j).value) at hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact ⟨entry t j,(mem_entries t _).mpr ⟨j,rfl⟩,rfl,hdepth j hj⟩
    · by_cases hz : (t i).depth = 0
      · unfold ParentLocal
        rw [ite_eq_left (show (entry t i).depth = 0 from hz)]
        cases hp : (t i).parent with
        | none =>
          simp only [parentOK,hp] at hpar
          simp [entry,hp,hpar.2]
        | some p =>
          rcases p with ⟨p,j⟩
          simp only [parentOK,hp] at hpar
          omega
      · unfold ParentLocal
        rw [ite_eq_right (show (entry t i).depth ≠ 0 from hz)]
        cases hp : (t i).parent with
        | none =>
          simp only [parentOK,hp] at hpar
          exact (hz hpar.1).elim
        | some p =>
          rcases p with ⟨p,j⟩
          simp only [parentOK,hp] at hpar
          refine ⟨entry t p,(mem_entries t _).mpr ⟨p,rfl⟩,j,?_,?_,?_,hpar.2.2.1,?_⟩
          · simpa [entry] using hpar.2.1
          · simp [entry,hp]
          · simp [entry,hpar.1]
          · simp [entry,hpar.2.2.2]
    · unfold SeedDepth
      change (if (t i).value ∈ (seeds : Finset Pair) then (t i).depth = 0 else (t i).depth > 0)
      by_cases hr : i ∈ roots
      · simp [(hroot i).mpr hr, hsd.mp hr]
      · have hn : (t i).value ∉ (seeds : Finset Pair) := fun a => hr ((hroot i).mp a)
        have hd : (t i).depth ≠ 0 := fun a => hr (hsd.mpr a)
        simp [hn, Nat.pos_of_ne_zero hd]
    · cases hk : (t i).hit with
      | none =>
        simp only [HitLocal, entry, hk] at ⊢
        simp only [hitOK,hk] at hhit
        refine ⟨hhit.1,?_⟩
        intro q hq f hf heq
        obtain ⟨j,hj,hjv⟩ := List.mem_map.mp hq
        obtain ⟨k,rfl⟩ := (mem_entries t f).mp hf
        have hkj : k = j := hinj (heq.trans hjv.symm)
        subst k
        exact hhit.2 j hj
      | some k =>
        cases k with
        | zero => simpa [HitLocal,entry,hk,hitOK] using hhit
        | succ k =>
          simp only [HitLocal,entry,hk] at ⊢
          simp only [hitOK,hk] at hhit
          obtain ⟨j,hj,hjhit⟩ := hhit.2
          exact ⟨hhit.1,entry t j,(mem_entries t _).mpr ⟨j,rfl⟩,
            List.mem_map_of_mem hj,hjhit⟩
    · intro q hq f hf heq
      change q ∈ (t i).children.map (fun j => (t j).value) at hq
      obtain ⟨j,hj,hjv⟩ := List.mem_map.mp hq
      obtain ⟨k,rfl⟩ := (mem_entries t f).mp hf
      have hkj : k = j := hinj (heq.trans hjv.symm)
      subst k
      exact hedge j hj

theorem checked_valid {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (idx : Pair → Option (Fin n)) (h : checkIndexed s t roots idx = true) :
    Valid s (entries t) :=
  indexed_valid s t roots idx (of_decide_eq_true h)

theorem checked_exact {n : Nat} (s : Sigma) (t : Fin n → Row n) (roots : List (Fin n))
    (idx : Pair → Option (Fin n)) (h : checkIndexed s t roots idx = true) :
    carrier (entries t) = bpaStatesNC s :=
  exact_carrier s (entries t) (checked_valid s t roots idx h)

end Psc.IndexedRenewal

#print axioms Psc.IndexedRenewal.fastRow_eq
#print axioms Psc.IndexedRenewal.mem_entries
#print axioms Psc.IndexedRenewal.index_injective
#print axioms Psc.IndexedRenewal.indexed_valid
#print axioms Psc.IndexedRenewal.checked_valid
#print axioms Psc.IndexedRenewal.checked_exact
