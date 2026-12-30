import Memory

namespace Renewal64.Stream
open Memory

abbrev Letter := Fin 3
structure Counter where
  diff : Vector Int 3
  unequal : Int

def zero : Counter := ⟨#v[0,0,0],0⟩
def bit (x : Int) : Int := if x = 0 then 0 else 1
def total (d : Vector Int 3) := bit d[0] + bit d[1] + bit d[2]
def Coherent (c : Counter) := c.unequal = total c.diff

def bump (c : Counter) (a : Letter) (inc : Int) : Counter :=
  let before := c.diff[a]
  let after := before + inc
  let n := if before = 0 then c.unequal+1 else c.unequal
  ⟨c.diff.set a after, if after = 0 then n-1 else n⟩

def pair (c : Counter) (a b : Letter) : Counter :=
  if a = b then c else bump (bump c a 1) b (-1)

theorem total_set (d : Vector Int 3) (i : Letter) (v : Int) :
    total (d.set i v) = total d + bit v - bit d[i] := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases h with rfl|rfl|rfl <;> simp [total] <;> omega

theorem bump_ok {c : Counter} (h : Coherent c) (i : Letter) (v : Int) :
    Coherent (bump c i v) := by
  unfold Coherent at *
  simp only [bump,total_set,bit,h]
  split <;> split <;> simp_all <;> omega

theorem tally {c : Counter} (h : Coherent c) :
    (c.unequal = 0 ↔ ∀ i : Letter, c.diff[i] = 0) ∧ 0 ≤ c.unequal ∧ c.unequal ≤ 3 := by
  have z : (∀ i : Letter, c.diff[i] = 0) ↔
      c.diff[0] = 0 ∧ c.diff[1] = 0 ∧ c.diff[2] = 0 := by
    constructor
    · intro f; exact ⟨f 0,f 1,f 2⟩
    · rintro ⟨a,b,d⟩ i
      have eq : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
      rcases eq with rfl|rfl|rfl <;> assumption
  rw [z,show c.unequal = _ from h]
  unfold total bit
  split <;> split <;> split <;> simp_all

structure Tracks (c : Counter) (u v : Word) : Prop where
  ok : Coherent c
  count : ∀ i : Letter, c.diff[i] = (u.count i : Int) - v.count i

theorem empty : Tracks zero [] [] := by
  refine ⟨rfl,fun i => ?_⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases h with rfl|rfl|rfl <;> rfl

theorem bump_read (c : Counter) (i j : Letter) (v : Int) :
    (bump c i v).diff[j] = c.diff[j] + if j = i then v else 0 := by
  by_cases h : j = i
  · subst j; simp [bump]
  · simp only [bump,ite_eq_right h,Int.add_zero]
    exact Vector.getElem_set_ne i.isLt j.isLt (xs := c.diff) (x := c.diff[i]+v)
      (fun e => h (Fin.ext e.symm))

theorem tracks_step {c : Counter} {u v : Word} (h : Tracks c u v) (a b : Letter) :
    Tracks (pair c a b) (u ++ [a]) (v ++ [b]) := by
  constructor
  · unfold pair
    split
    · exact h.ok
    · exact bump_ok (bump_ok h.ok _ _) _ _
  intro i
  rw [List.count_append,List.count_append]
  by_cases same : a = b
  · subst b; simp [pair,h.count]; omega
  simp only [pair,ite_eq_right same,bump_read,h.count]
  simp only [List.count_singleton,beq_iff_eq]
  split <;> split <;> split <;> split <;> grind

theorem closes {c : Counter} {u v : Word} (h : Tracks c u v) :
    c.unequal = 0 ↔ u.Perm v := by
  rw [(tally h.ok).1,List.perm_iff_count]
  simp only [h.count,Int.sub_eq_zero,Int.natCast_inj]

theorem safe_bump {c : Counter} {u v : Word} (h : Tracks c u v) (a b : Letter)
    (le : u.length < 2^63-1) (le' : v.length < 2^63-1) :
    let m := bump c a 1;
    -(2^63 : Int) ≤ c.diff[a]+1 ∧ c.diff[a]+1 < 2^63 ∧
    -(2^63 : Int) ≤ m.diff[b]-1 ∧ m.diff[b]-1 < 2^63 ∧
    0 ≤ c.unequal ∧ c.unequal+1 ≤ 4 ∧ 0 ≤ m.unequal ∧ m.unequal+1 ≤ 4 := by
  have x := (tally h.ok).2
  have y := (tally (bump_ok h.ok a 1)).2
  have au := List.count_le_length (a := a) (l := u)
  have av := List.count_le_length (a := a) (l := v)
  have bu := List.count_le_length (a := b) (l := u)
  have bv := List.count_le_length (a := b) (l := v)
  simp only [bump_read,h.count]
  split <;> omega

end Renewal64.Stream
#print axioms Renewal64.Stream.total_set
#print axioms Renewal64.Stream.bump_ok
#print axioms Renewal64.Stream.tally
#print axioms Renewal64.Stream.empty
#print axioms Renewal64.Stream.bump_read
#print axioms Renewal64.Stream.tracks_step
#print axioms Renewal64.Stream.closes
#print axioms Renewal64.Stream.safe_bump
