import Stream
namespace Renewal64.Stream
open Memory

structure Pos where
  i : Nat
  j : Nat
  deriving DecidableEq, Repr

/-- The two source indices iu and ju, or iv and jv. -/
inductive Represents (s : Sigma) (w : Word) : Pos → Word → Prop
  | done : Represents s w ⟨w.length,0⟩ []
  | live (i j : Nat) (hi : i < w.length) (hj : j < (s w[i]).length) :
      Represents s w ⟨i,j⟩
        ((s w[i]).drop j ++ (((w.drop (i+1)).map s).flatten))

def Nonerasing (s : Sigma) := ∀ a, 0 < (s a).length

theorem entry {s : Sigma} (ne : Nonerasing s) (w : Word) (i : Nat) (le : i ≤ w.length) :
    Represents s w ⟨i,0⟩ ((w.drop i).map s).flatten := by
  by_cases endp : i = w.length
  · subst i
    simp only [List.drop_length,List.map_nil,List.flatten_nil]
    exact .done
  have h : i < w.length := by omega
  rw [List.drop_eq_getElem_cons h,List.map_cons,List.flatten_cons]
  simpa using Represents.live (s:=s) (w:=w) i 0 h (ne _)

def readNext (μ : Heap) (t u : Header) (p : Pos) : Option (Letter × Pos) := do
  guard (p.i < u.size)
  let a ← load μ u.ptr 8 p.i 0
  guard (a < 3)
  let image ← readHeader μ t.ptr 24 a 0
  guard (p.j < image.size)
  let b ← load μ image.ptr 8 p.j 0
  if hb : b < 3 then
    return (⟨b,hb⟩,if p.j+1 = image.size then ⟨p.i+1,0⟩ else ⟨p.i,p.j+1⟩)
  else none

variable {μ : Heap} {s : Sigma} {w : Word} {t u : Header} {p : Pos}

theorem done_index (h : Represents s w p []) : p.i = w.length := by
  generalize hx : ([] : Word) = xs at h
  cases h with
  | done => rfl
  | live i j hi hj => rw [List.drop_eq_getElem_cons hj] at hx; contradiction

theorem access (tab : Table μ t s) (vec : Memory.Vector μ u w)
    (i j : Nat) (hi : i < w.length) (hj : j < (s w[i]).length) :
    readNext μ t u ⟨i,j⟩ =
      some ((s w[i])[j],if j+1 = (s w[i]).length then ⟨i+1,0⟩ else ⟨i,j+1⟩) := by
  obtain ⟨img,atImg,rep⟩ := tab.entries w[i]
  have k : w[i].val < t.size := by rw [tab.size]; exact Fin.isLt _
  have hd := header_read (d:=0) tab.valid k (by decide) (by decide) atImg
  simp [readNext,vec.size,hi,letter vec hi,guard,hd,rep.size,hj,letter rep hj]

theorem advance (tab : Table μ t s) (vec : Memory.Vector μ u w) (ne : Nonerasing s)
    {a : Letter} {xs : Word} (h : Represents s w p (a::xs)) :
    p.i < u.size ∧ ∃ q, readNext μ t u p = some (a,q) ∧ Represents s w q xs := by
  generalize hx : a::xs = ys at h
  cases h with
  | done => contradiction
  | live i j hi hj =>
    rw [List.drop_eq_getElem_cons hj,List.cons_append,List.cons.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    refine ⟨by simpa [vec.size],_,access tab vec i j hi hj,?_⟩
    split
    · rename_i last
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq last.symm),List.nil_append]
      exact entry ne _ _ hi
    · exact .live i (j+1) hi (by omega)

end Renewal64.Stream
#print axioms Renewal64.Stream.entry
#print axioms Renewal64.Stream.done_index
#print axioms Renewal64.Stream.access
#print axioms Renewal64.Stream.advance
