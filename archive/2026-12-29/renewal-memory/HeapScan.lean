import Cursor
import ReadLoop

namespace Renewal64.Stream
open Memory

def walk (μ : Heap) (t u v : Header) (L : Nat) :
    Nat → Pos → Pos → Word → Word → Nat → Counter → List State → Nat → Option Batch
  | 0,p,_,_,_,_,_,acc,r =>
    if p.i = u.size then some ⟨acc.reverse,false,r⟩ else none
  | fuel+1,p,q,x,y,n,c,acc,r =>
    if p.i = u.size then some ⟨acc.reverse,false,r⟩
    else do
      let (a,p') ← readNext μ t u p
      let (b,q') ← readNext μ t v q
      if n = L then return ⟨acc.reverse,true,r+1⟩
      let next := pair c a b
      if next.unequal = 0 then
        walk μ t u v L fuel p' q' [] [] 0 next (orient ((a::x).reverse,(b::y).reverse)::acc) (r+1)
      else walk μ t u v L fuel p' q' (a::x) (b::y) (n+1) next acc (r+1)

variable {μ : Heap} {s : Sigma} {t u v : Header} {w z : Word}

theorem walk_eq (tab : Table μ t s) (ne : Nonerasing s)
    (top : Memory.Vector μ u w) (bot : Memory.Vector μ v z) (L : Nat)
    (us vs : Word) (p q : Pos) (a : Represents s w p us) (b : Represents s z q vs)
    (len : us.length = vs.length) (x y : Word) (n : Nat) (c : Counter)
    (acc : List State) (r fuel : Nat) (enough : us.length ≤ fuel) :
    walk μ t u v L fuel p q x y n c acc r = some (scan L us vs x y n c acc r) := by
  induction us generalizing vs p q x y n c acc r fuel with
  | nil =>
    have e : p.i = u.size := (done_index a).trans top.size.symm
    cases vs <;> cases fuel <;> simp [walk,e,scan]
  | cons i us ih =>
    cases vs with
    | nil => simp at len
    | cons j vs =>
      obtain ⟨le,p',first,hp⟩ := advance tab top ne a
      obtain ⟨_,q',second,hq⟩ := advance tab bot ne b
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        simp only [List.length_cons,Nat.succ.injEq,Nat.succ_le_succ_iff] at enough len
        rw [walk,ite_eq_right (Nat.ne_of_lt le),scan]
        simp only [first,second,Option.bind_eq_bind,Option.bind_some]
        split
        · rfl
        · split <;> exact ih vs p' q' hp hq len _ _ _ _ _ _ _ enough

def row (μ : Heap) (t u v : Header) (L fuel : Nat) : Option Batch := do
  if ← same μ u v then return ⟨[],false,0⟩
  walk μ t u v L fuel ⟨0,0⟩ ⟨0,0⟩ [] [] 0 zero [] 0

theorem row_eq (tab : Table μ t s) (ne : Nonerasing s)
    (top : Memory.Vector μ u w) (bot : Memory.Vector μ v z)
    (L fuel : Nat) (len : (w.map s).flatten.length = (z.map s).flatten.length)
    (enough : (w.map s).flatten.length ≤ fuel) :
    row μ t u v L fuel = some (children s L (w,z)) := by
  have hw := entry ne w 0 (Nat.zero_le _)
  have hz := entry ne z 0 (Nat.zero_le _)
  simp only [List.drop_zero] at hw hz
  by_cases eq : w = z
  · simp [row,same_exact top bot,eq,children]
  · simpa [row,same_exact top bot,eq,children,run] using
      walk_eq tab ne top bot L _ _ _ _ hw hz len [] [] 0 zero [] 0 fuel enough

end Renewal64.Stream
#print axioms Renewal64.Stream.walk_eq
#print axioms Renewal64.Stream.row_eq
