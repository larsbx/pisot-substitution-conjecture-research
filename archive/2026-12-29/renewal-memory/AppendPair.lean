import Writes
import Counter

namespace Renewal64.Stream
open Memory

def appendPair (μ : Heap) (u v : Header) (c : Counter) (a b : Letter) :
    Option (Heap × Header × Header × Counter) := do
  guard (u.ptr+u.cap*8 ≤ v.ptr ∨ v.ptr+v.cap*8 ≤ u.ptr)
  let (ν,u') ← pushLetter μ u a
  let (ξ,v') ← pushLetter ν v b
  return (ξ,u',v',pair c a b)

theorem frame_word {μ ν : Heap} {u v : Header} {x : Word} (vec : Memory.Vector μ u x)
    (apart : Apart u v.ptr v.cap) (within : v.size < v.cap)
    (frame : ∀ a, a ≠ v.ptr+v.size*8 → ν a = μ a) :
    Memory.Vector ν u x := by
  refine ⟨vec.valid,vec.size,?_⟩
  intro j hj
  have len := vec.size
  have lim := vec.valid.within
  unfold Apart at apart
  rw [frame _ (by omega)]
  exact vec.data _ hj

theorem appended {μ : Heap} {u v : Header} {x y : Word} {c : Counter}
    (left : Memory.Vector μ u x) (right : Memory.Vector μ v y)
    (pu : 0 < u.ptr) (pv : 0 < v.ptr)
    (apart : Apart u v.ptr v.cap) (su : u.size < u.cap) (sv : v.size < v.cap)
    (diff : Tracks c x y) (a b : Letter) :
    ∃ ν i j d, appendPair μ u v c a b = some (ν,i,j,d) ∧
      Memory.Vector ν i (x++[a]) ∧ Memory.Vector ν j (y++[b]) ∧
      Apart i j.ptr j.cap ∧ Tracks d (x++[a]) (y++[b]) ∧
      (d.unequal = 0 ↔ (x++[a]).Perm (y++[b])) ∧
      ∀ p, p ≠ u.ptr+u.size*8 → p ≠ v.ptr+v.size*8 → ν p = μ p := by
  obtain ⟨η,i,one,top,rfl,frame⟩ := push_ok left pu su a
  have right' := frame_word (v:=u) right (Or.symm apart) su frame
  obtain ⟨ν,j,two,bot,rfl,keep⟩ := push_ok right' pv sv b
  have ok := tracks_step diff a b
  exact ⟨ν,_,_,pair c a b,by unfold Apart at apart; simp [appendPair,guard,apart,one,two],
    frame_word (v:=v) top apart sv keep,bot,apart,ok,closes ok,
    fun p hu hv => (keep p hv).trans (frame p hu)⟩

end Renewal64.Stream
#print axioms Renewal64.Stream.frame_word
#print axioms Renewal64.Stream.appended
