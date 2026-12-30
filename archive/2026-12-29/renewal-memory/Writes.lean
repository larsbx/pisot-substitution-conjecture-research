import Memory
namespace Renewal64.Memory

/-- Allocation is supplied by the caller. Validate qword capacity and
    distinguish an empty logical payload from a full region. -/
def storageOK (r : Header) : Bool :=
  decide (r.ptr % 8 = 0 ∧ r.size ≤ r.cap ∧ r.cap < 2^63 ∧ r.ptr + r.cap*8 ≤ 2^64)

def put (μ : Heap) (addr value : Nat) : Heap :=
  fun a => if a = addr then some value else μ a

def pushLetter (μ : Heap) (r : Header) (x : Fin 3) : Option (Heap × Header) :=
  if storageOK r && decide (0 < r.ptr ∧ r.size < r.cap) then
    let addr := effective r.ptr 8 r.size 0
    some (put μ addr.toNat x.val,⟨r.ptr,(UInt64.ofNat r.size+1).toNat,r.cap⟩)
  else none

variable {μ : Heap} {r : Header} {w : Word}

theorem span_ok (v : Vector μ r w) : storageOK r = true :=
  decide_eq_true ⟨v.valid.aligned,v.valid.within,v.valid.signed,v.valid.space⟩

theorem push_ok (v : Vector μ r w) (ptr : 0 < r.ptr) (space : r.size < r.cap) (x : Fin 3) :
    ∃ ν t, pushLetter μ r x = some (ν,t) ∧ Vector ν t (w++[x]) ∧
      t = ⟨r.ptr,r.size+1,r.cap⟩ ∧ ∀ a, a ≠ r.ptr+r.size*8 → ν a = μ a := by
  have len := v.size
  have cap := v.valid.signed
  have alloc := v.valid.space
  have eq := address r.ptr 8 r.size 0 (by omega)
  have inc : (UInt64.ofNat r.size+1).toNat = r.size+1 := by
    change (UInt64.ofNat r.size + UInt64.ofNat 1).toNat = _
    rw [← UInt64.ofNat_add,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  simp only [pushLetter,span_ok v,decide_eq_true (And.intro ptr space),Bool.true_and,
    ite_true,eq,inc,Nat.add_zero]
  refine ⟨_,_,rfl,⟨⟨v.valid.aligned,rfl,space,cap,alloc⟩,by simp [len],?_⟩,rfl,?_⟩
  · intro j hj
    simp only [List.length_append,List.length_singleton] at hj
    by_cases small : j < w.length
    · rw [List.getElem_append_left small]
      have ne : r.ptr+j*8 ≠ r.ptr+r.size*8 := by omega
      simpa only [put,ite_eq_right ne] using v.data j small
    · have e : j = w.length := by omega
      subst j
      simp [put,len]
  · intro a ha
    simp [put,ha]

theorem push_full (x : Fin 3) (h : r.size = r.cap) : pushLetter μ r x = none := by
  simp [pushLetter,h]

/-- Prefix copy reads from the current heap. Preservation of unread cells
    is essential even when source and destination have different capacities. -/
def copy (src dst : Nat) (μ : Heap) : Nat → Option Heap
  | 0 => some μ
  | n+1 => do
    let ν ← copy src dst μ n
    let val ← load ν src 8 n 0
    return put ν (effective dst 8 n 0).toNat val

def Apart (r : Header) (dst cap : Nat) :=
  r.ptr+r.cap*8 ≤ dst ∨ dst+cap*8 ≤ r.ptr

theorem copy_ok (v : Vector μ r w) {dst cap : Nat} (alloc : Span dst 8 r.size cap)
    (apart : Apart r dst cap) (n : Nat) (le : n ≤ w.length) :
    ∃ ν, copy r.ptr dst μ n = some ν ∧
      (∀ j (hj : j < w.length), j < n → ν (dst+j*8) = some w[j].val) ∧
      (∀ a, a < dst ∨ dst+n*8 ≤ a → ν a = μ a) := by
  induction n with
  | zero =>
    exact ⟨μ,rfl,fun _ _ h => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ν,hv,prior,frame⟩ := ih (by omega)
    have len := v.size
    have lim := v.valid.within
    have room := alloc.within
    have endp := alloc.space
    have diff : r.ptr+n*8 < dst ∨ dst+n*8 ≤ r.ptr+n*8 := by unfold Apart at apart; omega
    have read : load ν r.ptr 8 n 0 = some w[n].val := by
      rw [v.valid.read ν (by omega) (by decide) (by decide),Nat.add_zero,frame _ diff]
      exact v.data _ le
    have eq := address dst 8 n 0 (by omega)
    simp only [copy,hv,Option.bind_eq_bind,Option.bind_some,read,eq,Nat.add_zero,Option.pure_def]
    refine ⟨_,rfl,?_,?_⟩
    · intro j hj hj'
      by_cases e : j = n
      · subst j; simp [put]
      · rw [put,ite_eq_right (by omega)]
        exact prior j hj (by omega)
    · intro a ha
      rw [put,ite_eq_right (by omega)]
      exact frame _ (by omega)

def reserve (μ : Heap) (r : Header) (dst cap : Nat) : Option (Heap × Header) := do
  let t : Header := ⟨dst,r.size,cap⟩
  guard (storageOK r && storageOK t)
  guard (0 < dst)
  guard (r.ptr+r.cap*8 ≤ dst ∨ dst+cap*8 ≤ r.ptr)
  return (← copy r.ptr dst μ r.size,t)

theorem reserve_ok (v : Vector μ r w) {dst cap : Nat} (ptr : 0 < dst) (alloc : Span dst 8 r.size cap)
    (apart : Apart r dst cap) :
    ∃ ν, reserve μ r dst cap = some (ν,⟨dst,r.size,cap⟩) ∧
      Vector ν ⟨dst,r.size,cap⟩ w ∧ Vector ν r w ∧
      ∀ a, a < dst ∨ dst+r.size*8 ≤ a → ν a = μ a := by
  obtain ⟨ν,c,data,frame⟩ := copy_ok v alloc apart r.size (Nat.le_of_eq v.size)
  have ok : storageOK ⟨dst,r.size,cap⟩ = true :=
    decide_eq_true ⟨alloc.aligned,alloc.within,alloc.signed,alloc.space⟩
  refine ⟨ν,?_,⟨alloc,v.size,fun j h => data j h (v.size.symm ▸ h)⟩,
    ⟨v.valid,v.size,?_⟩,frame⟩
  · unfold Apart at apart
    simp [reserve,span_ok v,ok,guard,ptr,apart,c]
  · intro j hj
    have len := v.size
    have lim := v.valid.within
    have room := alloc.within
    unfold Apart at apart
    rw [frame _ (by omega)]
    exact v.data j hj

theorem refuse_alias :
    (reserve (fun _ => some 0) ⟨8,1,2⟩ 16 4).isNone = true ∧
    (reserve (fun _ => some 0) ⟨8,1,2⟩ (2^64-8) 2).isNone = true ∧
    (reserve (fun _ => none) ⟨8,1,2⟩ 40 2).isNone = true ∧
    (reserve (fun _ => some 0) ⟨40,1,2⟩ 0 2).isNone = true ∧
    (pushLetter (fun _ => none) ⟨0,0,1⟩ 1).isNone = true ∧
    (pushLetter (fun _ => none) ⟨8,2,2⟩ 1).isNone = true := by decide +kernel

end Renewal64.Memory
#print axioms Renewal64.Memory.span_ok
#print axioms Renewal64.Memory.push_ok
#print axioms Renewal64.Memory.push_full
#print axioms Renewal64.Memory.copy_ok
#print axioms Renewal64.Memory.reserve_ok
#print axioms Renewal64.Memory.refuse_alias
