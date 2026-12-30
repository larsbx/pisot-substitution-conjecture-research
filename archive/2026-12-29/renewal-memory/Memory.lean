import Loop

namespace Renewal64.Memory
open Renewal64.Elf

abbrev Heap := Nat → Option Nat
abbrev Word := List (Fin 3)
abbrev State := Word × Word
abbrev Sigma := Fin 3 → Word

def effective (base stride j disp : Nat) : UInt64 :=
  UInt64.ofNat base + UInt64.ofNat j * UInt64.ofNat stride + UInt64.ofNat disp

def load (μ : Heap) (base stride j disp : Nat) : Option Nat :=
  let p := effective base stride j disp
  if p.toNat = base+j*stride+disp ∧ p.toNat % 8 = 0 then μ p.toNat else none

theorem address (b s j d : Nat) (h : b+j*s+d+8 ≤ 2^64) :
    (effective b s j d).toNat = b+j*s+d := by
  unfold effective
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

structure Span (base stride len cap : Nat) : Prop where
  aligned : base % 8 = 0
  multiple : stride % 8 = 0
  within : len ≤ cap
  signed : cap < 2^63
  space : base + cap*stride ≤ 2^64

theorem Span.read {base stride len cap : Nat} (h : Span base stride len cap)
    (μ : Heap) {j d : Nat} (hj : j < len) (hd : d+8 ≤ stride) (ha : d%8 = 0) :
    load μ base stride j d = μ (base+j*stride+d) := by
  have hh := Nat.mul_le_mul_right stride (Nat.le_trans hj h.within)
  rw [Nat.succ_mul] at hh
  have bound := h.space
  have fit := address base stride j d (by omega)
  have align : (base+j*stride+d)%8 = 0 := by
    simp [Nat.add_mod,Nat.mul_mod,h.aligned,h.multiple,ha]
  simp only [load,fit,align,and_self,ite_true]

structure Header where
  ptr : Nat
  size : Nat
  cap : Nat

def readHeader (μ : Heap) (base stride j d : Nat) : Option Header := do
  return ⟨← load μ base stride j d, ← load μ base stride j (d+8),
    ← load μ base stride j (d+16)⟩

structure HeaderAt (μ : Heap) (a : Nat) (r : Header) : Prop where
  ptr : μ a = some r.ptr
  size : μ (a+8) = some r.size
  cap : μ (a+16) = some r.cap

theorem header_read {μ : Heap} {b s n c j d : Nat} {r : Header} (span : Span b s n c)
    (hj : j < n) (hd : d+24 ≤ s) (ha : d%8 = 0) (h : HeaderAt μ (b+j*s+d) r) :
    readHeader μ b s j d = some r := by
  simp only [readHeader,span.read μ hj (d:=d) (by omega) ha,
    span.read μ hj (d:=d+8) (by omega) (by omega),
    span.read μ hj (d:=d+16) (by omega) (by omega),
    ← Nat.add_assoc,h.ptr,h.size,h.cap]
  rfl

structure Vector (μ : Heap) (r : Header) (w : Word) : Prop where
  valid : Span r.ptr 8 r.size r.cap
  size : r.size = w.length
  data : ∀ j (h : j < w.length), μ (r.ptr+j*8) = some w[j].val

theorem letter {μ : Heap} {r : Header} {w : Word} (rep : Vector μ r w)
    {j : Nat} (hj : j < w.length) :
    load μ r.ptr 8 j 0 = some w[j].val := by
  rw [rep.valid.read μ (rep.size.symm ▸ hj) (by decide) (by decide)]
  exact rep.data j hj

structure Table (μ : Heap) (t : Header) (sigma : Sigma) : Prop where
  valid : Span t.ptr 24 t.size t.cap
  size : t.size = 3
  entries : ∀ a, ∃ r, HeaderAt μ (t.ptr+a.val*24) r ∧ Vector μ r (sigma a)

structure Graph (μ : Heap) (g : Header) (ps : List State) : Prop where
  valid : Span g.ptr 48 g.size g.cap
  size : g.size = ps.length
  entries : ∀ j (h : j < ps.length), ∃ u v,
    HeaderAt μ (g.ptr+j*48) u ∧ HeaderAt μ (g.ptr+j*48+24) v ∧
    Vector μ u ps[j].1 ∧ Vector μ v ps[j].2

def readPair (μ : Heap) (g : Header) (j : Nat) : Option (Header × Header) := do
  if j ≥ g.size then none
  else return (← readHeader μ g.ptr 48 j 0, ← readHeader μ g.ptr 48 j 24)

theorem pair_read {μ : Heap} {g : Header} {ps : List State} (gr : Graph μ g ps)
    {j : Nat} (h : j < ps.length) :
    ∃ u v, readPair μ g j = some (u,v) ∧ Vector μ u ps[j].1 ∧ Vector μ v ps[j].2 := by
  obtain ⟨u,v,hu,hv,au,av⟩ := gr.entries j h
  have hj : j < g.size := by rw [gr.size]; exact h
  refine ⟨u,v,?_,au,av⟩
  simp [readPair,Nat.not_le_of_lt hj,
    header_read (d:=0) gr.valid hj (by decide) (by decide) hu,
    header_read (d:=24) gr.valid hj (by decide) (by decide) hv]

def readSize (μ : Heap) (t : Header) (a : Nat) : Option Nat :=
  if a < 3 then load μ t.ptr 24 a 8 else none

theorem image_read {μ : Heap} {t : Header} {s : Sigma} (tab : Table μ t s) (a : Fin 3) :
    readSize μ t a.val = some (s a).length := by
  obtain ⟨r,h,v⟩ := tab.entries a
  have ha : a.val < t.size := by rw [tab.size]; exact a.isLt
  rw [readSize,ite_eq_left a.isLt,tab.valid.read μ ha (by decide) (by decide),h.size,v.size]

theorem rejected :
    load (fun _ => some 0) (2^64-8) 8 1 0 = none ∧
    load (fun _ => some 0) 9 8 0 0 = none ∧
    load (fun _ => none) 8 8 0 0 = none := by decide +kernel

end Renewal64.Memory
#print axioms Renewal64.Memory.address
#print axioms Renewal64.Memory.Span.read
#print axioms Renewal64.Memory.header_read
#print axioms Renewal64.Memory.letter
#print axioms Renewal64.Memory.pair_read
#print axioms Renewal64.Memory.image_read
#print axioms Renewal64.Memory.rejected
