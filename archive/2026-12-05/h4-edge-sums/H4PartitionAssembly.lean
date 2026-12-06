/- Finite concatenation of strictly ordered, labelled geometric intervals.
   This is independent of the substitution and of the cocycle. -/
import H4FlapAlignment
set_option autoImplicit false

namespace Psc.H4PartitionAssembly
open Psc.H4AlignedBinding Psc.H4Cech Psc.H4Cech.Cover

variable {Y : Type*} [TopologicalSpace Y] (U : Cover Y) (g : ℝ → Y)

/-- An interval chain with explicit endpoint labels and literal step list.
    Zero intervals are allowed only when both endpoint data agree. -/
structure Chain (l r : ℝ) (a b : Fin U.n) where
  count : ℕ
  time : ℕ → ℝ
  label : ℕ → Fin U.n
  start : time 0 = l
  finish : time count = r
  first : label 0 = a
  last : label count = b
  strict : ∀ i j : ℕ, i<j → j≤count → time i<time j
  inside : ∀ j<count, ∀ x : ℝ, time j<x → x<time (j+1) →
    g x ∈ U.sets (label j) ∧ g x ∈ U.sets (label (j+1))

variable {U g}

def single {l r : ℝ} {a b : Fin U.n} (h : l<r)
    (hg : ∀ x : ℝ, l<x → x<r → g x ∈ U.sets a ∧ g x ∈ U.sets b) :
    Chain U g l r a b where
  count := 1
  time i := if i=0 then l else r
  label i := if i=0 then a else b
  start := by simp
  finish := by simp
  first := by simp
  last := by simp
  strict := by
    intro i j hij hj
    have hi : i=0 := by omega
    have hj' : j=1 := by omega
    simpa [hi,hj'] using h
  inside := by
    intro j hj x hl hr
    have h0 : j=0 := by omega
    subst j
    simp only [if_pos rfl, Nat.zero_add, Nat.reduceAdd, Nat.one_ne_zero, if_false] at hl hr ⊢
    exact hg x hl hr

def singleton {l : ℝ} (a : Fin U.n) : Chain U g l l a a where
  count := 0
  time _ := l
  label _ := a
  start := rfl
  finish := rfl
  first := rfl
  last := rfl
  strict := by omega
  inside := by omega

theorem time_le_end {l r : ℝ} {a b : Fin U.n} (A : Chain U g l r a b)
    (i : ℕ) (hi : i≤A.count) : A.time i≤r := by
  rcases lt_or_eq_of_le hi with h|h
  · exact (A.strict i A.count h le_rfl).le.trans (le_of_eq A.finish)
  · rw [h,A.finish]

theorem start_le_time {l r : ℝ} {a b : Fin U.n} (A : Chain U g l r a b)
    (i : ℕ) (hi : i≤A.count) : l≤A.time i := by
  by_cases h : i=0
  · rw [h,A.start]
  · exact (le_of_eq A.start.symm).trans (A.strict 0 i (by omega) hi).le

/-- Concatenation keeps the shared endpoint once. Both strictness and actual
    cover membership survive, including chains of one or zero intervals. -/
def append {l m r : ℝ} {a b c : Fin U.n}
    (A : Chain U g l m a b) (B : Chain U g m r b c) : Chain U g l r a c where
  count := A.count+B.count
  time i := if i≤A.count then A.time i else B.time (i-A.count)
  label i := if i≤A.count then A.label i else B.label (i-A.count)
  start := by simp [A.start]
  first := by simp [A.first]
  finish := by
    by_cases h : B.count=0
    · have hh : m=r := B.start.symm.trans (by simpa [h] using B.finish)
      simp [h,A.finish,hh]
    · have hn : ¬ A.count+B.count≤A.count := by omega
      rw [if_neg hn,Nat.add_sub_cancel_left,B.finish]
  last := by
    by_cases h : B.count=0
    · have hh : b=c := B.first.symm.trans (by simpa [h] using B.last)
      simp [h,A.last,hh]
    · have hn : ¬ A.count+B.count≤A.count := by omega
      rw [if_neg hn,Nat.add_sub_cancel_left,B.last]
  strict := by
    intro i j hij hj
    by_cases h : j≤A.count
    · rw [if_pos (by omega : i≤A.count),if_pos h]
      exact A.strict i j hij h
    · rw [if_neg h]
      by_cases hi : i≤A.count
      · rw [if_pos hi]
        have hB := B.strict 0 (j-A.count) (by omega) (by omega)
        rw [B.start] at hB
        exact (time_le_end A i hi).trans_lt hB
      · rw [if_neg hi]
        exact B.strict _ _ (by omega) (by omega)
  inside := by
    intro j hj x hl hr
    by_cases h : j+1≤A.count
    · simp only [if_pos h,if_pos (by omega : j≤A.count)] at hl hr ⊢
      exact A.inside j (by omega) x hl hr
    · by_cases he : j=A.count
      · subst j
        simp only [if_pos le_rfl,if_neg h,A.finish,A.last] at hl hr ⊢
        have hb : 0<B.count := by omega
        have hidx : A.count+1-A.count=1 := by omega
        rw [hidx] at hr ⊢
        have hlo : B.time 0<x := by rw [B.start]; exact hl
        simpa [B.first] using B.inside 0 hb x hlo hr
      · have hleft : ¬ j≤A.count := by omega
        simp only [if_neg hleft,if_neg h] at hl hr ⊢
        have hidx : j+1-A.count=(j-A.count)+1 := by omega
        rw [hidx] at hr ⊢
        exact B.inside (j-A.count) (by omega) x hl hr

/-- No pauses are lost or created by concatenation, except the explicitly
    erased diagonal transitions. -/
theorem erasePauses_append {ι : Type*} [DecidableEq ι] (w z : List (ι × ι)) :
    erasePauses (w++z) = erasePauses w ++ erasePauses z := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i,j⟩
    by_cases h : i=j <;> simp [erasePauses,h,ih]

theorem walkSteps_congr_prefix {ι : Type*} (a b : ℕ → ι) (n : ℕ)
    (h : ∀ i≤n, a i=b i) : walkSteps a n=walkSteps b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walkSteps]
    rw [ih (fun i hi => h i (by omega)),h n (by omega),h (n+1) le_rfl]

theorem walkSteps_shift {ι : Type*} (a : ℕ → ι) (m n : ℕ) :
    walkSteps a (m+n) = walkSteps a m ++ walkSteps (fun j => a (m+j)) n := by
  induction n with
  | zero => simp [walkSteps]
  | succ n ih =>
    rw [show m+(n+1)=m+n+1 by omega,walkSteps,ih,walkSteps,List.append_assoc,Nat.add_assoc]

theorem append_steps {l m r : ℝ} {a b c : Fin U.n}
    (A : Chain U g l m a b) (B : Chain U g m r b c) :
    walkSteps (append A B).label (append A B).count =
      walkSteps A.label A.count ++ walkSteps B.label B.count := by
  change walkSteps (fun i => if i≤A.count then A.label i else B.label (i-A.count))
    (A.count+B.count)=_
  rw [walkSteps_shift]
  congr 1
  · apply walkSteps_congr_prefix
    intro i hi
    simp [hi]
  · apply walkSteps_congr_prefix
    intro i hi
    by_cases h : i=0
    · subst i
      simp [A.last,B.first]
    · have hn : ¬ A.count+i≤A.count := by omega
      simp [hn]

/-- Ordered step commitment attached to a chain; it is a literal list,
    not a cohomology-class equality. -/
def Cert (l r : ℝ) (a b : Fin U.n) (w : List (Fin U.n × Fin U.n)) :=
  { A : Chain U g l r a b // erasePauses (walkSteps A.label A.count) = w }

def certAppend {l m r : ℝ} {a b c : Fin U.n} {w z : List (Fin U.n × Fin U.n)}
    (A : Cert (U:=U) (g:=g) l m a b w) (B : Cert (U:=U) (g:=g) m r b c z) :
    Cert (U:=U) (g:=g) l r a c (w++z) :=
  ⟨append A.1 B.1,by rw [append_steps,erasePauses_append,A.2,B.2]⟩

def certPause {l r : ℝ} (a : Fin U.n) (h : l<r)
    (hg : ∀ x : ℝ, l<x → x<r → g x ∈ U.sets a) :
    Cert (U:=U) (g:=g) l r a a [] :=
  ⟨single h (fun x hl hr => ⟨hg x hl hr,hg x hl hr⟩),by simp [single,walkSteps,erasePauses]⟩

end Psc.H4PartitionAssembly
