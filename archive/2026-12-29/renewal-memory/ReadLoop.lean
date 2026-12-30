import Memory
namespace Renewal64.Memory
open Renewal64.Elf

variable {μ : Heap} {u v t g : Header} {s : Sigma} {ps : List State} {x y : Word}

/-- Scan the common length, stopping at the first mismatch. -/
def sameFrom (μ : Heap) (u v : Header) : Nat → Nat → Option Bool
  | 0,_ => some true
  | n+1,j => do
    let a ← load μ u.ptr 8 j 0
    let b ← load μ v.ptr 8 j 0
    if a = b then sameFrom μ u v n (j+1) else some false

def same (μ : Heap) (u v : Header) :=
  if u.size = v.size then sameFrom μ u v u.size 0 else some false

theorem same_suffix (a : Vector μ u x) (b : Vector μ v y) (n j : Nat)
    (hx : j+n = x.length) (hy : j+n = y.length) :
    sameFrom μ u v n j = some (decide (x.drop j = y.drop j)) := by
  induction n generalizing j with
  | zero =>
    have ex : x.length ≤ j := by omega
    have ey : y.length ≤ j := by omega
    simp [sameFrom,List.drop_eq_nil_of_le ex,List.drop_eq_nil_of_le ey]
  | succ n ih =>
    have lx : j < x.length := by omega
    have ly : j < y.length := by omega
    rw [sameFrom,letter a lx,letter b ly,List.drop_eq_getElem_cons lx,List.drop_eq_getElem_cons ly]
    simp only [List.cons.injEq,Option.bind_eq_bind,Option.bind_some]
    by_cases e : x[j] = y[j]
    · simp [e,ih (j+1) (by omega) (by omega)]
    · have ne : x[j].val ≠ y[j].val := fun h => e (Fin.ext h)
      simp [ne,e]

theorem same_exact (a : Vector μ u x) (b : Vector μ v y) :
    same μ u v = some (decide (x = y)) := by
  rw [same,a.size,b.size]
  by_cases e : x.length = y.length
  · simpa [e] using same_suffix a b y.length 0 (by omega) (by omega)
  · simp [e,show x ≠ y from fun h => e (congrArg List.length h)]

def lengths (s : Sigma) (w : Word) := w.map fun a => (s a).length

def accumulate (μ : Heap) (t : Header) (i : Build) (u : Header) :
    Nat → Nat → Int64 → Option Int64
  | 0,_,acc => some acc
  | n+1,j,acc => do
    let a ← load μ u.ptr 8 j 0
    let val ← readSize μ t a
    let next ← (inner i acc (Int64.ofInt val)).join
    accumulate μ t i u n (j+1) next

theorem accumulate_exact (tab : Table μ t s) (a : Vector μ u x) (i : Build)
    (n j : Nat) (h : j+n = x.length) (acc : Int64) :
    accumulate μ t i u n j acc = expand i (lengths s (x.drop j)) acc := by
  induction n generalizing j acc with
  | zero => simp [accumulate,lengths,List.drop_eq_nil_of_le (show x.length ≤ j by omega),expand]
  | succ n ih =>
    have lt : j < x.length := by omega
    rw [accumulate,letter a lt,List.drop_eq_getElem_cons lt]
    simp only [Option.bind_eq_bind,Option.bind_some,image_read tab,lengths,List.map_cons,expand]
    cases (inner i acc (Int64.ofInt (s x[j]).length)).join with
    | none => rfl
    | some r => exact ih (j+1) (by omega) r

def rowsOf (s : Sigma) : List State → Rows
  | [] => []
  | p::tail => if p.1 = p.2 then rowsOf s tail else lengths s p.1 :: rowsOf s tail

/-- The physical index j advances at every step. The charged row index k
    advances only for a noncoincidence that passed the cap. -/
def scan (μ : Heap) (g t : Header) (i : Build) (cap : Int64) :
    Nat → Nat → Int64 → Nat → Verdict
  | 0,_,acc,_ => .accepted acc.toInt
  | n+1,j,acc,k =>
    match readPair μ g j with
    | none => .fault
    | some (a,b) =>
      match same μ a b with
      | none => .fault
      | some true => scan μ g t i cap n (j+1) acc k
      | some false =>
        match accumulate μ t i a a.size 0 0 with
        | none => .fault
        | some v =>
          match compiledRow i acc v cap with
          | some (some (total,true)) => scan μ g t i cap n (j+1) (Int64.ofInt total) (k+1)
          | some (some (total,false)) => .stopped k total
          | _ => .fault

theorem scan_exact (tab : Table μ t s) (gr : Graph μ g ps) (i : Build) (cap : Int64)
    (n j : Nat) (h : j+n = ps.length) (acc : Int64) (k : Nat) :
    scan μ g t i cap n j acc k = walk i cap (rowsOf s (ps.drop j)) acc k := by
  induction n generalizing j acc k with
  | zero => simp [scan,List.drop_eq_nil_of_le (show ps.length ≤ j by omega),rowsOf,walk]
  | succ n ih =>
    have lt : j < ps.length := by omega
    obtain ⟨a,b,r,top,bot⟩ := pair_read gr lt
    have step := ih (j+1) (by omega)
    rw [scan,r,List.drop_eq_getElem_cons lt,rowsOf]
    by_cases eq : ps[j].1 = ps[j].2
    · simp [same_exact top bot,eq,step]
    · have ex := accumulate_exact tab top i a.size 0 (by rw [Nat.zero_add,top.size]) 0
      rw [List.drop_zero] at ex
      simp only [same_exact top bot,decide_eq_false eq,ite_eq_right eq,ex,walk,step]
      cases expand i (lengths s ps[j].1) 0 with
      | none => rfl
      | some val =>
        cases compiledRow i acc val cap with
        | none => rfl
        | some z =>
          cases z with
          | none => rfl
          | some z => rcases z with ⟨_,_|_⟩ <;> rfl

def execute (μ : Heap) (g t : Header) (i : Build) (cap : Int64) :=
  scan μ g t i cap g.size 0 0 0

theorem execute_exact (tab : Table μ t s) (gr : Graph μ g ps) (i : Build) (cap : Int64) :
    execute μ g t i cap = walk i cap (rowsOf s ps) 0 0 := by
  simpa [execute] using scan_exact tab gr i cap g.size 0 (by rw [Nat.zero_add,gr.size]) 0 0

theorem full_budget (tab : Table μ t s) (gr : Graph μ g ps) (i : Build)
    {S L E M : Nat} (budget : Budget S L E M)
    (short : ∀ p ∈ ps, p.1.length ≤ L) (width : ∀ a, (s a).length ≤ M) :
    validOutcome 0 E 0 (rowsOf s ps) (execute μ g t i (Int64.ofInt E)) := by
  have aux (w : Word) : (lengths s w).sum ≤ w.length*M := by
    induction w with
    | nil => simp [lengths]
    | cons a w ih =>
      change (s a).length + (lengths s w).sum ≤ (w.length+1)*M
      rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (width a)
  have bound : ∀ r ∈ rowsOf s ps, r.sum ≤ L*M := by
    clear gr
    induction ps with
    | nil => simp [rowsOf]
    | cons p ps ih =>
      have tail := ih (fun q h => short q (List.mem_cons_of_mem _ h))
      rw [rowsOf]
      split
      · exact tail
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact Nat.le_trans (aux p.1) (Nat.mul_le_mul_right M (short p List.mem_cons_self))
      · exact tail r hr
  rw [execute_exact tab gr]
  exact walk_exact i budget _ bound 0 0 (Nat.zero_le _)

end Renewal64.Memory
#print axioms Renewal64.Memory.same_suffix
#print axioms Renewal64.Memory.same_exact
#print axioms Renewal64.Memory.accumulate_exact
#print axioms Renewal64.Memory.scan_exact
#print axioms Renewal64.Memory.execute_exact
#print axioms Renewal64.Memory.full_budget
