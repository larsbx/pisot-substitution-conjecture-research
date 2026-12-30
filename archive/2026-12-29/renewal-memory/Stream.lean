import Counter

namespace Renewal64.Stream
open Memory

def cut (L : Nat) : List State → List State × Bool
  | [] => ([],false)
  | p::ps => if p.1.length ≤ L then
      let rest := cut L ps
      (p::rest.1,rest.2)
    else ([],true)

structure Batch where
  children : List State
  over : Bool
  read : Nat
  deriving DecidableEq

def Batch.view (r : Batch) := (r.children,r.over)

def orient (p : State) : State := if p.2 < p.1 then p.swap else p

/-- The failing read never enters either pending buffer. -/
def scan (L : Nat) : Word → Word → Word → Word → Nat → Counter → List State → Nat → Batch
  | a::u,b::v,x,y,n,c,acc,r =>
    if n = L then ⟨acc.reverse,true,r+1⟩
    else
      let next := pair c a b
      if next.unequal = 0 then
        scan L u v [] [] 0 next (orient ((a::x).reverse,(b::y).reverse)::acc) (r+1)
      else scan L u v (a::x) (b::y) (n+1) next acc (r+1)
  | _,_,_,_,_,_,acc,r => ⟨acc.reverse,false,r⟩

def run (L : Nat) (u v : Word) := scan L u v [] [] 0 zero [] 0

def fits (s : Sigma) (L : Nat) : Word → Nat → Bool
  | [],_ => true
  | a::u,n => if (s a).length > L-n then false else fits s L u (n+(s a).length)

theorem fits_iff (s : Sigma) (L : Nat) (u : Word) (n : Nat) (h : n ≤ L) :
    fits s L u n = true ↔ n + (u.flatMap s).length ≤ L := by
  induction u generalizing n with
  | nil => simpa [fits]
  | cons a u ih =>
    rw [fits,List.flatMap_cons,List.length_append]
    split
    · simp; omega
    · rw [ih _ (by omega)]
      omega

theorem read_bound (L : Nat) (u v x y : Word) (n : Nat) (c : Counter) (acc : List State) (r : Nat) :
    (scan L u v x y n c acc r).read ≤ r + u.length := by
  induction u generalizing v x y n c acc r with
  | nil => cases v <;> simp [scan]
  | cons a u ih =>
    cases v with
    | nil => simp [scan]
    | cons b v =>
      rw [scan]
      simp only [List.length_cons]
      split
      · simp
      · split <;> apply Nat.le_trans (ih _ _ _ _ _ _ _) <;> omega

def children (s : Sigma) (L : Nat) (p : State) : Batch :=
  if p.1 = p.2 then ⟨[],false,0⟩ else run L ((p.1.map s).flatten) ((p.2.map s).flatten)

theorem fits_run (L : Nat) (u v x y : Word) (n : Nat) (c : Counter) (acc : List State) (r : Nat)
    (len : u.length = v.length) (ok : n + u.length ≤ L) :
    (scan L u v x y n c acc r).over = false ∧ (scan L u v x y n c acc r).read = r+u.length := by
  induction u generalizing v x y n c acc r with
  | nil => cases v <;> simp [scan]
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at len ok ⊢
      rw [scan,ite_eq_right (show n ≠ L by omega)]
      simp only [show r + (u.length+1) = r+1+u.length by omega]
      split <;> apply ih <;> omega

theorem cutoff :
    run 2 [0,0,0,1,1] [0,1,1,0,0] = ⟨[([0],[0])],true,4⟩ ∧
    run 4 [0,0,0,1,1] [0,1,1,0,0] = ⟨[([0],[0]),([0,0,1,1],[1,1,0,0])],false,5⟩ := by
  decide +kernel

end Renewal64.Stream
#print axioms Renewal64.Stream.fits_iff
#print axioms Renewal64.Stream.read_bound
#print axioms Renewal64.Stream.fits_run
#print axioms Renewal64.Stream.cutoff
