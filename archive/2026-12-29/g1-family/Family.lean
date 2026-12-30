import Std
/- Standalone exact certificate checker. No floats, native_decide or external libraries. -/
namespace Family
structure P where
  a : Nat
  b : Nat
  x : Int
  y : Int
  z : Int
  deriving BEq, Repr, DecidableEq

def P.zero (p : P) := p.x == 0 && p.y == 0 && p.z == 0
def P.diag (p : P) := p.a == p.b && p.zero

-- Coefficients (constant, linear, quadratic) of the two margins.
structure Q where
  c : Int
  b : Int
  a : Int
  deriving Repr

def margin (i : Nat) (x y z : Int) : Q :=
  ⟨2*z + (if i == 2 then 2 else 0), x+z + (if i == 1 then 0 else 1),
    y + (if i == 1 then 1 else 0)⟩

def left (p : P) := margin p.a p.x p.y p.z
def right (p : P) := margin p.b (-p.x) (-p.y) (-p.z)
def lower (k : Nat) : Int := if k == 1 then 2269530 else if k == 2 then 2919639 else 3689095
def den : Int := 1000000
def f (k : Nat) (x : Int) := x*x*x - (k:Int)*x*x*den - 2*x*den*den - 2*den*den*den
def bracket (k : Nat) : Bool :=
  let l := lower k
  decide ((k:Int)*den < l ∧ f k l < 0 ∧ 0 < f k (l+1))

-- On a bounded interval use the three homogenized Bernstein coefficients
-- (with the positive factor two removed from the middle by doubling its value).
def coeff (k : Nat) (q : Q) : Q :=
  if k == 4 then ⟨q.c+4*q.b+16*q.a,q.b+8*q.a,q.a⟩
  else
    let l := lower k
    let h := l+1
    let t := q.c*den*den
    let b := q.b*den
    ⟨t+b*l+q.a*l*l,2*t+b*(l+h)+2*q.a*l*h,t+b*h+q.a*h*h⟩

inductive Sign where | pos | out | unknown deriving BEq, Repr
def classify (q : Q) : Sign :=
  if q.c ≤ 0 ∧ q.b ≤ 0 ∧ q.a ≤ 0 then .out
  else if 0 ≤ q.c ∧ 0 ≤ q.b ∧ 0 ≤ q.a then .pos
  else .unknown

def interior (k : Nat) (p : P) : Sign :=
  match classify (coeff k (left p)), classify (coeff k (right p)) with
  | .pos, .pos => .pos
  | .unknown, _ | _, .unknown => .unknown
  | _, _ => .out

structure Mark where
  a : Nat
  x : Int
  y : Int
  z : Int

def letter (a : Nat) : Mark := ⟨a,0,0,0⟩
def advance (m : Mark) (a : Nat) : Mark :=
  ⟨m.a,m.x+(if a==0 then 1 else 0),m.y+(if a==1 then 1 else 0),m.z+(if a==2 then 1 else 0)⟩
def marks : List Nat → List Mark
  | [] => []
  | a::as => letter a :: (marks as).map (fun m => advance m a)
def word (k a : Nat) : List Nat :=
  if a==0 then [1] else if a==1 then 0 :: List.replicate k 1 ++ [2] else [0,0,1]
def offset (p : P) (u v : Mark) : P :=
  ⟨u.a,v.a,p.x+u.x-v.x,p.y+u.y-v.y,p.z+u.z-v.z⟩
def productMap {α β γ : Type} (xs : List α) (ys : List β) (g : α → β → γ) :=
  xs.flatMap fun x => ys.map (g x)
def seedMarks :=
  ([0,1,2] : List Nat).flatMap fun a => [0,1,2].flatMap fun b =>
    if a == b then [] else productMap (marks [a,b]) (marks [b,a]) (offset ⟨0,0,0,0,0⟩)
def literal (k : Nat) (p : P) :=
  productMap (marks (word k p.a)) (marks (word k p.b))
    (offset ⟨0,0,p.y+2*p.z,p.x+k*p.y+p.z,p.y⟩)

-- Block label, x prefix count, min and max y prefix counts (affine in k),
-- and the constant to add to the y count for the actual zero-based index.
structure Lin where
  m : Int
  c : Int
def Lin.atK (l : Lin) (k : Int) := l.m*k+l.c
structure Block where
  a : Nat
  x : Int
  lo : Lin
  hi : Lin
  shift : Int
def fixed (a : Nat) (x shift : Int) : Block := ⟨a,x,⟨0,0⟩,⟨0,0⟩,shift⟩
def blocks (a : Nat) : List Block :=
  if a==0 then [fixed 1 0 0] else if a==1 then
    [fixed 0 0 0,⟨1,1,⟨0,0⟩,⟨1,-1⟩,1⟩,⟨2,1,⟨1,0⟩,⟨1,0⟩,1⟩]
  else [fixed 0 0 0,fixed 0 1 1,fixed 1 2 2]
def endpoint (p : P) (u v : Lin) : Lin := ⟨p.y+u.m-v.m,p.x+p.z+u.c-v.c⟩
def target (p : P) (u v : Block) (n : Int) : P :=
  ⟨u.a,v.a,p.y+2*p.z+u.x-v.x,n,p.y⟩

def occurs (l h : Lin) (n k : Int) := decide (l.atK k ≤ n ∧ n ≤ h.atK k)
def persists (l h : Lin) (n : Int) :=
  occurs l h n 5 && decide (l.m ≤ 0 ∧ 0 ≤ h.m)
def excluded (l h : Lin) (n : Int) :=
  decide ((n < l.atK 5 ∧ 0 ≤ l.m) ∨ (h.atK 5 < n ∧ h.m ≤ 0))

theorem atFive (a : Lin) (k : Int) : a.atK k = a.atK 5 + a.m * (k-5) := by
  unfold Lin.atK
  rw [Int.mul_sub]
  omega

theorem alwaysOccurs {l h : Lin} {n k : Int} (hk : 5 ≤ k)
    (hp : persists l h n = true) : occurs l h n k = true := by
  simp [persists, occurs] at hp
  have h1 := Int.mul_nonpos_of_nonpos_of_nonneg hp.2.1 (show 0 ≤ k-5 by omega)
  have h2 := Int.mul_nonneg hp.2.2 (show 0 ≤ k-5 by omega)
  simp only [occurs, decide_eq_true_eq, atFive l k, atFive h k]
  omega

theorem neverOccurs {l h : Lin} {n k : Int} (hk : 5 ≤ k)
    (hp : excluded l h n = true) : occurs l h n k = false := by
  simp [excluded] at hp
  simp only [occurs, decide_eq_false_iff_not, atFive l k, atFive h k]
  rcases hp with hp | hp
  · have := Int.mul_nonneg hp.2 (show 0 ≤ k-5 by omega)
    omega
  · have := Int.mul_nonpos_of_nonpos_of_nonneg hp.2 (show 0 ≤ k-5 by omega)
    omega

-- All literal realizations, including when both choices come from the run.
theorem difference_iff (a b c d t : Int) (hab : a ≤ b) (hcd : c ≤ d) :
    (∃ i j : Int, a ≤ i ∧ i ≤ b ∧ c ≤ j ∧ j ≤ d ∧ i-j=t) ↔ a-d ≤ t ∧ t ≤ b-c := by
  constructor
  · rintro ⟨i,j,hi,hj,hc,hd,he⟩
    omega
  · intro ht
    exact ⟨max a (c+t), max a (c+t)-t, by omega⟩

inductive Kind where | skip | old | extra | bad deriving BEq, Repr
def concreteKind (k : Nat) (p : P) : Kind :=
  match interior k p with
  | .pos => .old
  | .out => .skip
  | .unknown => .bad

def slice (l h : Lin) (q : P) : Kind :=
  let n := q.y
  if !occurs l h n 4 && excluded l h n then .skip
  else match interior 4 q with
    | .out => .skip
    | .unknown => .bad
    | .pos => if persists l h n then (if occurs l h n 4 then .old else .extra) else .bad

def band (p : P) (u v : Block) : List (Kind × P) :=
  let t := target p u v
  let l := endpoint p u.lo v.hi
  let h := endpoint p u.hi v.lo
  -- Negative tail excluded by left margin, positive tail by right.
  if classify (coeff 4 (left (t (-3)))) == .out &&
     classify (coeff 4 (right (t 3))) == .out then
    [-2,-1,0,1,2].map fun n => (slice l h (t n),t n)
  else [(.bad,p)]
def children (k : Nat) (p : P) : List (Kind × P) :=
  if k == 4 then (productMap (blocks p.a) (blocks p.b) (band p)).flatten
  else (literal k p).map fun q => (concreteKind k q,q)

-- A predecessor is required unless the row is an actual strict seed.
structure Row where
  p : P
  reach : Nat
  zrank : Nat
  rank : Nat
  parent : Option P
  deriving Repr
def key (p : P) : Int := ((((p.a:Int)*3+p.b)*32+p.x)*32+p.y)*32+p.z

inductive Tree where
  | leaf
  | node (l : Tree) (r : Row) (h : Tree)
def Tree.lookup (p : P) : Tree → Option Row
  | .leaf => none
  | .node l r h =>
    if key p < key r.p then l.lookup p
    else if key r.p < key p then h.lookup p
    else if p == r.p then some r else none

def Tree.rows : Tree → List Row
  | .leaf => []
  | .node l r h => l.rows ++ r :: h.rows
def Tree.sorted (lo hi : Int) : Tree → Bool
  | .leaf => true
  | .node l r h =>
    let i := key r.p
    decide (lo < i ∧ i < hi) && l.sorted lo i && h.sorted i hi

def seedsOK (k : Nat) (t : Tree) : Bool :=
  seedMarks.length == 24 && seedMarks.all fun p =>
    match interior k p with
    | .unknown => false
    | .out => true
    | .pos => (t.lookup p).isSome

def reachable (k : Nat) (t : Tree) (r : Row) : Bool :=
  match r.parent with
  | none => r.reach == 0 && seedMarks.contains r.p
  | some q =>
    match t.lookup q with
    | none => false
    | some v => r.reach == v.reach+1 &&
      (children k q).any (fun e => e.1 == .old && e.2 == r.p)

def lowerBound (t : Tree) (r : Row) (e : Kind × P) : Bool :=
  match e.1 with
  | .bad => false
  | .skip => true
  | _ =>
    match t.lookup e.2 with
    | none => false
    | some v => decide (r.rank ≤ v.rank+1 ∧ r.zrank ≤ v.zrank+1)

def falls (t : Tree) (d : Row → Nat) (r : Row) (e : Kind × P) : Bool :=
  e.1 == .old && match t.lookup e.2 with
    | some v => d r == d v + 1
    | none => false

def valid (k : Nat) (t : Tree) (r : Row) : Bool :=
  let es := children k r.p
  decide (r.p.a < 3 ∧ r.p.b < 3) && interior k r.p == .pos &&
  reachable k t r && es.all (lowerBound t r) &&
  ((r.rank == 0) == r.p.diag) && ((r.zrank == 0) == r.p.zero) &&
  (r.rank == 0 || es.any (falls t Row.rank r)) &&
  (r.zrank == 0 || es.any (falls t Row.zrank r))

def sizeAt (k : Nat) (r : Row) (kind : Kind) :=
  (((children k r.p).filter fun e => e.1 == kind).map Prod.snd).eraseDups.length

def totals (k : Nat) (rows : List Row) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (rows.length, (rows.map Row.zrank).foldl max 0, (rows.map Row.rank).foldl max 0,
    (rows.map (fun r => sizeAt k r .old)).sum, (rows.map (fun r => sizeAt k r .extra)).sum,
    (rows.map fun r => (blocks r.p.a).length * (blocks r.p.b).length).sum)

def check (k : Nat) (t : Tree) :=
  decide (1 ≤ k ∧ k ≤ 4) && (k == 4 || bracket k) &&
  t.sorted (-1000000) 1000000 && seedsOK k t && t.rows.all (valid k t)

end Family
