import Caller
namespace Renewal64.Elf

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Corresponding accumulator in the inner loop. The ADD into R10 is
    executed before TEST and the provisional result is ignored on error.
    Index, memory reads and loop scheduling are external to this projection. -/
def innerBlock (guardBytes exitBytes : Bytes) (r10 r9 r15 : Int64) : Option (Option Int64) :=
  match guardBytes with
  | 0x4c::0x89::0xf8::0x4c::0x29::0xc8::0x49::0x39::0xc2::0x0f::0x9f::0xc1::
    0x48::0xff::0xc0::0x49::0x39::0xc2::0x0f::0x9c::0xc0::0x4d::0x85::0xc9::0x0f::0x98::0xc2::
    0x41::0x0f::0x9f::0xc5::0x20::0xc2::0x41::0x20::0xcd::0x41::8::0xd5::0x41::0x80::0xfd::1::
    0x0f::0x85::0x5e::0xff::0xff::0xff::[] =>
    let ax := r15 - r9
    let cl := decide (r10.toInt > ax.toInt)
    let al := decide (r10.toInt < (ax+1).toInt)
    let dl := decide (r9.toInt < 0)
    let flag := (decide (r9.toInt > 0) && cl) || (dl && al)
    match exitBytes with
    | 0x48::0x8b::0x44::0x24::0x28::0x40::0x88::0xdd::0x4d::1::0xca::0x48::1::0xe8::
      0x45::0x84::0xed::0x0f::0x85::0x44::2::0::0::[] =>
      let tmp := r10+r9
      some (if flag then none else some tmp)
    | _ => none
  | _ => none

def inner (i : Build) (a b : Int64) :=
  match i with
  | .first => innerBlock inner1 innerExit1 a b 9223372036854775807
  | .second => innerBlock inner2 innerExit2 a b 9223372036854775807

theorem inner_spec (i : Build) (a b : Int64) : inner i a b = some (add a b) := by
  rw [← inlineAdd_spec]
  cases i <;> rfl

def expand (i : Build) : List Nat → Int64 → Option Int64
  | [], acc => some acc
  | v::vs, acc => (inner i acc (Int64.ofInt v)).join.bind (expand i vs)

theorem expand_exact (i : Build) (xs : List Nat) (n : Nat) (h : n+xs.sum ≤ 99999999) :
    expand i xs (Int64.ofInt n) = some (Int64.ofInt (n+xs.sum : Nat)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.sum_cons, ← Nat.add_assoc] at h ⊢
    have ha := add_exact (Int64.ofInt n) (Int64.ofInt v)
    rw [repr64 (by unfold Fits; omega),repr64 (by unfold Fits; omega)] at ha
    have ad : add (Int64.ofInt n) (Int64.ofInt v) = some (Int64.ofInt (n+v : Nat)) := by
      have q := ha.mpr (by unfold Fits; omega)
      cases eq : add (Int64.ofInt n) (Int64.ofInt v) with
      | none => rw [eq] at q; contradiction
      | some w =>
        rw [eq, Option.map_some, Option.some.injEq] at q
        rw [Option.some.injEq, ← Int64.toInt_inj, q, repr64 (by unfold Fits; omega)]
        omega
    rw [expand,inner_spec,ad]
    exact ih (n+v) h

abbrev Rows := List (List Nat)
def cost (rs : Rows) := 2 * (rs.map List.sum).sum
theorem cost_cons (r : List Nat) (rs : Rows) :
    cost (r::rs) = 2*r.sum + cost rs := by simp [cost,Nat.mul_add]

inductive Verdict where
  | accepted (total : Int)
  | stopped (index : Nat) (total : Int)
  | fault
  deriving Repr, DecidableEq

/-- Compose the two observed block transitions on supplied image lengths.
    Index counts noncoincidence rows in the supplied order, starting at zero. -/
def walk (i : Build) (cap : Int64) : Rows → Int64 → Nat → Verdict
  | [], acc, _ => .accepted acc.toInt
  | r::rs, acc, j =>
    match expand i r 0 with
    | none => .fault
    | some n =>
      match compiledRow i acc n cap with
      | some (some (x,true)) => walk i cap rs (Int64.ofInt x) (j+1)
      | some (some (x,false)) => .stopped j x
      | _ => .fault

def validOutcome (prev cap j : Nat) (rs : Rows) : Verdict → Prop
  | .accepted x => prev + cost rs ≤ cap ∧ x = (prev + cost rs : Nat)
  | .stopped k x =>
    ∃ pre r post, rs = pre ++ r::post ∧ k = j + pre.length ∧
      prev + cost pre ≤ cap ∧ cap < prev + cost pre + 2*r.sum ∧
      x = (prev + cost pre + 2*r.sum : Nat)
  | .fault => False

theorem walk_exact (i : Build) {s l e m : Nat} (h : Budget s l e m)
    (rs : Rows) (bounded : ∀ r ∈ rs, r.sum ≤ l*m) (prev j : Nat) (hp : prev ≤ e) :
    validOutcome prev e j rs (walk i (Int64.ofInt e) rs (Int64.ofInt prev) j) := by
  have he := h.expansion
  have hs := h.single
  induction rs generalizing prev j with
  | nil =>
    change prev + 0 ≤ e ∧ (Int64.ofInt prev).toInt = ((prev+0 : Nat):Int)
    exact ⟨hp,repr64 (by unfold Fits; omega)⟩
  | cons r rs ih =>
    have hr := bounded r (by simp)
    have ex := expand_exact i r 0 (by omega)
    rw [Nat.zero_add] at ex
    change expand i r 0 = some (Int64.ofInt r.sum) at ex
    rw [walk,ex]
    dsimp only
    rw [compiled_prefix i h hp hr]
    by_cases pass : prev + 2*r.sum ≤ e
    · rw [decide_eq_true pass]
      have cast : (prev:Int) + 2*r.sum = ((prev + 2*r.sum : Nat):Int) := by omega
      rw [cast]
      have v := ih (fun x hx => bounded x (by exact List.mem_cons_of_mem r hx))
        (prev+2*r.sum) (j+1) pass
      dsimp only
      cases eq : walk i (Int64.ofInt e) rs (Int64.ofInt (prev+2*r.sum : Nat)) (j+1) with
      | fault => rw [eq] at v; exact False.elim v
      | accepted x =>
        rw [eq] at v
        simp only [validOutcome, cost_cons] at v ⊢
        omega
      | stopped k x =>
        rw [eq] at v
        obtain ⟨pre,u,post,split,hk,hpre,hover,hx⟩ := v
        refine ⟨r::pre,u,post, by rw [split]; rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp only [List.length_cons,cost_cons] <;> omega
    · rw [decide_eq_false pass]
      exact ⟨[],r,rs,rfl,rfl,hp,by change e < prev+0+2*r.sum; omega,
        by change (prev:Int)+2*r.sum = ((prev+0+2*r.sum : Nat):Int); omega⟩

end Renewal64.Elf
#print axioms Renewal64.Elf.inner_spec
#print axioms Renewal64.Elf.expand_exact
#print axioms Renewal64.Elf.cost_cons
#print axioms Renewal64.Elf.walk_exact
