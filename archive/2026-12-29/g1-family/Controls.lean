import Proof
import K4
namespace Family
deriving instance DecidableEq for Sign
set_option maxHeartbeats 0
set_option maxRecDepth 8000
-- Two fresh edges are required. The two source rows are distinct, and
-- a duplicate projection could otherwise inflate a summed count.
def plus : P := ⟨1,1,2,0,1⟩
def minus : P := ⟨1,1,-2,0,-1⟩
def ex1 : P := ⟨1,1,2,-1,0⟩
def ex2 : P := ⟨1,1,-2,1,0⟩
def has (p q : P) (a : Kind) :=
  (K4.table.lookup p).isSome && (children 4 p).contains (a,q)
theorem extras : has plus ex1 .extra && has minus ex2 .extra &&
    !has plus ex1 .old && !has minus ex2 .old := by decide +kernel

theorem mixed_zero : (⟨0,1,0,0,0⟩ : P).diag = false := by decide +kernel
theorem tangent : interior 4 ⟨0,0,1,0,0⟩ = .out := by decide +kernel
theorem unknown : interior 4 ⟨0,0,2,-1,1⟩ = .unknown := by decide +kernel
theorem omit_target : lowerBound .leaf ⟨plus,0,1,1,none⟩ (.extra,ex1) = false := by decide +kernel
theorem invalid_rank :
    valid 4 K4.table ⟨⟨0,1,0,0,0⟩,0,0,0,none⟩ = false := by decide +kernel
theorem boundary_old : occurs ⟨-1,4⟩ ⟨0,3⟩ (-1) 4 = false ∧
    occurs ⟨-1,4⟩ ⟨0,3⟩ (-1) 5 = true := by decide +kernel
theorem hist : ([0,1,2,3,4].map fun d =>
    (K4.table.rows.filter fun r => r.rank == d).length) = [3,8,24,26,6] := by decide +kernel
end Family
#print axioms Family.extras
#print axioms Family.hist
