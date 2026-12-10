/- Small kernel-reducible refusal controls. Larger exact bounded controls
are independent position-combination and canonical Mojo tests. -/
import C4UnitPeriodicGate
set_option autoImplicit false
namespace Psc.C4UnitLeadingControls
open Psc.Binomial Psc.Reduction Psc.C4RawLeadingDefect
open Psc.C4TensorSpectrum Psc.C4UnitTensor

def plus : Fin 3 → List (Fin 3) :=
  fun a => if a = 0 then [0,1] else if a = 1 then [1,2] else [0,2,1]

def repeatChild : List (Fin 3) × List (Fin 3) := ([1,0,2],[2,1,0])
def inventory : List (List (Fin 3) × List (Fin 3)) :=
  [([0],[0]),repeatChild,repeatChild,([1],[1])]

theorem actual_repeated_children :
    red (subst plus [0,2,2]) (subst plus [2,2,0])=inventory := by decide

theorem omitted_child_refused :
    red (subst plus [0,2,2]) (subst plus [2,2,0]) ≠
      [([0],[0]),repeatChild,([1],[1])] := by decide

theorem reordered_child_refused :
    red (subst plus [0,2,2]) (subst plus [2,2,0]) ≠
      [repeatChild,([0],[0]),repeatChild,([1],[1])] := by decide

theorem productive_inventory_not_strict :
    ([0],[0]) ∈ red (subst plus [0,2,2]) (subst plus [2,2,0]) := by decide

theorem repeated_positions :
    ([0,0,1,0] : List (Fin 3)).sublists'.count [0,0] = 3 := by decide

def i3 : TensorIndex 3 := (0,1,2,())
def i4 : TensorIndex 4 := (0,0,1,2,())
def i5 : TensorIndex 5 := (0,0,1,1,2,())

theorem cubic_shape : counts 3 i3 0=1 ∧ counts 3 i3 1=1 ∧ counts 3 i3 2=1 := by decide

theorem quartic_shape : counts 4 i4 0=2 ∧ counts 4 i4 1=1 ∧ counts 4 i4 2=1 := by decide

theorem quintic_shape : counts 5 i5 0=2 ∧ counts 5 i5 1=2 ∧ counts 5 i5 2=1 := by decide

end Psc.C4UnitLeadingControls
