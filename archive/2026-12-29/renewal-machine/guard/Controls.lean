import Loop
namespace Renewal64.Elf

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Mutate JBE, its taken offset, the caller comparison and the inlined SETG.
    The interpreter must distinguish an unsupported program from overflow. -/
theorem mutations :
    interpret (image2.set 95 0x77) 2 3 = .unsupported ∧
    interpret (image2.set 96 0x1c) 2 3 = .unsupported ∧
    capBlock (first2.set 88 0x7f) (.ret false 6) 6 = none ∧
    sumBlock (check2.set 18 0x9e) 1 2 9223372036854775807 = none := by
  decide +kernel

theorem controls :
    compiledCap .first 53 4 211 = some false ∧
    compiledCap .second 53 4 212 = some true ∧
    compiledRow .first 5762 1 5764 = some (some (5764,true)) ∧
    compiledRow .second 5762 1 5763 = some (some (5764,false)) ∧
    compiledRow .second 9223372036854775807 1 5764 = some none ∧
    compiledRow .first 0 9223372036854775807 5764 = some none := by
  decide +kernel
theorem walk_controls :
    walk .first 14 [[1,2],[4],[7]] 0 0 = .stopped 2 28 ∧
    walk .second 13 [[1,2],[4],[7]] 0 0 = .stopped 1 14 ∧
    walk .second 28 [[1,2],[4],[7]] 0 0 = .accepted 28 ∧
    walk .first 1 [] 0 0 = .accepted 0 := by decide +kernel

end Renewal64.Elf
#print axioms Renewal64.Elf.mutations
#print axioms Renewal64.Elf.controls
#print axioms Renewal64.Elf.walk_controls
