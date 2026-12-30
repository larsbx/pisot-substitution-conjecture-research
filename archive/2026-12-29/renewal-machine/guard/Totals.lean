import Loop

namespace Renewal64.Elf
/-- For larger replays it suffices to feed one checked row total per row.
    The proof uses the bound on each inner prefix, including on a refused row. -/
theorem batch (i : Build) (cap : Int64) (rs : Rows)
    (h : ∀ r ∈ rs, r.sum ≤ 99999999) (prev : Int64) (j : Nat) :
    walk i cap rs prev j = walk i cap (rs.map fun r => [r.sum]) prev j := by
  induction rs generalizing prev j with
  | nil => rfl
  | cons r rs ih =>
    have he (x : List Nat) (hx : x.sum ≤ 99999999) :
        expand i x 0 = some (Int64.ofInt x.sum) := by
      have e := expand_exact i x 0 (by omega)
      rw [Nat.zero_add] at e
      exact e
    have hr := h r (by simp)
    rw [walk,List.map_cons,walk,he r hr,he [r.sum] (by simpa using hr),List.sum_singleton]
    have e := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    dsimp only
    split <;> first | rfl | apply e

end Renewal64.Elf
#print axioms Renewal64.Elf.batch

open Renewal64.Elf

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "one totals file required")
  for line in (← IO.FS.lines path) do
    let name::length::width::cap::total::xs := line.splitOn " " |
      throw (IO.userError "incomplete case")
    let l := Int64.ofInt length.toNat!
    let m := Int64.ofInt width.toNat!
    let rs := xs.map fun x => [x.toNat!]
    let expected := total.toNat!
    let e := Int64.ofInt cap.toNat!
    for i in [Build.first, Build.second] do
      unless compiledCap i l m e == some true do throw (IO.userError "initial gate")
      let good := walk i e rs 0 0
      unless good == Verdict.accepted expected do throw (IO.userError s!"{repr good}")
      if name == "1_0112_001" && e == 5764 then
        let over := walk i 5763 rs 0 0
        unless over == Verdict.stopped (rs.length-1) 5764 do throw (IO.userError s!"{repr over}")
        let label := match i with | .first => "1" | .second => "2"
        IO.println s!"PASS image {label} {name} first refusal at index {rs.length-1}, sum=5764, cap=5763"
    IO.println s!"PASS both images {name} rows={rs.length} sum={expected} cap={e}"
