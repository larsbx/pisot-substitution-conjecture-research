import Lean.Elab.Tactic.Omega

local notation "ℤ" => Int

/-!
# Integer budgets for the net-three companion descent

The marked moves act on actual C-prefix gaps in the companion proof. These
lemmas check their counter changes and the arithmetic of the short-centre
case splits. The choice of intervals is given in the written proof.
-/

namespace Psc.BHCompanionNetThree

private def qRank (s excess : ℤ) : ℤ := 10 * s + 9 - excess

theorem direct_omission_descent (s net marks : ℤ)
    (hs : 12 ≤ s) (hnet : -9 ≤ net)
    (hmarks : 0 ≤ marks)
    (hexit : net ≤ 1 ∨ net = 2 ∧ 0 < marks) :
    0 ≤ s - 2 + net ∧ qRank (s - 2 + net) marks < qRank s 0 := by
  unfold qRank
  omega

theorem direct_T_descent (s net marks : ℤ)
    (hs : 12 ≤ s) (hnet : -9 ≤ net ∧ net ≤ 1) (hmarks : 0 ≤ marks) :
    0 ≤ s - 1 + net ∧ 10 * (s - 1 + net) + 4 - marks < qRank s 0 := by
  unfold qRank
  omega

theorem net_two_return_descent (s entryMarks gapNet gapMarks : ℤ)
    (hs : 12 ≤ s) (hentry : 0 ≤ entryMarks ∧ entryMarks ≤ 2)
    (hgap : -9 ≤ gapNet) (hmarks : 0 ≤ gapMarks)
    (hexit : gapNet ≤ 0 ∨ gapNet = 1 ∧ 0 < gapMarks) :
    0 ≤ s - 1 - entryMarks + gapNet ∧
      qRank (s - 1 - entryMarks + gapNet) gapMarks < qRank s 0 := by
  unfold qRank
  omega

theorem net_three_return_descent (s entryMarks gapNet gapMarks : ℤ)
    (hs : 12 ≤ s) (hentry : 0 ≤ entryMarks ∧ entryMarks ≤ 2)
    (hgap : -9 ≤ gapNet) (hmarks : 0 ≤ gapMarks)
    (hexit : gapNet < 0 ∨ gapNet = 0 ∧ (0 < entryMarks ∨ 0 < gapMarks)) :
    0 ≤ s - entryMarks + gapNet ∧
      qRank (s - entryMarks + gapNet) gapMarks < qRank s 0 := by
  unfold qRank
  omega

theorem net_two_shortened_marked_omissions (left right : ℤ)
    (hleft : 3 ≤ -3 + left) (hright : 3 ≤ -3 + right)
    (hbudget : left + right ≤ 11) : False := by omega

theorem net_three_short_centre_limit (centre inwardLeft inwardRight : ℤ)
    (hleft : -centre ≤ inwardLeft) (hright : -centre ≤ inwardRight)
    (hbudget : inwardLeft + inwardRight ≤ 11) : -5 ≤ centre := by omega

theorem net_three_minus_three_outside_only (leftNet rightNet leftMass rightMass : ℤ)
    (hleft : leftNet ≤ -1) (hright : rightNet ≤ 0)
    (hbudget : leftMass + rightMass ≤ 4)
    (homitLeft : 3 ≤ leftNet + rightMass) (homitRight : 3 ≤ rightNet + leftMass) :
    False := by omega

theorem net_three_minus_three_outer_split (outer left right centreMass : ℤ)
    (houter : outer ≤ -1) (hcentre : 1 ≤ centreMass)
    (hleft : 3 ≤ outer + left) (hright : 3 ≤ outer + right)
    (hbudget : centreMass + left + right ≤ 11) :
    outer = -1 ∨ outer = -2 ∧ left = 5 ∧ right = 5 ∧ centreMass = 1 := by omega

theorem net_three_minus_three_two_tails (leftTail rightTail added : ℤ)
    (htails : leftTail + rightTail = -3) (hadded : added ≤ 5) :
    -3 + leftTail + rightTail + added ≤ -1 := by omega

/-- In the last zero-gap case the extended omission keeps net three.
The adjacent restored rank has weight zero because the surplus is exhausted. -/
theorem net_three_zero_gap_marked_entry
    (leftNet rightNet leftMass rightMass centreMass tailMass added restored : ℤ)
    (hnet : 4 ≤ leftNet ∧ 4 ≤ rightNet)
    (hmass : leftNet ≤ leftMass ∧ rightNet ≤ rightMass ∧ 1 ≤ centreMass ∧ 0 ≤ tailMass)
    (hbudget : leftMass + rightMass + centreMass + tailMass ≤ 11)
    (hadded : added ≤ leftMass ∧ added ≤ rightMass)
    (hzero : -3 + (3 - leftNet) + (3 - rightNet) + added = 0)
    (hrestored : restored ≤ tailMass ∧ 3 ≤ -1 + leftNet + restored) :
    leftNet = 4 ∧ rightNet = 4 ∧ leftMass = 5 ∧ rightMass = 5 ∧
      centreMass = 1 ∧ tailMass = 0 ∧ restored = 0 ∧ -1 + leftNet + restored = 3 := by
  omega

theorem long_three_two_overlaps_impossible (centreNet leftNet rightNet endpointMass : ℤ)
    (hnet : centreNet = -4 ∨ centreNet = -3 ∨ centreNet = -2)
    (hend : 0 ≤ endpointMass ∧ (centreNet = -3 → 1 ≤ endpointMass) ∧
      (centreNet = -2 → 2 ≤ endpointMass))
    (hleft : 0 ≤ centreNet + leftNet) (hright : 0 ≤ centreNet + rightNet)
    (hmark : centreNet = -2 → 1 ≤ centreNet + leftNet ∧ 1 ≤ centreNet + rightNet)
    (hbudget : endpointMass + leftNet + rightNet ≤ centreNet + 9) :
    False := by omega

theorem long_three_minus_two_marked_tails (leftTail rightTail leftMass rightMass : ℤ)
    (hcover : leftTail + rightTail = -5 ∧ -3 ≤ leftTail ∧ -3 ≤ rightTail)
    (hbudget : leftMass + rightMass ≤ 6)
    (hl : 3 ≤ leftMass) (hr : 3 ≤ rightMass) :
    (leftTail = -3 ∧ rightTail = -2 ∨ leftTail = -2 ∧ rightTail = -3) ∧
      leftMass = 3 ∧ rightMass = 3 := by omega

theorem long_three_minus_three_outer_omission (outer leftInward rightInward : ℤ)
    (houter : outer ≤ -1) (hbudget : leftInward + rightInward ≤ 7) :
    outer + leftInward ≤ 2 ∨ outer + rightInward ≤ 2 := by omega

/-- At zero net an unmarked route can keep the same rank. -/
theorem unmarked_zero_gap_preserves_rank (s : ℤ) :
    qRank (s - 0 + 0) 0 = qRank s 0 := by simp

end Psc.BHCompanionNetThree
