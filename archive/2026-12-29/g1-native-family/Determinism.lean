import Canonical

namespace Psc.SerializedRenewal
open Psc.RenewalFIFO Psc.RenewalReflection

/-- A successful run determines the same discovery order regardless of the
chosen state, length and dequeue caps. Partial discoveries cannot enter. -/
theorem run_unique {s : Sigma} {S L f S' L' g : Nat} {w a b : Work}
    (ha : run s S L f w = some a) (hb : run s S' L' g w = some b) : a = b := by
  induction f generalizing w g with
  | zero =>
    cases e : w.queue with
    | nil =>
      cases g <;> simp [run,e] at ha hb <;> exact ha.symm.trans hb
    | cons p ps => simp [run,e] at ha
  | succ f ih =>
    cases e : w.queue with
    | nil =>
      cases g <;> simp [run,e] at ha hb <;> exact ha.symm.trans hb
    | cons p ps =>
      cases g with
      | zero => simp [run,e] at hb
      | succ g =>
        rw [run,e] at ha hb
        dsimp only at ha hb
        by_cases h : p ∈ w.seen
        · rw [ite_eq_left h] at ha hb
          exact ih ha hb
        · rw [ite_eq_right h] at ha hb
          split at ha
          · split at hb
            · exact ih ha hb
            · contradiction
          · contradiction

theorem Canonical.same_layout (a b : Canonical)
    (h : a.raw.marks.graph.sigma = b.raw.marks.graph.sigma) :
    observed a.raw.marks a.raw.extra = observed b.raw.marks b.raw.extra := by
  have ha := a.done
  unfold orderRun at ha
  rw [h] at ha
  rw [a.layout,b.layout,run_unique ha b.done]
end Psc.SerializedRenewal
