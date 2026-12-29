/-
Selected first hits in a finite directed graph. This core-only layer never
asserts that *all* infinite walks reach a target. A selected witness may
be shortened by deleting a repeated-state prefix and stopping at its
first target. Its length is strictly below the size of any finite closed
carrier listing its source.
-/
import Std

namespace Psc.BestPeresBHBounds

variable {α : Type} (r : α → α → Prop) (goal : α → Prop)

/-- A literal graph walk ending at a target. The vertex list includes the
source and terminal vertices. -/
inductive Hit : α → List α → Prop
  | target (a : α) (h : goal a) : Hit a [a]
  | step {a b : α} {xs : List α} (h : r a b) (tail : Hit b xs) :
      Hit a (a :: xs)

theorem Hit.source {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : Hit r goal a xs) : a ∈ xs := by
  cases h <;> simp

/-- A suffix starting at a supplied vertex is still an actual target walk. -/
theorem Hit.suffix {r : α → α → Prop} {goal : α → Prop}
    {a b : α} {xs : List α} (h : Hit r goal a xs) (hb : b ∈ xs) :
    ∃ ys, Hit r goal b ys ∧ (∀ x ∈ ys, x ∈ xs) := by
  induction h with
  | target a ha =>
      have he : b = a := by simpa using hb
      subst b
      exact ⟨[a], .target a ha, fun _ h => h⟩
  | @step a c zs hstep ht ih =>
      simp only [List.mem_cons] at hb
      rcases hb with he | hb
      · subst b
        exact ⟨_, .step hstep ht, fun _ h => h⟩
      · obtain ⟨ys,hys,hsub⟩ := ih hb
        exact ⟨ys,hys,fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩

/-- A first-hit walk stops at the very first goal it visits. -/
inductive FirstHit : α → List α → Prop
  | target (a : α) (h : goal a) : FirstHit a [a]
  | step {a b : α} {xs : List α} (hng : ¬ goal a)
      (h : r a b) (tail : FirstHit b xs) : FirstHit a (a :: xs)

theorem FirstHit.hit {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : FirstHit r goal a xs) : Hit r goal a xs := by
  induction h with
  | target a hg => exact .target a hg
  | step _ hr _ ih => exact .step hr ih

theorem FirstHit.suffix {r : α → α → Prop} {goal : α → Prop}
    {a b : α} {xs : List α} (h : FirstHit r goal a xs) (hb : b ∈ xs)
    (hn : xs.Nodup) :
    ∃ ys, FirstHit r goal b ys ∧ ys.Nodup ∧ (∀ x ∈ ys, x ∈ xs) := by
  induction h with
  | target a ha =>
      have he : b = a := by simpa using hb
      subst b
      exact ⟨[a], .target a ha, hn, fun _ hx => hx⟩
  | @step a c zs hng hstep ht ih =>
      simp only [List.mem_cons] at hb
      rcases hb with he | hb
      · subst b
        exact ⟨_, .step hng hstep ht, hn, fun _ hx => hx⟩
      · obtain ⟨ys,hys,hny,hsub⟩ := ih hb (List.nodup_cons.mp hn).2
        exact ⟨ys,hys,hny,fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩

/-- Loop deletion and first-target truncation preserve all actual edges
and never leave the original carrier. -/
theorem Hit.toFirstHit {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : Hit r goal a xs) :
    ∃ ys, FirstHit r goal a ys ∧ ys.Nodup ∧ (∀ x ∈ ys, x ∈ xs) := by
  classical
  induction h with
  | target a hg => exact ⟨[a], .target a hg, by simp, fun _ hx => hx⟩
  | @step a b zs hstep ht ih =>
      by_cases hg : goal a
      · exact ⟨[a], .target a hg, by simp, fun x hx => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hx))⟩
      · obtain ⟨ys, hy, hn, hsub⟩ := ih
        by_cases ha : a ∈ ys
        · obtain ⟨ws, hw, hnw, hwsub⟩ := hy.suffix ha hn
          exact ⟨ws, hw, hnw, fun x hx => List.mem_cons_of_mem _ (hsub x (hwsub x hx))⟩
        · exact ⟨a :: ys, .step hg hstep hy, List.nodup_cons.mpr ⟨ha, hn⟩, by
            intro x hx
            rcases List.mem_cons.mp hx with hxa | hxy
            · exact List.mem_cons.mpr (Or.inl hxa)
            · exact List.mem_cons_of_mem _ (hsub x hxy)⟩

/-- Complete directed closure keeps the actual walk inside the carrier. -/
theorem Hit.cover {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : Hit r goal a xs) (C : List α)
    (ha : a ∈ C) (hclosed : ∀ a ∈ C, ∀ b, r a b → b ∈ C) :
    ∀ x ∈ xs, x ∈ C := by
  induction h with
  | target a hg =>
      intro x hx
      have he : x = a := by simpa using hx
      exact he ▸ ha
  | @step a b zs hstep ht ih =>
      intro x hx
      rcases List.mem_cons.mp hx with he | hmem
      · exact he ▸ ha
      · exact ih (hclosed a ha b hstep) x hmem

/-- A nonempty covered walk to a target has a simple first-hit witness
with strictly fewer edges than the number of listed carrier vertices. -/
theorem firstHit_bound {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : Hit r goal a xs) (C : List α)
    (ha : a ∈ C) (hclosed : ∀ a ∈ C, ∀ b, r a b → b ∈ C) :
    ∃ ys, FirstHit r goal a ys ∧ ys.Nodup ∧
      (∀ x ∈ ys, x ∈ C) ∧ ys.length - 1 < C.length := by
  classical
  obtain ⟨ys,hy,hnd,hsub⟩ := h.toFirstHit
  have hc := fun x hx => h.cover C ha hclosed x (hsub x hx)
  have hle : ys.length ≤ C.length := hnd.length_le_of_subset hc
  have hpos : 0 < ys.length := by
    cases hy <;> simp
  exact ⟨ys,hy,hnd,hc,by omega⟩

/-- Exact directed path length for consumers that preserve occurrence
addresses rather than the compressed vertex list. -/
inductive Steps (r : α → α → Prop) : α → α → Nat → Prop
  | refl (a : α) : Steps r a a 0
  | cons {a b c : α} {n : Nat} (h : r a b) (tail : Steps r b c n) :
      Steps r a c (n+1)

theorem Hit.toSteps {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : Hit r goal a xs) :
    ∃ t, Steps r a t (xs.length-1) ∧ goal t := by
  induction h with
  | target a hg => exact ⟨a, .refl a, hg⟩
  | @step a b zs hr ht ih =>
      obtain ⟨t,hs,hg⟩ := ih
      have hn : 0 < zs.length := by
        have hb := ht.source
        cases zs with
        | nil => simp at hb
        | cons x xs => simp
      have he : (a :: zs).length - 1 = (zs.length - 1) + 1 := by simp; omega
      rw [he]
      exact ⟨t, .cons hr hs, hg⟩

/-- Finite closed cover gives an exact path index below its cardinal
bound. This is a selected existential witness; it is not inevitability. -/
theorem finite_hit_steps {r : α → α → Prop} {goal : α → Prop}
    {a : α} {xs : List α} (h : Hit r goal a xs) (C : List α)
    (ha : a ∈ C) (hclosed : ∀ a ∈ C, ∀ b, r a b → b ∈ C) :
    ∃ n, n < C.length ∧ ∃ t, Steps r a t n ∧ goal t := by
  obtain ⟨ys,hy,_,_,hb⟩ := firstHit_bound h C ha hclosed
  exact ⟨ys.length-1,hb,hy.hit.toSteps⟩

section Controls

def exitEdge (a b : Nat) : Prop := a = 0 ∧ (b = 0 ∨ b = 1)
def targetOne (a : Nat) : Prop := a = 1

/-- A loop with an exit is productive but admits an infinite avoiding
walk. Selected first-hit bounds must not conflate these notions. -/
theorem loop_exit_control :
    ∃ n, n < 2 ∧ ∃ t, Steps exitEdge 0 t n ∧ targetOne t := by
  have htr : Hit exitEdge targetOne 0 [0,0,1] :=
    .step (by simp [exitEdge]) (.step (by simp [exitEdge]) (.target 1 rfl))
  apply finite_hit_steps htr ([0,1] : List Nat) (by simp)
  intro a _ b hb
  simpa using hb.2

/-- Explicit infinite avoiding sequence in that same graph, disallowing
the leap from existence of an exit to inevitability. -/
theorem exit_not_inevitable_control :
    ∃ f : Nat → Nat, f 0 = 0 ∧ (∀ k, exitEdge (f k) (f (k+1))) ∧
      (∀ k, ¬ targetOne (f k)) := by
  refine ⟨fun _ => 0,rfl,?_,?_⟩
  · intro; simp [exitEdge]
  · intro; simp [targetOne]

/-- A carrier that omits the real target fails all-child closure. -/
theorem omitted_exit_control :
    ¬ (∀ a ∈ ([0] : List Nat), ∀ b, exitEdge a b → b ∈ ([0] : List Nat)) := by
  intro h
  have hx := h 0 (by simp) 1 (by simp [exitEdge])
  simp at hx

def closedEdge (a b : Nat) : Prop := a = 0 ∧ b = 0

/-- A genuinely closed strict cycle has no target walk. -/
theorem closed_cycle_control : ¬ ∃ xs, Hit closedEdge targetOne 0 xs := by
  rintro ⟨xs,h⟩
  suffices ∀ (a : Nat) (xs : List Nat), Hit closedEdge targetOne a xs → a = 1 by
    exact (by decide : (0 : Nat) ≠ 1) (this 0 xs h)
  intro a xs h
  induction h with
  | target _ hg => exact hg
  | step hedge _ ih => exact False.elim ((by decide : (0 : Nat) ≠ 1) (hedge.2.symm.trans ih))

end Controls

end Psc.BestPeresBHBounds
