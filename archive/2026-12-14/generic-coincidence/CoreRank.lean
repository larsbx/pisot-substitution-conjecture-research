import Std

namespace Psc.GenericRank

/-- Every path uses a declared actual edge. Zero rank is a diagonal-exit row,
so this path has rank many strict steps and one final exit. -/
inductive Path {α : Type} (edge : α → α → Prop) (loss : α → Prop) : α → Nat → Prop
  | done {a} : loss a → Path edge loss a 0
  | step {a b n} : edge a b → Path edge loss b n → Path edge loss a (n+1)

theorem ranked_paths {α : Type} (edge : α → α → Prop) (loss : α → Prop)
    (rank : α → Nat) (zero : ∀ a, rank a = 0 → loss a)
    (desc : ∀ a, rank a ≠ 0 → ∃ b, edge a b ∧ rank b + 1 = rank a)
    (n : Nat) (a : α) (ha : rank a = n) : Path edge loss a n := by
  induction n generalizing a with
  | zero => exact Path.done (zero a ha)
  | succ n ih =>
    obtain ⟨b, hab, hb⟩ := desc a (by omega)
    have hbn : rank b = n := by omega
    exact Path.step hab (ih b hbn)

/-- Bound the number of strict steps, not all possible choices of edges. -/
theorem rankBound {α : Type} (edge : α → α → Prop) (loss : α → Prop)
    (rank : α → Nat) (zero : ∀ a, rank a = 0 → loss a)
    (desc : ∀ a, rank a ≠ 0 → ∃ b, edge a b ∧ rank b + 1 = rank a)
    (D : Nat) (a : α) (hb : rank a < D) : ∃ n, n < D ∧ Path edge loss a n :=
  ⟨rank a, hb, ranked_paths edge loss rank zero desc (rank a) a rfl⟩

/-- Enumeration is by original occurrence positions, not distinct labels. -/
def occurrenceRows {α : Type} (u v : List α) : List (Nat × Nat) :=
  (List.range u.length).flatMap (fun i => (List.range v.length).map (fun j => (i,j)))

theorem occurrenceRows_complete {α : Type} (u v : List α) (i j : Nat) :
    (i,j) ∈ occurrenceRows u v ↔ i < u.length ∧ j < v.length := by
  simp [occurrenceRows]

#print axioms ranked_paths
#print axioms rankBound
#print axioms occurrenceRows_complete
end Psc.GenericRank
