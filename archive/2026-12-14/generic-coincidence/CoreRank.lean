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

/-- The executable checker uses exactly one selected literal strict target per
nonzero row. Finite row membership and rank descent are recomputed. -/
def rowOK {n : Nat} (rows : Fin n → List (Fin n)) (loss : Fin n → Bool)
    (rank : Fin n → Nat) (select : Fin n → Option (Fin n)) (a : Fin n) : Bool :=
  if rank a = 0 then loss a && (select a).isNone
  else match select a with
  | none => false
  | some b => !loss a && decide (b ∈ rows a ∧ rank b + 1 = rank a)

def checkRows {n : Nat} (rows : Fin n → List (Fin n)) (loss : Fin n → Bool)
    (rank : Fin n → Nat) (select : Fin n → Option (Fin n)) : Bool :=
  (List.finRange n).all (rowOK rows loss rank select)

theorem checkRows_sound {n : Nat} (rows : Fin n → List (Fin n)) (loss : Fin n → Bool)
    (rank : Fin n → Nat) (select : Fin n → Option (Fin n))
    (h : checkRows rows loss rank select = true) (a : Fin n) :
    Path (fun u v => v ∈ rows u) (fun u => loss u = true) a (rank a) := by
  have hall (v : Fin n) : rowOK rows loss rank select v = true :=
    (List.all_eq_true.mp h) v (List.mem_finRange v)
  apply ranked_paths (fun u v => v ∈ rows u) (fun u => loss u = true) rank
  · intro v hv
    have hh := hall v
    simp [rowOK, hv] at hh
    exact hh.1
  · intro v hv
    have hh := hall v
    cases hs : select v with
    | none => simp [rowOK, hv, hs] at hh
    | some b =>
      simp [rowOK, hv, hs] at hh
      exact ⟨b, hh.2⟩
  · rfl

structure InputRow where
  targets : Array Nat
  loss : Bool
  rank : Nat
  ordinal : Option Nat
  deriving Inhabited

def asFin (n k : Nat) : Option (Fin n) := if h : k < n then some ⟨k,h⟩ else none

def rowTargets (data : Array InputRow) (a : Fin data.size) : List (Fin data.size) :=
  data[a].targets.toList.filterMap (asFin data.size)

def rowSelected (data : Array InputRow) (a : Fin data.size) : Option (Fin data.size) := do
  let ord ← data[a].ordinal
  let target ← data[a].targets[ord]?
  asFin data.size target

def checkInput (data : Array InputRow) : Bool :=
  data.all (fun r => r.targets.all (fun t => t < data.size) && r.rank < data.size &&
    (match r.ordinal with | none => r.rank == 0 | some e => e < r.targets.size && r.rank != 0)) &&
  checkRows (rowTargets data) (fun a => data[a].loss) (fun a => data[a].rank) (rowSelected data)

theorem checkInput_sound (data : Array InputRow) (h : checkInput data = true)
    (a : Fin data.size) :
    Path (fun u v => v ∈ rowTargets data u) (fun u => data[u].loss = true) a data[a].rank := by
  simp only [checkInput, Bool.and_eq_true] at h
  have hh := h.2
  exact checkRows_sound _ _ _ _ hh a

#print axioms ranked_paths
#print axioms rankBound
#print axioms occurrenceRows_complete
#print axioms checkRows_sound
#print axioms checkInput_sound
end Psc.GenericRank
