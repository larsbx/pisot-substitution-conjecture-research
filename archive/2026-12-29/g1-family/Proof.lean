import Family
namespace Family
deriving instance ReflBEq, LawfulBEq for P
deriving instance ReflBEq, LawfulBEq for Kind
theorem lookup_mem {p : P} {t : Tree} {r : Row} (h : t.lookup p = some r) :
    r ∈ t.rows ∧ p = r.p := by
  induction t with
  | leaf => simp [Tree.lookup] at h
  | node l s u ihl ihu =>
    rw [Tree.lookup] at h
    simp only [Tree.rows, List.mem_append, List.mem_cons]
    split at h
    · have hh := ihl h
      exact ⟨Or.inl hh.1,hh.2⟩
    split at h
    · have hh := ihu h
      exact ⟨Or.inr (Or.inr hh.1),hh.2⟩
    split at h
    · have eq : s = r := Option.some.inj h
      subst s
      rename_i he
      exact ⟨Or.inr (Or.inl rfl),by simpa using he⟩
    contradiction

def active (k : Nat) (a : Kind) : Prop := a = .old ∨ (a = .extra ∧ 5 ≤ k)
def Arc (k : Nat) (p q : P) : Prop :=
  ∃ a, (a,q) ∈ children (min k 4) p ∧ active k a
inductive Hit (k : Nat) : P → Nat → Prop where
  | finish {p} (h : p.diag = true) : Hit k p 0
  | next {p q n} (he : Arc k p q) (hh : Hit k q n) : Hit k p (n+1)

variable {k : Nat} {t : Tree} {r : Row}
theorem checked (ok : check (min k 4) t = true) (hr : r ∈ t.rows) :
    valid (min k 4) t r = true := by
  unfold check at ok
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hr

theorem closed (ok : check (min k 4) t = true) (hr : r ∈ t.rows)
    {q : P} (he : Arc k r.p q) :
    ∃ v ∈ t.rows, q = v.p ∧ r.rank ≤ v.rank+1 := by
  obtain ⟨a,ha,h⟩ := he
  have hv := checked ok hr
  simp only [valid, Bool.and_eq_true_iff, List.all_eq_true] at hv
  have hl := hv.1.1.1.1.2 _ ha
  rcases h with h | ⟨h,_⟩ <;> subst a <;>
    simp only [lowerBound] at hl <;> split at hl
  all_goals try contradiction
  all_goals
    rename_i v he
    obtain ⟨h1,h2⟩ := lookup_mem he
    exact ⟨v,h1,h2,(of_decide_eq_true hl).1⟩

theorem terminal (ok : check (min k 4) t = true) (hr : r ∈ t.rows) :
    r.rank = 0 ↔ r.p.diag = true := by
  have hv := checked ok hr
  simp only [valid, Bool.and_eq_true_iff] at hv
  have h := hv.1.1.1.2
  have h1 : (r.rank == 0) = r.p.diag := by simpa using h
  rw [← h1]
  simp

theorem descend (ok : check (min k 4) t = true) (hr : r ∈ t.rows)
    (hn : r.rank ≠ 0) :
    ∃ v ∈ t.rows, Arc k r.p v.p ∧ r.rank = v.rank + 1 := by
  have hv := checked ok hr
  simp only [valid, Bool.and_eq_true_iff] at hv
  have h := hv.1.2
  simp [hn, List.any_eq_true] at h
  obtain ⟨a,q,hm,ha⟩ := h
  simp only [falls, Bool.and_eq_true_iff] at ha
  have he : a = .old := by simpa using ha.1
  subst a
  cases hh : t.lookup q with
  | none => simp [hh] at ha
  | some v =>
    obtain ⟨hh1,hh2⟩ := lookup_mem hh
    subst q
    exact ⟨v,hh1,⟨.old,hm,.inl rfl⟩,by simpa [hh] using ha.2⟩

theorem least (ok : check (min k 4) t = true) (hr : r ∈ t.rows) :
    Hit k r.p r.rank ∧ ∀ n, Hit k r.p n → r.rank ≤ n := by
  constructor
  · generalize he : r.rank = n
    induction n generalizing r with
    | zero => exact .finish ((terminal ok hr).mp he)
    | succ n ih =>
      obtain ⟨v,hv,ha,hb⟩ := descend ok hr (by omega)
      exact .next ha (ih hv (by omega))
  · intro n
    induction n generalizing r with
    | zero =>
      intro h
      cases h with
      | finish h => exact Nat.le_of_eq ((terminal ok hr).mpr h)
    | succ n ih =>
      intro h
      cases h with
      | next ha hb =>
        obtain ⟨v,hv,rfl,hle⟩ := closed ok hr ha
        exact Nat.le_trans hle (Nat.succ_le_succ (ih hv hb))

end Family
