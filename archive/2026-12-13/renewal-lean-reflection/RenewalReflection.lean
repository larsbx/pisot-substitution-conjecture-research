import PscVerif.Termination

/-! Native reflection for the ordered terminal-child projection of the v1 renewal transcript.
The checker uses the literal `red` list (retaining multiplicities), not a graph supplied as an axiom.
-/
namespace Psc.RenewalReflection
open Psc.Binomial Psc.Reduction Psc.Descendants

abbrev Pair := List (Fin 3) × List (Fin 3)
abbrev Sigma := Fin 3 → List (Fin 3)

/-- The actual terminal descendant row, with original factor order and multiplicities. -/
def terminalRow (s : Sigma) (p : Pair) : List Pair :=
  if p.1 = p.2 then [] else red (subst s p.1) (subst s p.2)

theorem mem_terminalRow (s : Sigma) (p q : Pair) : q ∈ terminalRow s p ↔ ChildNC s p q := by
  by_cases h : p.1 = p.2 <;> simp [terminalRow, ChildNC, Child, h]

/-- Canonical six ordered swap seeds, not a noncomputable Finset enumeration. -/
def seedList : List Pair :=
  [([0,1],[1,0]), ([1,0],[0,1]), ([0,2],[2,0]), ([2,0],[0,2]),
   ([1,2],[2,1]), ([2,1],[1,2])]

theorem seedList_iff (r : Pair) : r ∈ seedList ↔ r ∈ (seeds : Finset Pair) := by
  constructor
  · intro h
    simp only [seedList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;> decide
  · intro h
    obtain ⟨a,b,hab,rfl⟩ := mem_seeds.mp h
    fin_cases a <;> fin_cases b <;> simp_all [seedList]

structure Entry where
  value : Pair
  row : List Pair
  depth : Nat
  parent : Option (Pair × Nat)
  seed : Pair
  hit : Option Nat
  deriving DecidableEq, Repr

def HitLocal (entries : List Entry) (e : Entry) : Prop :=
  match e.hit with
  | none => e.value.1 ≠ e.value.2 ∧
      ∀ q ∈ e.row, ∀ f ∈ entries, f.value = q → f.hit = none
  | some 0 => e.value.1 = e.value.2
  | some (n+1) => e.value.1 ≠ e.value.2 ∧
      ∃ f ∈ entries, f.value ∈ e.row ∧ f.hit = some n

instance (entries : List Entry) (e : Entry) : Decidable (HitLocal entries e) := by
  unfold HitLocal
  split <;> infer_instance

def EdgeRank (e f : Entry) : Prop :=
  match f.hit, e.hit with
  | some m, some k => k ≤ m + 1
  | some _, none => False
  | none, _ => True

instance (e f : Entry) : Decidable (EdgeRank e f) := by
  unfold EdgeRank
  split <;> infer_instance

def ParentLocal (entries : List Entry) (e : Entry) : Prop :=
  if e.depth = 0 then e.parent = none ∧ e.value = e.seed
  else ∃ p ∈ entries, ∃ j ∈ List.range p.row.length,
    e.parent = some (p.value, j) ∧ p.row[j]? = some e.value ∧
      p.depth + 1 = e.depth ∧ p.seed = e.seed

instance (entries : List Entry) (e : Entry) : Decidable (ParentLocal entries e) := by
  unfold ParentLocal
  split <;> infer_instance

def SeedDepth (e : Entry) : Prop :=
  if e.value ∈ (seeds : Finset Pair) then e.depth = 0 else e.depth > 0

instance (e : Entry) : Decidable (SeedDepth e) := by
  unfold SeedDepth
  split <;> infer_instance

/-- All six literal swaps occur; every row is exact, each stored edge is closed.
Discovery-parent and first-hit ranks are preserved, with `none` the no-hit sentinel.
All checks quantify only over finite lists. -/
def Valid (s : Sigma) (entries : List Entry) : Prop :=
  (entries.map Entry.value).Nodup ∧
  (∀ r ∈ seedList, r ∈ entries.map Entry.value) ∧
  (∀ e ∈ entries, e.row = terminalRow s e.value ∧
    e.seed ∈ (seeds : Finset Pair) ∧
    (∀ q ∈ e.row, ∃ f ∈ entries, f.value = q ∧ f.depth ≤ e.depth + 1) ∧
    ParentLocal entries e ∧
    SeedDepth e ∧
    HitLocal entries e ∧
    (∀ q ∈ e.row, ∀ f ∈ entries, f.value = q → EdgeRank e f))

instance (s : Sigma) (entries : List Entry) : Decidable (Valid s entries) := by
  unfold Valid
  infer_instance

def check (s : Sigma) (entries : List Entry) : Bool := decide (Valid s entries)

theorem check_iff (s : Sigma) (entries : List Entry) : check s entries = true ↔ Valid s entries := by
  simp [check]

/-- The graph contains exactly the native seeds and their literal terminal children. -/
def carrier (entries : List Entry) : Set Pair := {p | p ∈ entries.map Entry.value}

theorem member_carrier (entries : List Entry) (p : Pair) :
    p ∈ carrier entries ↔ ∃ e ∈ entries, e.value = p := by
  exact List.mem_map

theorem forward_closed (s : Sigma) (entries : List Entry) (h : Valid s entries) :
    bpaStatesNC s ⊆ carrier entries := by
  apply bpaStatesNC_subset s
  · intro r hr
    exact h.2.1 r ((seedList_iff r).mpr hr)
  · intro e he hne q hq
    obtain ⟨a, ha, rfl⟩ := (member_carrier entries e).mp he
    have hh := h.2.2 a ha
    have hrow : q ∈ a.row := by
      rw [hh.1]
      exact (mem_terminalRow s a.value q).mpr ⟨hne, hq⟩
    obtain ⟨f, hf, heq, _⟩ := hh.2.2.1 q hrow
    exact (member_carrier entries q).mpr ⟨f, hf, heq⟩

/-- Explicit parent chains prove that no disconnected extra state is accepted. -/
theorem discovery_reachable (s : Sigma) (entries : List Entry) (h : Valid s entries)
    (e : Entry) (he : e ∈ entries) : Relation.ReflTransGen (ChildNC s) e.seed e.value := by
  generalize hd : e.depth = n
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    have hh := h.2.2 e he
    by_cases hz : n = 0
    · have hz' : e.depth = 0 := hd.trans hz
      have hh' := hh.2.2.2.1
      simp only [ParentLocal, ite_eq_left hz'] at hh'
      rw [hh'.2]
    · have hz' : e.depth ≠ 0 := fun a => hz (hd.symm.trans a)
      have hp := hh.2.2.2.1
      simp only [ParentLocal, ite_eq_right hz'] at hp
      obtain ⟨p, hp, j, _, _, hj, hpd, hseed⟩ := hp
      have hpv : e.value ∈ p.row := List.mem_of_getElem? hj
      have hchild : ChildNC s p.value e.value := (mem_terminalRow s _ _).mp (by
        rw [← (h.2.2 p hp).1]; exact hpv)
      have hlt : p.depth < n := by omega
      have hpath := ih p.depth hlt p hp rfl
      rw [hseed] at hpath
      exact hpath.tail hchild

theorem exact_carrier (s : Sigma) (entries : List Entry) (h : Valid s entries) :
    carrier entries = bpaStatesNC s := by
  apply Set.Subset.antisymm _ (forward_closed s entries h)
  intro p hp
  obtain ⟨e, he, rfl⟩ := (member_carrier entries p).mp hp
  exact ⟨e.seed, (h.2.2 e he).2.1, discovery_reachable s entries h e he⟩

theorem finite_carrier (s : Sigma) (entries : List Entry) (h : check s entries = true) :
    (bpaStatesNC s).Finite := by
  rw [← exact_carrier s entries ((check_iff s entries).mp h)]
  exact (entries.map Entry.value).finite_toSet

/-- A finite distance certificate provides an actual path to labelled coincidence. -/
theorem productive_of_hit (s : Sigma) (entries : List Entry) (h : Valid s entries)
    (e : Entry) (he : e ∈ entries) (n : Nat) (hn : e.hit = some n) :
    Psc.StrictSystem.Productive s e.value := by
  induction n generalizing e with
  | zero =>
    have hh := (h.2.2 e he).2.2.2.2.2.1
    simp only [HitLocal, hn] at hh
    exact ⟨e.value, .refl, hh⟩
  | succ n ih =>
    have hh := (h.2.2 e he).2.2.2.2.2.1
    simp only [HitLocal, hn] at hh
    obtain ⟨f, hf, hrow, hhit⟩ := hh.2
    have hstep : ChildNC s e.value f.value := (mem_terminalRow s _ _).mp (by
      rw [← (h.2.2 e he).1]; exact hrow)
    obtain ⟨q, hpath, hco⟩ := ih f hf hhit
    exact ⟨q, (Relation.ReflTransGen.single hstep).trans hpath, hco⟩

/-- Finite support and verified finite hits give actual seedwise termination. -/
theorem terminates_of_check (s : Sigma) (entries : List Entry) (h : check s entries = true)
    (hall : ∀ e ∈ entries, e.hit.isSome = true) (r : Pair) (hr : r ∈ (seeds : Finset Pair)) :
    Psc.StrictSystem.TerminatesWithCoincidence s r := by
  have hv := (check_iff s entries).mp h
  refine ⟨(finite_carrier s entries h).subset ?_, ?_⟩
  · intro p hp
    exact ⟨r, hr, hp⟩
  · intro p hp
    have hc : p ∈ carrier entries := forward_closed s entries hv ⟨r, hr, hp⟩
    obtain ⟨e, he, rfl⟩ := (member_carrier entries p).mp hc
    cases hh : e.hit with
    | none => have hn := hall e he
              simp [hh] at hn
    | some n => exact productive_of_hit s entries hv e he n hh

/-- A genuine literal path with its number of terminal-child edges. -/
inductive PathN (s : Sigma) : Nat → Pair → Pair → Prop
  | zero (p : Pair) : PathN s 0 p p
  | succ {n : Nat} {p q r : Pair} : ChildNC s p q → PathN s n q r → PathN s (n+1) p r

theorem hit_path (s : Sigma) (entries : List Entry) (h : Valid s entries)
    (e : Entry) (he : e ∈ entries) (n : Nat) (hn : e.hit = some n) :
    ∃ q, PathN s n e.value q ∧ q.1 = q.2 := by
  induction n generalizing e with
  | zero =>
    have hh := (h.2.2 e he).2.2.2.2.2.1
    simp only [HitLocal, hn] at hh
    exact ⟨e.value, .zero _, hh⟩
  | succ n ih =>
    have hh := (h.2.2 e he).2.2.2.2.2.1
    simp only [HitLocal, hn] at hh
    obtain ⟨f, hf, hrow, hhit⟩ := hh.2
    have hstep : ChildNC s e.value f.value := (mem_terminalRow s _ _).mp (by
      rw [← (h.2.2 e he).1]; exact hrow)
    obtain ⟨q, hpath, hco⟩ := ih f hf hhit
    exact ⟨q, .succ hstep hpath, hco⟩

/-- For every literal path to a diagonal, the stored hit is finite and
no greater than that path's length. Thus `none` is genuine nonproductivity
for finite paths, and a finite hit rank is the least possible length. -/
theorem hit_le_path (s : Sigma) (entries : List Entry) (h : Valid s entries)
    (n : Nat) (p q : Pair) (hp : PathN s n p q) (hq : q.1 = q.2)
    (e : Entry) (he : e ∈ entries) (hv : e.value = p) :
    ∃ k, e.hit = some k ∧ k ≤ n := by
  induction hp generalizing e with
  | zero p =>
    have hdiag : e.value.1 = e.value.2 := by rw [hv]; exact hq
    have hh := (h.2.2 e he).2.2.2.2.2.1
    cases hk : e.hit with
    | none => simp only [HitLocal, hk] at hh; exact (hh.1 hdiag).elim
    | some k =>
      cases k with
      | zero => exact ⟨0, rfl, le_rfl⟩
      | succ k => simp only [HitLocal, hk] at hh; exact (hh.1 hdiag).elim
  | @succ n p u q hpu huq ih =>
    have hr : u ∈ e.row := by
      rw [(h.2.2 e he).1, hv]
      exact (mem_terminalRow s p u).mpr hpu
    obtain ⟨f, hf, hfval, _⟩ := (h.2.2 e he).2.2.1 u hr
    obtain ⟨m, hm, hmn⟩ := ih hq f hf hfval
    have hrank := (h.2.2 e he).2.2.2.2.2.2 u hr f hf hfval
    cases hk : e.hit with
    | none => simp [EdgeRank, hm, hk] at hrank
    | some k =>
      simp only [EdgeRank, hm, hk] at hrank
      exact ⟨k, rfl, by omega⟩

theorem PathN.tail {s : Sigma} {n : Nat} {p q r : Pair}
    (h : PathN s n p q) (hr : ChildNC s q r) : PathN s (n+1) p r := by
  induction h with
  | zero p => exact .succ hr (.zero r)
  | succ hstep hrest ih => exact .succ hstep (ih hr)

theorem exists_pathN {s : Sigma} {p q : Pair} (h : Relation.ReflTransGen (ChildNC s) p q) :
    ∃ n, PathN s n p q := by
  induction h with
  | refl => exact ⟨0, .zero _⟩
  | tail _ hstep ih => obtain ⟨n, hpath⟩ := ih; exact ⟨n+1, hpath.tail hstep⟩

theorem nonproductive_of_none (s : Sigma) (entries : List Entry) (h : Valid s entries)
    (e : Entry) (he : e ∈ entries) (hn : e.hit = none) :
    ¬ Psc.StrictSystem.Productive s e.value := by
  rintro ⟨q, hpath, hq⟩
  obtain ⟨n, hp⟩ := exists_pathN hpath
  obtain ⟨k, hk, _⟩ := hit_le_path s entries h n e.value q hp hq e he rfl
  rw [hn] at hk
  contradiction

/-- Discovery parent/ordinal records certify the exact length to their recorded seed. -/
theorem discovery_path (s : Sigma) (entries : List Entry) (h : Valid s entries)
    (e : Entry) (he : e ∈ entries) : PathN s e.depth e.seed e.value := by
  generalize hd : e.depth = n
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    have hh := (h.2.2 e he).2.2.2.1
    by_cases hz : n = 0
    · have hz' : e.depth = 0 := hd.trans hz
      simp only [ParentLocal, ite_eq_left hz'] at hh
      rw [hz, hh.2]
      exact .zero _
    · have hz' : e.depth ≠ 0 := fun a => hz (hd.symm.trans a)
      simp only [ParentLocal, ite_eq_right hz'] at hh
      obtain ⟨p, hp, j, _, _, hj, hpd, hseed⟩ := hh
      have hpv : e.value ∈ p.row := List.mem_of_getElem? hj
      have hchild : ChildNC s p.value e.value := (mem_terminalRow s _ _).mp (by
        rw [← (h.2.2 p hp).1]; exact hpv)
      have hlt : p.depth < n := by omega
      have hprev := ih p.depth hlt p hp rfl
      rw [hseed] at hprev
      have hnext := hprev.tail hchild
      rwa [hpd, hd] at hnext

private theorem entry_unique (entries : List Entry) (h : (entries.map Entry.value).Nodup)
    {e f : Entry} (he : e ∈ entries) (hf : f ∈ entries) (hv : e.value = f.value) : e = f :=
  List.inj_on_of_nodup_map h he hf hv

/-- The row inequalities make the stored discovery rank no larger than
any actual path from any seed, while `discovery_path` realizes it. -/
theorem depth_le_path (s : Sigma) (entries : List Entry) (h : Valid s entries)
    {n : Nat} {p q : Pair} (r : PathN s n p q)
    (e f : Entry) (he : e ∈ entries) (hf : f ∈ entries)
    (hev : e.value = p) (hfv : f.value = q) : f.depth ≤ e.depth + n := by
  induction r generalizing e f with
  | zero p =>
    have heq := entry_unique entries h.1 he hf (hev.trans hfv.symm)
    subst f
    simp
  | @succ n p u q hpu huq ih =>
    have hr : u ∈ e.row := by
      rw [(h.2.2 e he).1, hev]
      exact (mem_terminalRow s p u).mpr hpu
    obtain ⟨g, hg, hgv, hgd⟩ := (h.2.2 e he).2.2.1 u hr
    have hk := ih g f hg hf hgv hfv
    omega

/-- Exact maximum hit bound on the finite literal carrier, when every entry
has a finite hit. The checker does not assert that every input has such a certificate. -/
theorem bounded_selected_hit (s : Sigma) (entries : List Entry) (h : check s entries = true)
    (B : Nat) (hb : ∀ e ∈ entries, ∃ n, e.hit = some n ∧ n ≤ B)
    (p : Pair) (hp : p ∈ bpaStatesNC s) :
    ∃ n ≤ B, ∃ q, PathN s n p q ∧ q.1 = q.2 := by
  have hv := (check_iff s entries).mp h
  obtain ⟨e, he, rfl⟩ := (member_carrier entries p).mp (forward_closed s entries hv hp)
  obtain ⟨n, hn, hnb⟩ := hb e he
  obtain ⟨q, hpath, hq⟩ := hit_path s entries hv e he n hn
  exact ⟨n, hnb, q, hpath, hq⟩

end Psc.RenewalReflection

#print axioms Psc.RenewalReflection.mem_terminalRow
#print axioms Psc.RenewalReflection.check_iff
#print axioms Psc.RenewalReflection.forward_closed
#print axioms Psc.RenewalReflection.discovery_reachable
#print axioms Psc.RenewalReflection.exact_carrier
#print axioms Psc.RenewalReflection.finite_carrier
#print axioms Psc.RenewalReflection.productive_of_hit
#print axioms Psc.RenewalReflection.terminates_of_check

#print axioms Psc.RenewalReflection.seedList_iff
#print axioms Psc.RenewalReflection.hit_path
#print axioms Psc.RenewalReflection.hit_le_path
#print axioms Psc.RenewalReflection.bounded_selected_hit

#print axioms Psc.RenewalReflection.exists_pathN
#print axioms Psc.RenewalReflection.nonproductive_of_none
#print axioms Psc.RenewalReflection.discovery_path
#print axioms Psc.RenewalReflection.depth_le_path
