import PscVerif.Descendants

/-! Streaming ternary reduction, with equality to the original ordered
native reduction (including the unbalanced and unequal-length conventions).
The reversed tracks and three counters avoid repeated prefix permutations. -/
namespace Psc.FastRenewal
open Psc.Binomial Psc.Reduction Psc.Descendants

abbrev Word := List (Fin 3)
abbrev Pair := Word × Word
abbrev Sigma := Fin 3 → Word

structure Counts where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  deriving DecidableEq

def zeroCounts : Counts := ⟨0,0,0⟩

def countWord (w : Word) : Counts := ⟨w.count 0, w.count 1, w.count 2⟩

def bump (d : Counts) (a : Fin 3) : Counts :=
  ⟨d.n0 + (if a = 0 then 1 else 0),
   d.n1 + (if a = 1 then 1 else 0),
   d.n2 + (if a = 2 then 1 else 0)⟩

theorem count_cons (a : Fin 3) (w : Word) :
    countWord (a :: w) = bump (countWord w) a := by
  fin_cases a <;> simp [countWord, bump, Nat.add_comm]

theorem count_reverse (w : Word) : countWord w.reverse = countWord w := by
  simp [countWord, List.count_reverse]

theorem count_eq_iff_perm (u v : Word) :
    countWord u = countWord v ↔ u.Perm v := by
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro c
    fin_cases c
    · exact congrArg Counts.n0 h
    · exact congrArg Counts.n1 h
    · exact congrArg Counts.n2 h
  · intro h
    have hc := List.perm_iff_count.mp h
    simp [countWord, hc 0, hc 1, hc 2]

def fastAux : Word → Word → Counts → Counts → Word → Word → List Pair
  | ru, rv, d, e, a :: u, b :: v =>
    let d' := bump d a
    let e' := bump e b
    if d' = e' then
      ((a :: ru).reverse, (b :: rv).reverse) :: fastAux [] [] zeroCounts zeroCounts u v
    else fastAux (a :: ru) (b :: rv) d' e' u v
  | ru, rv, _, _, _, _ =>
    if ru = [] ∧ rv = [] then [] else [(ru.reverse, rv.reverse)]

theorem fastAux_eq (u v ru rv : Word) (d e : Counts)
    (hd : d = countWord ru) (he : e = countWord rv) :
    fastAux ru rv d e u v = redAux ru.reverse rv.reverse u v := by
  induction u generalizing v ru rv d e with
  | nil =>
    rw [redAux_of_nil _ _ (Or.inl rfl)]
    simp [fastAux]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [redAux_of_nil _ _ (Or.inr rfl)]
      simp [fastAux]
    | cons b v =>
      have hdu : bump d a = countWord (a :: ru) := by rw [hd, count_cons]
      have hev : bump e b = countWord (b :: rv) := by rw [he, count_cons]
      have hP : bump d a = bump e b ↔ (ru.reverse ++ [a]).Perm (rv.reverse ++ [b]) := by
        rw [hdu, hev, ← List.reverse_cons, ← List.reverse_cons,
          ← count_eq_iff_perm, count_reverse, count_reverse]
      rw [fastAux, redAux_cons_cons]
      by_cases h : bump d a = bump e b
      · rw [ite_eq_left h, ite_eq_left (hP.mp h)]
        have h0 : zeroCounts = countWord [] := rfl
        rw [ih v [] [] zeroCounts zeroCounts h0 h0]
        simp [List.reverse_cons]
      · rw [ite_eq_right h, ite_eq_right (fun hp => h (hP.mpr hp))]
        rw [ih v (a :: ru) (b :: rv) (bump d a) (bump e b) hdu hev]
        simp [List.reverse_cons]

def fastRed (u v : Word) : List Pair :=
  fastAux [] [] zeroCounts zeroCounts u v

theorem fastRed_eq (u v : Word) : fastRed u v = red u v := by
  exact fastAux_eq u v [] [] zeroCounts zeroCounts rfl rfl

structure Cut where
  ordinal : Nat
  lo : Nat
  hi : Nat
  deriving Repr

def step (s : Sigma) (p : Pair) (c : Cut) : Option Pair :=
  if p.1 = p.2 then none else
    let row := fastRed (subst s p.1) (subst s p.2)
    match row[c.ordinal]? with
    | none => none
    | some q =>
      let lo := ((row.take c.ordinal).map fun t => t.1.length).sum
      if lo = c.lo ∧ lo + q.1.length = c.hi then some q else none

theorem step_sound (s : Sigma) (p q : Pair) (c : Cut)
    (h : step s p c = some q) : ChildNC s p q := by
  by_cases hp : p.1 = p.2
  · simp [step, hp] at h
  · let row := fastRed (subst s p.1) (subst s p.2)
    cases hget : row[c.ordinal]? with
    | none => simp [step, hp, ← show row = fastRed (subst s p.1) (subst s p.2) from rfl, hget] at h
    | some child =>
      have h' : (if ((row.take c.ordinal).map fun t => t.1.length).sum = c.lo ∧
        ((row.take c.ordinal).map fun t => t.1.length).sum + child.1.length = c.hi
        then some child else none) = some q := by
        simpa only [step, ite_eq_right hp, ← show row = fastRed (subst s p.1) (subst s p.2) from rfl, hget] using h
      split at h'
      · have hc : child = q := Option.some.inj h'
        have hm : child ∈ row := List.mem_of_getElem? hget
        refine ⟨hp, ?_⟩
        change q ∈ red (subst s p.1) (subst s p.2)
        rw [← fastRed_eq, ← hc]
        exact hm
      · contradiction

def replay (s : Sigma) (p : Pair) : List Cut → Option Pair
  | [] => some p
  | c :: cs =>
    match step s p c with
    | none => none
    | some q => replay s q cs

theorem replay_mem (s : Sigma) (cs : List Cut) (p q : Pair)
    (hp : p ∈ bpaStatesNC s) (h : replay s p cs = some q) :
    q ∈ bpaStatesNC s := by
  induction cs generalizing p with
  | nil =>
    have he : p = q := Option.some.inj h
    simpa [← he] using hp
  | cons c cs ih =>
    cases hs : step s p c with
    | none => simp [replay, hs] at h
    | some next =>
      have hn : next ∈ bpaStatesNC s := by
        obtain ⟨root, hr, hpath⟩ := hp
        exact ⟨root, hr, hpath.tail (step_sound s p next c hs)⟩
      exact ih next hn (by simpa [replay, hs] using h)

/-- The actual ordered seed is checked, not an arbitrary supplied start. -/
theorem replay_from_seed (s : Sigma) (cs : List Cut) (p q : Pair)
    (hp : p ∈ (seeds : Finset Pair)) (h : replay s p cs = some q) :
    q ∈ bpaStatesNC s :=
  replay_mem s cs p q ⟨p, hp, .refl⟩ h

def distance (d e : Counts) : Nat :=
  max (max (max (d.n0-e.n0) (e.n0-d.n0)) (max (d.n1-e.n1) (e.n1-d.n1)))
    (max (d.n2-e.n2) (e.n2-d.n2))

def maxDefectAux : Word → Word → Counts → Counts → Nat → Nat
  | a :: u, b :: v, d, e, m =>
    let d' := bump d a
    let e' := bump e b
    maxDefectAux u v d' e' (max m (distance d' e'))
  | _, _, _, _, m => m

def maxDefect (p : Pair) : Nat := maxDefectAux p.1 p.2 zeroCounts zeroCounts 0

end Psc.FastRenewal

#print axioms Psc.FastRenewal.count_cons
#print axioms Psc.FastRenewal.count_reverse
#print axioms Psc.FastRenewal.count_eq_iff_perm
#print axioms Psc.FastRenewal.fastAux_eq
#print axioms Psc.FastRenewal.fastRed_eq
#print axioms Psc.FastRenewal.step_sound
#print axioms Psc.FastRenewal.replay_mem
#print axioms Psc.FastRenewal.replay_from_seed
