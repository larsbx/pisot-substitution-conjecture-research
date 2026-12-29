import RenewalReflection

/-! Normalized producer reachability versus native ordered terminal reachability.
The normalized graph is defined by its actual rows, not by a supplied finite
carrier. This is a mathematical refinement of the algorithm interface, not a
compiler or machine-execution correctness theorem. -/
namespace Psc.RenewalProducerRefinement
open Psc.RenewalReflection Psc.Descendants Psc.Reduction Psc.Binomial

def normalize (p : Pair) : Pair :=
  if p.2 < p.1 then p.swap else p

theorem normalize_eq_or_swap (p : Pair) : normalize p = p ∨ normalize p = p.swap := by
  by_cases h : p.2 < p.1 <;> simp [normalize,h]

theorem normalize_swap (p : Pair) : normalize p.swap = normalize p := by
  rcases p with ⟨u,v⟩
  rcases lt_trichotomy u v with h | h | h
  · simp [normalize,h,not_lt_of_ge h.le]
  · subst v
    simp [normalize]
  · simp [normalize,h,not_lt_of_ge h.le]

theorem normalize_idem (p : Pair) : normalize (normalize p) = normalize p := by
  rcases normalize_eq_or_swap p with h | h
  · exact congrArg normalize h
  · exact (congrArg normalize h).trans (normalize_swap p)

theorem terminalRow_swap (s : Sigma) (p : Pair) :
    terminalRow s p.swap = (terminalRow s p).map Prod.swap := by
  rcases p with ⟨u,v⟩
  by_cases h : u = v
  · subst v
    simp [terminalRow]
  · change (if v = u then [] else red (subst s v) (subst s u)) =
      (if u = v then [] else red (subst s u) (subst s v)).map Prod.swap
    rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    exact red_swap (subst s u) (subst s v)

def normRow (s : Sigma) (p : Pair) : List Pair := (terminalRow s p).map normalize

theorem normRow_swap (s : Sigma) (p : Pair) : normRow s p.swap = normRow s p := by
  simp only [normRow,terminalRow_swap,List.map_map]
  apply List.map_congr_left
  intro q _
  exact normalize_swap q

theorem normRow_normalize (s : Sigma) (p : Pair) :
    normRow s (normalize p) = normRow s p := by
  rcases normalize_eq_or_swap p with h | h
  · rw [h]
  · rw [h,normRow_swap]

def NormChild (s : Sigma) (p q : Pair) : Prop := q ∈ normRow s p

def normalizedCarrier (s : Sigma) : Set Pair :=
  {q | ∃ r ∈ (seeds : Finset Pair), Relation.ReflTransGen (NormChild s) (normalize r) q}

theorem native_swap (s : Sigma) (p : Pair) (hp : p ∈ bpaStatesNC s) :
    p.swap ∈ bpaStatesNC s := by
  obtain ⟨r,hr,hpath⟩ := hp
  refine ⟨r.swap,seeds_swapClosed r hr,hpath.lift Prod.swap ?_⟩
  intro u v huv
  exact ⟨by simpa using Ne.symm huv.1,child_swap huv.2⟩

theorem native_normalize (s : Sigma) (p : Pair) (hp : p ∈ bpaStatesNC s) :
    normalize p ∈ bpaStatesNC s := by
  rcases normalize_eq_or_swap p with h | h
  · rw [h]; exact hp
  · rw [h]; exact native_swap s p hp

theorem norm_step (s : Sigma) {p q : Pair} (h : ChildNC s p q) :
    NormChild s (normalize p) (normalize q) := by
  unfold NormChild
  rw [normRow_normalize]
  exact List.mem_map.mpr ⟨q,(mem_terminalRow s p q).mpr h,rfl⟩

theorem normalized_of_native (s : Sigma) (p : Pair) (hp : p ∈ bpaStatesNC s) :
    normalize p ∈ normalizedCarrier s := by
  obtain ⟨r,hr,hpath⟩ := hp
  exact ⟨r,hr,hpath.lift normalize (fun _ _ he => norm_step s he)⟩

theorem normalized_native (s : Sigma) (p : Pair) (hp : p ∈ normalizedCarrier s) :
    p ∈ bpaStatesNC s := by
  obtain ⟨r,hr,hpath⟩ := hp
  induction hpath with
  | refl => exact native_normalize s r ⟨r,hr,.refl⟩
  | tail _ hstep ih =>
    change _ ∈ (terminalRow s _).map normalize at hstep
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hstep
    have he := (mem_terminalRow s _ u).mp hu
    obtain ⟨seed,hseed,hreach⟩ := ih
    exact native_normalize s u ⟨seed,hseed,hreach.tail he⟩

theorem normalized_fixed (s : Sigma) (p : Pair) (hp : p ∈ normalizedCarrier s) :
    normalize p = p := by
  obtain ⟨r,_,hpath⟩ := hp
  induction hpath with
  | refl => exact normalize_idem r
  | tail _ hstep _ =>
    change _ ∈ (terminalRow s _).map normalize at hstep
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hstep
    exact normalize_idem u

theorem normalizedCarrier_eq (s : Sigma) :
    normalizedCarrier s = normalize '' bpaStatesNC s := by
  ext p
  constructor
  · intro hp
    exact ⟨p,normalized_native s p hp,normalized_fixed s p hp⟩
  · rintro ⟨q,hq,rfl⟩
    exact normalized_of_native s q hq

theorem ordered_lift_exact (s : Sigma) (p : Pair) :
    p ∈ bpaStatesNC s ↔ p ∈ normalizedCarrier s ∨ p.swap ∈ normalizedCarrier s := by
  constructor
  · intro hp
    have hn := normalized_of_native s p hp
    rcases normalize_eq_or_swap p with h | h
    · exact Or.inl (h ▸ hn)
    · exact Or.inr (h ▸ hn)
  · rintro (hp | hp)
    · exact normalized_native s p hp
    · simpa using native_swap s p.swap (normalized_native s p.swap hp)

theorem normalized_finite (s : Sigma) (h : (bpaStatesNC s).Finite) :
    (normalizedCarrier s).Finite := by
  rw [normalizedCarrier_eq]
  exact h.image normalize

def liftPair (p : Pair) : List Pair := if p.1 = p.2 then [p] else [p,p.swap]

def work (s : Sigma) (p : Pair) : Nat :=
  if p.1 = p.2 then 0 else (subst s p.1).length

def normalizedWork (s : Sigma) (p : Pair) : Nat :=
  if p.1 = p.2 then 0 else 2 * (subst s p.1).length

theorem work_liftPair (s : Sigma) (p : Pair) (h : Equiv1 p.1 p.2) :
    ((liftPair p).map (work s)).sum = normalizedWork s p := by
  have hl := (equiv1_subst s h).length_eq
  by_cases he : p.1 = p.2
  · simp [liftPair,work,normalizedWork,he]
  · simp [liftPair,work,normalizedWork,he,Ne.symm he,← hl,two_mul]

theorem work_lift_exact (s : Sigma) (ns : List Pair)
    (h : ∀ p ∈ ns, Equiv1 p.1 p.2) :
    (((ns.flatMap liftPair).map (work s))).sum =
      (ns.map (normalizedWork s)).sum := by
  induction ns with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs : ∀ q ∈ ps, Equiv1 q.1 q.2 := fun q hq => h q (by simp [hq])
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [work_liftPair s p hp, ih hs]

theorem expansion_cap_iff (s : Sigma) (ns : List Pair)
    (h : ∀ p ∈ ns, Equiv1 p.1 p.2) (L M E : Nat) :
    (L*M ≤ E ∧ (((ns.flatMap liftPair).map (work s))).sum ≤ E) ↔
      max (L*M) (ns.map (normalizedWork s)).sum ≤ E := by
  rw [work_lift_exact s ns h,max_le_iff]

end Psc.RenewalProducerRefinement

#print axioms Psc.RenewalProducerRefinement.normalize_eq_or_swap
#print axioms Psc.RenewalProducerRefinement.normalize_swap
#print axioms Psc.RenewalProducerRefinement.normalize_idem
#print axioms Psc.RenewalProducerRefinement.terminalRow_swap
#print axioms Psc.RenewalProducerRefinement.normRow_swap
#print axioms Psc.RenewalProducerRefinement.normRow_normalize
#print axioms Psc.RenewalProducerRefinement.native_swap
#print axioms Psc.RenewalProducerRefinement.native_normalize
#print axioms Psc.RenewalProducerRefinement.norm_step
#print axioms Psc.RenewalProducerRefinement.normalized_of_native
#print axioms Psc.RenewalProducerRefinement.normalized_native
#print axioms Psc.RenewalProducerRefinement.normalized_fixed
#print axioms Psc.RenewalProducerRefinement.normalizedCarrier_eq
#print axioms Psc.RenewalProducerRefinement.ordered_lift_exact
#print axioms Psc.RenewalProducerRefinement.normalized_finite
#print axioms Psc.RenewalProducerRefinement.work_liftPair
#print axioms Psc.RenewalProducerRefinement.work_lift_exact
#print axioms Psc.RenewalProducerRefinement.expansion_cap_iff
