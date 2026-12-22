import ProducerRefinement

/-! FIFO dequeue-time duplicate suppression, matching the successful
untruncated discovery branch of the vendored normalized builder. The
finite fuel is an analysis witness, not a new required producer cap. -/
namespace Psc.RenewalFIFO
open Psc.RenewalReflection Psc.RenewalProducerRefinement Psc.Descendants

def roots : List Pair :=
  [([0,1],[1,0]),([0,2],[2,0]),([1,2],[2,1])]

theorem root_iff (p : Pair) :
    p ∈ roots ↔ ∃ r ∈ (seeds : Finset Pair), normalize r = p := by
  have h : p ∈ seedList.map normalize ↔ ∃ r ∈ (seeds : Finset Pair), normalize r = p := by
    simp only [List.mem_map, seedList_iff]
  rw [← h]
  have e : seedList.map normalize =
      [([0,1],[1,0]),([0,1],[1,0]),([0,2],[2,0]),([0,2],[2,0]),
       ([1,2],[2,1]),([1,2],[2,1])] := by decide
  rw [e]
  simp [roots]

theorem root_native (s : Sigma) (p : Pair) (hp : p ∈ roots) :
    p ∈ normalizedCarrier s := by
  obtain ⟨r,hr,rfl⟩ := (root_iff p).mp hp
  exact ⟨r,hr,.refl⟩

theorem child_native (s : Sigma) (p q : Pair) (hp : p ∈ normalizedCarrier s)
    (hq : q ∈ normRow s p) : q ∈ normalizedCarrier s := by
  obtain ⟨r,hr,hpath⟩ := hp
  exact ⟨r,hr,hpath.tail hq⟩

structure Work where
  seen : Finset Pair
  revOrder : List Pair
  queue : List Pair

def initial : Work := ⟨∅,[],roots⟩

def skip (w : Work) (tail : List Pair) : Work := {w with queue := tail}

def visit (s : Sigma) (w : Work) (p : Pair) (tail : List Pair) : Work :=
  ⟨insert p w.seen,p::w.revOrder,tail ++ normRow s p⟩

structure Invariant (s : Sigma) (w : Work) : Prop where
  known : ∀ p ∈ w.seen, p ∈ normalizedCarrier s
  pending : ∀ p ∈ w.queue, p ∈ normalizedCarrier s
  seedsCovered : ∀ p ∈ roots, p ∈ w.seen ∨ p ∈ w.queue
  childrenCovered : ∀ p ∈ w.seen, ∀ q ∈ normRow s p, q ∈ w.seen ∨ q ∈ w.queue
  same : w.revOrder.toFinset = w.seen
  unique : w.revOrder.Nodup

theorem initial_inv (s : Sigma) : Invariant s initial := by
  constructor
  · simp [initial]
  · exact root_native s
  · intro p hp
    exact Or.inr hp
  · simp [initial]
  · rfl
  · simp [initial]

theorem skip_inv (s : Sigma) (w : Work) (p : Pair) (tail : List Pair)
    (h : Invariant s w) (hq : w.queue = p::tail) (hp : p ∈ w.seen) :
    Invariant s (skip w tail) := by
  have covered : ∀ x, x ∈ w.seen ∨ x ∈ w.queue → x ∈ w.seen ∨ x ∈ tail := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · rw [hq,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl hp
      · exact Or.inr hx
  exact ⟨h.known,fun x hx => h.pending x (by rw [hq]; exact List.mem_cons_of_mem _ hx),
    fun x hx => covered x (h.seedsCovered x hx),
    fun x hx y hy => covered y (h.childrenCovered x hx y hy),h.same,h.unique⟩

theorem visit_inv (s : Sigma) (w : Work) (p : Pair) (tail : List Pair)
    (h : Invariant s w) (hq : w.queue = p::tail) (hp : p ∉ w.seen) :
    Invariant s (visit s w p tail) := by
  have hn : p ∈ normalizedCarrier s := h.pending p (by rw [hq]; simp)
  have covered : ∀ x, x ∈ w.seen ∨ x ∈ w.queue →
      x ∈ (visit s w p tail).seen ∨ x ∈ (visit s w p tail).queue := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (Finset.mem_insert_of_mem hx)
    · rw [hq,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (List.mem_append_left _ hx)
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hn
    · exact h.known x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.pending x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
    · exact child_native s p x hn hx
  · intro x hx
    exact covered x (h.seedsCovered x hx)
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr (List.mem_append_right _ hy)
    · exact covered y (h.childrenCovered x hx y hy)
  · simp [visit,h.same]
  · have hp' : p ∉ w.revOrder := by
      intro hh
      apply hp
      rw [← h.same]
      exact List.mem_toFinset.mpr hh
    exact List.nodup_cons.mpr ⟨hp',h.unique⟩

/-- Fuel counts dequeued slots, including duplicate occurrences. The original
builder checks the state cap before the word-length cap for unseen states. -/
def run (s : Sigma) (S L : Nat) : Nat → Work → Option Work
  | 0,w => if w.queue.isEmpty then some w else none
  | f+1,w =>
    match w.queue with
    | [] => some w
    | p::tail =>
      if p ∈ w.seen then run s S L f (skip w tail)
      else if w.seen.card < S ∧ p.1.length ≤ L then
        run s S L f (visit s w p tail)
      else none

def Caps (S L : Nat) (w : Work) : Prop :=
  w.seen.card ≤ S ∧ ∀ p ∈ w.seen, p.1.length ≤ L

theorem run_sound (s : Sigma) (S L f : Nat) (w out : Work)
    (h : Invariant s w) (hc : Caps S L w) (hr : run s S L f w = some out) :
    Invariant s out ∧ Caps S L out ∧ out.queue = [] := by
  induction f generalizing w with
  | zero =>
    cases hq : w.queue with
    | nil =>
      have he : w = out := by simpa [run,hq] using hr
      subst out
      exact ⟨h,hc,hq⟩
    | cons p tail => simp [run,hq] at hr
  | succ f ih =>
    cases hq : w.queue with
    | nil =>
      have he : w = out := by simpa [run,hq] using hr
      subst out
      exact ⟨h,hc,hq⟩
    | cons p tail =>
      by_cases hp : p ∈ w.seen
      · exact ih (skip w tail) (skip_inv s w p tail h hq hp) hc
          (by simpa [run,hq,hp] using hr)
      · by_cases hb : w.seen.card < S ∧ p.1.length ≤ L
        · have hc' : Caps S L (visit s w p tail) := by
            refine ⟨?_,?_⟩
            · simp [visit,Finset.card_insert_of_notMem hp]
              omega
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hb.2
              · exact hc.2 x hx
          exact ih (visit s w p tail) (visit_inv s w p tail h hq hp) hc'
            (by simpa [run,hq,hp,hb] using hr)
        · simp [run,hq,hp,hb] at hr

theorem finished_exact (s : Sigma) (w : Work) (h : Invariant s w)
    (hq : w.queue = []) : (↑w.seen : Set Pair) = normalizedCarrier s := by
  apply Set.Subset.antisymm h.known
  intro x hx
  obtain ⟨r,hr,hpath⟩ := hx
  induction hpath with
  | refl =>
    have hroot : normalize r ∈ roots := (root_iff _).mpr ⟨r,hr,rfl⟩
    simpa [hq] using h.seedsCovered _ hroot
  | tail _ he ih =>
    simpa [hq] using h.childrenCovered _ ih _ he

theorem run_exact (s : Sigma) (S L f : Nat) (out : Work)
    (h : run s S L f initial = some out) :
    (↑out.seen : Set Pair) = normalizedCarrier s ∧
    out.revOrder.Nodup ∧ out.revOrder.toFinset = out.seen ∧ Caps S L out := by
  have hcap : Caps S L initial := by simp [Caps,initial]
  obtain ⟨hi,hc,hq⟩ := run_sound s S L f initial out (initial_inv s) hcap h
  exact ⟨finished_exact s out hi hq,hi.unique,hi.same,hc⟩

/-- A finite envelope bounds unique visits. Each such visit appends at most B
literal child slots. Thus queue length plus remaining visits times B is
sufficient fuel even with repeated targets and duplicate pending slots. -/
theorem run_complete (s : Sigma) (D : Finset Pair) (S L B f : Nat) (w : Work)
    (hD : normalizedCarrier s ⊆ (↑D : Set Pair))
    (hS : D.card ≤ S)
    (hL : ∀ p ∈ D, p.1.length ≤ L)
    (hB : ∀ p ∈ D, (normRow s p).length ≤ B)
    (hi : Invariant s w)
    (hf : w.queue.length + (D.card - w.seen.card)*B ≤ f) :
    ∃ out, run s S L f w = some out := by
  induction f generalizing w with
  | zero =>
    have hq : w.queue = [] := by
      apply List.length_eq_zero_iff.mp
      omega
    exact ⟨w,by simp [run,hq]⟩
  | succ f ih =>
    cases hq : w.queue with
    | nil => exact ⟨w,by simp [run,hq]⟩
    | cons p tail =>
      have hqf : tail.length+1+(D.card-w.seen.card)*B ≤ f+1 := by
        simpa [hq,Nat.add_assoc] using hf
      by_cases hp : p ∈ w.seen
      · have hnext : (skip w tail).queue.length +
            (D.card-(skip w tail).seen.card)*B ≤ f := by
          change tail.length+(D.card-w.seen.card)*B ≤ f
          omega
        obtain ⟨out,ho⟩ := ih (skip w tail) (skip_inv s w p tail hi hq hp) hnext
        exact ⟨out,by simpa [run,hq,hp] using ho⟩
      · have hpD : p ∈ D := hD (hi.pending p (by rw [hq]; simp))
        have hsub : insert p w.seen ⊆ D := by
          intro q hq'
          rcases Finset.mem_insert.mp hq' with rfl | hq'
          · exact hpD
          · exact hD (hi.known q hq')
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hp] at hc
        have hcap : w.seen.card < S ∧ p.1.length ≤ L :=
          ⟨by omega,hL p hpD⟩
        have hd : D.card-w.seen.card = (D.card-(w.seen.card+1))+1 := by omega
        rw [hd,Nat.add_mul,one_mul] at hqf
        have hrow := hB p hpD
        have hnext : (visit s w p tail).queue.length +
            (D.card-(visit s w p tail).seen.card)*B ≤ f := by
          simp only [visit,List.length_append,Finset.card_insert_of_notMem hp]
          omega
        obtain ⟨out,ho⟩ := ih (visit s w p tail)
          (visit_inv s w p tail hi hq hp) hnext
        exact ⟨out,by simpa [run,hq,hp,hcap] using ho⟩

theorem sufficient_caps (s : Sigma) (D : Finset Pair) (S L B : Nat)
    (hD : normalizedCarrier s ⊆ (↑D : Set Pair)) (hS : D.card ≤ S)
    (hL : ∀ p ∈ D, p.1.length ≤ L) (hB : ∀ p ∈ D, (normRow s p).length ≤ B) :
    ∃ out, run s S L (3+D.card*B) initial = some out ∧
      (↑out.seen : Set Pair) = normalizedCarrier s := by
  obtain ⟨out,ho⟩ := run_complete s D S L B (3+D.card*B) initial
    hD hS hL hB (initial_inv s) (by simp [initial,roots])
  exact ⟨out,ho,(run_exact s S L _ out ho).1⟩


/-- Stable first-occurrence filtering, with the already visited set as input. -/
def stableUnseen (V : Finset Pair) : List Pair → List Pair
  | [] => []
  | p :: tail =>
    if p ∈ V then stableUnseen V tail
    else p :: stableUnseen (insert p V) tail

theorem stableUnseen_append (V : Finset Pair) (a b : List Pair) :
    stableUnseen V (a ++ b) =
      stableUnseen V a ++ stableUnseen (V ∪ a.toFinset) b := by
  induction a generalizing V with
  | nil => simp [stableUnseen]
  | cons p tail ih =>
    by_cases hp : p ∈ V
    · have he : V ∪ (p :: tail).toFinset = V ∪ tail.toFinset := by
        ext x
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro (hx | hx | hx)
          · exact Or.inl hx
          · exact Or.inl (hx ▸ hp)
          · exact Or.inr hx
        · intro hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      simp [stableUnseen, hp, ih, he]
    · have he : V ∪ (p :: tail).toFinset = insert p V ∪ tail.toFinset := by
        ext x
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        tauto
      simp [stableUnseen, hp, ih, he]

theorem duplicate_pop_stutter (V : Finset Pair) (p : Pair) (tail : List Pair)
    (hp : p ∈ V) :
    stableUnseen V (p :: tail) = stableUnseen V tail := by
  simp [stableUnseen, hp]

theorem fresh_pop_simulation (s : Sigma) (V : Finset Pair) (p : Pair)
    (tail : List Pair) (hp : p ∉ V) :
    stableUnseen V (p :: tail) = p :: stableUnseen (insert p V) tail ∧
    stableUnseen (insert p V) (tail ++ normRow s p) =
      stableUnseen (insert p V) tail ++
        stableUnseen (insert p V ∪ tail.toFinset) (normRow s p) := by
  exact ⟨by simp [stableUnseen, hp], stableUnseen_append _ _ _⟩

/-- Count literal child slots using the reverse first-visit list. -/
def appendedSlots (s : Sigma) (w : Work) : Nat :=
  (w.revOrder.map fun p => (normRow s p).length).sum

/-- Exact accounting for a successful run, recording actual pops rather
than the supplied (possibly excessive) fuel. -/
inductive Counted (s : Sigma) : Work → Nat → Work → Prop
  | done (w : Work) (hq : w.queue = []) : Counted s w 0 w
  | duplicate (w : Work) (p : Pair) (tail : List Pair) (k : Nat) (out : Work)
      (hq : w.queue = p :: tail) (hp : p ∈ w.seen)
      (next : Counted s (skip w tail) k out) : Counted s w (k+1) out
  | fresh (w : Work) (p : Pair) (tail : List Pair) (k : Nat) (out : Work)
      (hq : w.queue = p :: tail) (hp : p ∉ w.seen)
      (next : Counted s (visit s w p tail) k out) : Counted s w (k+1) out

theorem counted_accounting (s : Sigma) (w out : Work) (k : Nat)
    (h : Counted s w k out) :
    k + out.queue.length + appendedSlots s w =
      w.queue.length + appendedSlots s out := by
  induction h with
  | done w hq => simp
  | duplicate w p tail k out hq hp next ih =>
    simp only [skip, appendedSlots] at ih
    rw [hq]
    simp only [List.length_cons]
    unfold appendedSlots
    omega
  | fresh w p tail k out hq hp next ih =>
    simp only [visit, appendedSlots, List.length_append, List.map_cons,
      List.sum_cons] at ih
    rw [hq]
    simp only [List.length_cons]
    unfold appendedSlots
    omega

theorem run_counted (s : Sigma) (S L f : Nat) (w out : Work)
    (hr : run s S L f w = some out) :
    ∃ k ≤ f, Counted s w k out := by
  induction f generalizing w with
  | zero =>
    cases hq : w.queue with
    | nil =>
      have he : w = out := by simpa [run,hq] using hr
      subst out
      exact ⟨0, Nat.le_refl _, .done w hq⟩
    | cons p tail => simp [run,hq] at hr
  | succ f ih =>
    cases hq : w.queue with
    | nil =>
      have he : w = out := by simpa [run,hq] using hr
      subst out
      exact ⟨0, Nat.zero_le _, .done w hq⟩
    | cons p tail =>
      by_cases hp : p ∈ w.seen
      · obtain ⟨k,hk,ht⟩ := ih (skip w tail) (by simpa [run,hq,hp] using hr)
        exact ⟨k+1, Nat.succ_le_succ hk, .duplicate w p tail k out hq hp ht⟩
      · by_cases hb : w.seen.card < S ∧ p.1.length ≤ L
        · obtain ⟨k,hk,ht⟩ := ih (visit s w p tail)
            (by simpa [run,hq,hp,hb] using hr)
          exact ⟨k+1, Nat.succ_le_succ hk, .fresh w p tail k out hq hp ht⟩
        · simp [run,hq,hp,hb] at hr

theorem exact_dequeue_budget (s : Sigma) (S L f : Nat) (out : Work)
    (hr : run s S L f initial = some out) :
    ∃ k ≤ f, Counted s initial k out ∧ k = 3 + appendedSlots s out := by
  obtain ⟨k,hk,ht⟩ := run_counted s S L f initial out hr
  have hc : Caps S L initial := by simp [Caps,initial]
  obtain ⟨_,_,hq⟩ := run_sound s S L f initial out (initial_inv s) hc hr
  have ha := counted_accounting s initial out k ht
  exact ⟨k,hk,ht,by simpa [initial,roots,appendedSlots,hq] using ha⟩


/-- Abstract enqueue-deduplicated execution: only fresh visits consume
a step. Pending slots are stable-filtered before appending new children. -/
inductive EnqueueTrace (s : Sigma) :
    Finset Pair → List Pair → List Pair → List Pair → Prop
  | done (V : Finset Pair) (O : List Pair) :
      EnqueueTrace s V O [] O
  | fresh (V : Finset Pair) (O : List Pair) (p : Pair) (tail : List Pair)
      (out : List Pair) (hp : p ∉ V)
      (next : EnqueueTrace s (insert p V) (p :: O)
        (tail ++ stableUnseen (insert p V ∪ tail.toFinset) (normRow s p)) out) :
      EnqueueTrace s V O (p :: tail) out

theorem stableUnseen_union (V : Finset Pair) (q : List Pair) :
    V ∪ (stableUnseen V q).toFinset = V ∪ q.toFinset := by
  induction q generalizing V with
  | nil => simp [stableUnseen]
  | cons p tail ih =>
    by_cases hp : p ∈ V
    · have he : V ∪ (p :: tail).toFinset = V ∪ tail.toFinset := by
        ext x
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro (hx | hx | hx)
          · exact Or.inl hx
          · subst x
            exact Or.inl hp
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      simp [stableUnseen, hp, ih, he]
    · simp only [stableUnseen, hp, ite_false, List.toFinset_cons]
      have assoc (A : Finset Pair) :
          V ∪ insert p A = insert p V ∪ A := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [assoc, ih, assoc]

theorem counted_enqueue_trace (s : Sigma) (w out : Work) (k : Nat)
    (h : Counted s w k out) :
    EnqueueTrace s w.seen w.revOrder (stableUnseen w.seen w.queue) out.revOrder := by
  induction h with
  | done w hq =>
    rw [hq]
    exact .done w.seen w.revOrder
  | duplicate w p tail k out hq hp next ih =>
    rw [hq, duplicate_pop_stutter _ _ _ hp]
    exact ih
  | fresh w p tail k out hq hp next ih =>
    rw [hq, (fresh_pop_simulation s w.seen p tail hp).1]
    apply EnqueueTrace.fresh _ _ _ _ _ hp
    change EnqueueTrace s (insert p w.seen) (p :: w.revOrder)
      (stableUnseen (insert p w.seen) tail ++
        stableUnseen (insert p w.seen ∪
          (stableUnseen (insert p w.seen) tail).toFinset) (normRow s p)) out.revOrder
    rw [stableUnseen_union, ← stableUnseen_append]
    exact ih

theorem successful_enqueue_trace (s : Sigma) (S L f : Nat) (out : Work)
    (hr : run s S L f initial = some out) :
    EnqueueTrace s initial.seen initial.revOrder
      (stableUnseen initial.seen initial.queue) out.revOrder := by
  obtain ⟨k,_,ht⟩ := run_counted s S L f initial out hr
  exact counted_enqueue_trace s initial out k ht

end Psc.RenewalFIFO

#print axioms Psc.RenewalFIFO.root_iff
#print axioms Psc.RenewalFIFO.root_native
#print axioms Psc.RenewalFIFO.child_native
#print axioms Psc.RenewalFIFO.initial_inv
#print axioms Psc.RenewalFIFO.skip_inv
#print axioms Psc.RenewalFIFO.visit_inv
#print axioms Psc.RenewalFIFO.run_sound
#print axioms Psc.RenewalFIFO.finished_exact
#print axioms Psc.RenewalFIFO.run_exact
#print axioms Psc.RenewalFIFO.run_complete
#print axioms Psc.RenewalFIFO.sufficient_caps
#print axioms Psc.RenewalFIFO.stableUnseen_append
#print axioms Psc.RenewalFIFO.duplicate_pop_stutter
#print axioms Psc.RenewalFIFO.fresh_pop_simulation
#print axioms Psc.RenewalFIFO.counted_accounting
#print axioms Psc.RenewalFIFO.run_counted
#print axioms Psc.RenewalFIFO.exact_dequeue_budget
#print axioms Psc.RenewalFIFO.stableUnseen_union
#print axioms Psc.RenewalFIFO.counted_enqueue_trace
#print axioms Psc.RenewalFIFO.successful_enqueue_trace
