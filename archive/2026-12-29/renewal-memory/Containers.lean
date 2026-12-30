import ReadLoop
import QueueSafety

namespace Renewal64.Containers
open Memory Psc.RenewalFIFO Psc.RenewalProducerRefinement Psc.SerializedRenewal

/-- The key is the full ordered pair. Equality is structural, including
    orientation. Hash buckets and the Mojo token encoder are separate. -/
structure Store where
  data : Array State
  ids : Std.HashMap State Nat

def start : Store := ⟨#[],∅⟩
def push (p : Store) (a : State) : Store :=
  ⟨p.data.push a,p.ids.insert a p.data.size⟩
def Indexed (p : Store) : Prop :=
  ∀ (a : State) (i : Nat), p.ids[a]? = some i ↔ p.data.toList[i]? = some a

theorem empty_index : Indexed start := by
  simp [Indexed,start]

theorem member {p : Store} (h : Indexed p) (a : State) :
    p.ids.contains a = true ↔ a ∈ p.data.toList := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  constructor
  · intro yes
    cases eq : p.ids[a]? with
    | none => simp [eq] at yes
    | some i => exact List.mem_of_getElem? ((h a i).mp eq)
  · intro mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    rw [(h a i).mpr hi]
    rfl

theorem push_index {p : Store} (idx : Indexed p) {a : State}
    (fresh : a ∉ p.data.toList) : Indexed (push p a) := by
  intro b i
  simp only [push,Array.toList_push,Std.HashMap.getElem?_insert]
  by_cases old : i < p.data.toList.length
  · rw [List.getElem?_append_left old]
    by_cases e : a = b
    · subst b
      have miss : p.data.toList[i]? ≠ some a := fun h => fresh (List.mem_of_getElem? h)
      have ne : p.data.size ≠ i := by rw [Array.length_toList] at old; omega
      simp only [beq_iff_eq,ite_true,Option.some.injEq,miss,ne] <;> simp
    · simpa [e,Ne.symm e] using idx b i
  · rw [List.getElem?_append_right (Nat.le_of_not_gt old)]
    have miss : p.ids[b]? ≠ some i := by
      intro hit
      have m := (idx b i).mp hit
      rw [List.getElem?_eq_none (Nat.le_of_not_gt old)] at m
      contradiction
    rw [Array.length_toList] at old ⊢
    by_cases e : i = p.data.size
    · subst i
      by_cases eq : a = b
      · subst b; simp
      · simp [eq,miss]
    · have off : [a][i-p.data.size]? = none := List.getElem?_eq_none (by simp; omega)
      rw [off]
      by_cases eq : a = b
      · subst b; simp [Ne.symm e]
      · simp [eq,miss]

structure Buffer where
  data : Array State
  head : Nat

def Buffer.tail (q : Buffer) := q.data.toList.drop q.head
def Buffer.pop (q : Buffer) : Buffer := {q with head := q.head+1}
def Buffer.enqueue (q : Buffer) (cs : List State) : Buffer :=
  ⟨q.data ++ cs.toArray,q.head+1⟩

theorem head_some {q : Buffer} {a : State} (e : q.data[q.head]? = some a) :
    q.tail = a :: q.pop.tail ∧ q.head < q.data.toList.length := by
  have r : q.data.toList[q.head]? = some a := by simpa using e
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp r
  exact ⟨by rw [Buffer.tail,List.drop_eq_getElem_cons lt,eq]; rfl,lt⟩

theorem enqueue_tail (q : Buffer) (cs : List State) (lt : q.head < q.data.toList.length) :
    (q.enqueue cs).tail = q.pop.tail ++ cs := by
  have sub : q.head+1-q.data.size = 0 := by rw [Array.length_toList] at lt; omega
  simp [Buffer.tail,Buffer.enqueue,Buffer.pop,List.drop_append,sub]

def view (p : Store) (q : Buffer) : Work :=
  ⟨p.data.toList.toFinset,p.data.toList.reverse,q.tail⟩

def generate (s : Sigma) (S L : Nat) : Nat → Store → Buffer → Option (Store × Buffer)
  | 0,p,q => if q.tail.isEmpty then some (p,q) else none
  | n+1,p,q =>
    match q.data[q.head]? with
    | none => some (p,q)
    | some a =>
      if p.ids.contains a then generate s S L n p q.pop
      else if p.data.size < S ∧ a.1.length ≤ L then
        generate s S L n (push p a) (q.enqueue (normRow s a))
      else none

def result (r : Option (Store × Buffer)) := r.map (fun z => view z.1 z.2)

theorem generate_eq (s : Sigma) (S L n : Nat) (p : Store) (q : Buffer)
    (idx : Indexed p) (nd : p.data.toList.Nodup) :
    result (generate s S L n p q) = run s S L n (view p q) ∧
    ∀ z, generate s S L n p q = some z → Indexed z.1 := by
  induction n generalizing p q with
  | zero =>
    rw [generate,run]
    change result (if q.tail.isEmpty then some (p,q) else none) =
      (if q.tail.isEmpty then some (view p q) else none) ∧ _
    split <;> simp [result,idx]
  | succ n ih =>
    rw [generate,run]
    cases e : q.data[q.head]? with
    | none =>
      have eq : q.data.toList[q.head]? = none := by simpa using e
      have nil : (view p q).queue = [] :=
        List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp eq)
      rw [nil]
      simp [result,idx]
    | some a =>
      obtain ⟨head,lt⟩ := head_some (q:=q) e
      have front : (view p q).queue = a::q.pop.tail := head
      rw [front]
      have seen : a ∈ (view p q).seen ↔ a ∈ p.data.toList := List.mem_toFinset
      have size : (view p q).seen.card = p.data.size :=
        (List.toFinset_card_of_nodup nd).trans Array.length_toList
      simp only [member idx,seen,size]
      by_cases mem : a ∈ p.data.toList
      · simp only [mem,ite_true]
        exact ih _ _ idx nd
      simp only [mem,ite_false]
      split
      · have fresh : (push p a).data.toList.Nodup := by
          simp [push,List.nodup_append,nd]
          have absent : a ∉ p.data := by simpa using mem
          exact fun u v h eq => absent (eq ▸ h)
        have link : visit s (view p q) a q.pop.tail =
            view (push p a) (q.enqueue (normRow s a)) := by
          simp [visit,view,push,enqueue_tail q _ lt]
        rw [link]
        exact ih _ _ (push_index idx mem) fresh
      · simp [result]

def realize (a : Canonical) := generate a.raw.marks.graph.sigma
  a.raw.caps.states a.raw.caps.length (3+a.raw.summary.edges) start ⟨roots.toArray,0⟩

theorem generated (a : Canonical) :
    ∃ p q, realize a = some (p,q) ∧ Indexed p ∧ p.data.toList = a.out.revOrder.reverse := by
  have h := generate_eq a.raw.marks.graph.sigma a.raw.caps.states a.raw.caps.length
    (3+a.raw.summary.edges) start ⟨roots.toArray,0⟩ empty_index (by simp [start])
  have e : view start ⟨roots.toArray,0⟩ = initial := by simp [view,start,Buffer.tail,initial]
  rw [e] at h
  have ok : result (realize a) = some a.out := h.1.trans a.done
  cases r : realize a with
  | none => rw [r] at ok; contradiction
  | some z =>
    obtain ⟨p,q⟩ := z
    rw [r] at ok
    have eq := congrArg Work.revOrder (Option.some.inj ok)
    exact ⟨p,q,rfl,h.2 _ r,by simpa [view] using congrArg List.reverse eq⟩

def resolve (p : Store) (cs : List State) := cs.mapM (fun c => p.ids[c]?)

theorem resolve_order {p : Store} (idx : Indexed p) (cs : List State)
    (closed : ∀ c ∈ cs, c ∈ p.data.toList) :
    ∃ ids, resolve p cs = some ids ∧ ids.map (fun j => p.data.toList[j]?) = cs.map some := by
  induction cs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (closed c List.mem_cons_self)
    obtain ⟨ids,r,back⟩ := ih (fun x h => closed x (List.mem_cons_of_mem _ h))
    refine ⟨i::ids,?_,by simp only [List.map_cons,hi,back]⟩
    unfold resolve at r ⊢
    simp [List.mapM_cons,(idx c i).mpr hi,r]

end Renewal64.Containers
#print axioms Renewal64.Containers.empty_index
#print axioms Renewal64.Containers.member
#print axioms Renewal64.Containers.push_index
#print axioms Renewal64.Containers.head_some
#print axioms Renewal64.Containers.enqueue_tail
#print axioms Renewal64.Containers.generate_eq
#print axioms Renewal64.Containers.generated
#print axioms Renewal64.Containers.resolve_order
