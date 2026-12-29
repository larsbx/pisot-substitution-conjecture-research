import FIFOCompleteness

/- FIFO refinement for the bounded producer. A single pending flag stands for
the first overlength slot, regardless of the rest of the literal queue. -/
namespace Psc.QueueMarker
open Psc.RenewalReflection Psc.RenewalProducerRefinement Psc.RenewalFIFO

structure Pending where
  front : List Pair
  blocked : Bool

def pack (L : Nat) : List Pair → Pending
  | [] => ⟨[],false⟩
  | p::ps => if p.1.length ≤ L then
      let r := pack L ps
      ⟨p::r.front,r.blocked⟩
    else ⟨[],true⟩

def append (w : Pending) (r : Pending) : Pending :=
  if w.blocked then w else ⟨w.front ++ r.front,r.blocked⟩

theorem pack_append (L : Nat) (a b : List Pair) :
    pack L (a ++ b) = append (pack L a) (pack L b) := by
  induction a with
  | nil => simp [pack,append]
  | cons p ps ih =>
    by_cases h : p.1.length ≤ L
    · cases hb : (pack L ps).blocked <;> simp [pack,h,ih,append,hb]
    · simp [pack,h,append]

open Psc.Binomial Psc.Reduction

abbrev Track := List (Fin 3)

theorem norm_length (u v : Track) (h : u.length = v.length) :
    (normalize (u,v)).1.length = u.length := by
  rcases normalize_eq_or_swap (u,v) with e | e
  · rw [e]
  · rw [e]; exact h.symm

theorem excess (L : Nat) (pu pv u v : Track)
    (hu : L < pu.length) (he : pu.length = pv.length) :
    pack L ((redAux pu pv u v).map normalize) = ⟨[],true⟩ := by
  have hn : pu ≠ [] := by intro e; simp [e] at hu
  induction u generalizing pu pv v with
  | nil =>
    rw [redAux_of_nil _ _ (.inl rfl)]
    simp [hn,pack,norm_length pu pv he, Nat.not_le.mpr hu]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [redAux_of_nil _ _ (.inr rfl)]
      simp [hn,pack,norm_length pu pv he, Nat.not_le.mpr hu]
    | cons b v =>
      have he' : (pu ++ [a]).length = (pv ++ [b]).length := by simp [he]
      have hu' : L < (pu ++ [a]).length := by simp; omega
      rw [redAux_cons_cons]
      split
      · rw [List.map_cons,pack,norm_length _ _ he',ite_eq_right (Nat.not_le.mpr hu')]
      · exact ih _ _ _ hu' he' (by simp)

def bounded (L : Nat) : Track → Track → Track → Track → Pending
  | pu,pv,a::u,b::v =>
    if L ≤ pu.length then ⟨[],true⟩
    else if (pu ++ [a]).Perm (pv ++ [b]) then
      let r := bounded L [] [] u v
      ⟨normalize (pu ++ [a],pv ++ [b]) :: r.front,r.blocked⟩
    else bounded L (pu ++ [a]) (pv ++ [b]) u v
  | pu,pv,_,_ => pack L ((if pu = [] ∧ pv = [] then [] else [(pu,pv)]).map normalize)

theorem bounded_spec (L : Nat) (pu pv u v : Track) (he : pu.length = pv.length) :
    bounded L pu pv u v = pack L ((redAux pu pv u v).map normalize) := by
  induction u generalizing pu pv v with
  | nil => rw [redAux_of_nil _ _ (.inl rfl),bounded]; simp
  | cons a u ih =>
    cases v with
    | nil => rw [redAux_of_nil _ _ (.inr rfl),bounded]; simp
    | cons b v =>
      have he' : (pu ++ [a]).length = (pv ++ [b]).length := by simp [he]
      rw [bounded,redAux_cons_cons]
      by_cases h : L ≤ pu.length
      · have hx : L < (pu ++ [a]).length := by simp; omega
        rw [ite_eq_left h]
        split
        · rw [List.map_cons,pack,norm_length _ _ he',ite_eq_right (Nat.not_le.mpr hx)]
        · exact (excess L _ _ _ _ hx he').symm
      · have hx : (pu ++ [a]).length ≤ L := by simp; omega
        rw [ite_eq_right h]
        split
        · rw [List.map_cons,pack,norm_length _ _ he',ite_eq_left hx,ih [] [] v rfl]
        · exact ih _ _ _ he'

def children (s : Sigma) (L : Nat) (p : Pair) :=
  if p.1 = p.2 then (⟨[],false⟩ : Pending)
  else bounded L [] [] (subst s p.1) (subst s p.2)

theorem children_exact (s : Sigma) (L : Nat) (p : Pair) :
    children s L p = pack L (normRow s p) := by
  unfold children normRow terminalRow
  split
  · rfl
  · exact bounded_spec L _ _ _ _ rfl

inductive Status where
  | fuel | states | length | complete
  deriving DecidableEq, Repr
structure Answer where
  status : Status
  seen : Finset Pair
  order : List Pair
  deriving DecidableEq

def answer (z : Status) (V : Finset Pair) (O : List Pair) : Answer := ⟨z,V,O.reverse⟩

def full (s : Sigma) (S L : Nat) :
    Nat → Finset Pair → List Pair → List Pair → Answer
  | 0,V,O,q => answer (if q.isEmpty then .complete else .fuel) V O
  | _+1,V,O,[] => answer .complete V O
  | f+1,V,O,p::ps =>
    if p ∈ V then full s S L f V O ps
    else if V.card < S then
      if p.1.length ≤ L then full s S L f (insert p V) (p::O) (ps ++ normRow s p)
      else answer .length V O
    else answer .states V O

def stream (s : Sigma) (S L : Nat) :
    Nat → Finset Pair → List Pair → Pending → Answer
  | 0,V,O,w => answer (if w.front.isEmpty && !w.blocked then .complete else .fuel) V O
  | f+1,V,O,w =>
    match w.front with
    | [] => if w.blocked then answer (if V.card < S then .length else .states) V O
            else answer .complete V O
    | p::ps =>
      if p ∈ V then stream s S L f V O ⟨ps,w.blocked⟩
      else if V.card < S then
        let next := if w.blocked then (⟨ps,true⟩ : Pending)
                    else append ⟨ps,false⟩ (children s L p)
        stream s S L f (insert p V) (p::O) next
      else answer .states V O

def Fits (L : Nat) (V : Finset Pair) : Prop := ∀ p ∈ V, p.1.length ≤ L

theorem stream_exact (s : Sigma) (S L f : Nat) (V : Finset Pair) (O q : List Pair)
    (hv : Fits L V) :
    stream s S L f V O (pack L q) = full s S L f V O q := by
  induction f generalizing V O q with
  | zero =>
    cases q with
    | nil => rfl
    | cons p ps => by_cases h : p.1.length ≤ L <;> simp [stream,pack,full,h]
  | succ f ih =>
    cases q with
    | nil => rfl
    | cons p ps =>
      by_cases h : p.1.length ≤ L
      · rw [full,stream,pack,ite_eq_left h]
        dsimp only
        by_cases hp : p ∈ V
        · simp only [hp,ite_true]
          exact ih _ _ _ hv
        simp only [hp,ite_false,h,ite_true]
        split
        · have hv' : Fits L (insert p V) := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl|hm
            · exact h
            exact hv a hm
          rw [← ih _ _ _ hv',pack_append,children_exact]
          cases hb : pack L ps with
          | mk ps' flag => cases flag <;> rfl
        · rfl
      · have hp : p ∉ V := fun hm => h (hv _ hm)
        by_cases hc : V.card < S <;> simp [pack,h,stream,full,hp,hc]

theorem success (s : Sigma) (S L f : Nat) (w out : Work)
    (h : run s S L f w = some out) :
    full s S L f w.seen w.revOrder w.queue = answer .complete out.seen out.revOrder := by
  induction f generalizing w with
  | zero =>
    rw [run] at h
    split at h
    · rename_i he
      cases h
      simp [full,he]
    · contradiction
  | succ f ih =>
    rw [run] at h
    cases he : w.queue with
    | nil =>
      rw [he] at h
      simp only at h
      cases h
      rfl
    | cons p ps =>
      rw [he] at h
      dsimp only at h
      rw [full]
      split at h
      · rename_i hp
        rw [ite_eq_left hp]
        exact ih _ h
      · rename_i hp
        split at h
        · rename_i hc
          rw [ite_eq_right hp,ite_eq_left hc.1,ite_eq_left hc.2]
          exact ih _ h
        · contradiction

theorem stream_complete (s : Sigma) (S L f : Nat) (out : Work)
    (h : run s S L f initial = some out) :
    stream s S L f ∅ [] (pack L roots) = answer .complete out.seen out.revOrder := by
  rw [stream_exact _ _ _ _ _ _ _ (by simp [Fits])]
  exact success s S L f initial out h

end Psc.QueueMarker
