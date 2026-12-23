import IndexedRenewal
import MarkedCutReflection

/-! Linear prefix construction and indexed lookups for exact marked cuts.
The proof target is the already reviewed Cut.Valid and complete proper
zero-return predicate, not a replacement definition of geometric validity. -/
namespace Psc.IndexedCuts
open Psc.Binomial Psc.OccurrenceTransport Psc.RenewalCutReflection Matrix

structure Pop where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def ofFn (f : Fin 3 → Int) : Pop := ⟨f 0,f 1,f 2⟩
def asFn (p : Pop) : Fin 3 → Int := ![p.x,p.y,p.z]
def plus (p q : Pop) : Pop := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def zeroPop : Pop := ⟨0,0,0⟩

theorem ofFn_add (f g : Fin 3 → Int) :
    ofFn (f+g) = plus (ofFn f) (ofFn g) := rfl

theorem asFn_ofFn (f : Fin 3 → Int) : asFn (ofFn f) = f := by
  funext i
  fin_cases i <;> rfl

theorem ofFn_injective : Function.Injective ofFn := by
  intro f g h
  rw [← asFn_ofFn f, ← asFn_ofFn g, h]

theorem plus_assoc (a b c : Pop) : plus (plus a b) c = plus a (plus b c) := by
  cases a; cases b; cases c
  simp [plus,add_assoc]

structure Stat where
  offset : Nat
  pop : Pop

def zeroStat : Stat := ⟨0,zeroPop⟩

def advance (s : Sigma) (st : Stat) (w : Word) : Stat :=
  ⟨st.offset + (subst s w).length,plus st.pop (ofFn (parikhZ w))⟩

theorem advance_nil (s : Sigma) (st : Stat) : advance s st [] = st := by
  cases st with
  | mk off p =>
    cases p
    simp [advance,subst,parikhZ,ofFn,plus]

theorem advance_append (s : Sigma) (st : Stat) (u v : Word) :
    advance s (advance s st u) v = advance s st (u++v) := by
  simp [advance,subst_append,parikhZ_append,ofFn_add,plus_assoc,Nat.add_assoc]

def scan (s : Sigma) : Word → Stat → List Stat
  | [], st => [st]
  | a::w, st => st :: scan s w (advance s st [a])

theorem scan_at (s : Sigma) (w : Word) (st : Stat) (i : Nat) (hi : i ≤ w.length) :
    (scan s w st)[i]? = some (advance s st (w.take i)) := by
  induction w generalizing st i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    simp [scan,advance_nil]
  | cons a w ih =>
    cases i with
    | zero => simp [scan,advance_nil]
    | succ i =>
      have hi' : i ≤ w.length := by simpa using hi
      simp only [scan,List.getElem?_cons_succ,List.take_succ_cons]
      rw [ih _ _ hi',advance_append]
      rfl

def table (s : Sigma) (w : Word) : Array Stat := (scan s w zeroStat).toArray

def atStat (t : Array Stat) (i : Nat) : Stat := t[i]?.getD zeroStat

theorem atStat_table (s : Sigma) (w : Word) (i : Nat) (hi : i ≤ w.length) :
    atStat (table s w) i = ⟨(subst s (w.take i)).length,ofFn (parikhZ (w.take i))⟩ := by
  have h := scan_at s w zeroStat i hi
  simp only [atStat,table,List.getElem?_toArray,h,Option.getD_some]
  simp [advance,zeroStat,zeroPop,plus,ofFn]

def addressOK (s : Sigma) (w : Word) (t : Array Stat) (c : Nat) (a : Address) : Prop :=
  a.index < w.length ∧ w.toArray[a.index]? = some a.letter ∧
    a.digit < (s a.letter).length ∧ c = (atStat t a.index).offset + a.digit

instance (s : Sigma) (w : Word) (t : Array Stat) (c : Nat) (a : Address) :
    Decidable (addressOK s w t c a) := by unfold addressOK; infer_instance

theorem address_sound (s : Sigma) (w : Word) (c : Nat) (a : Address)
    (h : addressOK s w (table s w) c a) : a.Valid s w c := by
  refine ⟨?_,h.2.2.1,?_⟩
  · simpa using h.2.1
  · simpa [atStat_table s w a.index h.1.le] using h.2.2.2

def cachedResidual (t b : Array Stat) (i j : Nat) : Fin 3 → Int :=
  asFn (atStat t i).pop - asFn (atStat b j).pop

theorem cachedResidual_eq (s : Sigma) (p : Pair) (i j : Nat)
    (hi : i ≤ p.1.length) (hj : j ≤ p.2.length) :
    cachedResidual (table s p.1) (table s p.2) i j =
      residual (p.1.take i) (p.2.take j) := by
  simp [cachedResidual,atStat_table s p.1 i hi,atStat_table s p.2 j hj,
    asFn_ofFn,Psc.OccurrenceTransport.residual]

def cutOK (s : Sigma) (p : Pair) (t b : Array Stat) (lu lv : Nat) (c : Cut) : Prop :=
  let z := cachedResidual t b c.top.index c.bottom.index
  0 < c.position ∧ c.position < lu ∧ c.position < lv ∧
  addressOK s p.1 t c.position c.top ∧ addressOK s p.2 b c.position c.bottom ∧
  c.indexDelta = (c.top.index : Int) - c.bottom.index ∧
  c.sourceDefect = coords z ∧
  c.scaledDefect = coords (incidenceZ s *ᵥ z) ∧
  c.correction = coords (digitResidual s c.top c.bottom) ∧
  incidenceZ s *ᵥ z + digitResidual s c.top c.bottom = 0

instance (s : Sigma) (p : Pair) (t b : Array Stat) (lu lv : Nat) (c : Cut) :
    Decidable (cutOK s p t b lu lv c) := by unfold cutOK; infer_instance

theorem cut_sound (s : Sigma) (p : Pair) (c : Cut)
    (h : cutOK s p (table s p.1) (table s p.2)
      (subst s p.1).length (subst s p.2).length c) : c.Valid s p := by
  change 0 < c.position ∧ c.position < (subst s p.1).length ∧
    c.position < (subst s p.2).length ∧ _ at h
  obtain ⟨h0,hu,hv,ht,hb,hd,hs,hm,hc,hz⟩ := h
  have he := cachedResidual_eq s p c.top.index c.bottom.index ht.1.le hb.1.le
  rw [he] at hs hm hz
  exact ⟨h0,hu,hv,address_sound s p.1 _ _ ht,address_sound s p.2 _ _ hb,
    hd,hs,hm,hc,hz⟩

def idSub : Sigma := fun a => [a]

def cachedPositions (s : Sigma) (p : Pair) : List Nat :=
  if p.1 = p.2 then [] else
    let u := subst s p.1
    let v := subst s p.2
    let t := table idSub u
    let b := table idSub v
    (List.range u.length).filter fun k =>
      decide (0 < k ∧ (atStat t k).pop = (atStat b k).pop)

theorem cachedPositions_eq (s : Sigma) (p : Pair)
    (h : (subst s p.1).length = (subst s p.2).length) :
    cachedPositions s p = cutPositions s p := by
  by_cases hd : p.1 = p.2
  · simp [cachedPositions,cutPositions,hd]
  · simp only [cachedPositions,cutPositions,ite_eq_right hd]
    apply List.filter_congr
    intro k hk
    have hu : k ≤ (subst s p.1).length := (List.mem_range.mp hk).le
    have hv : k ≤ (subst s p.2).length := by rw [← h]; exact hu
    simp only [atStat_table idSub _ _ hu,atStat_table idSub _ _ hv]
    have he : ofFn (parikhZ ((subst s p.1).take k)) =
        ofFn (parikhZ ((subst s p.2).take k)) ↔
        Equiv1 ((subst s p.1).take k) ((subst s p.2).take k) := by
      constructor
      · intro h'; exact equiv1_of_parikhZ_eq (ofFn_injective h')
      · intro h'; rw [parikhZ_eq_of_equiv1 h']
    simp [he]

structure MarkedRow where
  spans : List (Nat × Nat)
  cuts : List Cut

def rowCheck (s : Sigma) (p : Pair) (m : MarkedRow) : Prop :=
  let u := subst s p.1
  let v := subst s p.2
  let t := table s p.1
  let b := table s p.2
  let row := Psc.IndexedRenewal.fastRow s p
  u.length = v.length ∧
  m.spans = (List.range row.length).map (cutSpan row) ∧
  m.cuts.map Cut.position = cachedPositions s p ∧
  ∀ c ∈ m.cuts, cutOK s p t b u.length v.length c

instance (s : Sigma) (p : Pair) (m : MarkedRow) : Decidable (rowCheck s p m) := by
  unfold rowCheck
  infer_instance

theorem row_sound (s : Sigma) (p : Pair) (m : MarkedRow) (h : rowCheck s p m) :
    m.spans = spans s p ∧ m.cuts.map Cut.position = cutPositions s p ∧
      ∀ c ∈ m.cuts, c.Valid s p := by
  obtain ⟨hlen,hs,hc,hv⟩ := h
  refine ⟨?_,hc.trans (cachedPositions_eq s p hlen),?_⟩
  · simpa [spans,Psc.IndexedRenewal.fastRow_eq,Psc.RenewalReflection.terminalRow,terminalRow] using hs
  · intro c hm
    exact cut_sound s p c (hv c hm)

theorem row_complete (s : Sigma) (p : Pair) (m : MarkedRow) (h : rowCheck s p m)
    (k : Nat) :
    (∃ c ∈ m.cuts, c.position = k ∧ c.Valid s p) ↔
      p.1 ≠ p.2 ∧ 0 < k ∧ k < (subst s p.1).length ∧
        Equiv1 ((subst s p.1).take k) ((subst s p.2).take k) := by
  have hs := row_sound s p m h
  rw [← mem_cutPositions, ← hs.2.1]
  constructor
  · rintro ⟨c,hc,hk,_⟩
    exact List.mem_map.mpr ⟨c,hc,hk⟩
  · intro hk
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hk
    exact ⟨c,hc,he,hs.2.2 c hc⟩

end Psc.IndexedCuts

#print axioms Psc.IndexedCuts.ofFn_add
#print axioms Psc.IndexedCuts.asFn_ofFn
#print axioms Psc.IndexedCuts.ofFn_injective
#print axioms Psc.IndexedCuts.plus_assoc
#print axioms Psc.IndexedCuts.advance_nil
#print axioms Psc.IndexedCuts.advance_append
#print axioms Psc.IndexedCuts.scan_at
#print axioms Psc.IndexedCuts.atStat_table
#print axioms Psc.IndexedCuts.address_sound
#print axioms Psc.IndexedCuts.cachedResidual_eq
#print axioms Psc.IndexedCuts.cut_sound
#print axioms Psc.IndexedCuts.cachedPositions_eq
#print axioms Psc.IndexedCuts.row_sound
#print axioms Psc.IndexedCuts.row_complete
