import PscVerif.OccurrenceTransport

/-! Reflection of the ordered prefix-defect, cut-span, and marked renewal-address
projection. A cut is at an integral letter index of both inflated tracks.
The actual native `locate` and `residual_inflate` supply the proof, rather
than interpreting a mere zero physical displacement as a literal cut. -/
namespace Psc.RenewalCutReflection
open Psc.Binomial Psc.Reduction Psc.Descendants Psc.OccurrenceAddress
open Psc.OccurrenceTransport Matrix
open scoped BigOperators

abbrev Sigma := Fin 3 → Word
abbrev Pair := Word × Word

def coords (z : Fin 3 → ℤ) : List ℤ := [z 0, z 1, z 2]

theorem coords_injective : Function.Injective coords := by
  intro x y h
  change [x 0, x 1, x 2] = [y 0, y 1, y 2] at h
  have h0 : x 0 = y 0 := (List.cons.inj h).1
  have h1 : x 1 = y 1 := (List.cons.inj (List.cons.inj h).2).1
  have h2 : x 2 = y 2 := (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1
  funext i
  fin_cases i <;> assumption

theorem residual_zero_iff (u v : Word) : residual u v = 0 ↔ Equiv1 u v := by
  constructor
  · intro h
    apply equiv1_of_parikhZ_eq
    exact sub_eq_zero.mp h
  · intro h
    simp [Psc.OccurrenceTransport.residual, parikhZ_eq_of_equiv1 h]

structure Address where
  index : Nat
  letter : Fin 3
  digit : Nat
  deriving DecidableEq, Repr

def Address.Valid (s : Sigma) (w : Word) (c : Nat) (a : Address) : Prop :=
  w[a.index]? = some a.letter ∧ a.digit < (s a.letter).length ∧
    c = (subst s (w.take a.index)).length + a.digit

instance (s : Sigma) (w : Word) (c : Nat) (a : Address) : Decidable (a.Valid s w c) := by
  unfold Address.Valid
  infer_instance

/-- A claimed address resolves to the unique actual ordinal and digit in
the ordered inflated track, even when identical image words repeat. -/
theorem address_locate (s : Sigma) (w : Word) (c : Nat) (a : Address)
    (h : a.Valid s w c) : locate (w.map s) c = some (a.index, a.digit) := by
  apply locate_complete (w := s a.letter)
  · simp [List.getElem?_map, h.1]
  · exact h.2.1
  · simpa [prefixLength, subst, List.map_take] using h.2.2

theorem address_unique (s : Sigma) (w : Word) (c : Nat) (a b : Address)
    (ha : a.Valid s w c) (hb : b.Valid s w c) : a = b := by
  have h := (address_locate s w c a ha).symm.trans (address_locate s w c b hb)
  obtain ⟨hi, hd⟩ := Prod.mk.inj (Option.some.inj h)
  have hl : a.letter = b.letter := by
    apply Option.some.inj
    rw [← ha.1, hi, hb.1]
  cases a; cases b; simp_all

/-- Exact inflated prefix decomposition at the claimed source and digit. -/
theorem address_prefix (s : Sigma) (w : Word) (c : Nat) (a : Address)
    (h : a.Valid s w c) :
    (subst s w).take c = subst s (w.take a.index) ++ (s a.letter).take a.digit := by
  have hget : (w.map s)[a.index]? = some (s a.letter) := by
    simp [List.getElem?_map, h.1]
  have hc : c = prefixLength (w.map s) a.index + a.digit := by
    simpa [prefixLength, subst, List.map_take] using h.2.2
  have hp := locate_prefix hget h.2.1 hc
  simpa [subst, List.map_take] using hp

structure Cut where
  position : Nat
  top : Address
  bottom : Address
  indexDelta : Int
  sourceDefect : List Int
  scaledDefect : List Int
  correction : List Int
  deriving DecidableEq, Repr

def sourceResidual (p : Pair) (t b : Address) : Fin 3 → ℤ :=
  residual (p.1.take t.index) (p.2.take b.index)

def digitResidual (s : Sigma) (t b : Address) : Fin 3 → ℤ :=
  residual ((s t.letter).take t.digit) ((s b.letter).take b.digit)

/-- All source and digit locations, the signed index displacement, integer
vectors and affine zero equation agree with the actual parent words. -/
def Cut.Valid (s : Sigma) (p : Pair) (c : Cut) : Prop :=
  0 < c.position ∧ c.position < (subst s p.1).length ∧
  c.position < (subst s p.2).length ∧
  c.top.Valid s p.1 c.position ∧ c.bottom.Valid s p.2 c.position ∧
  c.indexDelta = (c.top.index : ℤ) - c.bottom.index ∧
  c.sourceDefect = coords (sourceResidual p c.top c.bottom) ∧
  c.scaledDefect = coords (incidenceZ s *ᵥ sourceResidual p c.top c.bottom) ∧
  c.correction = coords (digitResidual s c.top c.bottom) ∧
  incidenceZ s *ᵥ sourceResidual p c.top c.bottom + digitResidual s c.top c.bottom = 0

instance (s : Sigma) (p : Pair) (c : Cut) : Decidable (c.Valid s p) := by
  unfold Cut.Valid
  infer_instance

/-- The verified arithmetic is the actual full integer residual at this
literal inflated position, not a quotient or projected height. -/
theorem cut_affine (s : Sigma) (p : Pair) (c : Cut) (hc : c.Valid s p) :
    residual ((subst s p.1).take c.position) ((subst s p.2).take c.position) =
      incidenceZ s *ᵥ sourceResidual p c.top c.bottom + digitResidual s c.top c.bottom := by
  rw [address_prefix s p.1 c.position c.top hc.2.2.2.1,
      address_prefix s p.2 c.position c.bottom hc.2.2.2.2.1]
  exact residual_inflate _ _ _ _ _

theorem cut_zero_return (s : Sigma) (p : Pair) (c : Cut) (hc : c.Valid s p) :
    Equiv1 ((subst s p.1).take c.position) ((subst s p.2).take c.position) := by
  apply (residual_zero_iff _ _).mp
  rw [cut_affine s p c hc]
  exact hc.2.2.2.2.2.2.2.2.2

/-- The occurrence address identifies the actual boundary in the native
zero-return decomposition, for a genuinely balanced parent. -/
theorem cut_is_native_boundary (s : Sigma) (p : Pair) (c : Cut) (hc : c.Valid s p)
    (hp : Equiv1 p.1 p.2) :
    ∃ j, (((red (subst s p.1) (subst s p.2)).take j).map fun q => q.1.length).sum = c.position :=
  (zero_return_iff (equiv1_subst s hp) (Nat.le_of_lt hc.2.1)).mp (cut_zero_return s p c hc)

/-- The three integral letter counts recover the actual word length. -/
theorem coords_parikh_sum (w : Word) : (coords (parikhZ w)).sum = (w.length : ℤ) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    fin_cases a <;> simp [coords, parikhZ] at ih ⊢ <;> omega

theorem coords_residual_sum (u v : Word) : (coords (residual u v)).sum = (u.length : ℤ) - v.length := by
  have hu := coords_parikh_sum u
  have hv := coords_parikh_sum v
  simp [coords, Psc.OccurrenceTransport.residual, Pi.sub_apply] at hu hv ⊢
  omega

/-- The serialized source-index difference is necessarily the sum of the
full signed source population difference, including asynchronous cuts. -/
theorem cut_index_delta (s : Sigma) (p : Pair) (c : Cut) (hc : c.Valid s p) :
    c.sourceDefect.sum = c.indexDelta := by
  have ht : c.top.index < p.1.length := (List.getElem?_eq_some_iff.mp hc.2.2.2.1.1).1
  have hb : c.bottom.index < p.2.length := (List.getElem?_eq_some_iff.mp hc.2.2.2.2.1.1).1
  rw [hc.2.2.2.2.2.2.1, sourceResidual, coords_residual_sum, hc.2.2.2.2.2.1]
  simp [List.length_take, min_eq_left ht.le, min_eq_left hb.le]

/-- An independent native reconstruction of every proper prefix return.
The caller retains the terminal-child convention, so a diagonal has no cuts. -/
def cutPositions (s : Sigma) (p : Pair) : List Nat :=
  if p.1 = p.2 then [] else
    (List.range (subst s p.1).length).filter fun k =>
      decide (0 < k ∧ Equiv1 ((subst s p.1).take k) ((subst s p.2).take k))

theorem mem_cutPositions (s : Sigma) (p : Pair) (k : Nat) :
    k ∈ cutPositions s p ↔ p.1 ≠ p.2 ∧ 0 < k ∧ k < (subst s p.1).length ∧
        Equiv1 ((subst s p.1).take k) ((subst s p.2).take k) := by
  by_cases h : p.1 = p.2 <;> simp [cutPositions, h, and_left_comm]

theorem cutPositions_nodup (s : Sigma) (p : Pair) : (cutPositions s p).Nodup := by
  unfold cutPositions
  split
  · simp
  · exact List.Nodup.filter _ List.nodup_range

/-- Exact ordered prefix path, including zero and final prefix. -/
def prefixDefects (p : Pair) : List Int :=
  (List.range (p.1.length + 1)).flatMap fun k => coords (residual (p.1.take k) (p.2.take k))

def labels (p : Pair) : List Nat := (p.1.zip p.2).map fun ab => 3 * ab.1.val + ab.2.val

def terminalRow (s : Sigma) (p : Pair) : List Pair :=
  if p.1 = p.2 then [] else red (subst s p.1) (subst s p.2)

def cutSpan (row : List Pair) (j : Nat) : Nat × Nat :=
  (((row.take j).map fun q => q.1.length).sum,
    ((row.take (j+1)).map fun q => q.1.length).sum)

def spans (s : Sigma) (p : Pair) : List (Nat × Nat) :=
  (List.range (terminalRow s p).length).map (cutSpan (terminalRow s p))

structure Metadata where
  labels : List Nat
  prefixDefect : List Int
  spans : List (Nat × Nat)
  cuts : List Cut
  deriving Repr

def Check (s : Sigma) (p : Pair) (m : Metadata) : Prop :=
  m.labels = labels p ∧ m.prefixDefect = prefixDefects p ∧ m.spans = spans s p ∧
    m.cuts.map Cut.position = cutPositions s p ∧ ∀ c ∈ m.cuts, c.Valid s p

instance (s : Sigma) (p : Pair) (m : Metadata) : Decidable (Check s p m) := by
  unfold Check
  infer_instance

def check (s : Sigma) (p : Pair) (m : Metadata) : Bool := decide (Check s p m)

theorem check_iff (s : Sigma) (p : Pair) (m : Metadata) : check s p m = true ↔ Check s p m := by
  simp [check]

/-- Every proper zero return in the actual nonterminal parent inflation
appears, and every serialized cut is a true literal zero return. -/
theorem complete_cuts (s : Sigma) (p : Pair) (m : Metadata) (h : check s p m = true) (k : Nat) :
    (∃ c ∈ m.cuts, c.position = k ∧ c.Valid s p) ↔
      p.1 ≠ p.2 ∧ 0 < k ∧ k < (subst s p.1).length ∧
        Equiv1 ((subst s p.1).take k) ((subst s p.2).take k) := by
  have hh := (check_iff s p m).mp h
  rw [← mem_cutPositions, ← hh.2.2.2.1]
  constructor
  · rintro ⟨c, hc, hpos, _⟩
    exact List.mem_map.mpr ⟨c, hc, hpos⟩
  · intro hk
    obtain ⟨c, hc, hpos⟩ := List.mem_map.mp hk
    exact ⟨c, hc, hpos, hh.2.2.2.2 c hc⟩

/-- An accepted ordered cut list cannot contain duplicate positions. -/
theorem accepted_cut_nodup (s : Sigma) (p : Pair) (m : Metadata) (h : check s p m = true) :
    (m.cuts.map Cut.position).Nodup := by
  rw [((check_iff s p m).mp h).2.2.2.1]
  exact cutPositions_nodup s p

end Psc.RenewalCutReflection

#print axioms Psc.RenewalCutReflection.coords_injective
#print axioms Psc.RenewalCutReflection.residual_zero_iff
#print axioms Psc.RenewalCutReflection.address_locate
#print axioms Psc.RenewalCutReflection.address_unique
#print axioms Psc.RenewalCutReflection.address_prefix
#print axioms Psc.RenewalCutReflection.cut_affine
#print axioms Psc.RenewalCutReflection.cut_zero_return
#print axioms Psc.RenewalCutReflection.cut_is_native_boundary
#print axioms Psc.RenewalCutReflection.mem_cutPositions
#print axioms Psc.RenewalCutReflection.check_iff
#print axioms Psc.RenewalCutReflection.complete_cuts

#print axioms Psc.RenewalCutReflection.coords_parikh_sum
#print axioms Psc.RenewalCutReflection.coords_residual_sum
#print axioms Psc.RenewalCutReflection.cut_index_delta
#print axioms Psc.RenewalCutReflection.cutPositions_nodup
#print axioms Psc.RenewalCutReflection.accepted_cut_nodup
