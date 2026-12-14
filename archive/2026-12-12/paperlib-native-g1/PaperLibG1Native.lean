/-
# Pinned PaperLib all-positive-parent descendants to native finite BPA

The common positioned descendant preserves the full integer position and
label. Its exact word-prefix witnesses enter the already checked native
G1 consumer. No identification of different hull or measure definitions
is used for this route.

Replay this file, PaperLibG1SmallCycle, PaperLibG1WordBinding and
NativeG1Geometry in one isolated pinned Lean 4.36.0 environment, with
the actual tracked native source closure rebuilt in that toolchain.
-/
import PaperLibG1WordBinding
import PaperLibG1SmallCycle
import NativeG1Geometry
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIterates
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence

noncomputable section

namespace Psc.ExternalG1

open Matrix Polynomial
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceInverse
open Psc.BHPisotFiniteBPA

local instance : PaperLib.Pisot.Native.AlphabetSize 3 := ⟨by decide⟩
local instance : Nat.AtLeastTwo 3 := ⟨by decide⟩

theorem population_agrees (w : Word) :
    PaperLib.Pisot.Native.population w = GeometricF.pvec w := by
  funext a
  simpa only [GeometricF.pvec] using PaperLib.Pisot.Native.population_apply_count w a

theorem height_agrees (ℓ : Fin 3 → ℝ) (z : Fin 3 → ℤ) :
    PaperLib.Pisot.Native.physicalHeight ℓ z = GeometricF.lenHom ℓ z := by
  rw [PaperLib.Pisot.Native.physicalHeight_def,
    PaperLib.Pisot.Perron.populationHeight_def, GeometricF.lenHom_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Algebra.smul_def, map_intCast, mul_comm]

theorem incidence_agrees (s : Fin 3 → Word) :
    PaperLib.Pisot.Native.incidence s = GeometricF.incZ s := by
  ext i j
  simp [PaperLib.Pisot.Native.incidence_eq_count, GeometricF.incZ,
    Psc.Incidence.inc, Matrix.map_apply]

theorem push_iterate_agrees (s : Fin 3 → Word) (n : ℕ) (z : Fin 3 → ℤ) :
    (PaperLib.Pisot.Native.pushPopulation s)^[n] z =
      GeometricF.incZ s ^ n *ᵥ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change PaperLib.Pisot.Native.incidence s *ᵥ (GeometricF.incZ s ^ n *ᵥ z) = _
    rw [incidence_agrees, Matrix.mulVec_mulVec, pow_succ']

/-- The native packet stores top-minus-bottom; the bottom starts at the
negative of that residual in PaperLib's physical coordinate. -/
theorem positive_parent_overlap (ℓ : Fin 3 → ℝ) (p : Packet)
    (hi : p.Interior ℓ) :
    PaperLib.Pisot.Native.PositiveParentOverlap ℓ p.top p.bottom (-p.delta) := by
  obtain ⟨x, hx, ht, hb, hbe⟩ := hi
  have hshift : PaperLib.Pisot.Native.physicalHeight ℓ (-p.delta) =
      -offset ℓ p.delta := by
    rw [height_agrees, lenHom_offset, offset_neg]
  refine ⟨max 0 (-offset ℓ p.delta), x, max_lt_iff.mpr ⟨hx, by linarith⟩,
    le_max_left _ _, ht.le, ?_, ?_⟩
  · rw [hshift]
    exact le_max_right _ _
  · rw [hshift]
    linarith

/-- Exact source occurrence membership converts to the existing native
integer EdgeDescendant, retaining a literal selected letter plus both its
prefix and suffix witnesses and full integral position. -/
theorem edge_descendant_of_occurrence (s : Fin 3 → Word) (n : ℕ)
    (i a : Fin 3) (z v : Fin 3 → ℤ)
    (h : (v, a) ∈ PaperLib.Pisot.Native.occurrences
      ((PaperLib.Pisot.Native.pushPopulation s)^[n] z)
      (PaperLib.Pisot.Native.iterWord s n [i])) :
    GeometricF.EdgeDescendant s n (i,z) (a,v) := by
  obtain ⟨P,Q,hw,hv⟩ := (PaperLib.Pisot.Native.mem_occurrences_iff _ _ _ _).mp h
  refine ⟨P,Q,?_,?_⟩
  · change (subst s)^[n] [i] = P ++ a :: Q
    rw [← Psc.ExternalStationary.iterate_agrees]
    exact hw
  · change v = GeometricF.incZ s ^ n *ᵥ z + GeometricF.pvec P
    rwa [push_iterate_agrees, population_agrees] at hv

/-- The extracted upstream positive-descendant theorem applies to exactly
the actual two native source edges, with bottom-minus-top sign. -/
theorem all_parent_edges_coincident (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive s)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot s β)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ)
    (p : Packet) (hinterior : p.Interior ℓ) :
    GeometricF.EdgeCoincident s (p.top,0) (p.bottom,-p.delta) := by
  obtain ⟨n,⟨v,a⟩,h₁,h₂⟩ :=
    PaperLib.Pisot.Native.psc_all_positive_parent_descendants s β ℓ hp hP hl
      p.top p.bottom (-p.delta) (positive_parent_overlap ℓ p hinterior)
  refine ⟨n,(a,v),?_,edge_descendant_of_occurrence s n p.bottom a (-p.delta) v h₂⟩
  apply edge_descendant_of_occurrence s n p.top a 0 v
  simpa only [PaperLib.Pisot.Native.iterate_pushPopulation_zero] using h₁

theorem scaling_of_perron (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ) :
    ∀ a, physicalLength ℓ (s a) = β * ℓ a := by
  intro a
  have h := (Psc.ExternalStationary.perron_length_agrees s β ℓ).mp hl
  simpa [physicalLength, dotProduct, Psc.Incidence.inc] using h.2 a

/-- Literal strict interior paths to integral labelled diagonals for all
native packet sources; no complete carrier or seed legality is assumed. -/
theorem all_source_diagonal (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive s)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot s β)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ)
    (p : Packet) (hinterior : p.Interior ℓ) :
    ∃ q : Packet, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal :=
  Psc.NativeG1Geometry.diagonal_of_edgeCoincident s β ℓ
    (zero_lt_one.trans hP.2.1) hl.1 (scaling_of_perron s β ℓ hl) p
    (all_parent_edges_coincident s β ℓ hp hP hl p hinterior)

/-- Every separately fixed irreducible balanced seed terminates; there is
no assumption that the seed belongs to the legal symbolic language. -/
theorem all_blocks_terminate (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive s)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot s β)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ)
    (T : WordPair) (hT : IsBlock T) :
    Psc.StrictSystem.TerminatesWithCoincidence s T := by
  have hcast : (Nat.cast : ℕ → ℚ) = ⇑(Nat.castRingHom ℚ) := rfl
  apply Psc.NativeG1Geometry.all_blocks_terminate s β ℓ
    (zero_lt_one.trans hP.2.1) hl.1 (scaling_of_perron s β ℓ hl) ?_ ?_ ?_ T hT
  · rw [hcast, ← Psc.ExternalStationary.charpoly_agrees]
    exact hP.1
  · intro z hz hzne
    have hz' : (PaperLib.Pisot.Native.rationalCharpoly s).eval₂
        (algebraMap ℚ ℂ) z = 0 := by
      rw [Psc.ExternalStationary.charpoly_agrees, ← hcast, ← Polynomial.aeval_def]
      exact hz
    exact (hP.2.2.2 z hz' hzne).2
  · exact all_parent_edges_coincident s β ℓ hp hP hl

theorem all_swap_seeds_terminate (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive s)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot s β)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ)
    (a b : Fin 3) (hab : a ≠ b) :
    Psc.StrictSystem.TerminatesWithCoincidence s ([a,b],[b,a]) :=
  all_blocks_terminate s β ℓ hp hP hl _ (seed_isBlock hab)

theorem finite_bpa_terminal (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive s)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot s β)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ) :
    (bpaStatesNC s).Finite :=
  Psc.NativeG1Geometry.finite_bpa_terminal_of_all_blocks s
    (all_blocks_terminate s β ℓ hp hP hl)

theorem finite_bpa_full (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hp : PaperLib.Pisot.Native.IsPrimitive s)
    (hP : PaperLib.Pisot.Native.IsIrreduciblePisot s β)
    (hl : PaperLib.Pisot.Native.IsPerronLength s β ℓ) :
    (bpaStates s).Finite :=
  Psc.NativeG1Geometry.finite_bpa_full_of_all_blocks s
    (all_blocks_terminate s β ℓ hp hP hl)

/-- Native incidence hypotheses, with exactly the actual matrix and root
conditions of the existing imported stationary endpoint. In particular,
a Perron length, productivity or spectral premise is not supplied. -/
def NativePIP (s : Fin 3 → Word) (β : ℝ) : Prop :=
    (∃ k : ℕ, 0 < k ∧ ∀ i j,
      0 < (((Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ)) ^ k) i j) ∧
    (Irreducible ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly ∧
      1 < β ∧
      ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) (β : ℂ) = 0 ∧
      ∀ z : ℂ, ((Psc.Incidence.inc s).map (Nat.castRingHom ℚ)).charpoly.eval₂
        (algebraMap ℚ ℂ) z = 0 → z ≠ (β : ℂ) → 0 < ‖z‖ ∧ ‖z‖ < 1)

theorem nativePIP_upstream (s : Fin 3 → Word) (β : ℝ) (h : NativePIP s β) :
    PaperLib.Pisot.Native.IsPrimitive s ∧ PaperLib.Pisot.Native.IsIrreduciblePisot s β := by
  constructor
  · unfold PaperLib.Pisot.Native.IsPrimitive
    rw [Psc.ExternalStationary.column_incidence_agrees]
    exact h.1
  · unfold PaperLib.Pisot.Native.IsIrreduciblePisot
    rw [Psc.ExternalStationary.charpoly_agrees]
    exact h.2

/-- The native ternary stationary G1 theorem on the actual ordered
terminal and full carriers, including every fixed irreducible balanced
seed. The Perron lengths are derived rather than assumed. -/
theorem native_stationary_G1 (s : Fin 3 → Word) (β : ℝ) (h : NativePIP s β) :
    (bpaStatesNC s).Finite ∧ (bpaStates s).Finite ∧
      ∀ T : WordPair, IsBlock T → Psc.StrictSystem.TerminatesWithCoincidence s T := by
  obtain ⟨hp,hP⟩ := nativePIP_upstream s β h
  obtain ⟨ℓ,hl⟩ := PaperLib.Pisot.Native.exists_native_perron_length s β hp hP
  exact ⟨finite_bpa_terminal s β ℓ hp hP hl, finite_bpa_full s β ℓ hp hP hl,
    fun T hT => all_blocks_terminate s β ℓ hp hP hl T hT⟩

/-- The manuscript's G1b-2 is a discrepancy restriction of the actual
reachable ordered carrier. This result proves every predicate restriction
finite; the discrepancy predicate need not be recoded into a proxy word. -/
theorem native_restricted_renewal_finite (s : Fin 3 → Word) (β : ℝ)
    (h : NativePIP s β) (R : WordPair → Prop) :
    {T | T ∈ bpaStatesNC s ∧ R T}.Finite :=
  Psc.NativeG1Geometry.restricted_renewal_finite s (native_stationary_G1 s β h).1 R

/-- Any normalization of the actual ordered carrier has finite image,
including exchanging the two tracks to obtain the manuscript quotient. -/
theorem native_normalized_bpa_finite {γ : Type*} (s : Fin 3 → Word) (β : ℝ)
    (h : NativePIP s β) (norm : WordPair → γ) :
    (norm '' bpaStatesNC s).Finite :=
  Psc.NativeG1Geometry.normalized_bpa_finite s (native_stationary_G1 s β h).1 norm

end Psc.ExternalG1

#print axioms Psc.ExternalG1.population_agrees
#print axioms Psc.ExternalG1.height_agrees
#print axioms Psc.ExternalG1.incidence_agrees
#print axioms Psc.ExternalG1.push_iterate_agrees
#print axioms Psc.ExternalG1.positive_parent_overlap
#print axioms Psc.ExternalG1.edge_descendant_of_occurrence
#print axioms Psc.ExternalG1.all_parent_edges_coincident
#print axioms Psc.ExternalG1.scaling_of_perron
#print axioms Psc.ExternalG1.all_source_diagonal
#print axioms Psc.ExternalG1.all_blocks_terminate
#print axioms Psc.ExternalG1.all_swap_seeds_terminate
#print axioms Psc.ExternalG1.finite_bpa_terminal
#print axioms Psc.ExternalG1.finite_bpa_full
#print axioms Psc.ExternalG1.nativePIP_upstream
#print axioms Psc.ExternalG1.native_stationary_G1
#print axioms Psc.ExternalG1.native_restricted_renewal_finite
#print axioms Psc.ExternalG1.native_normalized_bpa_finite
