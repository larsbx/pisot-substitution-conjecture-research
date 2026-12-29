/-
# Native G1 consumer for literal common positioned descendants

The source theorem supplies actual same-level common integral edges, not
merely coincident physical heights. The existing strict-overlap realization
turns these into native occurrence-indexed diagonal paths. This module
isolates the native part of the proof for independent replay in the native
toolchain, retaining the external literal-edge statement as a hypothesis.
-/
import PscVerif.BHPisotFiniteBPA
import PscVerif.OccurrenceInverse

namespace Psc.NativeG1Geometry

open Matrix Polynomial
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.Descendants
open Psc.OccurrenceNewborn Psc.OccurrenceTransport Psc.OccurrenceInverse
open Psc.BHPisotFiniteBPA

/-- Reverse the native coordinate-only adapter on each literal edge;
the selected prefix/suffix witnesses produce actual Mark values. -/
theorem digitStep_of_literalOverlapChild {s : Fin 3 → Word}
    {u v : GeometricF.OverlapCoordinates (Fin 3)}
    (h : GeometricF.LiteralOverlapChild s u v) :
    DigitStep s (overlapPacket u) (overlapPacket v) := by
  obtain ⟨U,U',V,V',hU,hV,hz⟩ := h
  refine ⟨⟨U,v.top,U',hU⟩, ⟨V,v.bottom,V',hV⟩, ?_⟩
  apply packet_ext
  · rfl
  · rfl
  · change -v.shift = incidenceZ s *ᵥ (-u.shift) + Psc.OccurrenceTransport.residual U V
    rw [hz, incZ_incidence, pvec_parikh, pvec_parikh, Matrix.mulVec_neg]
    unfold Psc.OccurrenceTransport.residual
    abel

/-- Each strict literal overlap edge lifts to the actual native packet path,
not just to a path in a graph of abstract offsets. -/
theorem overlapReach_packet_path {s : Fin 3 → Word} (ℓ : Fin 3 → ℝ)
    (hpos : ∀ a, 0 < ℓ a)
    {u v : GeometricF.StrictOverlap (GeometricF.lenHom ℓ)}
    (h : GeometricF.OverlapReach s (GeometricF.lenHom ℓ) u v) :
    Relation.ReflTransGen (InteriorStep s ℓ) (overlapPacket u.val) (overlapPacket v.val) := by
  refine h.lift (fun x => overlapPacket x.val) ?_
  intro a b hab
  refine ⟨digitStep_of_literalOverlapChild hab, ?_⟩
  exact (packetOverlap_interior_iff ℓ hpos _).mp (by simpa using b.property)

/-- Bottom starts at minus the native top-minus-bottom residual. A common
literal positioned edge (same label and full integer location) yields an
ordered strict descendant path ending at the native integral diagonal. -/
theorem diagonal_of_edgeCoincident (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hβ : 0 < β) (hpos : ∀ a, 0 < ℓ a)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (p : Packet)
    (hco : GeometricF.EdgeCoincident s (p.top,0) (p.bottom,-p.delta)) :
    ∃ q : Packet, Relation.ReflTransGen (InteriorStep s ℓ) p q ∧ q.Diagonal := by
  have hL := GeometricF.lengthData_of_left_eigen
    hβ hpos (left_eigen_of_scaling s ℓ β hscale)
  obtain ⟨hu,v,hpath,hd⟩ := (GeometricF.edgeCoincident_iff_overlap_productive hL).mp hco
  have hroot : overlapPacket (GeometricF.overlapOf (p.top,0) (p.bottom,-p.delta)) = p := by
    cases p
    simp [GeometricF.overlapOf, overlapPacket]
  have hchain := overlapReach_packet_path ℓ hpos hpath
  change Relation.ReflTransGen (InteriorStep s ℓ)
    (overlapPacket (GeometricF.overlapOf (p.top,0) (p.bottom,-p.delta)))
    (overlapPacket v.val) at hchain
  rw [hroot] at hchain
  refine ⟨overlapPacket v.val, hchain, hd.1, ?_⟩
  change -v.val.shift = 0
  rw [hd.2, neg_zero]

/-- Native finite terminal reachable carrier and labelled productivity for
each fixed irreducible balanced seed. The finite carrier is supplied by the
existing Pisot contraction theorem rather than assumed. -/
theorem all_blocks_terminate (s : Fin 3 → Word) (β : ℝ) (ℓ : Fin 3 → ℝ)
    (hβ : 0 < β) (hpos : ∀ a, 0 < ℓ a)
    (hscale : ∀ a, physicalLength ℓ (s a) = β * ℓ a)
    (hirr : Irreducible ((inc s).map (Nat.cast : ℕ → ℚ)).charpoly)
    (hpisot : ∀ z : ℂ, aeval z ((inc s).map (Nat.cast : ℕ → ℚ)).charpoly = 0 →
      z ≠ (β : ℂ) → ‖z‖ < 1)
    (hcommon : ∀ p : Packet, p.Interior ℓ →
      GeometricF.EdgeCoincident s (p.top,0) (p.bottom,-p.delta))
    (T : WordPair) (hT : IsBlock T) :
    Psc.StrictSystem.TerminatesWithCoincidence s T := by
  apply terminates_of_pisot_all_source_exit s ℓ β hpos hβ hscale hirr hpisot ?_ T hT
  intro p hp
  exact diagonal_of_edgeCoincident s β ℓ hβ hpos hscale p (hcommon p hp)

/-- Finiteness of every fixed seed's terminal reachable carrier implies
finiteness of the actual finite union over all ordered swap seeds.
No union over arbitrary initial words is taken. -/
theorem finite_bpa_terminal_of_all_blocks (s : Fin 3 → Word)
    (hterm : ∀ T : WordPair, IsBlock T → Psc.StrictSystem.TerminatesWithCoincidence s T) :
    (bpaStatesNC s).Finite := by
  classical
  let S : Finset WordPair := seeds
  have hf : (⋃ T ∈ (↑S : Set WordPair),
      {U | Relation.ReflTransGen (ChildNC s) T U}).Finite :=
    S.finite_toSet.biUnion (fun T hT => (hterm T (seeds_isBlock T hT)).1)
  apply hf.subset
  rintro U ⟨T,hT,hTU⟩
  exact Set.mem_iUnion₂.mpr ⟨T,hT,hTU⟩

/-- The native full and terminal definitions have the same finiteness
property, despite potentially different descendants after a coincidence. -/
theorem finite_bpa_full_of_all_blocks (s : Fin 3 → Word)
    (hterm : ∀ T : WordPair, IsBlock T → Psc.StrictSystem.TerminatesWithCoincidence s T) :
    (bpaStates s).Finite :=
  (finite_bpaStates_iff s).mpr (finite_bpa_terminal_of_all_blocks s hterm)

/-- Any disparity-radius predicate restricts the actual ordered reachable
carrier; the proof neither alters the predicate nor adds arbitrary seeds. -/
theorem restricted_renewal_finite (s : Fin 3 → Word)
    (hfin : (bpaStatesNC s).Finite) (R : WordPair → Prop) :
    {T | T ∈ bpaStatesNC s ∧ R T}.Finite :=
  hfin.subset (fun _ hT => hT.1)

/-- Every normalization of the finite ordered carrier has finite image,
in particular the native side-swap quotient. -/
theorem normalized_bpa_finite {γ : Type*} (s : Fin 3 → Word)
    (hfin : (bpaStatesNC s).Finite) (norm : WordPair → γ) :
    (norm '' bpaStatesNC s).Finite :=
  hfin.image norm

/-- A depth-zero common positioned edge can occur only at the true
integral labelled diagonal. In particular mere physical alignment of
different integer positions or of different labels is insufficient. -/
theorem depth_zero_common_iff_diagonal (s : Fin 3 → Word) (p : Packet) :
    (∃ e : GeometricF.IntegralEdge (Fin 3),
      GeometricF.EdgeDescendant s 0 (p.top,0) e ∧
      GeometricF.EdgeDescendant s 0 (p.bottom,-p.delta) e) ↔ p.Diagonal := by
  constructor
  · rintro ⟨e,ht,hb⟩
    have he := (GeometricF.edgeDescendant_zero_iff.mp ht).trans
      (GeometricF.edgeDescendant_zero_iff.mp hb).symm
    have hz : (0 : Fin 3 → ℤ) = -p.delta := congrArg Prod.snd he
    exact ⟨congrArg Prod.fst he, neg_eq_zero.mp hz.symm⟩
  · intro h
    refine ⟨(p.top,0),GeometricF.edgeDescendant_zero_iff.mpr rfl,?_⟩
    apply GeometricF.edgeDescendant_zero_iff.mpr
    simp [h.1,h.2]

end Psc.NativeG1Geometry

#print axioms Psc.NativeG1Geometry.digitStep_of_literalOverlapChild
#print axioms Psc.NativeG1Geometry.overlapReach_packet_path
#print axioms Psc.NativeG1Geometry.diagonal_of_edgeCoincident
#print axioms Psc.NativeG1Geometry.all_blocks_terminate
#print axioms Psc.NativeG1Geometry.finite_bpa_terminal_of_all_blocks
#print axioms Psc.NativeG1Geometry.finite_bpa_full_of_all_blocks
#print axioms Psc.NativeG1Geometry.restricted_renewal_finite
#print axioms Psc.NativeG1Geometry.normalized_bpa_finite

#print axioms Psc.NativeG1Geometry.depth_zero_common_iff_diagonal
