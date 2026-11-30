/-
# Rational first cohomology of a finite graph

Layer H1 of `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md`.

A finite directed multigraph is given by vertex and edge types with source and target maps.
Its coboundary is `δ f e = f (target e) − f (source e)`, and its rational first cohomology is
the cokernel `H¹ = (E → ℚ) ⧸ range δ`.
* `ker_coboundary`: on a connected graph, `ker δ` is the constants.
* `finrank_H1`: `dim H¹ = |E| − |V| + 1` for a connected graph with a vertex.
* `cycle_iff_finrank_H1` (the bridge to the eventual range): the bipartite graph of eventual
  edges, on the periodic letters of the two endpoint maps, has `dim H¹ ≥ 1` exactly when
  `|L| + |R| ≤ |E|`.  This is the `cycle` field of `EventualRange`.

This is the cohomology of a finite graph only.  The Barge–Diamond model of the hull's
cohomology (layer H2), the formula `dim H¹(Ω; ℚ) = 3 + β₁(ER)` (H3), and its identification
with Čech cohomology (H4) are not constructed.

Source decision: `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md`.
-/
import PscVerif.PeriodicPartnerFixedPointParity
import PscVerif.PeriodicPartner
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Psc.GraphCohomology

open Module

variable {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V)

/-- The coboundary `δ f e = f (tgt e) − f (src e)`. -/
def coboundary : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun f e := f (tgt e) - f (src e)
  map_add' f g := by ext e; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Rational first cohomology: the cokernel of the coboundary. -/
abbrev H1 := (E → ℚ) ⧸ LinearMap.range (coboundary src tgt)

/-- Connectivity: the symmetric-transitive closure of adjacency relates all vertices. -/
def Connected : Prop :=
  ∀ v w, Relation.EqvGen (fun a b => ∃ e, src e = a ∧ tgt e = b) v w

variable {src tgt}

omit [Fintype V] [Fintype E] in
/-- On a connected graph, the kernel of the coboundary is the constants. -/
theorem ker_coboundary (hc : Connected src tgt) {f : V → ℚ} :
    f ∈ LinearMap.ker (coboundary src tgt) ↔ ∀ v w, f v = f w := by
  constructor
  · intro hf v w
    have hedge : ∀ e, f (tgt e) = f (src e) := fun e => by
      have := congrFun (LinearMap.mem_ker.mp hf) e
      simpa [coboundary, sub_eq_zero] using this
    induction hc v w with
    | rel a b h => obtain ⟨e, rfl, rfl⟩ := h; exact (hedge e).symm
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hf
    apply LinearMap.mem_ker.mpr
    ext e
    simp [coboundary, hf (tgt e) (src e)]

omit [Fintype V] [Fintype E] in
/-- The constants have dimension one. -/
theorem finrank_ker_coboundary [Nonempty V] (hc : Connected src tgt) :
    finrank ℚ (LinearMap.ker (coboundary src tgt)) = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hspan : LinearMap.ker (coboundary src tgt) = Submodule.span ℚ {fun _ => (1 : ℚ)} := by
    ext f
    rw [ker_coboundary hc, Submodule.mem_span_singleton]
    constructor
    · intro h
      exact ⟨f v₀, funext fun v => by simp [h v v₀]⟩
    · rintro ⟨c, rfl⟩ v w
      rfl
  rw [hspan, finrank_span_singleton]
  intro h
  exact one_ne_zero (congrFun h v₀)

/-- **`dim H¹ = |E| − |V| + 1`** for a connected graph with at least one vertex. -/
theorem finrank_H1 [Nonempty V] (hc : Connected src tgt) :
    finrank ℚ (H1 src tgt) + Fintype.card V = Fintype.card E + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundary src tgt)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (coboundary src tgt))
  rw [finrank_ker_coboundary hc, Module.finrank_fintype_fun_eq_card] at hrn
  rw [Module.finrank_fintype_fun_eq_card] at hq
  change finrank ℚ ((E → ℚ) ⧸ LinearMap.range (coboundary src tgt)) + _ = _
  omega

/-! ## The eventual-range graph -/

open Psc.PeriodicPartnerFixedPointParity

variable (last first : Fin 3 → Fin 3) (legal : Finset (Fin 3 × Fin 3))

/-- Vertices: periodic letters of `g_R` on the left, of `g_L` on the right. -/
abbrev ERVertex := ↥(periodicLetters last) ⊕ ↥(periodicLetters first)

/-- Edges: the eventual edges. -/
abbrev EREdge := ↥(eventualEdges last first legal)

/-- An eventual edge `ba` runs from its left letter `b` to its right letter `a`. -/
def erSrc (e : EREdge last first legal) : ERVertex last first :=
  .inl ⟨e.1.1, (Finset.mem_product.mp (Finset.mem_inter.mp e.2).1).1⟩

def erTgt (e : EREdge last first legal) : ERVertex last first :=
  .inr ⟨e.1.2, (Finset.mem_product.mp (Finset.mem_inter.mp e.2).1).2⟩

/-- For a connected eventual range, positive first Betti number is exactly the cycle bound
`|L| + |R| ≤ |E|`, the `cycle` field of `EventualRange`. -/
theorem cycle_iff_finrank_H1 (hc : Connected (erSrc last first legal) (erTgt last first legal)) :
    (periodicLetters last).card + (periodicLetters first).card ≤
        (eventualEdges last first legal).card ↔
      1 ≤ finrank ℚ (H1 (erSrc last first legal) (erTgt last first legal)) := by
  have hne : Nonempty (ERVertex last first) := by
    refine ⟨.inl ⟨last^[2] 0, ?_⟩⟩
    simp only [periodicLetters, mem_fixedLetters, Fintype.card_fin]
    exact Psc.PeriodicPartner.endpoint_period_six last 0
  have h := finrank_H1 hc
  simp only [Fintype.card_sum, Fintype.card_coe] at h
  omega

end Psc.GraphCohomology
