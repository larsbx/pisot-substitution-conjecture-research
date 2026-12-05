/- Archived candidate, not in the governed proof bank.
   Finite cochain normalization for the circle-phase obstruction.
   No topological or coincidence-rank assumption is hidden here. -/
import PscVerif.BargeDiamondEventual
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Psc.TreePhaseDraft
open Function Module Psc.GraphCohomology Psc.BDCohomology

section Graph
variable {V E : Type*} [Fintype V] [Fintype E] {s t : E → V}

/-- Vanishing rational first cohomology makes every cochain a gradient. -/
theorem gradient_of_zero (h : finrank ℚ (H1 s t) = 0) (c : E → ℚ) :
    ∃ p : V → ℚ, ∀ e, c e = p (t e) - p (s e) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (coboundary s t))
  change finrank ℚ (H1 s t) + _ = _ at hq
  have ht : LinearMap.range (coboundary s t) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    omega
  have hc : c ∈ LinearMap.range (coboundary s t) := by simp [ht]
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, fun e => (congrFun hp e).symm⟩

/-- Pullback from the eventual subgraph gives a potential on all vertices;
    transient flaps are included, not dropped. -/
theorem eventual_gradient [DecidableEq V] [DecidableEq E] (f : GHom s t s t)
    (h : finrank ℚ (H1 (evSrc f) (evTgt f)) = 0) (c : E → ℚ) :
    ∃ p : V → ℚ, ∀ e, c ((idem f).fE e) = p (t e) - p (s e) := by
  obtain ⟨q, hq⟩ := gradient_of_zero h (fun e : EvE f => c e.1)
  refine ⟨fun v => q ((evProj f).fV v), fun e => ?_⟩
  have he := hq ((evProj f).fE e)
  rw [(evProj f).hs, (evProj f).ht] at he
  exact he
end Graph

section BD
variable {α : Type*} [Fintype α] [DecidableEq α] (D : Data α)

/-- An explicit recursive pullback of graph cochains. -/
def pullIter : ℕ → (BDEdge D → ℚ) → (BDEdge D → ℚ)
  | 0, c => c
  | n+1, c => bdMap₁ D (pullIter n c)

theorem pullIter_flap (n : ℕ) (c : BDEdge D → ℚ) (e : ↥D.L) :
    pullIter D n c (.inr e) = c (.inr ((flapF D)^[n] e)) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    change flapVal D (pullIter D n c) (flapF D e).1 = _
    rw [flapVal_of_mem, ih, Function.iterate_succ_apply]

/-- Every graph cochain, after a common positive pullback, is a tile cochain
    plus a vertex gradient when the eventual graph has zero H1. -/
theorem normalize_after_eventual (h : betti₁ER D = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ c : BDEdge D → ℚ,
      ∃ w : α → ℚ, ∃ p : BDVertex α → ℚ,
        ∀ e, pullIter D n c e = tileExt D w e + δK D p e := by
  refine ⟨idemN (flapHom D), idemN_pos (flapHom D), fun c => ?_⟩
  obtain ⟨p, hp⟩ := eventual_gradient (flapHom D) h (fun e => c (.inr e))
  let n := idemN (flapHom D)
  refine ⟨fun a => pullIter D n c (.inl a) - δK D p (.inl a), p, ?_⟩
  intro e
  rcases e with a | e
  · change pullIter D n c (.inl a) = pullIter D n c (.inl a) - δK D p (.inl a) + δK D p (.inl a)
    ring
  · rw [pullIter_flap]
    change c (.inr ((flapF D)^[n] e)) = 0 + (p (flapTgt D e) - p (flapSrc D e))
    rw [zero_add]
    exact hp e
end BD

/-- A bounded continuous phase correction cannot turn an odd sheet phase
    into an invariant function if its twin difference is constant and nonzero.
    The continuity/connectedness argument giving constancy is a separate obligation. -/
theorem involution_constant_difference {X : Type*} [Nonempty X]
    (i : X → X) (hi : Involutive i) (u : X → ℝ) (c : ℝ)
    (h : ∀ x, u (i x) - u x = c) : c = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := h x
  have hy := h (i x)
  rw [hi x] at hy
  linarith

end Psc.TreePhaseDraft
