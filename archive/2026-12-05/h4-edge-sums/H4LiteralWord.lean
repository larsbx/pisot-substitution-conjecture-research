/- Ordered literal path bookkeeping. Distinct occurrences retain their
   positions and flap legality is derived from the original image word. -/
import H4PartitionNaturality

set_option autoImplicit false

namespace Psc.H4LiteralWord
open Psc.BDCohomology

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev RawEdge (α : Type*) := α ⊕ (α × α)

def orderedWord : List α → List (RawEdge α)
  | [] => []
  | [x] => [.inl x]
  | x :: y :: r => .inl x :: .inr (x,y) :: orderedWord (y::r)

def rawValue (D : Data α) (φ : BDEdge D → ℚ) : RawEdge α → ℚ
  | .inl x => φ (.inl x)
  | .inr p => flapVal D φ p

theorem word_sum (D : Data α) (φ : BDEdge D → ℚ) :
    ∀ w : List α, ((orderedWord w).map (rawValue D φ)).sum =
      (w.map fun x => φ (.inl x)).sum + ((pairs w).map (flapVal D φ)).sum
  | [] => by simp [orderedWord,pairs]
  | [x] => by simp [orderedWord,rawValue,pairs]
  | x :: y :: r => by
    have ih := word_sum D φ (y::r)
    simp only [orderedWord,List.map_cons,List.sum_cons,rawValue,pairs,List.map_nil] at ih ⊢
    linarith

/-- A flap appearing in the ordered path comes from a consecutive pair,
    not a merely endpoint-compatible extra edge. -/
theorem flap_occurs {p : α × α} : ∀ w : List α,
    Sum.inr p ∈ orderedWord w → p ∈ pairs w
  | [] => by simp [orderedWord]
  | [x] => by simp [orderedWord]
  | x :: y :: r => by
    intro h
    rw [orderedWord,List.mem_cons,List.mem_cons] at h
    rcases h with h|h|h
    · cases h
    · exact List.mem_cons.mpr (Or.inl (Sum.inr.inj h))
    · exact List.mem_cons.mpr (Or.inr (flap_occurs (y::r) h))

def imagePath (D : Data α) : BDEdge D → List (RawEdge α)
  | .inl a => orderedWord (D.σ a)
  | .inr p => [.inr (D.last p.1.1,D.first p.1.2)]

theorem image_flap_legal (D : Data α) (e : BDEdge D) (p : α × α)
    (h : Sum.inr p ∈ imagePath D e) : p ∈ D.L := by
  cases e with
  | inl a => exact D.interior a p (flap_occurs (D.σ a) h)
  | inr q =>
    have he : p = (D.last q.1.1,D.first q.1.2) := by simpa [imagePath] using h
    rw [he]
    exact D.flap q.1 q.2

theorem image_sum_eq_bdMap (D : Data α) (φ : BDEdge D → ℚ) (e : BDEdge D) :
    ((imagePath D e).map (rawValue D φ)).sum = bdMap₁ D φ e := by
  cases e with
  | inl a => exact word_sum D φ (D.σ a)
  | inr p => simp [imagePath,rawValue,bdMap₁_inr]

end Psc.H4LiteralWord
