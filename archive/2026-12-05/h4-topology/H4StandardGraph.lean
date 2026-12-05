/- The patch-based graph normal form identifies precisely the usual endpoints
   of the oriented finite labelled graph, and no others. -/
import H4GraphRealization

set_option autoImplicit false

namespace Psc.H4StandardGraph
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.BDCohomology Psc.H4GraphRealization

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ)

abbrev StandardKey (α : Type*) := BDVertex α ⊕ ((α ⊕ (α × α)) × ℝ)

def edgeLabel : Edge S → α ⊕ (α × α)
  | .inl a => .inl a
  | .inr p => .inr p.1

theorem edgeLabel_injective : Injective (edgeLabel S) := by
  rintro (a|a) (b|b) h <;> simp [edgeLabel] at h ⊢
  · exact congrArg Sum.inl h
  · exact congrArg Sum.inr h

/-- The standard cell gluing: a labelled open interval plus its two
named vertices, retaining edge identities even for parallel edges. -/
noncomputable def standardKey (c : Cell S) : StandardKey α := by
  classical
  exact if (c.2 : ℝ) = 0 then .inl (bdSrc (ofSubst S) c.1)
    else if (c.2 : ℝ) = 1 then .inl (bdTgt (ofSubst S) c.1)
    else .inr (edgeLabel S c.1,c.2)

def encode : StandardKey α → Key α
  | .inl (.inl a) => .inl (a,ε)
  | .inl (.inr a) => .inl (a,S.ℓ a-ε)
  | .inr (.inl a,r) => .inl (a,tileParam S ε a r)
  | .inr (.inr p,r) => .inr (p,seamParam ε r)

noncomputable def decode : Key α → StandardKey α := by
  classical
  exact fun
  | .inl (a,t) => if t = ε then .inl (.inl a)
      else if t = S.ℓ a-ε then .inl (.inr a)
      else .inr (.inl a,(t-ε)/(S.ℓ a-2*ε))
  | .inr (p,t) => .inr (.inr p,(t+ε)/(2*ε))

theorem encode_standard (c : Cell S) : encode S ε (standardKey S c) = normalKey S ε c := by
  classical
  rcases c with ⟨(a|p),r⟩ <;> by_cases h0 : (r:ℝ) = 0 <;> by_cases h1 : (r:ℝ) = 1
  all_goals simp [encode,standardKey,normalKey,h0,h1,edgeLabel,bdSrc,bdTgt,tileParam] <;> ring

variable (hε : 0 < ε) (hsmall : ∀ a : α, 2*ε < S.ℓ a)

include hε hsmall in
theorem decode_normal (c : Cell S) : decode S ε (normalKey S ε c) = standardKey S c := by
  classical
  rcases c with ⟨(a|p),r⟩
  · have hd : 0 < S.ℓ a-2*ε := by linarith [hsmall a]
    by_cases h0 : (r:ℝ) = 0
    · simp [decode,normalKey,standardKey,h0,bdSrc,tileParam]
    · by_cases h1 : (r:ℝ) = 1
      · have ht : tileParam S ε a 1 = S.ℓ a-ε := by simp [tileParam]; ring
        have hn : S.ℓ a-ε ≠ ε := by linarith
        simp [decode,normalKey,standardKey,h0,h1,bdTgt,ht,hn]
      · have hr0 : 0 < (r:ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h0)
        have hr1 : (r:ℝ) < 1 := lt_of_le_of_ne r.2.2 h1
        have ht0 : tileParam S ε a r ≠ ε := by
          unfold tileParam; nlinarith [mul_pos hd hr0]
        have ht1 : tileParam S ε a r ≠ S.ℓ a-ε := by
          unfold tileParam; nlinarith [mul_pos hd (sub_pos.mpr hr1)]
        have ht : (tileParam S ε a r-ε)/(S.ℓ a-2*ε) = (r:ℝ) := by
          apply (div_eq_iff hd.ne').mpr
          unfold tileParam; ring
        simp [decode,normalKey,standardKey,h0,h1,edgeLabel,ht0,ht1,ht]
  · by_cases h0 : (r:ℝ) = 0
    · have hn : S.ℓ p.1.1-ε ≠ ε := by linarith [hsmall p.1.1]
      simp [decode,normalKey,standardKey,h0,bdSrc,hn]
    · by_cases h1 : (r:ℝ) = 1
      · simp [decode,normalKey,standardKey,h0,h1,bdTgt]
      · have ht : (seamParam ε r+ε)/(2*ε) = (r:ℝ) := by
          apply (div_eq_iff (show 2*ε ≠ 0 by linarith)).mpr
          unfold seamParam; ring
        simp [decode,normalKey,standardKey,h0,h1,edgeLabel,ht]

include hε hsmall in
theorem exact_gluing (c d : Cell S) : normalKey S ε c = normalKey S ε d ↔ standardKey S c = standardKey S d := by
  constructor
  · intro h
    rw [← decode_normal S ε hε hsmall c,← decode_normal S ε hε hsmall d,h]
  · intro h
    rw [← encode_standard S ε c,← encode_standard S ε d,h]

end Psc.H4StandardGraph
