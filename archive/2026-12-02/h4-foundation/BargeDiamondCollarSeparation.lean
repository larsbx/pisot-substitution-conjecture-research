/- Archived H4 candidate: separation by expanding exact collars. Kernel replay pending. -/
import PscVerif.PeriodicPartnerHull

namespace Psc.BDInverseLimit

open Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst

variable {α : Type*} [Nonempty α] {S : LengthSubst α}

/-- Agreement at every desubstitution level expands to agreement at every radius
at each fixed level. No topology on the exact-agreement metric is used. -/
theorem collar_history_expand {ε : ℝ} (T U : ℕ → S.Hull)
    (hT : ∀ k, inflateH (T (k+1)) = T k)
    (hU : ∀ k, inflateH (U (k+1)) = U k)
    (h : ∀ k, Agree ε (T k) (U k)) :
    ∀ n k, Agree (S.β ^ n * ε) (T k) (U k) := by
  intro n
  induction n with
  | zero => intro k; simpa using h k
  | succ n ih =>
    intro k
    rw [← hT k, ← hU k, pow_succ']
    have hb := S.β_pos
    apply AgreeOn.inflate (ih (k+1))
    rintro z ⟨hz₁, hz₂⟩
    constructor
    · rw [lt_div_iff₀ hb]; nlinarith only [hz₁]
    · rw [div_lt_iff₀ hb]; nlinarith only [hz₂]

/-- A positive common collar at all inverse levels identifies the tilings at
level zero, when inflation expands lengths. -/
theorem collar_history_separates {ε : ℝ} (hε : 0 < ε) (hβ : 1 < S.β)
    (T U : ℕ → S.Hull)
    (hT : ∀ k, inflateH (T (k+1)) = T k)
    (hU : ∀ k, inflateH (U (k+1)) = U k)
    (h : ∀ k, Agree ε (T k) (U k)) : T 0 = U 0 := by
  apply Subtype.ext
  ext p
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((|p.2| + 1) / ε) hβ
  have hr : |p.2| + 1 < S.β ^ n * ε := (div_lt_iff₀ hε).mp hn
  have hp : (S.supp p ∩ Ioo (-(S.β ^ n * ε)) (S.β ^ n * ε)).Nonempty := by
    refine ⟨p.2, ⟨le_rfl, ?_⟩, ?_, ?_⟩
    · linarith [S.ℓ_pos p.1]
    · linarith [neg_abs_le p.2]
    · linarith [le_abs_self p.2]
  exact collar_history_expand T U hT hU h n 0 p hp

end Psc.BDInverseLimit

#print axioms Psc.BDInverseLimit.collar_history_expand
#print axioms Psc.BDInverseLimit.collar_history_separates
