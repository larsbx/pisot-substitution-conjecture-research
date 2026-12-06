/- Exact geometric images of the finite cells under actual inflation. These
   patch formulas are the source-bound input to the cellular path comparison. -/
import H4CellularGeometry

set_option autoImplicit false

namespace Psc.H4InflatedCells
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerFixedPointHull
open Psc.H4CollarHull Psc.H4GraphRealization Psc.H4CellularGeometry Psc.BDCohomology

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0 < ε) (hβ : 1 < S.β)
variable (hsmall : ∀ a : α, 2 * (S.β * ε) < S.ℓ a)
variable {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)

/-- A strictly positive collar with strictly positive compressed middles
exists for every finite expanding length substitution. -/
theorem exists_small_collar (S : LengthSubst α) :
    ∃ r > 0, ∀ a : α, 2*(S.β*r) < S.ℓ a := by
  obtain ⟨b,hb⟩ := Finite.exists_min S.ℓ
  let r := S.ℓ b/(4*S.β)
  have hβ := S.β_pos
  have hden : 0 < 4*S.β := by linarith
  refine ⟨r,div_pos (S.ℓ_pos b) hden,?_⟩
  intro a
  have hr : S.β*r = S.ℓ b/4 := by
    dsimp [r]
    field_simp [hβ.ne']
    <;> ring
  rw [hr]
  linarith [hb a,S.ℓ_pos b]

def restricted (P : Set (α × ℝ)) : Set (α × ℝ) :=
  {p ∈ P | (S.supp p ∩ Ioo (-ε) ε).Nonempty}

include hε hβ hsmall in
theorem tileParameter_bounds (a : α) (r : I) :
    ε ≤ tileParam S ε a r ∧ tileParam S ε a r ≤ S.ℓ a - ε := by
  have hd : 0 < S.ℓ a - 2*ε := by nlinarith [hsmall a]
  have hr := r.2
  constructor
  · unfold tileParam
    linarith [mul_nonneg hd.le hr.1]
  · unfold tileParam
    linarith [mul_le_mul_of_nonneg_left hr.2 hd.le]

include hε hβ hsmall in
/-- The original tile word, not a guessed adjacency path, supplies all of the
inflated patch at the point of a tile cell. -/
theorem inflated_tile_patch (a : α) (r : I) :
    collarPatch S ε (inflate S (cellHull S ε hβ hprim ⟨.inl a,r⟩)).toHull =
      restricted S ε {p | p ∈ S.place (S.σ a) (-(S.β * tileParam S ε a r))} := by
  let t := tileParam S ε a r
  let T := cellHull S ε hβ hprim ⟨Sum.inl a,r⟩
  have ha : (a,-t) ∈ T.toHull.1 := by
    change (a,-t+t) ∈ (tileAnchor S hβ hprim a).1
    simpa using tileAnchor_mem S hβ hprim a
  have ht := tileParameter_bounds S ε hε hβ hsmall a r
  have hβt : ε ≤ S.β*t := by nlinarith [ht.1]
  have hβend : ε ≤ S.β*(S.ℓ a-t) := by nlinarith [ht.2]
  apply patch_of_cover
  · intro p hp
    change ∃ q ∈ T.toHull.1, p ∈ S.place (S.σ q.1) (S.β*q.2)
    refine ⟨(a,-t),ha,?_⟩
    have hh : p ∈ S.place (S.σ a) (-(S.β*t)) := hp.1
    simpa only [mul_neg] using hh
  · exact fun _ hp => hp.2
  · intro z hz
    have hzspan : z ∈ Ico (-(S.β*t)) (-(S.β*t)+(List.map S.ℓ (S.σ a)).sum) := by
      rw [S.eigen]
      constructor <;> nlinarith [hz.1,hz.2]
    obtain ⟨p,hp,hzp⟩ := S.place_cover hzspan
    exact ⟨p,⟨hp,⟨z,hzp,hz⟩⟩,hzp⟩

include hε in
theorem seamParameter_bounds (r : I) : -ε ≤ seamParam ε r ∧ seamParam ε r ≤ ε := by
  unfold seamParam
  constructor
  · linarith [mul_nonneg hε.le r.2.1]
  · linarith [mul_le_mul_of_nonneg_left r.2.2 hε.le]

include hε hβ hsmall in
/-- On a flap the actual inflated patch uses just the last/first child,
with the cut scaled by beta. At the two flap endpoints one of the children
can meet the collar only on its excluded boundary. -/
theorem inflated_seam_patch (p : ↥(ofSubst S).L) (r : I) :
    collarPatch S ε (inflate S (cellHull S ε hβ hprim ⟨.inr p,r⟩)).toHull =
      restricted S ε {(S.lastLetter p.1.1,-(S.β*seamParam ε r)-S.ℓ (S.lastLetter p.1.1)),
        (S.firstLetter p.1.2,-(S.β*seamParam ε r))} := by
  let t := seamParam ε r
  let T := cellHull S ε hβ hprim ⟨Sum.inr p,r⟩
  have hanc := seamAnchor_mem S hβ hprim p
  have hb : (p.1.1,-t-S.ℓ p.1.1) ∈ T.toHull.1 := by
    change (p.1.1,-t-S.ℓ p.1.1+t) ∈ (seamAnchor S hβ hprim p).1
    convert hanc.1 using 2 <;> ring
  have ha : (p.1.2,-t) ∈ T.toHull.1 := by
    change (p.1.2,-t+t) ∈ (seamAnchor S hβ hprim p).1
    simpa using hanc.2
  have hchildb : (S.lastLetter p.1.1,-(S.β*t)-S.ℓ (S.lastLetter p.1.1)) ∈
      (inflate S T).toHull.1 := by
    refine ⟨_,hb,?_⟩
    have h := S.place_last (S.ne_nil p.1.1) (S.β*(-t-S.ℓ p.1.1))
    rw [S.eigen] at h
    convert h using 2
    · rfl
    · simp only [LengthSubst.lastLetter]; ring
  have hchilda : (S.firstLetter p.1.2,-(S.β*t)) ∈ (inflate S T).toHull.1 := by
    refine ⟨_,ha,?_⟩
    simpa only [mul_neg, Psc.PeriodicPartnerFixedPointHull.firstLetter,
      Psc.PeriodicPartnerHull.LengthSubst.firstLetter] using
      place_head S (S.ne_nil p.1.2) (S.β*(-t))
  have ht := seamParameter_bounds ε hε r
  have hlow : -(S.β*ε) ≤ S.β*t := by nlinarith [ht.1,S.β_pos]
  have hhigh : S.β*t ≤ S.β*ε := by nlinarith [ht.2,S.β_pos]
  apply patch_of_cover
  · intro q hq
    exact (pair_subset hchildb hchilda) hq.1
  · exact fun _ hq => hq.2
  · intro z hz
    by_cases hl : z < -(S.β*t)
    · let q := (S.lastLetter p.1.1,-(S.β*t)-S.ℓ (S.lastLetter p.1.1))
      have hq : z ∈ S.supp q := by
        constructor
        · dsimp [q]; nlinarith [hz.1,hsmall (S.lastLetter p.1.1)]
        · dsimp [q]; linarith
      exact ⟨q,⟨by simp [q,t],⟨z,hq,hz⟩⟩,hq⟩
    · let q := (S.firstLetter p.1.2,-(S.β*t))
      have hq : z ∈ S.supp q := by
        constructor
        · dsimp [q]; linarith
        · dsimp [q]; nlinarith [hz.2,hsmall (S.firstLetter p.1.2)]
      exact ⟨q,⟨by simp [q,t],⟨z,hq,hz⟩⟩,hq⟩

end Psc.H4InflatedCells
