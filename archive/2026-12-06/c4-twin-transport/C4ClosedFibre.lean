import C4FibreGap
import PscVerif.CoincidenceRankFoundations

namespace Psc.C4ClosedFibre
open Function Set Filter Topology Uniformity
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerRealizationContinuity Psc.CoincidenceRank
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Disjointness of actual tiles, not just of the vertices. -/
def Rel (T U : LocalHull S) : Prop :=
  realizeLocal P hR T = realizeLocal P hR U ∧
    ∀ p, p ∈ T.toHull.1 → p ∉ U.toHull.1

theorem isClosed_rel (hβ : 1 < S.β) :
    IsClosed {z : LocalHull S × LocalHull S | Rel P hR z.1 z.2} := by
  let R : Set (LocalHull S × LocalHull S) := {z | Rel P hR z.1 z.2}
  change IsClosed R
  apply isClosed_of_closure_subset
  intro z hz
  let : T2Space (Solenoid S) := solenoid_t2Space S
  have hc := continuous_realizeLocal P hR hβ
  have he : IsClosed {z : LocalHull S × LocalHull S |
      realizeLocal P hR z.1 = realizeLocal P hR z.2} :=
    isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)
  refine ⟨closure_minimal (fun _ h => h.1) he hz, ?_⟩
  intro p hp hq
  obtain ⟨δ, hδ, hg⟩ := C4FibreGap.overlapping_start_gap P hR hβ
  let ε := min (δ / 3) (S.ℓ p.1 / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith [S.ℓ_pos p.1])
  obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
  have hw : (S.supp p ∩ Ioo (-(n : ℝ)) n).Nonempty :=
    ⟨p.2, ⟨le_rfl, lt_add_of_pos_right _ (S.ℓ_pos p.1)⟩, abs_lt.mp hn⟩
  have hN : patch S z.1 ε n ×ˢ patch S z.2 ε n ∈ 𝓝 z :=
    (isOpen_patch S _ _ _ |>.prod (isOpen_patch S _ _ _)).mem_nhds
      ⟨mem_patch_self _ hε _, mem_patch_self _ hε _⟩
  obtain ⟨w, ⟨⟨r, hr, hA⟩, ⟨s, hs, hB⟩⟩, hR'⟩ :=
    mem_closure_iff_nhds.mp hz _ hN
  have hpr : (p.1, p.2 - r) ∈ w.1.toHull.1 := (hA p hw).mp hp
  have hps : (p.1, p.2 - s) ∈ w.2.toHull.1 := (hB p hw).mp hq
  have hf : torusRealize P hR w.1.toHull = torusRealize P hR w.2.toHull :=
    congrArg (fun x : Solenoid S => x.1 0) hR'.1
  have hrδ : |r| < δ / 3 := hr.trans_le (min_le_left _ _)
  have hsδ : |s| < δ / 3 := hs.trans_le (min_le_left _ _)
  have hrl : |r| < S.ℓ p.1 / 3 := hr.trans_le (min_le_right _ _)
  have hsl : |s| < S.ℓ p.1 / 3 := hs.trans_le (min_le_right _ _)
  have hov : (S.supp (p.1, p.2-r) ∩ S.supp (p.1, p.2-s)).Nonempty := by
    refine ⟨max (p.2-r) (p.2-s), ⟨le_max_left _ _, max_lt ?_ ?_⟩,
      ⟨le_max_right _ _, max_lt ?_ ?_⟩⟩ <;>
      linarith [(abs_lt.mp hrl).1, (abs_lt.mp hrl).2,
        (abs_lt.mp hsl).1, (abs_lt.mp hsl).2, S.ℓ_pos p.1]
  have hd : |(p.1, p.2-r).2 - (p.1, p.2-s).2| < δ := by
    change |p.2-r-(p.2-s)| < δ
    apply abs_lt.mpr
    constructor <;> linarith [(abs_lt.mp hrδ).1, (abs_lt.mp hrδ).2,
      (abs_lt.mp hsδ).1, (abs_lt.mp hsδ).2]
  have hEq := hg _ _ _ _ hf hpr hps hov hd
  change p.2-r = p.2-s at hEq
  exact hR'.2 _ hpr (by rwa [hEq])

/-- Common tiles persist in a sufficiently small ordinary neighborhood when
the nearby pair is in one fibre, with start displacement less than one. -/
theorem common_tile_neighborhood (hβ : 1 < S.β)
    (z : LocalHull S × LocalHull S) (p : Fin 3 × ℝ)
    (hp : p ∈ z.1.toHull.1) (hq : p ∈ z.2.toHull.1) :
    ∃ W ∈ 𝓝 z, ∀ w ∈ W, realizeLocal P hR w.1 = realizeLocal P hR w.2 →
      ∃ q : Fin 3 × ℝ, q ∈ w.1.toHull.1 ∧ q ∈ w.2.toHull.1 ∧
        |q.2-p.2| < 1 ∧ q.1 = p.1 := by
  obtain ⟨δ, hδ, hg⟩ := C4FibreGap.overlapping_start_gap P hR hβ
  let ε := min (δ / 3) (min (S.ℓ p.1 / 3) 1)
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith [S.ℓ_pos p.1]) zero_lt_one)
  obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
  have hw : (S.supp p ∩ Ioo (-(n : ℝ)) n).Nonempty :=
    ⟨p.2, ⟨le_rfl, lt_add_of_pos_right _ (S.ℓ_pos p.1)⟩, abs_lt.mp hn⟩
  refine ⟨patch S z.1 ε n ×ˢ patch S z.2 ε n,
    (isOpen_patch S _ _ _ |>.prod (isOpen_patch S _ _ _)).mem_nhds
      ⟨mem_patch_self _ hε _, mem_patch_self _ hε _⟩, ?_⟩
  rintro w ⟨⟨r,hr,hA⟩,⟨s,hs,hB⟩⟩ hfibre
  have hpr : (p.1, p.2 - r) ∈ w.1.toHull.1 := (hA p hw).mp hp
  have hps : (p.1, p.2 - s) ∈ w.2.toHull.1 := (hB p hw).mp hq
  have hf : torusRealize P hR w.1.toHull = torusRealize P hR w.2.toHull :=
    congrArg (fun x : Solenoid S => x.1 0) hfibre
  have hrδ : |r| < δ / 3 := hr.trans_le (min_le_left _ _)
  have hsδ : |s| < δ / 3 := hs.trans_le (min_le_left _ _)
  have hrl : |r| < S.ℓ p.1 / 3 := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsl : |s| < S.ℓ p.1 / 3 := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hov : (S.supp (p.1, p.2-r) ∩ S.supp (p.1, p.2-s)).Nonempty := by
    refine ⟨max (p.2-r) (p.2-s), ⟨le_max_left _ _, max_lt ?_ ?_⟩,
      ⟨le_max_right _ _, max_lt ?_ ?_⟩⟩ <;>
      linarith [(abs_lt.mp hrl).1, (abs_lt.mp hrl).2,
        (abs_lt.mp hsl).1, (abs_lt.mp hsl).2, S.ℓ_pos p.1]
  have hd : |(p.1, p.2-r).2 - (p.1, p.2-s).2| < δ := by
    change |p.2-r-(p.2-s)| < δ
    apply abs_lt.mpr
    constructor <;> linarith [(abs_lt.mp hrδ).1, (abs_lt.mp hrδ).2,
      (abs_lt.mp hsδ).1, (abs_lt.mp hsδ).2]
  have hEq := hg _ _ _ _ hf hpr hps hov hd
  change p.2-r = p.2-s at hEq
  refine ⟨(p.1,p.2-r), hpr, by rwa [hEq], ?_, rfl⟩
  change |p.2-r-p.2| < 1
  have hr1 := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [show p.2-r-p.2 = -r by ring, abs_neg]
  exact hr1

theorem rel_translate (hβ : 1 < S.β) (t : ℝ)
    {T U : LocalHull S} (h : Rel P hR T U) :
    Rel P hR (PeriodicPartnerLocalTopology.translate S t T)
      (PeriodicPartnerLocalTopology.translate S t U) := by
  constructor
  · rw [realizeLocal_translate P hR hβ, realizeLocal_translate P hR hβ, h.1]
  · intro p hp hq
    exact h.2 (p.1, p.2 + t) hp hq

theorem rel_irrefl (T : LocalHull S) : ¬ Rel P hR T T := by
  intro h
  obtain ⟨p, ⟨hp, -⟩, -⟩ := T.toHull.2.1 0
  exact h.2 p hp hp

/-- A disjoint pair in one concrete fibre cannot be proximal in the ordinary hull. -/
theorem nonproximal (hβ : 1 < S.β) {T U : LocalHull S} (h : Rel P hR T U) :
    ¬ @Proximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) T U := by
  let R : Set (LocalHull S × LocalHull S) := {z | Rel P hR z.1 z.2}
  have hc : IsClosed R := isClosed_rel P hR hβ
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let := hullUniformity S
  have hU : Rᶜ ∈ 𝓤 (LocalHull S) := by
    change Rᶜ ∈ 𝓝ˢ (diagonal (LocalHull S))
    apply hc.isOpen_compl.mem_nhdsSet.mpr
    rintro ⟨x,y⟩ hxy
    change x = y at hxy
    subst y
    exact rel_irrefl P hR x
  intro hp
  obtain ⟨t, ht⟩ := hp Rᶜ hU
  exact ht (rel_translate P hR hβ t h)

end Psc.C4ClosedFibre
