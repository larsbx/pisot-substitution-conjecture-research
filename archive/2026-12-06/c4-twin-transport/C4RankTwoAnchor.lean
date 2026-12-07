import C4PartnerTransport

namespace Psc.C4RankTwoAnchor
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerProximal Psc.PeriodicPartnerOrdinaryProximal
open Psc.CoincidenceRank Psc.C4ClosedFibre Psc.C4PartnerTransport
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

theorem inflate_level (n : ℕ) (T : S.Hull) : inflateH^[n] (level hR n T) = T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, inflateH_level_succ, ih]

theorem level_fibre {T U : S.Hull} (h : realize P hR T = realize P hR U) (n : ℕ) :
    realize P hR (level hR n T) = realize P hR (level hR n U) := by
  apply Subtype.ext
  funext m
  change torusRealize P hR (level hR m (level hR n T)) =
      torusRealize P hR (level hR m (level hR n U))
  rw [← level_add, ← level_add]
  exact congrArg (fun z : Solenoid S => z.1 (m+n)) h

/-- Arbitrarily deep shared tiles imply arbitrary exact common windows at
the original level, even if the common tile locations vary. -/
theorem exactProximal_of_deep_tiles (hβ : 1 < S.β) {T U : S.Hull}
    (h : ∀ N : ℕ, ∃ n ≥ N, ((level hR n T).1 ∩ (level hR n U).1).Nonempty) :
    ExactProximal S T U := by
  intro R hpos
  have hm : 0 < minLen S / 2 := half_pos minLen_pos
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / (minLen S / 2)) hβ
  obtain ⟨n, hn, q, hqT, hqU⟩ := h N
  let r := S.ℓ q.1 / 2
  let c := q.2 + r
  have hr : 0 < r := half_pos (S.ℓ_pos q.1)
  have hag := agree_at_common_tile S hqT hqU
  have hlarge := (agreementData (S := S)).agreement_iterate S.β_pos hr hag n
  change Agree (S.β ^ n * r) (inflateH^[n] (LengthSubst.translate c (level hR n T)))
    (inflateH^[n] (LengthSubst.translate c (level hR n U))) at hlarge
  rw [inflateH_iterate_translate, inflateH_iterate_translate, inflate_level hR,
    inflate_level hR] at hlarge
  have hR' : R ≤ S.β ^ n * (minLen S / 2) :=
    ((div_lt_iff₀ hm).mp (hN.trans_le (pow_le_pow_right₀ hβ.le hn))).le
  refine ⟨S.β ^ n * c, agree_mono hlarge (hR'.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (by dsimp [r]; linarith [minLen_le (S := S) q.1])
    (pow_nonneg S.β_pos.le _)

/-- Beyond one finite depth a nonproximal pair has no common tile at any
position. This is stronger than finding one disjoint pair. -/
theorem eventually_disjoint_levels (hβ : 1 < S.β) {T U : S.Hull}
    (h : ¬ @Proximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S)
      (ofExact S T) (ofExact S U)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, p ∈ (level hR n T).1 → p ∉ (level hR n U).1 := by
  by_contra! hn
  have hex : ExactProximal S T U := exactProximal_of_deep_tiles hR hβ
    (fun N => by obtain ⟨n,hn,p,ht,hu⟩ := hn N; exact ⟨n,hn,p,ht,hu⟩)
  let := hullUniformity S
  exact h (proximal_of_topologicallyProximal (topologicallyProximal_of_exactProximal S hex))

/-- Rank two supplies an actual disjoint pair in a concrete fibre by
desubstitution of a nonproximal pair. -/
theorem exists_anchor_rank_two (hβ : 1 < S.β)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) : ∃ A B : LocalHull S, Rel P hR A B := by
  classical
  let := hullUniformity S
  obtain ⟨s, hs, hc⟩ := (hrank T).1
  obtain ⟨A,B,hAB,he⟩ := Finset.card_eq_two.mp hc
  subst s
  have hf : realizeLocal P hR A = realizeLocal P hR B :=
    (hs.1 A (by simp)).trans (hs.1 B (by simp)).symm
  have hp : ¬ Proximal (PeriodicPartnerLocalTopology.translate S) A B :=
    hs.2 (by simp) (by simp) hAB
  obtain ⟨N,hN⟩ := eventually_disjoint_levels hR hβ (T := A.toHull) (U := B.toHull) hp
  refine ⟨ofExact S (level hR N A.toHull), ofExact S (level hR N B.toHull),
    level_fibre P hR hf N, hN N le_rfl⟩

/-- Existence for each tiling at rank two; uniqueness is not asserted. -/
theorem exists_partner_rank_two (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) : ∃ U, Rel P hR T U := by
  obtain ⟨A,B,hAB⟩ := exists_anchor_rank_two P hR hβ hrank T
  exact exists_partner_of_anchor P hR hβ hprim hAB T

/-- Forward-stable disjointness, including the zeroth level. -/
def StableRel (A B : LocalHull S) : Prop :=
  ∀ n : ℕ, Rel P hR ((PeriodicPartnerLocalTopology.inflate S)^[n] A)
    ((PeriodicPartnerLocalTopology.inflate S)^[n] B)

theorem stable_isClosed (hβ : 1 < S.β) :
    IsClosed {z : LocalHull S × LocalHull S | StableRel P hR z.1 z.2} := by
  have he : {z : LocalHull S × LocalHull S | StableRel P hR z.1 z.2} =
    ⋂ n : ℕ, {z : LocalHull S × LocalHull S |
    Rel P hR ((PeriodicPartnerLocalTopology.inflate S)^[n] z.1)
      ((PeriodicPartnerLocalTopology.inflate S)^[n] z.2)} := by
    ext z
    simp [StableRel]
  rw [he]
  apply isClosed_iInter
  intro n
  have hc := (continuous_inflate S).iterate n
  exact (isClosed_rel P hR hβ).preimage
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

theorem inflate_level_add (k n : ℕ) (T : S.Hull) :
    inflateH^[k] (level hR (n+k) T) = level hR n T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, show n+(k+1) = (n+k)+1 by omega, inflateH_level_succ, ih]

theorem toHull_iterate (k : ℕ) (A : LocalHull S) :
    ((PeriodicPartnerLocalTopology.inflate S)^[k] A).toHull = inflateH^[k] A.toHull := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change inflateH (((PeriodicPartnerLocalTopology.inflate S)^[k] A).toHull) = _
    rw [ih]

/-- By compactness, a pair which is nonproximal at one level gives an anchor
disjoint at *every* forward inflation level. -/
theorem stable_anchor_of_nonproximal (hβ : 1 < S.β) {T U : S.Hull}
    (hf : realize P hR T = realize P hR U)
    (hp : ¬ @Proximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S)
      (ofExact S T) (ofExact S U)) : ∃ A B, StableRel P hR A B := by
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  obtain ⟨N,hN⟩ := eventually_disjoint_levels hR hβ hp
  let f : ℕ → LocalHull S × LocalHull S := fun n =>
    (ofExact S (level hR n T), ofExact S (level hR n U))
  obtain ⟨z,hz⟩ := exists_clusterPt_of_compactSpace (Filter.map f atTop)
  refine ⟨z.1,z.2,fun k => ?_⟩
  let g : LocalHull S × LocalHull S → LocalHull S × LocalHull S := fun q =>
    ((PeriodicPartnerLocalTopology.inflate S)^[k] q.1,
     (PeriodicPartnerLocalTopology.inflate S)^[k] q.2)
  have hc := (continuous_inflate S).iterate k
  have hclosed := (isClosed_rel P hR hβ).preimage
    (show Continuous g from (hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  apply hclosed.mem_of_mapClusterPt (show MapClusterPt z atTop f from hz)
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  have he : n = (n-k)+k := by omega
  have hT : (PeriodicPartnerLocalTopology.inflate S)^[k] (ofExact S (level hR n T)) =
      ofExact S (level hR (n-k) T) := by
    apply LocalHull.ext
    rw [toHull_iterate]
    change inflateH^[k] (level hR n T) = level hR (n-k) T
    conv_lhs => rw [he]
    exact inflate_level_add hR k (n-k) T
  have hU : (PeriodicPartnerLocalTopology.inflate S)^[k] (ofExact S (level hR n U)) =
      ofExact S (level hR (n-k) U) := by
    apply LocalHull.ext
    rw [toHull_iterate]
    change inflateH^[k] (level hR n U) = level hR (n-k) U
    conv_lhs => rw [he]
    exact inflate_level_add hR k (n-k) U
  change Rel P hR ((PeriodicPartnerLocalTopology.inflate S)^[k] (ofExact S (level hR n T)))
    ((PeriodicPartnerLocalTopology.inflate S)^[k] (ofExact S (level hR n U)))
  rw [hT,hU]
  exact ⟨level_fibre P hR hf (n-k), hN (n-k) (by omega)⟩

theorem stable_anchor_rank_two (hβ : 1 < S.β)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) : ∃ A B, StableRel P hR A B := by
  classical
  let := hullUniformity S
  obtain ⟨s,hs,hc⟩ := (hrank T).1
  obtain ⟨A,B,hAB,he⟩ := Finset.card_eq_two.mp hc
  subst s
  have hf := (hs.1 A (by simp)).trans (hs.1 B (by simp)).symm
  have hp : ¬ Proximal (PeriodicPartnerLocalTopology.translate S) A B :=
    hs.2 (by simp) (by simp) hAB
  exact stable_anchor_of_nonproximal P hR hβ (T := A.toHull) (U := B.toHull) hf hp

theorem stable_translate (hβ : 1 < S.β) (t : ℝ) {A B : LocalHull S}
    (h : StableRel P hR A B) : StableRel P hR
      (PeriodicPartnerLocalTopology.translate S t A)
      (PeriodicPartnerLocalTopology.translate S t B) := by
  intro n
  have hc (V : LocalHull S) :
      (PeriodicPartnerLocalTopology.inflate S)^[n]
        (PeriodicPartnerLocalTopology.translate S t V) =
      PeriodicPartnerLocalTopology.translate S (S.β^n*t)
        ((PeriodicPartnerLocalTopology.inflate S)^[n] V) := by
    apply LocalHull.ext
    rw [toHull_iterate]
    change inflateH^[n] (LengthSubst.translate t V.toHull) =
      LengthSubst.translate (S.β^n*t)
        (((PeriodicPartnerLocalTopology.inflate S)^[n] V).toHull)
    rw [toHull_iterate, inflateH_iterate_translate]
  rw [hc, hc]
  exact rel_translate P hR hβ _ (h n)

/-- Every tiling has a partner disjoint at all forward levels, not merely
at the current level. This uses the actual compact ordinary hull. -/
theorem exists_stable_partner_rank_two (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a, t) ∈ S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (T : LocalHull S) : ∃ U, StableRel P hR T U := by
  obtain ⟨A,B,hAB⟩ := stable_anchor_rank_two P hR hβ hrank T
  let : CompactSpace (LocalHull S) :=
    Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let R : Set (LocalHull S × LocalHull S) := {z | StableRel P hR z.1 z.2}
  have hc : IsClosed (Prod.fst '' R) :=
    isClosedMap_fst_of_compactSpace _ (stable_isClosed P hR hβ)
  have hT : T ∈ Prod.fst '' R := by
    apply hc.closure_subset_iff.mpr ?_ (dense_translate hβ hprim A T)
    rintro _ ⟨t,rfl⟩
    exact ⟨(PeriodicPartnerLocalTopology.translate S t A,
      PeriodicPartnerLocalTopology.translate S t B), stable_translate P hR hβ t hAB, rfl⟩
  obtain ⟨z,hz,he⟩ := hT
  change StableRel P hR z.1 z.2 at hz
  exact ⟨z.2, by rw [← he]; exact hz⟩

end Psc.C4RankTwoAnchor
