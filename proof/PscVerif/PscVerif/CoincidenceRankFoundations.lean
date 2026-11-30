/-
# Foundations for coincidence rank and the twin

Layers C1–C3 of `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md`.

* **C1.**  `Proximal` and `RegionallyProximal` for a flow on a uniform space.  Ordinary
  topological proximality (`PeriodicPartnerOrdinaryProximal.TopologicallyProximal`) implies
  `Proximal`, which implies `RegionallyProximal`; both relations are symmetric.
* **C2.**  Pairwise non-proximal families in a fibre of a factor map, and `HasCoincidenceRank`.
  At rank one every fibre is proximal; at rank two a non-proximal pair captures every third
  member of its fibre.
* **C3.**  A relation with a unique partner for every point defines a partner map.  Symmetry
  makes it an involution, irreflexivity makes it free, and preservation by a map makes it
  commute with that map.  On the hull, Barge's twin relation (regionally proximal in the
  ordinary topology, with no common tile) gives the `Twin` fields `involutive`, `free` and
  `commute` from the statement of Barge's Lemma 13.  Here that statement is a premise.

Not proved: Lemma 13's existence and uniqueness from coincidence rank two (layer C4), and the
remaining `Twin` fields (exact asymptotic preservation, vertex-disjointness).

Source decision: `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md`.
-/
import PscVerif.PeriodicPartnerHullTheoremR
import PscVerif.PeriodicPartnerOrdinaryProximal
import PscVerif.PeriodicPartnerLocalAction
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Psc.CoincidenceRank

open Function Filter Set Topology Uniformity

/-! ## C1: proximality and regional proximality -/

section Proximality

variable {X : Type*} [UniformSpace X] (act : ℝ → X → X)

/-- Proximal: every entourage contains the pair at some common time. -/
def Proximal (x y : X) : Prop := ∀ U ∈ 𝓤 X, ∃ t, (act t x, act t y) ∈ U

/-- Regionally proximal: arbitrarily near the pair is a pair that is entourage-close at a
common time. -/
def RegionallyProximal (x y : X) : Prop :=
  ∀ U ∈ 𝓤 X, ∃ x' y' t, (x, x') ∈ U ∧ (y, y') ∈ U ∧ (act t x', act t y') ∈ U

variable {act}

theorem Proximal.regionallyProximal {x y : X} (h : Proximal act x y) :
    RegionallyProximal act x y := fun U hU => by
  obtain ⟨t, ht⟩ := h U hU
  exact ⟨x, y, t, refl_mem_uniformity hU, refl_mem_uniformity hU, ht⟩

theorem Proximal.symm {x y : X} (h : Proximal act x y) : Proximal act y x := fun U hU => by
  obtain ⟨t, ht⟩ := h _ (symmetrize_mem_uniformity hU)
  exact ⟨t, SetRel.symmetrize_subset_self (SetRel.symm _ ht)⟩

theorem RegionallyProximal.symm {x y : X} (h : RegionallyProximal act x y) :
    RegionallyProximal act y x := fun U hU => by
  obtain ⟨x', y', t, hx, hy, ht⟩ := h _ (symmetrize_mem_uniformity hU)
  exact ⟨y', x', t, SetRel.symmetrize_subset_self hy, SetRel.symmetrize_subset_self hx,
    SetRel.symmetrize_subset_self (SetRel.symm _ ht)⟩

theorem proximal_refl (x : X) : Proximal act x x := fun _ hU => ⟨0, refl_mem_uniformity hU⟩

/-- The existing closure-of-orbit proximality implies uniform proximality. -/
theorem proximal_of_topologicallyProximal {x y : X}
    (h : Psc.PeriodicPartnerOrdinaryProximal.TopologicallyProximal act x y) :
    Proximal act x y := by
  intro U hU
  obtain ⟨V, hV, hVsymm, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨z, hz⟩ := h
  have hn : UniformSpace.ball z V ×ˢ UniformSpace.ball z V ∈ 𝓝 (z, z) :=
    prod_mem_nhds (UniformSpace.ball_mem_nhds z hV) (UniformSpace.ball_mem_nhds z hV)
  obtain ⟨_, ⟨ha, hb⟩, t, rfl⟩ := mem_closure_iff_nhds.mp hz _ hn
  have := hVsymm
  exact ⟨t, hVU (SetRel.prodMk_mem_comp (SetRel.symm _ ha) hb)⟩

/-- A uniformly continuous map that intertwines two flows up to a time change preserves
regional proximality. -/
theorem RegionallyProximal.map {Y : Type*} [UniformSpace Y] {act' : ℝ → Y → Y} {f : X → Y}
    (hf : UniformContinuous f) {c : ℝ} (hcomm : ∀ t x, f (act t x) = act' (c * t) (f x))
    {x y : X} (h : RegionallyProximal act x y) : RegionallyProximal act' (f x) (f y) := by
  intro U hU
  obtain ⟨x', y', t, hx, hy, ht⟩ := h _ (hf hU)
  refine ⟨f x', f y', c * t, hx, hy, ?_⟩
  rw [← hcomm, ← hcomm]
  exact ht

end Proximality

/-! ## C2: coincidence rank -/

section Rank

variable {X Y : Type*} [UniformSpace X] (act : ℝ → X → X) (π : X → Y)

/-- A finite family in the fibre over `y` whose members are pairwise not proximal. -/
def NonproximalFamily (y : Y) (s : Finset X) : Prop :=
  (∀ x ∈ s, π x = y) ∧ (s : Set X).Pairwise fun a b => ¬ Proximal act a b

/-- Coincidence rank `r`: every fibre over a point of the image carries a pairwise
non-proximal family of size `r`, and none larger. -/
def HasCoincidenceRank (r : ℕ) : Prop :=
  ∀ x : X, (∃ s, NonproximalFamily act π (π x) s ∧ s.card = r) ∧
    ∀ s, NonproximalFamily act π (π x) s → s.card ≤ r

variable {act π}

/-- At rank one, any two members of a fibre are proximal. -/
theorem proximal_of_rank_one (h : HasCoincidenceRank act π 1) {x y : X} (hxy : π x = π y) :
    Proximal act x y := by
  classical
  by_contra hp
  have hne : x ≠ y := fun e => hp (e ▸ proximal_refl x)
  have hfam : NonproximalFamily act π (π x) {x, y} := by
    refine ⟨by simp [hxy], ?_⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hp
    · exact fun h' => hp h'.symm
    · exact absurd rfl hab
  have := (h x).2 _ hfam
  rw [Finset.card_pair hne] at this
  omega

/-- At rank two, a non-proximal pair in a fibre captures every other member: it is proximal
to one of them. -/
theorem proximal_of_rank_two (h : HasCoincidenceRank act π 2) {x y z : X}
    (hxy : π x = π y) (hxz : π x = π z) (hp : ¬ Proximal act x y) :
    Proximal act z x ∨ Proximal act z y := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hzx, hzy⟩ := hno
  have hne₁ : x ≠ y := fun e => hp (e ▸ proximal_refl x)
  have hne₂ : z ≠ x := fun e => hzx (e ▸ proximal_refl z)
  have hne₃ : z ≠ y := fun e => hzy (e ▸ proximal_refl z)
  have hfam : NonproximalFamily act π (π x) {x, y, z} := by
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact hxy.symm
      · exact hxz.symm
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact hp
      | exact fun h' => hp h'.symm
      | exact fun h' => hzx h'.symm
      | exact hzx
      | exact fun h' => hzy h'.symm
      | exact hzy
  have hcard := (h x).2 _ hfam
  rw [Finset.card_insert_of_notMem (by simp [hne₁, hne₂.symm]),
    Finset.card_pair hne₃.symm] at hcard
  omega

end Rank

/-! ## C3: the partner of a unique-partner relation -/

section Partner

variable {X : Type*} {R : X → X → Prop}

/-- Every point has exactly one partner. -/
def UniquePartner (R : X → X → Prop) : Prop := ∀ x, ∃! y, R x y

/-- The partner map. -/
noncomputable def partner (h : UniquePartner R) (x : X) : X := (h x).exists.choose

theorem partner_spec (h : UniquePartner R) (x : X) : R x (partner h x) :=
  (h x).exists.choose_spec

theorem partner_eq (h : UniquePartner R) {x y : X} (hxy : R x y) : partner h x = y :=
  (h x).unique (partner_spec h x) hxy

theorem partner_involutive (h : UniquePartner R) (hsymm : ∀ {x y}, R x y → R y x) :
    Involutive (partner h) := fun x =>
  partner_eq h (hsymm (x := x) (y := partner h x) (partner_spec h x))

theorem partner_ne (h : UniquePartner R) (hirr : ∀ x, ¬ R x x) (x : X) : partner h x ≠ x :=
  fun e => by
    have hs := partner_spec h x
    rw [e] at hs
    exact hirr x hs

theorem partner_commute (h : UniquePartner R) {f : X → X} (hf : ∀ {x y}, R x y → R (f x) (f y)) :
    Function.Commute f (partner h) := fun x =>
  (partner_eq h (hf (partner_spec h x))).symm

end Partner

/-! ## The twin relation on the hull -/

section Hull

open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology

variable {S : LengthSubst (Fin 3)}

/-- The canonical uniformity of the compact Hausdorff ordinary hull. -/
@[instance_reducible] noncomputable def hullUniformity (S : LengthSubst (Fin 3)) : UniformSpace (LocalHull S) :=
  letI : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  uniformSpaceOfCompactR1

/-- Barge's twin relation: regionally proximal in the ordinary topology, with no common
tile. -/
def TwinRel (S : LengthSubst (Fin 3)) (T U : S.Hull) : Prop :=
  @RegionallyProximal (LocalHull S) (hullUniformity S) (translate S) ⟨T⟩ ⟨U⟩ ∧
    ∀ p, p ∈ T.1 → p ∉ U.1

theorem twinRel_symm {T U : S.Hull} (h : TwinRel S T U) : TwinRel S U T :=
  ⟨@RegionallyProximal.symm _ (hullUniformity S) _ _ _ h.1, fun p hU hT => h.2 p hT hU⟩

theorem twinRel_irrefl (T : S.Hull) : ¬ TwinRel S T T := by
  intro h
  obtain ⟨p, ⟨hp, -⟩, -⟩ := T.2.1 0
  exact h.2 p hp hp

/-- Regional proximality is preserved by inflation: it is uniformly continuous on the compact
ordinary hull and rescales the flow by `β`. -/
theorem regionallyProximal_inflate {T U : S.Hull}
    (h : @RegionallyProximal (LocalHull S) (hullUniformity S) (translate S) ⟨T⟩ ⟨U⟩) :
    @RegionallyProximal (LocalHull S) (hullUniformity S) (translate S)
      ⟨inflateH T⟩ ⟨inflateH U⟩ := by
  let _ : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let _ := hullUniformity S
  have hu : UniformContinuous (Psc.PeriodicPartnerLocalTopology.inflate S) :=
    CompactSpace.uniformContinuous_of_continuous (Psc.PeriodicPartnerLocalTopology.continuous_inflate S)
  exact RegionallyProximal.map (act := translate S) (act' := translate S) hu (c := S.β)
    (fun t V => LocalHull.ext (inflateH_translate t V.toHull)) h

/-- **Layer C3 on the hull.**  From the statement of Barge's Lemma 13 (each tiling has a
unique twin-related partner), and preservation of tile-disjointness by inflation, the
partner map is a free involution commuting with inflation. -/
theorem twin_fields (hL13 : UniquePartner (TwinRel S))
    (hdisj : ∀ {T U : S.Hull}, (∀ p, p ∈ T.1 → p ∉ U.1) →
      ∀ p, p ∈ (inflateH T).1 → p ∉ (inflateH U).1) :
    Involutive (partner hL13) ∧ (∀ T, partner hL13 T ≠ T) ∧
      Function.Commute (inflateH (S := S)) (partner hL13) :=
  ⟨partner_involutive hL13 twinRel_symm, partner_ne hL13 twinRel_irrefl,
    partner_commute hL13 fun h => ⟨regionallyProximal_inflate h.1, hdisj h.2⟩⟩

/-- The `Twin` structure of `PeriodicPartnerHullTheoremR`, with its algebraic fields derived
from Lemma 13's statement.  The asymptotic and vertex fields remain premises. -/
noncomputable def twinOfLemma13 (hL13 : UniquePartner (TwinRel S))
    (hdisj : ∀ {T U : S.Hull}, (∀ p, p ∈ T.1 → p ∉ U.1) →
      ∀ p, p ∈ (inflateH T).1 → p ∉ (inflateH U).1)
    (right_asym : ∀ {T U}, Psc.PeriodicPartnerDynamics.RightAsymptotic AgreeRight T U →
      Psc.PeriodicPartnerDynamics.RightAsymptotic AgreeRight (partner hL13 T) (partner hL13 U))
    (left_asym : ∀ {T U}, Psc.PeriodicPartnerReflection.LeftAsymptotic AgreeLeft T U →
      Psc.PeriodicPartnerReflection.LeftAsymptotic AgreeLeft (partner hL13 T) (partner hL13 U))
    (vertex_disjoint : ∀ T, Psc.PeriodicPartnerSelection.VertexAtOrigin EndsAt T →
      ¬ Psc.PeriodicPartnerSelection.VertexAtOrigin EndsAt (partner hL13 T)) : Twin S where
  ι := partner hL13
  involutive := (twin_fields hL13 hdisj).1
  free := (twin_fields hL13 hdisj).2.1
  commute := (twin_fields hL13 hdisj).2.2
  right_asym := right_asym
  left_asym := left_asym
  vertex_disjoint := vertex_disjoint

end Hull

end Psc.CoincidenceRank
