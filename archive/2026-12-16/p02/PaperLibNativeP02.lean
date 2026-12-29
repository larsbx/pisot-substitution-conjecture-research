import PaperLibNativeRows
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.SpectralMinimal
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.GeometryNativeFlow

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Psc.ExternalP02
open Function Set Topology
open scoped PaperLib.Pisot.Native BigOperators
open PaperLib.Pisot.Native (AlphabetSize)
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull)

variable {n : ℕ} [AlphabetSize n]
local instance : NeZero n := ⟨AlphabetSize.pos.ne'⟩

/-- Matrix primitivity supplies actual placed primitivity, not just a graph. -/
theorem placed_primitive (S : LengthSubst (Fin n)) (hp : PaperLib.Pisot.Native.IsPrimitive S.σ) :
    ∃ e : ℕ, 0 < e ∧ ∀ a c, ∃ t, (a,t) ∈ S.supertile c e := by
  obtain ⟨e,he,hall⟩ := PaperLib.Pisot.Native.primitive_superword_letters S.σ hp
  refine ⟨e,he,fun a c => ?_⟩
  have h : a ∈ S.iterWord e c := by rw [iter_word]; exact hall a c
  have hlabels (w : List (Fin n)) (x : ℝ) : (S.place w x).map Prod.fst = w := by
    induction w generalizing x with
    | nil => rfl
    | cons b w ih => simp [LengthSubst.place, ih]
  rw [← hlabels (S.iterWord e c) 0] at h
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp h
  exact ⟨p.2, by rwa [S.supertile_eq_place]⟩

/-- Generalize the native ternary count/length identity to every Fin n. -/
theorem sum_map_count (w : List (Fin n)) (f : Fin n → ℝ) :
    (w.map f).sum = ∑ b, (w.count b : ℝ) * f b := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    push_cast
    simp [add_mul, Finset.sum_add_distrib]
    ring

theorem perron_word_length (s : Fin n → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ)
    (hℓ : Psc.ExternalStationary.PscPerronLength s β ℓ) (a : Fin n) :
    ((s a).map ℓ).sum = β * ℓ a := by
  rw [sum_map_count]
  simpa only [Psc.Incidence.inc, Matrix.of_apply, mul_comm] using hℓ.2 a

/-- Build the actual native geometry using the exact positive Perron row.
No unit-determinant, dimension-three or recognition premise. -/
noncomputable def geometryOfPerron (s : Fin n → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ)
    (hβ : 1 < β) (hℓ : Psc.ExternalStationary.PscPerronLength s β ℓ) : LengthSubst (Fin n) where
  σ := s
  ne_nil a := by
    intro he
    have h := perron_word_length s β ℓ hℓ a
    rw [he] at h
    simp only [List.map_nil, List.sum_nil] at h
    exact (ne_of_gt (mul_pos (zero_lt_one.trans hβ) (hℓ.1 a))) h.symm
  ℓ := ℓ
  ℓ_pos := hℓ.1
  β := β
  eigen := perron_word_length s β ℓ hℓ

section Hull
variable (S : LengthSubst (Fin n)) (hβ : 1 < S.β) {e : ℕ}
  (hp : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)

/-- The anchored actual tile itinerary, followed by the identity row map. -/
noncomputable def anchoredHomeomorph : Psc.GenericSymbolicSection.Transversal S ≃ₜ PaperLib.Pisot.Native.Subshift S.σ :=
  (Psc.GenericSymbolicLanguage.itineraryHomeomorph hβ hp).trans (legalShiftHomeomorph S)

theorem anchored_next (B : Psc.GenericSymbolicSection.Transversal S) :
    anchoredHomeomorph S hβ hp (Psc.GenericSymbolicSection.next B) = PaperLib.Pisot.Native.shift S.σ (anchoredHomeomorph S hβ hp B) := by
  change legalShiftHomeomorph S (Psc.GenericSymbolicLanguage.itineraryHomeomorph hβ hp (Psc.GenericSymbolicSection.next B)) = _
  rw [Psc.GenericSymbolicLanguage.itineraryHomeomorph_next]
  exact shift_equivariant S _

theorem anchored_roof (B : Psc.GenericSymbolicSection.Transversal S) :
    PaperLib.Pisot.Native.roof S.ℓ (anchoredHomeomorph S hβ hp B) = Psc.GenericSymbolicSection.roof B := by
  change S.ℓ (Psc.GenericSymbolicLanguage.itinerary B 0) = _
  simp [Psc.GenericSymbolicLanguage.itinerary, Psc.GenericSymbolicSection.roof]

local notation "E" => anchoredHomeomorph S hβ hp

private theorem inverse_next (x : PaperLib.Pisot.Native.Subshift S.σ) :
    (E).symm (PaperLib.Pisot.Native.shift S.σ x) = Psc.GenericSymbolicSection.next ((E).symm x) := by
  apply (E).injective
  rw [Homeomorph.apply_symm_apply, anchored_next, Homeomorph.apply_symm_apply]

/-- Map the entire real-height cover, with the physical offset unchanged. -/
noncomputable def coverToHull (p : PaperLib.Pisot.Native.Subshift S.σ × ℝ) : LocalHull S :=
  Psc.GenericSymbolicSection.physical ((E).symm p.1,p.2)

theorem cover_continuous : Continuous (coverToHull S hβ hp) :=
  Psc.GenericSymbolicSection.continuous_physical.comp (((E).symm.continuous.comp continuous_fst).prodMk continuous_snd)

theorem cover_roof_relation (p q : PaperLib.Pisot.Native.Subshift S.σ × ℝ)
    (h : PaperLib.Pisot.Native.roofRelation S.σ S.ℓ p q) :
    coverToHull S hβ hp p = coverToHull S hβ hp q := by
  have hr : PaperLib.Pisot.Native.roof S.ℓ p.1 = Psc.GenericSymbolicSection.roof ((E).symm p.1) := by
    rw [← anchored_roof S hβ hp, Homeomorph.apply_symm_apply]
  have hrow : q.1 = PaperLib.Pisot.Native.shift S.σ p.1 := h.1
  have ht : q.2 = p.2 - PaperLib.Pisot.Native.roof S.ℓ p.1 := h.2
  unfold coverToHull
  rw [hrow, inverse_next, ht, hr]
  change Psc.PeriodicPartnerLocalTopology.translate S p.2 (Psc.PeriodicPartnerLocalTopology.ofExact S ((E).symm p.1).1) =
    Psc.PeriodicPartnerLocalTopology.translate S (p.2 - Psc.GenericSymbolicSection.roof ((E).symm p.1))
      (Psc.PeriodicPartnerLocalTopology.translate S (Psc.GenericSymbolicSection.roof ((E).symm p.1)) (Psc.PeriodicPartnerLocalTopology.ofExact S ((E).symm p.1).1))
  rw [Psc.PeriodicPartnerLocalTopology.translate_translate]
  congr 1
  ring

/-- Actual upstream quotient, not a new normalized-band quotient. -/
noncomputable def suspensionToHull : PaperLib.Pisot.Native.Suspension S.σ S.ℓ → LocalHull S :=
  Quot.lift (coverToHull S hβ hp) (cover_roof_relation S hβ hp)

theorem continuous_suspensionToHull : Continuous (suspensionToHull S hβ hp) := by
  apply continuous_coinduced_dom.mpr
  exact cover_continuous S hβ hp

theorem suspension_surjective : Surjective (suspensionToHull S hβ hp) := by
  intro T
  obtain ⟨⟨B,t⟩,ht,hT⟩ := Psc.GenericSymbolicSection.exists_physical T
  refine ⟨Quot.mk (PaperLib.Pisot.Native.roofRelation S.σ S.ℓ) (E B,t), ?_⟩
  change Psc.GenericSymbolicSection.physical ((E).symm (E B),t) = T
  rwa [Homeomorph.symm_apply_apply]

/-- Half-open normal form: positive minimum roof gives terminating descent.
    Start with the existing upstream bounded representative theorem. -/
theorem exists_halfopen_rep (z : PaperLib.Pisot.Native.Suspension S.σ S.ℓ) :
    ∃ (x : PaperLib.Pisot.Native.Subshift S.σ) (t : ℝ), t ∈ Ico 0 (PaperLib.Pisot.Native.roof S.ℓ x) ∧
      Quot.mk (PaperLib.Pisot.Native.roofRelation S.σ S.ℓ) (x,t) = z := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty S.ℓ
  let M := Finset.univ.sup' Finset.univ_nonempty S.ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ => S.ℓ_pos i)
  have hlo (i : Fin n) : m ≤ S.ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hhi (i : Fin n) : S.ℓ i ≤ M := Finset.le_sup' _ (Finset.mem_univ i)
  let Q := Quot.mk (PaperLib.Pisot.Native.roofRelation S.σ S.ℓ)
  have forward (k : ℕ) (x : PaperLib.Pisot.Native.Subshift S.σ) (t : ℝ)
      (ht : 0 ≤ t) (hk : t ≤ k*m) :
      ∃ (y : PaperLib.Pisot.Native.Subshift S.σ) (u : ℝ), u ∈ Ico 0 (PaperLib.Pisot.Native.roof S.ℓ y) ∧ Q (y,u) = Q (x,t) := by
    induction k generalizing x t with
    | zero =>
      have hz : t = 0 := by simp at hk; linarith
      exact ⟨x,t,⟨ht,by rw [hz]; exact S.ℓ_pos _⟩,rfl⟩
    | succ k ih =>
      by_cases h : t < PaperLib.Pisot.Native.roof S.ℓ x
      · exact ⟨x,t,⟨ht,h⟩,rfl⟩
      · have hr : m ≤ PaperLib.Pisot.Native.roof S.ℓ x := hlo _
        obtain ⟨y,u,hu,he⟩ := ih (PaperLib.Pisot.Native.shift S.σ x) (t-PaperLib.Pisot.Native.roof S.ℓ x)
          (sub_nonneg.mpr (le_of_not_gt h)) (by push_cast at hk; linarith)
        have hstep : Q (x,t) = Q (PaperLib.Pisot.Native.shift S.σ x,t-PaperLib.Pisot.Native.roof S.ℓ x) :=
          Quot.sound ⟨rfl,rfl⟩
        exact ⟨y,u,hu,he.trans hstep.symm⟩
  obtain ⟨x,t,ht,hz⟩ := PaperLib.Pisot.Geometry.exists_bounded_suspension_representative S.σ S.ℓ hm hlo hhi z
  obtain ⟨k,hk⟩ := exists_lt_nsmul hm t
  obtain ⟨y,u,hu,he⟩ := forward k x t ht.1 (by simpa only [nsmul_eq_mul] using hk.le)
  exact ⟨y,u,hu,he.trans hz⟩

theorem suspension_injective : Injective (suspensionToHull S hβ hp) := by
  intro z w he
  obtain ⟨x,t,ht,hz⟩ := exists_halfopen_rep S z
  obtain ⟨y,u,hu,hw⟩ := exists_halfopen_rep S w
  rw [← hz, ← hw] at he ⊢
  have hrx : PaperLib.Pisot.Native.roof S.ℓ x = Psc.GenericSymbolicSection.roof ((E).symm x) := by
    rw [← anchored_roof S hβ hp, Homeomorph.apply_symm_apply]
  have hry : PaperLib.Pisot.Native.roof S.ℓ y = Psc.GenericSymbolicSection.roof ((E).symm y) := by
    rw [← anchored_roof S hβ hp, Homeomorph.apply_symm_apply]
  have hx : ((E).symm x,t) ∈ Psc.GenericSymbolicSection.PhysicalStrip S := by simpa [Psc.GenericSymbolicSection.PhysicalStrip, ← hrx] using ht
  have hy : ((E).symm y,u) ∈ Psc.GenericSymbolicSection.PhysicalStrip S := by simpa [Psc.GenericSymbolicSection.PhysicalStrip, ← hry] using hu
  have h := Psc.GenericSymbolicSection.physical_injOn hx hy he
  have hxy : x = y := (E).symm.injective (congrArg Prod.fst h)
  have htu : t = u := congrArg Prod.snd h
  rw [hxy,htu]

/-- Compact actual suspension and Hausdorff ordinary local hull. -/
noncomputable def suspensionHomeomorph : PaperLib.Pisot.Native.Suspension S.σ S.ℓ ≃ₜ LocalHull S := by
  letI : CompactSpace (PaperLib.Pisot.Native.Suspension S.σ S.ℓ) :=
    PaperLib.Pisot.Geometry.compactSpace_nativeSuspension S.σ S.ℓ S.ℓ_pos
  let f := suspensionToHull S hβ hp
  let eqv := Equiv.ofBijective f ⟨suspension_injective S hβ hp,suspension_surjective S hβ hp⟩
  exact eqv.toHomeomorphOfContinuousClosed (continuous_suspensionToHull S hβ hp)
    (continuous_suspensionToHull S hβ hp).isClosedMap

/-- All real times, not merely equality of return maps or unit-roof orbit equivalence. -/
theorem suspension_time_equivariant (t : ℝ) (z : PaperLib.Pisot.Native.Suspension S.σ S.ℓ) :
    suspensionHomeomorph S hβ hp (PaperLib.Pisot.Native.translate S.σ S.ℓ t z) =
      Psc.PeriodicPartnerLocalTopology.translate S t (suspensionHomeomorph S hβ hp z) := by
  induction z using Quot.ind with
  | _ p =>
    change Psc.PeriodicPartnerLocalTopology.translate S (p.2+t) (Psc.PeriodicPartnerLocalTopology.ofExact S ((E).symm p.1).1) =
      Psc.PeriodicPartnerLocalTopology.translate S t (Psc.PeriodicPartnerLocalTopology.translate S p.2 (Psc.PeriodicPartnerLocalTopology.ofExact S ((E).symm p.1).1))
    rw [Psc.PeriodicPartnerLocalTopology.translate_translate, add_comm]

end Hull

/-- All-alphabet endpoint at the literal incidence and Perron data. -/
theorem actual_perron_hull_conjugacy (s : Fin n → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ)
    (hβ : 1 < β) (hℓ : Psc.ExternalStationary.PscPerronLength s β ℓ)
    (hp : ∃ e : ℕ, 0 < e ∧ ∀ i j,
      0 < (((Psc.Incidence.inc s).map (Nat.cast : ℕ → ℤ)) ^ e) i j) :
    ∃ E : PaperLib.Pisot.Native.Suspension s ℓ ≃ₜ LocalHull (geometryOfPerron s β ℓ hβ hℓ),
      ∀ (t : ℝ) z, E (PaperLib.Pisot.Native.translate s ℓ t z) =
        Psc.PeriodicPartnerLocalTopology.translate (geometryOfPerron s β ℓ hβ hℓ) t (E z) := by
  let S := geometryOfPerron s β ℓ hβ hℓ
  have hp' : PaperLib.Pisot.Native.IsPrimitive S.σ := by
    change PaperLib.Pisot.Native.IsPrimitive s
    unfold PaperLib.Pisot.Native.IsPrimitive
    rw [Psc.ExternalStationary.column_incidence_agrees]
    exact hp
  obtain ⟨e,_,he⟩ := placed_primitive S hp'
  exact ⟨suspensionHomeomorph S hβ he, suspension_time_equivariant S hβ he⟩

end Psc.ExternalP02

#print axioms Psc.ExternalP02.placed_primitive
#print axioms Psc.ExternalP02.anchoredHomeomorph
#print axioms Psc.ExternalP02.anchored_next
#print axioms Psc.ExternalP02.anchored_roof
#print axioms Psc.ExternalP02.cover_roof_relation
#print axioms Psc.ExternalP02.continuous_suspensionToHull
#print axioms Psc.ExternalP02.suspension_surjective
#print axioms Psc.ExternalP02.exists_halfopen_rep
#print axioms Psc.ExternalP02.suspension_injective
#print axioms Psc.ExternalP02.suspensionHomeomorph
#print axioms Psc.ExternalP02.suspension_time_equivariant
#print axioms Psc.ExternalP02.sum_map_count
#print axioms Psc.ExternalP02.perron_word_length
#print axioms Psc.ExternalP02.geometryOfPerron
#print axioms Psc.ExternalP02.actual_perron_hull_conjugacy
