/- Candidate, not elaborated. Compile in pinned PaperLib environment.
   Generic measured transport, followed by actual native carrier bindings.
   Reuses FinalSpectralTransport and the native family L² inverse proof. -/
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.FinalSpectralTransport
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.TargetDynamics
import C4GenericSymbolicLanguage
import PscVerif.PeriodicPartnerLocalTopology

namespace Psc.ExternalStationary.MeasuredTransport
open MeasureTheory Function Set
open PaperLib.Pisot.SpectralTransport
noncomputable section

variable {X Y I K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  (H : X ≃ₜ Y) (T : I → X → X) (S : I → Y → Y)
  (hT : ∀ t, Measurable (T t)) (hS : ∀ t, Measurable (S t))
  (hc : ∀ t x, H (T t x) = S t (H x))

abbrev InvariantProbability {Z : Type*} [MeasurableSpace Z]
    (A : I → Z → Z) (μ : Measure Z) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t, MeasurePreserving (A t) μ μ

def PurePoint {Z : Type*} [MeasurableSpace Z]
    (A : I → Z → Z) (χ : K → I → ℂ) : Prop :=
  ∃ μ : Measure Z, InvariantProbability A μ ∧
    (∀ ν, InvariantProbability A ν → ν = μ) ∧
    Dense (↑(Submodule.span ℂ (eigenfunctions A χ μ)) : Set (Lp ℂ 2 μ))

theorem map_back (μ : Measure X) : (μ.map H).map H.symm = μ := by
  rw [Measure.map_map H.symm.continuous.measurable H.continuous.measurable,
    show H.symm ∘ H = id from funext H.symm_apply_apply, Measure.map_id]

theorem map_forward (ν : Measure Y) : (ν.map H.symm).map H = ν :=
  map_back H.symm ν

include hc in
theorem inverse_semiconj (t : I) (y : Y) :
    H.symm (S t y) = T t (H.symm y) := by
  apply H.injective
  rw [H.apply_symm_apply, hc, H.apply_symm_apply]

include hS hc in
theorem map_invariant (μ : Measure X) (hμ : InvariantProbability T μ) :
    InvariantProbability S (μ.map H) := by
  let := hμ.1
  have hm := H.continuous.measurable
  exact ⟨inferInstance, fun t =>
    (hm.measurePreserving μ).of_semiconj (hμ.2 t) (hc t) (hS t)⟩

include hT hc in
theorem inverse_map_invariant (ν : Measure Y) (hν : InvariantProbability S ν) :
    InvariantProbability T (ν.map H.symm) :=
  map_invariant H.symm S T hT (inverse_semiconj H T S hc) ν hν

include H hT hS hc in
theorem unique_map (μ : Measure X) (hμ : InvariantProbability T μ)
    (hu : ∀ μ', InvariantProbability T μ' → μ' = μ) :
    ∃! ν, InvariantProbability S ν := by
  refine ⟨μ.map H, map_invariant H T S hS hc μ hμ, ?_⟩
  intro ν hν
  have h := hu _ (inverse_map_invariant H T S hT hc ν hν)
  rw [← h, map_forward H ν]

variable (μ : Measure X)

theorem forward_preserving : MeasurePreserving H μ (μ.map H) :=
  H.continuous.measurable.measurePreserving μ

theorem inverse_preserving : MeasurePreserving H.symm (μ.map H) μ :=
  ⟨H.symm.continuous.measurable, map_back H μ⟩

/-- Generalization of C4FamilyMeasuredSpectrum.compL2_surjective_of_ae_leftInverse,
    using the identical representative-level argument across different spaces. -/
theorem pull_surjective_of_ae_inverse {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {m : Measure A} {n : Measure B}
    {f : A → B} {g : B → A} (hf : MeasurePreserving f m n)
    (hg : MeasurePreserving g n m) (h : (g ∘ f) =ᵐ[m] id) :
    Surjective (pull hf) := by
  intro u
  let v := Lp.compMeasurePreserving g hg u
  refine ⟨v, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving v hf,
    hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hg), h] with x hx hy hgf
  exact hx.trans (hy.trans (congrArg (fun a : A => u a) hgf))

def l2Equiv : Lp ℂ 2 (μ.map H) ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (pull (forward_preserving H μ))
    (pull_surjective_of_ae_inverse (forward_preserving H μ) (inverse_preserving H μ)
      (Filter.Eventually.of_forall H.symm_apply_apply))

theorem l2Equiv_ae (f : Lp ℂ 2 (μ.map H)) :
    (l2Equiv H μ f : X → ℂ) =ᵐ[μ] (fun x => f (H x)) :=
  Lp.coeFn_compMeasurePreserving f (forward_preserving H μ)

theorem l2Equiv_intertwines (hμ : InvariantProbability T μ) (t : I)
    (f : Lp ℂ 2 (μ.map H)) :
    l2Equiv H μ (pull ((map_invariant H T S hS hc μ hμ).2 t) f) =
      pull (hμ.2 t) (l2Equiv H μ f) :=
  pull_intertwines (forward_preserving H μ) (hμ.2 t)
    ((map_invariant H T S hS hc μ hμ).2 t)
    (Filter.Eventually.of_forall (hc t)) f

/-- Eigen-equations correspond in both directions, with exactly the same scalar. -/
theorem eigenEquation_iff (hμ : InvariantProbability T μ) (t : I)
    (f : Lp ℂ 2 (μ.map H)) (z : ℂ) :
    pull ((map_invariant H T S hS hc μ hμ).2 t) f = z • f ↔
      pull (hμ.2 t) (l2Equiv H μ f) = z • l2Equiv H μ f := by
  constructor
  · intro hf
    rw [← l2Equiv_intertwines H T S hS hc μ hμ t f, hf, map_smul]
  · intro hf
    apply (l2Equiv H μ).injective
    rw [l2Equiv_intertwines H T S hS hc μ hμ t f, hf, map_smul]

include hS hc in
/-- The exact same character family is retained; no sign or time change. -/
theorem dense_map (χ : K → I → ℂ) (hμ : InvariantProbability T μ)
    (hd : Dense (↑(Submodule.span ℂ (eigenfunctions T χ μ)) : Set (Lp ℂ 2 μ))) :
    Dense (↑(Submodule.span ℂ (eigenfunctions S χ (μ.map H))) : Set (Lp ℂ 2 (μ.map H))) := by
  apply dense_eigenfunctions_pullback χ (inverse_preserving H μ)
    (map_invariant H T S hS hc μ hμ).2 hμ.2
    (fun t => Filter.Eventually.of_forall (inverse_semiconj H T S hc t))
    (pull_surjective_of_ae_inverse (inverse_preserving H μ) (forward_preserving H μ)
      (Filter.Eventually.of_forall H.apply_symm_apply)) hd

include H hT hS hc in
theorem purePoint_map (χ : K → I → ℂ) (hp : PurePoint T χ) : PurePoint S χ := by
  obtain ⟨μ, hμ, hu, hd⟩ := hp
  refine ⟨μ.map H, map_invariant H T S hS hc μ hμ, ?_, dense_map H T S hS hc μ χ hμ hd⟩
  intro ν hν
  have he := hu _ (inverse_map_invariant H T S hT hc ν hν)
  rw [← he, map_forward H ν]

end
end Psc.ExternalStationary.MeasuredTransport

namespace Psc.ExternalStationary.NativeSpectral
open MeasureTheory Set Function
open PaperLib.Pisot.Native
open PaperLib.Pisot.SpectralTransport
open Psc.ExternalStationary.MeasuredTransport
open Psc.PeriodicPartnerHull (LengthSubst)
open Psc.PeriodicPartnerLocalTopology (LocalHull)
noncomputable section
variable {n : ℕ} [AlphabetSize n]

/-- Actual ordinary-hull action, with the same physical frequency convention. -/
def NativeHullPurePoint (G : LengthSubst (Fin n))
    [MeasurableSpace (LocalHull G)] : Prop :=
  PurePoint (Psc.PeriodicPartnerLocalTopology.translate G) phase

/-- Conditional only on the actual P0.2 physical conjugacy, not a unit roof.
    H must subsequently be instantiated by the elaborated geometric bridge. -/
theorem native_hull_purePoint (s : Substitution) (ℓ : Letter → ℝ)
    (G : LengthSubst (Fin n)) [MeasurableSpace (LocalHull G)] [BorelSpace (LocalHull G)]
    (H : Suspension s ℓ ≃ₜ LocalHull G)
    (hc : ∀ t x, H (translate s ℓ t x) = Psc.PeriodicPartnerLocalTopology.translate G t (H x))
    (hp : TilingPurePoint s ℓ) : NativeHullPurePoint G := by
  have hp' : PurePoint (translate s ℓ) phase := by
    simpa only [PurePoint, InvariantProbability, eigenfunctions, phase, TilingPurePoint,
      FlowInvariantProbability, FlowEigenfunctions] using hp
  exact purePoint_map H (translate s ℓ) (Psc.PeriodicPartnerLocalTopology.translate G)
    (measurable_translate s ℓ)
    (fun t => ((Psc.PeriodicPartnerLocalTopology.translateHomeomorph G t).continuous).measurable)
    hc phase hp'

/-- The shift uses unit-modulus eigenvalues, not arbitrary complex scalars. -/
def unitCharacter (z : {z : ℂ // ‖z‖ = 1}) (_ : Unit) : ℂ := z.val

variable [Nonempty (Fin n)]

def NativeShiftPurePoint (G : LengthSubst (Fin n))
    [MeasurableSpace (Psc.GenericSymbolicLanguage.SymbolicHull G)] : Prop :=
  PurePoint (fun _ : Unit => Psc.GenericSymbolicLanguage.shift (S := G)) unitCharacter

theorem native_shift_purePoint (s : Substitution) (G : LengthSubst (Fin n))
    [MeasurableSpace (Psc.GenericSymbolicLanguage.SymbolicHull G)]
    [BorelSpace (Psc.GenericSymbolicLanguage.SymbolicHull G)]
    (H : Subshift s ≃ₜ Psc.GenericSymbolicLanguage.SymbolicHull G)
    (hc : ∀ x, H (shift s x) = Psc.GenericSymbolicLanguage.shift (H x))
    (hp : SymbolicPurePoint s) : NativeShiftPurePoint G := by
  obtain ⟨μ, hμ, hu, hd⟩ := hp
  have hInv (m : Measure (Subshift s)) :
      InvariantProbability (fun _ : Unit => shift s) m ↔ ShiftInvariantProbability s m := by
    constructor
    · exact fun h => ⟨h.1, h.2 ()⟩
    · exact fun h => ⟨h.1, fun _ => h.2⟩
  have hEig : eigenfunctions (fun _ : Unit => shift s) unitCharacter μ = ShiftEigenfunctions s μ := by
    ext f
    constructor
    · rintro ⟨hf, z, hz⟩
      exact ⟨hf, z.val, z.property, hz ()⟩
    · rintro ⟨hf, z, hz, he⟩
      exact ⟨hf, ⟨z, hz⟩, fun _ => he⟩
  have hp' : PurePoint (fun _ : Unit => shift s) unitCharacter :=
    ⟨μ, (hInv μ).2 hμ, fun m hm => hu m ((hInv m).1 hm), by rw [hEig]; exact hd⟩
  exact purePoint_map H (fun _ : Unit => shift s)
    (fun _ : Unit => Psc.GenericSymbolicLanguage.shift (S := G))
    (fun _ => measurable_shiftBy s 1)
    (fun _ => Psc.GenericSymbolicLanguage.continuous_shift.measurable)
    (fun _ => hc) unitCharacter hp'

end
end Psc.ExternalStationary.NativeSpectral

#print axioms Psc.ExternalStationary.MeasuredTransport.map_back
#print axioms Psc.ExternalStationary.MeasuredTransport.map_forward
#print axioms Psc.ExternalStationary.MeasuredTransport.inverse_semiconj
#print axioms Psc.ExternalStationary.MeasuredTransport.map_invariant
#print axioms Psc.ExternalStationary.MeasuredTransport.inverse_map_invariant
#print axioms Psc.ExternalStationary.MeasuredTransport.unique_map
#print axioms Psc.ExternalStationary.MeasuredTransport.forward_preserving
#print axioms Psc.ExternalStationary.MeasuredTransport.inverse_preserving
#print axioms Psc.ExternalStationary.MeasuredTransport.pull_surjective_of_ae_inverse
#print axioms Psc.ExternalStationary.MeasuredTransport.l2Equiv
#print axioms Psc.ExternalStationary.MeasuredTransport.l2Equiv_ae
#print axioms Psc.ExternalStationary.MeasuredTransport.l2Equiv_intertwines
#print axioms Psc.ExternalStationary.MeasuredTransport.eigenEquation_iff
#print axioms Psc.ExternalStationary.MeasuredTransport.dense_map
#print axioms Psc.ExternalStationary.MeasuredTransport.purePoint_map
#print axioms Psc.ExternalStationary.NativeSpectral.native_hull_purePoint
#print axioms Psc.ExternalStationary.NativeSpectral.native_shift_purePoint
