import C4ChainFibreBinding

namespace Psc.C4StackInverseLimit
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.C4StackRelation Psc.C4CollarChainBound Psc.C4CollarChainQuotient
open Psc.C4ChainFibreBinding Psc.H4CollarHull Psc.BDInverseLimit
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

def chainProject (ε : ℝ) (T : LocalHull S) : ChainCollar P hR ε :=
  Quotient.mk (chainSetoid P hR ε) (project S ε T)

theorem chainProject_continuous (ε : ℝ) : Continuous (chainProject P hR ε) :=
  continuous_quotient_mk'.comp (project_continuous S ε)

theorem chainProject_surjective (ε : ℝ) : Surjective (chainProject P hR ε) :=
  fun z => by
    obtain ⟨q,rfl⟩ := Quotient.exists_rep z
    obtain ⟨T,rfl⟩ := project_surjective S ε q
    exact ⟨T,rfl⟩

theorem chainProject_bond (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) (T : LocalHull S) :
    chainBond P hR hβ hε (chainProject P hR ε T) =
    chainProject P hR ε (PeriodicPartnerLocalTopology.inflate S T) := rfl

noncomputable def rawHistory (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) :
    LocalHull S → InverseLimit (chainBond P hR hβ hε) :=
  coordinates (chainBond P hR hβ hε) (inflateHomeomorph S hR).toEquiv
    (chainProject P hR ε) (chainProject_bond P hR hβ hε)

theorem rawHistory_stage (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) (T : LocalHull S) (n : ℕ) :
    (rawHistory P hR hβ hε T).val n = chainProject P hR ε ⟨level hR n T.toHull⟩ := by
  have hiter (n : ℕ) : ((inflateHomeomorph S hR).symm : LocalHull S → LocalHull S)^[n] T =
      ⟨level hR n T.toHull⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',ih]
      apply (inflateHomeomorph S hR).injective
      rw [Homeomorph.apply_symm_apply]
      exact (LocalHull.ext (inflateH_level_succ hR n T.toHull)).symm
  change chainProject P hR ε (((inflateHomeomorph S hR).symm : LocalHull S → LocalHull S)^[n] T)=_
  rw [hiter]

theorem rawHistory_eq_iff (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) (A B : LocalHull S) :
    rawHistory P hR hβ hε.le A=rawHistory P hR hβ hε.le B ↔ StackRel P hR A B := by
  rw [stack_iff_all_chains P hR hβ hε hno]
  constructor
  · intro h n
    have he := congrArg (fun z => z.val n) h
    rw [rawHistory_stage,rawHistory_stage] at he
    exact Quotient.exact he
  · intro h
    apply Subtype.ext
    funext n
    rw [rawHistory_stage,rawHistory_stage]
    exact Quotient.sound (h n)

theorem rawHistory_continuous (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) :
    Continuous (rawHistory P hR hβ hε) :=
  coordinates_continuous _ _ _ _ (chainProject_continuous P hR ε)

theorem rawHistory_surjective (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) :
    Surjective (rawHistory P hR hβ hε.le) := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let : T2Space (ChainCollar P hR ε) := chainCollarHausdorff P hR hβ hε hno
  exact coordinates_surjective _ _ _ _ (chainProject_continuous P hR ε)
    (chainProject_surjective P hR ε)

noncomputable def stackHistory (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) :
    StackHull P hR → InverseLimit (chainBond P hR hβ hε.le) :=
  Quotient.lift (rawHistory P hR hβ hε.le) (fun A B h => (rawHistory_eq_iff P hR hβ hε hno A B).mpr h)

theorem stackHistory_bijective (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) :
    Bijective (stackHistory P hR hβ hε hno) := by
  constructor
  · intro a b h
    obtain ⟨A,rfl⟩ := Quotient.exists_rep a
    obtain ⟨B,rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((rawHistory_eq_iff P hR hβ hε hno A B).mp h)
  · intro z
    obtain ⟨A,hA⟩ := rawHistory_surjective P hR hβ hε hno z
    exact ⟨Quotient.mk (stackSetoid P hR) A,hA⟩

/-- Under the explicit no-small-dense-shift hypothesis the actual
global quotient is a stationary inverse limit of local chain quotients,
not of the unrelated global-overlay alphabet. -/
noncomputable def stackHistoryHomeomorph (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) :
    StackHull P hR ≃ₜ InverseLimit (chainBond P hR hβ hε.le) := by
  let : CompactSpace (StackHull P hR) := stackCompact P hR
  let : T2Space (ChainCollar P hR ε) := chainCollarHausdorff P hR hβ hε hno
  have hc : Continuous (stackHistory P hR hβ hε hno) :=
    (isQuotientMap_quotient_mk' (s:=stackSetoid P hR)).continuous_iff.mpr
      (rawHistory_continuous P hR hβ hε.le)
  exact hc.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ (stackHistory_bijective P hR hβ hε hno))

theorem stackHistory_equivariant (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) (x : StackHull P hR) :
    stackHistoryHomeomorph P hR hβ hε hno (stackInflate P hR x)=
      shift (chainBond P hR hβ hε.le) (stackHistoryHomeomorph P hR hβ hε hno x) := by
  obtain ⟨T,rfl⟩ := Quotient.exists_rep x
  exact coordinates_equivariant _ (inflateHomeomorph S hR).toEquiv _
    (chainProject_bond P hR hβ hε.le) T

end Psc.C4StackInverseLimit
