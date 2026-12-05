/- H4 candidate: rational degree-one Čech continuity, with the single-stage
   cover cofinality and onto-nerve comparison proved, not assumed. -/
import H4CechDegreeOne
import H4GraphRealization

set_option autoImplicit false

namespace Psc.H4Cech
open Function Set Topology Module Psc.BDInverseLimit
open Cover

universe u v

/- The construction needs only the additive-monoid structure of module
colimits. This avoids imposing a different `AddCommGroup` instance on them. -/
section Stationary
variable {M : Type*} [AddCommMonoid M] [Module ℚ M]

def stationaryStep (A : M →ₗ[ℚ] M) (i j : ℕ) (_ : i ≤ j) : M →ₗ[ℚ] M := A ^ (j-i)

instance (A : M →ₗ[ℚ] M) : DirectedSystem (fun _ : ℕ => M) (fun i j h => stationaryStep A i j h) where
  map_self i x := by simp [stationaryStep]
  map_map {k j i} hij hjk x := by
    simp only [stationaryStep, ← Module.End.mul_apply, ← pow_add]
    congr 2
    omega

abbrev StationaryLim (A : M →ₗ[ℚ] M) := Module.DirectLimit (fun _ : ℕ => M) (stationaryStep A)
end Stationary

variable {X : Type u} {K : Type v} [TopologicalSpace X] [TopologicalSpace K]
variable [CompactSpace X] [T2Space K]
variable (F : K → K) (e : X ≃ₜ X) (p : X → K)
variable (h : ∀ x, F (p x) = p (e x)) (hp : Continuous p) (hs : Surjective p)
variable (hF : Continuous F)
variable (hsep : ∀ x y, (∀ n, stage e p n x = stage e p n y) → x = y)

include h hs hF hsep in
/-- A finite cover at a common sufficiently late stage, including an explicit
refinement of the given hull cover. Empty members cause no problem. -/
theorem stage_refinement (U : Cover X) (L : ℕ) :
    ∃ (N : ℕ) (hN : L ≤ N) (W : Cover K),
      Nonempty (Over U (W.preimage (stage e p N) (stage_continuous e p hp N)) id) := by
  classical
  obtain ⟨N,J,V,hN,hopen,hcover,hsub⟩ := finite_stage_cover F e p h hp hs hF hsep
    L U.sets U.isOpen U.covers
  let j := (Fintype.equivFin ↥J).symm
  let W : Cover K :=
    { n := Fintype.card ↥J
      sets := fun i => V (j i).1
      isOpen := fun i => hopen _ (j i).2
      covers := fun z => by
        obtain ⟨x,hx,hxz⟩ := hcover z
        exact ⟨j.symm ⟨x,hx⟩,by simpa only [Equiv.apply_symm_apply] using hxz⟩ }
  choose r hr using fun i : Fin W.n => hsub (j i).1 (j i).2
  exact ⟨N,hN,W,⟨⟨r,fun i x hx => hr i hx⟩⟩⟩

noncomputable def stagePull (n : ℕ) : CechH1 K →ₗ[ℚ] CechH1 X :=
  pullCech (stage e p n) (stage_continuous e p hp n)

noncomputable abbrev BondPull := pullCech F hF

include h in
theorem stagePull_compat {i j : ℕ} (hij : i ≤ j) :
    (stagePull e p hp j).comp (stationaryStep (BondPull F hF) i j hij) =
      stagePull e p hp i := by
  rw [stationaryStep,← pullCech_iter]
  unfold stagePull
  rw [pullCech_comp]
  have he : F^[j-i] ∘ stage e p j = stage e p i :=
    funext fun x => stage_compare F e p h x hij
  exact pullCech_congr _ _ he

noncomputable def stationaryToHull : StationaryLim (BondPull F hF) →ₗ[ℚ] CechH1 X :=
  Module.DirectLimit.lift ℚ ℕ (fun _ => CechH1 K) (stationaryStep (BondPull F hF))
    (stagePull e p hp) (fun _ _ hij x => LinearMap.congr_fun (stagePull_compat F e p h hp hF hij) x)

noncomputable def includeStage (n : ℕ) : CechH1 K →ₗ[ℚ] StationaryLim (BondPull F hF) :=
  Module.DirectLimit.of ℚ ℕ (fun _ => CechH1 K) (stationaryStep (BondPull F hF)) n

@[simp] theorem stationaryToHull_include (n : ℕ) (x : CechH1 K) :
    stationaryToHull F e p h hp hF (includeStage F hF n x) = stagePull e p hp n x :=
  Module.DirectLimit.lift_of _ _ _

include hs hsep in
theorem stationaryToHull_surjective : Surjective (stationaryToHull F e p h hp hF) := by
  intro z
  obtain ⟨U,x,rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨N,_,W,⟨r⟩⟩ := stage_refinement F e p h hp hs hF hsep U 0
  let pN := stage e p N
  let hpN := stage_continuous e p hp N
  let eqv := preimageEquiv W pN hpN (stage_surjective e p hs N)
  refine ⟨includeStage F hF N (includeCover W (eqv.symm (pullH1 r x))),?_⟩
  rw [stationaryToHull_include]
  change pullCech pN hpN (includeCover W (eqv.symm (pullH1 r x))) = includeCover U x
  rw [pullCech_include]
  change includeCover (W.preimage pN hpN) (eqv (eqv.symm (pullH1 r x))) = _
  rw [eqv.apply_symm_apply,include_refine]

include hs hsep in
theorem stationaryToHull_injective : Injective (stationaryToHull F e p h hp hF) := by
  intro z z' hz
  obtain ⟨n,y,y',rfl,rfl⟩ := Module.DirectLimit.exists_of₂ z z'
  obtain ⟨U,x,x',rfl,rfl⟩ := Module.DirectLimit.exists_of₂ y y'
  change stationaryToHull F e p h hp hF (includeStage F hF n (includeCover U x)) =
    stationaryToHull F e p h hp hF (includeStage F hF n (includeCover U x')) at hz
  rw [stationaryToHull_include,stationaryToHull_include] at hz
  let pn := stage e p n
  let hpn := stage_continuous e p hp n
  let Un := U.preimage pn hpn
  let rₙ := U.preimageOver pn hpn
  change pullCech pn hpn (includeCover U x) = pullCech pn hpn (includeCover U x') at hz
  rw [pullCech_include,pullCech_include] at hz
  have hz' : includeCover Un (pullH1 rₙ x) = includeCover Un (pullH1 rₙ x') := hz
  obtain ⟨V,hUV,heq⟩ := Module.DirectLimit.exists_eq_of_of_eq hz'
  let r₀ : Over Un V id := hUV.some
  have hz₀ : pullH1 r₀ (pullH1 rₙ x) = pullH1 r₀ (pullH1 rₙ x') := heq
  obtain ⟨N,hn,W,⟨r₁⟩⟩ := stage_refinement F e p h hp hs hF hsep V n
  let pN := stage e p N
  let hpN := stage_continuous e p hp N
  let WN := W.preimage pN hpN
  let r : Over Un WN id := r₀.comp r₁
  have hz₁ : pullH1 r (pullH1 rₙ x) = pullH1 r (pullH1 rₙ x') := by
    change pullH1 (r₀.comp r₁) (pullH1 rₙ x) = pullH1 (r₀.comp r₁) (pullH1 rₙ x')
    rw [← pullH1_comp,LinearMap.comp_apply,LinearMap.comp_apply,hz₀]
  -- Reflect the composite refinement through the onto projection at stage N.
  let R : Over U W (F^[N-n]) :=
    ⟨r.index,fun i k hk => by
      obtain ⟨t,rfl⟩ := stage_surjective e p hs N k
      rw [stage_compare F e p h t hn]
      exact r.maps i t hk⟩
  have hm : (pullH1 (W.preimageOver pN hpN)).comp (pullH1 R) =
      (pullH1 r).comp (pullH1 rₙ) := by
    rw [pullH1_comp,pullH1_comp]
    exact pullH1_sameIndex _ _ rfl
  have hz₂ : pullH1 (W.preimageOver pN hpN) (pullH1 R x) =
      pullH1 (W.preimageOver pN hpN) (pullH1 R x') := by
    change ((pullH1 (W.preimageOver pN hpN)).comp (pullH1 R)) x =
      ((pullH1 (W.preimageOver pN hpN)).comp (pullH1 R)) x'
    rw [hm]
    exact hz₁
  have hz₃ : pullH1 R x = pullH1 R x' :=
    (preimageEquiv W pN hpN (stage_surjective e p hs N)).injective hz₂
  have hz₄ : ((BondPull F hF) ^ (N-n)) (includeCover U x) =
      ((BondPull F hF) ^ (N-n)) (includeCover U x') := by
    rw [← pullCech_iter,pullCech_refined (hF.iterate _) R,pullCech_refined (hF.iterate _) R,hz₃]
  change includeStage F hF n (includeCover U x) = includeStage F hF n (includeCover U x')
  unfold includeStage
  calc
    _ = Module.DirectLimit.of ℚ ℕ (fun _ => CechH1 K) (stationaryStep (BondPull F hF)) N
      (((BondPull F hF) ^ (N-n)) (includeCover U x)) := (Module.DirectLimit.of_f (hij := hn)).symm
    _ = Module.DirectLimit.of ℚ ℕ (fun _ => CechH1 K) (stationaryStep (BondPull F hF)) N
      (((BondPull F hF) ^ (N-n)) (includeCover U x')) := by rw [hz₄]
    _ = _ := Module.DirectLimit.of_f (hij := hn)

/-- Degree-one Čech continuity at a compact stationary presentation. This is
an actual direct-limit comparison, not merely a dimension equality. -/
noncomputable def cechContinuity : StationaryLim (BondPull F hF) ≃ₗ[ℚ] CechH1 X :=
  LinearEquiv.ofBijective (stationaryToHull F e p h hp hF)
    ⟨stationaryToHull_injective F e p h hp hs hF hsep,
      stationaryToHull_surjective F e p h hp hs hF hsep⟩

end Psc.H4Cech
