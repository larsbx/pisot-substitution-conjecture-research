import C4AntiPhase
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Psc.C4ActualEigenphases
open Function Set Matrix Polynomial Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationContinuity
open Psc.C4EigenphaseSaturation
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- The coordinate character of the actual quotient torus. -/
noncomputable def coordinate (i : Fin 3) : Torus (Fin 3) →+ AddCircle (1:ℝ) :=
  QuotientAddGroup.lift (lattice (Fin 3))
    {toFun := fun v => (v i : AddCircle (1:ℝ)),map_zero' := rfl,map_add' := fun _ _ => rfl}
    (by
      intro v hv
      obtain ⟨n,hn⟩ := hv i
      change (v i : AddCircle (1:ℝ)) = 0
      exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simpa using hn⟩)

theorem continuous_coordinate (i : Fin 3) : Continuous (coordinate i) := by
  apply (QuotientAddGroup.isQuotientMap_mk (lattice (Fin 3))).continuous_iff.mpr
  exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

/-- The three zero-history coordinate phases on the ordinary hull. -/
noncomputable def eigenphases (hβ : 1 < S.β) (i : Fin 3) :
    C(LocalHull S,AddCircle (1:ℝ)) :=
  ⟨fun T => coordinate i ((realizeLocal P hR T).1 0),
    (continuous_coordinate i).comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp (continuous_realizeLocal P hR hβ)))⟩

theorem eigenphases_flow (hβ : 1 < S.β) (i : Fin 3) :
    Eigenphase (PeriodicPartnerLocalTopology.translate S) (eigenphases P hR hβ i) (P.u i) := by
  intro t T
  change coordinate i ((realizeLocal P hR (PeriodicPartnerLocalTopology.translate S t T)).1 0) =
    coordinate i ((realizeLocal P hR T).1 0) + ((P.u i*t:ℝ):AddCircle (1:ℝ))
  rw [realizeLocal_translate P hR hβ]
  change coordinate i ((realizeLocal P hR T).1 0 +
    (((t/S.β^0) • P.u : Fin 3 → ℝ) : Torus (Fin 3))) = _
  rw [map_add]
  congr 1
  change (((t/S.β^0)*P.u i:ℝ):AddCircle (1:ℝ)) = _
  rw [pow_zero,div_one,mul_comm]

/-- The rational incidence matrix, with the same convention as mat. -/
def incidenceQ (S : LengthSubst (Fin 3)) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun b a => ((S.σ a).count b : ℚ)

theorem incidenceQ_map : (incidenceQ S).map (algebraMap ℚ ℝ) = mat S := by
  ext i j
  simp [incidenceQ,mat]

include P in
theorem expanding_root : (incidenceQ S).charpoly.eval₂ (algebraMap ℚ ℝ) S.β = 0 := by
  rw [← Polynomial.eval_map,← Matrix.charpoly_map,incidenceQ_map,Matrix.eval_charpoly]
  by_contra hn
  have hzero : (Matrix.scalar (Fin 3) S.β-mat S) *ᵥ P.u=0 := by
    rw [Matrix.sub_mulVec,P.u_eigen]
    have hs : Matrix.scalar (Fin 3) S.β *ᵥ P.u = S.β • P.u := by
      funext a
      simp [Matrix.mulVec,dotProduct,Matrix.scalar,Matrix.diagonal]
    rw [hs,sub_self]
  have hu := Matrix.eq_zero_of_mulVec_eq_zero hn hzero
  have h := P.dot_u
  rw [hu,dotProduct_zero] at h
  exact zero_ne_one h

/-- An irreducible cubic root has independent first three powers over Q.
This uses only coprimality and evaluation, not an assumed algebraic basis. -/
theorem independent_powers {p : ℚ[X]} {β : ℝ} (hi : Irreducible p)
    (hd : p.natDegree=3) (hr : p.eval₂ (algebraMap ℚ ℝ) β=0) :
    LinearIndependent ℚ (fun i : Fin 3 => β^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq i
  let f : ℚ[X] := ∑ j : Fin 3, Polynomial.monomial j.val (q j)
  have hdeg : f.natDegree ≤ 2 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have hf : f.eval₂ (algebraMap ℚ ℝ) β = 0 := by
    dsimp [f]
    rw [Polynomial.eval₂_finsetSum]
    simpa [Polynomial.eval₂_monomial,Rat.smul_def] using hq
  have hz : f=0 := by
    by_contra hne
    have hnd : ¬ p ∣ f := by
      intro hdiv
      have hh := Polynomial.natDegree_le_of_dvd hdiv hne
      omega
    obtain ⟨a,b,he⟩ := hi.coprime_iff_not_dvd.mpr hnd
    have he' := congrArg (Polynomial.eval₂ (algebraMap ℚ ℝ) β) he
    simp [Polynomial.eval₂_mul,hr,hf] at he'
  have hcoeff : f.coeff i.val = q i := by
    dsimp [f]
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Polynomial.coeff_monomial,show j.val ≠ i.val from fun h => hji (Fin.ext h)]
    · simp
  rw [hz,Polynomial.coeff_zero] at hcoeff
  exact hcoeff.symm

/-- Irreducible incidence forces the actual normalized right eigenvector's
three entries to be independent frequencies. Its rational span is closed
under multiplication by β and contains three independent powers times a
nonzero entry. -/
theorem independent_frequencies (hi : Irreducible (incidenceQ S).charpoly) :
    LinearIndependent ℚ P.u := by
  let W := Submodule.span ℚ (range P.u)
  have hm (i : Fin 3) : P.u i ∈ W := Submodule.subset_span (mem_range_self i)
  have hβW (i : Fin 3) : S.β*P.u i ∈ W := by
    have he := congrFun P.u_eigen i
    change (∑ j : Fin 3, mat S i j * P.u j)=S.β*P.u i at he
    rw [← he]
    apply W.sum_mem
    intro j hj
    change (((S.σ j).count i : ℝ)*P.u j) ∈ W
    have h := W.smul_mem ((S.σ j).count i : ℚ) (hm j)
    simpa [Rat.smul_def] using h
  have hstable : ∀ x ∈ W, S.β*x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hβW i
    | zero => simp
    | add x y hx hy hx' hy' => simpa [mul_add] using W.add_mem hx' hy'
    | smul a x hx hx' =>
      have h := W.smul_mem a hx'
      simpa [Rat.smul_def,mul_left_comm] using h
  obtain ⟨i,hiu⟩ : ∃ i, P.u i ≠ 0 := by
    by_contra! hn
    have hzero : P.u = 0 := funext hn
    have h := P.dot_u
    rw [hzero,dotProduct_zero] at h
    exact zero_ne_one h
  have hp : LinearIndependent ℚ (fun n : Fin 3 => S.β^n.val) :=
    independent_powers hi (by simp [Matrix.charpoly_natDegree_eq_dim]) (expanding_root P)
  have hscaled : LinearIndependent ℚ (fun n : Fin 3 => S.β^n.val*P.u i) := by
    rw [Fintype.linearIndependent_iff] at hp ⊢
    intro q hq j
    have hq' : (∑ n : Fin 3, q n • S.β^n.val)*P.u i=0 := by
      rw [Finset.sum_mul]
      simpa [Rat.smul_def,mul_assoc] using hq
    exact hp q ((mul_eq_zero.mp hq').resolve_right hiu) j
  have hmem (n : ℕ) : S.β^n*P.u i ∈ W := by
    induction n with
    | zero => simpa using hm i
    | succ n ih => rw [pow_succ',mul_assoc]; exact hstable _ ih
  let g : Fin 3 → W := fun n => ⟨S.β^n.val*P.u i,hmem n.val⟩
  have hgi : LinearIndependent ℚ g :=
    LinearIndependent.of_comp W.subtype hscaled
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (finite_range _)
  have hlow := hgi.fintype_card_le_finrank
  have hhigh : Module.finrank ℚ W ≤ Fintype.card (Fin 3) :=
    finrank_range_le_card P.u
  exact linearIndependent_iff_card_eq_finrank_span.mpr (le_antisymm hlow hhigh)

end Psc.C4ActualEigenphases
