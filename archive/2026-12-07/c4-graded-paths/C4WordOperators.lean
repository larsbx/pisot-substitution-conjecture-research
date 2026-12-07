/- Bind collared occurrence counts to the *same* edge-chain operator
consumed by PeriodicPartnerGradedLift. -/
import C4CollaredSpectrum
import PscVerif.PeriodicPartnerGradedLift

set_option autoImplicit false
namespace Psc.C4WordOperators
open Polynomial Matrix Module
open Psc.C4CollaredSpectrum Psc.C4TensorSpectrum Psc.PeriodicPartnerGradedLift

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem edgeOp_matrix (f : E→List E) :
    LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E) (edgeOp ℚ f)=
      wordMatrix f := by
  ext i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,edgeOp,Module.Basis.constr_basis]
  change (((f j).map fun a=>Pi.basisFun ℚ E a).sum) i=((f j).count i:ℚ)
  rw [← sum_basis_count (f j) i]
  induction f j with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    rw [ih]
    congr 1
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

theorem edgeOp_charpoly (f : E→List E) :
    (edgeOp ℚ f).charpoly=(wordMatrix f).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℚ E),edgeOp_matrix]

/-- The computed collar matrix supplies the exact polynomial needed by
the graded edge correction, not only a similar abstract matrix. -/
theorem collar_corrector_coprime
    (σ : Fin 3→List (Fin 3)) (hne : ∀ a,σ a≠[])
    (hlen : ∀ a,2≤(σ a).length)
    (A : Set (Triple (Fin 3))) [Fintype A] [DecidableEq A]
    (hclosed : ∀ e∈A,∀ c∈collaredWord σ hne e,c∈A)
    (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1 < |(wordMatrix σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (edgeOp ℚ (restrictedWord (collaredWord σ hne) A hclosed)).charpoly
      (tensorPower (wordMatrix σ) d).charpoly := by
  rw [edgeOp_charpoly]
  exact legal_collar_tensor_coprime σ hne hlen A hclosed hi hn d hd

end Psc.C4WordOperators
