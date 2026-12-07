/- The actual linear substitution endomorphism of ordered words.
Its action on each successive top degree is the full ordered tensor. -/
import C4TruncatedTop
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Psc.C4TensorAction
open Function MonoidAlgebra Matrix
open Psc.C4TruncatedTop Psc.C4TensorSpectrum Psc.PeriodicPartnerGradedLift

noncomputable def generator (M : Matrix (Fin 3) (Fin 3) ℚ) (a : Fin 3) : PolyWord :=
  ∑ b, M b a • MonoidAlgebra.single (FreeMonoid.of b) 1

noncomputable def subst (M : Matrix (Fin 3) (Fin 3) ℚ) : PolyWord→ₐ[ℚ]PolyWord :=
  MonoidAlgebra.lift ℚ PolyWord (FreeMonoid (Fin 3)) (FreeMonoid.lift (generator M))

theorem subst_generator (M : Matrix (Fin 3) (Fin 3) ℚ) (a : Fin 3) :
    subst M (MonoidAlgebra.single (FreeMonoid.of a) 1)=generator M a := by
  simp [subst,FreeMonoid.lift_eval_of]

/-- Substitution of one ordered word has the exact full tensor
column as its coefficients, with no commutation of letters. -/
theorem subst_word (M : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ) (j : TensorIndex n) :
    subst M (MonoidAlgebra.single (FreeMonoid.ofList (indexWord n j)) 1) =
      ∑ i : TensorIndex n,tensorPower M n i j • MonoidAlgebra.single (FreeMonoid.ofList (indexWord n i)) 1 := by
  classical
  induction n with
  | zero =>
    letI : Unique (TensorIndex 0) := inferInstanceAs (Unique Unit)
    have hj : j=(default : TensorIndex 0) := Unique.eq_default j
    subst j
    change subst M (1:PolyWord)=_
    rw [map_one]
    simp [indexWord,tensorPower,Matrix.one_apply,MonoidAlgebra.one_def]
  | succ n ih =>
    change subst M (MonoidAlgebra.single (FreeMonoid.ofList (j.1::indexWord n j.2)) 1)=_
    rw [FreeMonoid.ofList_cons,← one_mul (1:ℚ),← single_mul_single,map_mul,
      subst_generator,ih]
    unfold generator
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,smul_mul_smul_comm,single_mul_single,one_mul,
      ← FreeMonoid.ofList_cons]
    change (∑ a : Fin 3,∑ i : TensorIndex n,
      (M a j.1*tensorPower M n i j.2) • MonoidAlgebra.single
        (FreeMonoid.ofList (a::indexWord n i)) 1)=_
    let F : Fin 3→TensorIndex n→PolyWord := fun a i=>
      (M a j.1*tensorPower M n i j.2) • MonoidAlgebra.single
        (FreeMonoid.ofList (a::indexWord n i)) 1
    change (∑ a,∑ i,F a i)=∑ p : Fin 3 × TensorIndex n,F p.1 p.2
    exact (Fintype.sum_prod_type' F).symm

theorem subst_embed (M : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ) (c : TensorIndex n→ℚ) :
    subst M (embed n c)=embed n ((tensorPower M n)*ᵥc) := by
  classical
  change subst M (∑ j,c j • MonoidAlgebra.single (FreeMonoid.ofList (indexWord n j)) 1)=
    ∑ i,((tensorPower M n)*ᵥc) i • MonoidAlgebra.single (FreeMonoid.ofList (indexWord n i)) 1
  simp only [map_sum,map_smul,subst_word,Finset.smul_sum,smul_smul,
    Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (c j)]

theorem above_smul {n : ℕ} {p : PolyWord} (hp : Above n p) (a : ℚ) :
    Above n (a • p) := by
  intro w hw
  simp [coeff_smul_apply,hp w hw]

/-- The augmentation filtration is preserved by the actual substitution. -/
theorem subst_above (M : Matrix (Fin 3) (Fin 3) ℚ) {n : ℕ} {p : PolyWord}
    (hp : Above n p) : Above n (subst M p) := by
  classical
  rw [subst,MonoidAlgebra.lift_apply]
  unfold Finsupp.sum
  have hterm (w : FreeMonoid (Fin 3)) (hw : w∈p.coeff.support) :
      Above n (p.coeff w • FreeMonoid.lift (generator M) w) := by
    have hlen : n≤w.toList.length := by
      by_contra! h
      exact (Finsupp.mem_support_iff.mp hw) (hp w h)
    obtain ⟨j,hj⟩ := indexWord_surj_length w.toList rfl
    have hw' : w=FreeMonoid.ofList (indexWord w.toList.length j) := by
      rw [hj,FreeMonoid.ofList_toList]
    have he : FreeMonoid.lift (generator M) w=subst M (MonoidAlgebra.single w 1) := by
      simp [subst]
    rw [he]
    apply above_smul
    rw [hw',subst_word]
    change Above n (embed w.toList.length
      (fun i=>tensorPower M w.toList.length i j))
    exact (embed_above _ _).mono hlen
  intro w hw
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi=>hterm i hi w hw

noncomputable def truncSubst (M : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ) :
    C4TruncatedTop.Trunc n→+*C4TruncatedTop.Trunc n :=
  Ideal.Quotient.lift _ ((q n).comp (subst M).toRingHom) (by
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (subst_above M hp))

theorem truncSubst_q (M : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ) (p : PolyWord) :
    truncSubst M n (q n p)=q n (subst M p) := rfl

theorem truncSubst_drop (M : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ) (z : C4TruncatedTop.Trunc (n+1)) :
    drop n (truncSubst M (n+1) z)=truncSubst M n (drop n z) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The top layer action is the actual ordered tensor power, not just
another endomorphism with matching eigenvalues. -/
theorem truncSubst_top (M : Matrix (Fin 3) (Fin 3) ℚ) (n : ℕ)
    (c : TensorIndex n→ℚ) :
    truncSubst M n (top n c)=top n ((tensorPower M n).toLin' c) := by
  change q n (subst M (embed n c))=q n (embed n ((tensorPower M n)*ᵥc))
  rw [subst_embed]

end Psc.C4TensorAction
