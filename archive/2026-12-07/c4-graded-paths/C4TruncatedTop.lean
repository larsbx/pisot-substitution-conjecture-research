/- The actual ordered polynomial truncation, with its homogeneous
   top layer. The remaining tensor-action binding is deliberately
   separate from the square-zero filtration. -/
import PscVerif.PeriodicPartnerGradedLift
import C4TensorSpectrum
import Mathlib.RingTheory.Ideal.Quotient.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Psc.C4TruncatedTop
open Function MonoidAlgebra
open Psc.PeriodicPartnerGradedLift Psc.C4TensorSpectrum

abbrev PolyWord := MonoidAlgebra ℚ (FreeMonoid (Fin 3))

def indexWord : (n : ℕ)→TensorIndex n→List (Fin 3)
  | 0, _ => []
  | n+1, i => i.1::indexWord n i.2

theorem indexWord_length (n : ℕ) (i : TensorIndex n) :
    (indexWord n i).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indexWord,ih]

theorem indexWord_injective (n : ℕ) : Injective (indexWord n) := by
  induction n with
  | zero => intro i j _; exact @Subsingleton.elim Unit inferInstance i j
  | succ n ih =>
    intro i j h
    have hh := List.cons.inj h
    exact Prod.ext hh.1 (ih hh.2)

theorem indexWord_surj_length {n : ℕ} (w : List (Fin 3)) (h : w.length=n) :
    ∃ i : TensorIndex n,indexWord n i=w := by
  induction w generalizing n with
  | nil =>
    have hn : n=0 := by simpa using h.symm
    subst n
    exact ⟨(),rfl⟩
  | cons a w ih =>
    have hn : n=w.length+1 := by simpa using h.symm
    subst n
    obtain ⟨i,hi⟩ := ih rfl
    exact ⟨(a,i),by simp [indexWord,hi]⟩

/-- All terms strictly above degree n are a two-sided ideal in the
noncommutative ordered word algebra. -/
def higherIdeal (n : ℕ) : Ideal PolyWord where
  carrier := {x | Above (n+1) x}
  zero_mem' := above_zero _
  add_mem' := fun h k=>h.add k
  smul_mem' r x h := by
    change Above (n+1) (r*x)
    simpa using (above_deg_zero r).mul h

instance higherIdeal_twoSided (n : ℕ) : (higherIdeal n).IsTwoSided where
  mul_mem_of_left b h := by
    change Above (n+1) (_*b)
    simpa using h.mul (above_deg_zero b)

abbrev Trunc (n : ℕ) := PolyWord ⧸ higherIdeal n

noncomputable def q (n : ℕ) : PolyWord→+*Trunc n := Ideal.Quotient.mk _

theorem q_eq_iff (n : ℕ) (x y : PolyWord) :
    q n x=q n y ↔ Above (n+1) (x-y) :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem x y

noncomputable def drop (n : ℕ) : Trunc (n+1)→+*Trunc n :=
  Ideal.Quotient.lift _ (q n) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx.mono (by omega)))

@[simp] theorem drop_q (n : ℕ) (x : PolyWord) :
    drop n (q (n+1) x)=q n x := rfl

theorem drop_surj (n : ℕ) : Surjective (drop n) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨q (n+1) x,rfl⟩

/-- The homogeneous polynomial with coefficient vector c in the
complete ordered tensor index. -/
noncomputable def embed (n : ℕ) : (TensorIndex n→ℚ)→ₗ[ℚ]PolyWord where
  toFun c := ∑ i, c i • single (FreeMonoid.ofList (indexWord n i)) 1
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum,smul_smul,mul_assoc]

theorem embed_coeff (n : ℕ) (c : TensorIndex n→ℚ) (i : TensorIndex n) :
    (embed n c).coeff (FreeMonoid.ofList (indexWord n i))=c i := by
  classical
  change (∑ j,c j • single (FreeMonoid.ofList (indexWord n j)) 1).coeff _=_
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_smul_apply,
    coeff_single,Finsupp.single_apply]
  have he (j : TensorIndex n) : FreeMonoid.ofList (indexWord n j)=
      FreeMonoid.ofList (indexWord n i) ↔ j=i :=
    ((FreeMonoid.ofList.injective.comp (indexWord_injective n))).eq_iff
  simp [he,eq_comm]

theorem embed_above (n : ℕ) (c : TensorIndex n→ℚ) : Above n (embed n c) := by
  classical
  intro w hw
  change (∑ j,c j • single (FreeMonoid.ofList (indexWord n j)) 1).coeff w=0
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_smul_apply,
    coeff_single,Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hn : FreeMonoid.ofList (indexWord n j)≠w := by
    intro he
    have hh := congrArg (fun x : FreeMonoid (Fin 3)=>x.toList.length) he
    rw [FreeMonoid.toList_ofList,indexWord_length] at hh
    omega
  simp [Ne.symm hn,hn]

/-- The actual top degree injects into the truncation. -/
noncomputable def top (n : ℕ) : (TensorIndex n→ℚ)→+Trunc n :=
  (q n).toAddMonoidHom.comp (embed n).toAddMonoidHom

theorem top_injective (n : ℕ) : Injective (top n) := by
  intro u v h
  have hz := (q_eq_iff n _ _).mp h
  funext i
  have he := hz (FreeMonoid.ofList (indexWord n i)) (by simp [indexWord_length])
  simpa [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,embed_coeff,sub_eq_zero] using he

theorem top_drop (n : ℕ) (c : TensorIndex (n+1)→ℚ) :
    drop n (top (n+1) c)=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (embed_above (n+1) c)

theorem top_kernel (n : ℕ) (r : Trunc (n+1)) (hr : drop n r=0) :
    ∃ c : TensorIndex (n+1)→ℚ,top (n+1) c=r := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  have hp : Above (n+1) p := Ideal.Quotient.eq_zero_iff_mem.mp hr
  let c : TensorIndex (n+1)→ℚ :=
    fun i=>p.coeff (FreeMonoid.ofList (indexWord (n+1) i))
  refine ⟨c,(q_eq_iff (n+1) _ _).mpr ?_⟩
  intro w hw
  by_cases hlt : w.toList.length<n+1
  · simp [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,embed_above _ _ w hlt,hp w hlt]
  · have he : w.toList.length=n+1 := by omega
    obtain ⟨i,hi⟩ := indexWord_surj_length w.toList he
    have hw' : w=FreeMonoid.ofList (indexWord (n+1) i) := by
      rw [hi,FreeMonoid.ofList_toList]
    rw [hw']
    simp [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,embed_coeff,c]

/-- Positive top layers are square-zero at their own truncation. -/
theorem top_square_zero (n : ℕ) (hn : 0<n) (u v : TensorIndex n→ℚ) :
    top n u*top n v=0 := by
  change q n (embed n u)*q n (embed n v)=0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (((embed_above n u).mul (embed_above n v)).mono (by omega))

/-- Constant-one labels act as the identity on the highest degree. -/
theorem top_left (n : ℕ) (p : PolyWord) (hp : Above 1 (p-1))
    (u : TensorIndex n→ℚ) : q n p*top n u=top n u := by
  change q n p*q n (embed n u)=q n (embed n u)
  rw [← map_mul,q_eq_iff]
  have h := hp.mul (embed_above n u)
  simpa [sub_mul,one_mul,Nat.add_comm] using h

theorem top_right (n : ℕ) (p : PolyWord) (hp : Above 1 (p-1))
    (u : TensorIndex n→ℚ) : top n u*q n p=top n u := by
  change q n (embed n u)*q n p=q n (embed n u)
  rw [← map_mul,q_eq_iff]
  simpa [mul_sub,mul_one] using (embed_above n u).mul hp

end Psc.C4TruncatedTop
