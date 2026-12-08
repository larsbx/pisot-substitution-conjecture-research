/- A coherent actual truncated ordered-word system. Its finite
operator hypotheses are precisely spectral separation plus degree one.
No actual graph or return-path theorem is assumed implicitly. -/
import C4TensorAction
import C4LiftTower

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Psc.C4WordLift
open Function Polynomial Module
open Psc.C4TruncatedTop Psc.C4TensorAction Psc.C4TensorSpectrum
open Psc.C4LiftTower Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity

def ConstantOne (n : ℕ) (x : C4TruncatedTop.Trunc n) : Prop :=
  ∃ p : PolyWord,Above 1 (p-1) ∧ q n p=x

theorem constantOne_of_drop {n : ℕ} {r : C4TruncatedTop.Trunc (n+1)}
    (h : ConstantOne n (drop n r)) : ConstantOne (n+1) r := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective r
  change q n p=q n z at he
  have hz := (q_eq_iff n z p).mp he.symm
  have hh := (hz.mono (by omega : 1≤n+1)).add hp
  refine ⟨z,?_,rfl⟩
  convert hh using 1
  abel

theorem constantOne_left {n : ℕ} {x : C4TruncatedTop.Trunc n} (h : ConstantOne n x)
    (c : TensorIndex n→ℚ) : x*top n c=top n c := by
  obtain ⟨p,hp,rfl⟩ := h
  exact top_left n p hp c

theorem constantOne_right {n : ℕ} {x : C4TruncatedTop.Trunc n} (h : ConstantOne n x)
    (c : TensorIndex n→ℚ) : top n c*x=top n c := by
  obtain ⟨p,hp,rfl⟩ := h
  exact top_right n p hp c

theorem evaluation_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (D : End ℚ V) (p : ℚ[X])
    (h : IsCoprime p D.charpoly) : Injective (aeval D p) := by
  obtain ⟨a,b,hab⟩ := h
  have hh := congrArg (aeval D) hab
  rw [map_add,map_mul,map_mul,LinearMap.aeval_self_charpoly,mul_zero,add_zero,map_one] at hh
  refine (show LeftInverse (aeval D a) (aeval D p) from fun x=>?_).injective
  change (aeval D a * aeval D p) x=x
  rw [hh]
  rfl

variable {E : Type} [Fintype E] [DecidableEq E]
variable (M : Matrix (Fin 3) (Fin 3) ℚ) (f : E→List E)

def Good (n : ℕ) (g : E→C4TruncatedTop.Trunc n) : Prop :=
  (∀ e,ConstantOne n (g e)) ∧
    ∀ e,pathProduct g (f e)=truncSubst M n (g e)

theorem product_one (R : Type*) [Monoid R] (w : List E) :
    pathProduct (fun _ : E=>(1:R)) w=1 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change 1*pathProduct (fun _ : E=>(1:R)) w=1
    rw [ih,mul_one]

/-- Degree one is precisely the actual additive edge-coordinate
equation in the tensor coordinates of degree one. -/
theorem degreeOne_good (v : E→TensorIndex 1→ℚ)
    (hv : ∀ e,((f e).map v).sum=(tensorPower M 1).toLin' (v e)) :
    Good M f 1 (fun e=>1+top 1 (v e)) := by
  constructor
  · intro e
    refine ⟨1+embed 1 (v e),?_,?_⟩
    · simpa using embed_above 1 (v e)
    · change q 1 (1+embed 1 (v e))=1+q 1 (embed 1 (v e))
      rw [map_add,map_one]
  · intro e
    have he := pathProduct_add_correction (fun _ : E=>(1:C4TruncatedTop.Trunc 1)) v (top 1)
      (fun a w=>one_mul _) (fun a w=>mul_one _)
      (top_square_zero 1 (by omega)) (f e)
    rw [he,product_one,hv,map_add,map_one,truncSubst_top]

/-- Every finite constant-one solution of positive degree has a unique
next-degree solution when the ordered tensor spectrum separates. -/
theorem step (n : ℕ) (hn : 0<n) (lo : E→C4TruncatedTop.Trunc n) (hlo : Good M f n lo)
    (hc : IsCoprime (edgeOp ℚ f).charpoly (tensorPower M (n+1)).charpoly) :
    ∃! hi : E→C4TruncatedTop.Trunc (n+1),Good M f (n+1) hi ∧ ∀ e,drop n (hi e)=lo e := by
  let B := edgeOp ℚ f
  let D := (tensorPower M (n+1)).toLin'
  have hd : Injective (aeval D B.charpoly) := by
    apply evaluation_injective D B.charpoly
    rw [Matrix.charpoly_toLin']
    exact hc
  obtain ⟨g,hg,huniq⟩ := lift_exists_unique f lo (truncSubst M n) hlo.2
    (drop n) (drop_surj n) (truncSubst M (n+1)) (truncSubst_drop M n)
    (top (n+1)) (top_injective (n+1)) (top_drop n) (top_kernel n)
    (fun e r he w=>constantOne_left (constantOne_of_drop (he.symm ▸ hlo.1 e)) w)
    (fun e r he w=>constantOne_right (constantOne_of_drop (he.symm ▸ hlo.1 e)) w)
    (top_square_zero (n+1) (by omega)) D (truncSubst_top M (n+1))
    B.charpoly (LinearMap.aeval_self_charpoly B) hd
  refine ⟨g,⟨⟨fun e=>constantOne_of_drop ((hg.1 e).symm ▸ hlo.1 e),hg.2⟩,hg.1⟩,?_⟩
  intro h hh
  exact huniq h ⟨hh.2,hh.1.2⟩

private theorem labelStep
    (hc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (n : ℕ) (lo : E→C4TruncatedTop.Trunc (n+1)) (hlo : Good M f (n+1) lo) :
    ∃! hi : E→C4TruncatedTop.Trunc (n+2),
      Good M f (n+2) hi ∧ (fun e=>drop (n+1) (hi e))=lo := by
  obtain ⟨g,hg,hu⟩ := step M f (n+1) (by omega) lo hlo (hc (n+2) (by omega))
  exact ⟨g,⟨hg.1,funext hg.2⟩,fun z hz=>hu z ⟨hz.1,congrFun hz.2⟩⟩

/-- An actual compatible sequence of finite ordered-word labels. The
cutoff n in the family is total degree n+1, beginning at degree one. -/
noncomputable def labels
    (base : E→C4TruncatedTop.Trunc 1) (hbase : Good M f 1 base)
    (hc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly) :
    ∀ n,E→C4TruncatedTop.Trunc (n+1) :=
  fun n=>(tower (Labels:=fun n=>E→C4TruncatedTop.Trunc (n+1))
    (fun n=>Good M f (n+1))
    (fun n (g : E→C4TruncatedTop.Trunc (n+2)) e=>drop (n+1) (g e))
    base hbase (labelStep M f hc) n).val

theorem labels_good
    (base : E→C4TruncatedTop.Trunc 1) (hbase : Good M f 1 base)
    (hc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (n : ℕ) :
    Good M f (n+1) (labels M f base hbase hc n) := by
  unfold labels
  exact Subtype.property _

theorem labels_drop
    (base : E→C4TruncatedTop.Trunc 1) (hbase : Good M f 1 base)
    (hc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (n : ℕ) (e : E) :
    drop (n+1) (labels M f base hbase hc (n+1) e)=labels M f base hbase hc n e := by
  exact congrFun (tower_drop (Labels:=fun n=>E→C4TruncatedTop.Trunc (n+1))
    (fun n=>Good M f (n+1))
    (fun n (g : E→C4TruncatedTop.Trunc (n+2)) e=>drop (n+1) (g e))
    base hbase (labelStep M f hc) n) e


/-- Comparing actual path pullback with the unique lift at each degree
is enough to compare all finite label products. -/
theorem labels_pullback {G : Type} [Fintype G] [DecidableEq G]
    (g : G→List G) (r : E→List G)
    (hcomm : ∀ e,(f e).flatMap r=(r e).flatMap g)
    (baseE : E→C4TruncatedTop.Trunc 1) (hE : Good M f 1 baseE)
    (baseG : G→C4TruncatedTop.Trunc 1) (hG : Good M g 1 baseG)
    (hcE : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (hcG : ∀ d≥2,IsCoprime (edgeOp ℚ g).charpoly (tensorPower M d).charpoly)
    (hb : ∀ e,pathProduct baseG (r e)=baseE e) :
    ∀ n e,pathProduct (labels M g baseG hG hcG n) (r e)=labels M f baseE hE hcE n e := by
  intro n
  induction n with
  | zero => exact hb
  | succ n ih =>
    let loE := labels M f baseE hE hcE n
    let hiE := labels M f baseE hE hcE (n+1)
    have hlow := labels_good M f baseE hE hcE n
    obtain ⟨z,hz,hu⟩ := step M f (n+1) (by omega) loE hlow (hcE (n+2) (by omega))
    have he : hiE=z := hu _ ⟨labels_good M f baseE hE hcE (n+1),
      labels_drop M f baseE hE hcE n⟩
    apply pullback_unique f g r hcomm (drop (n+1)) (truncSubst M (n+2))
      loE (labels M g baseG hG hcG n) hiE (labels M g baseG hG hcG (n+1))
      ih (labels_drop M g baseG hG hcG n) (labels_good M g baseG hG hcG (n+1)).2
    intro x hx
    have hh : Good M f (n+2) x := ⟨fun e=>
      constantOne_of_drop ((hx.1 e).symm ▸ hlow.1 e),hx.2⟩
    exact (hu x ⟨hh,hx.1⟩).trans he.symm

/-- Forget degrees above one without choosing polynomial representatives. -/
noncomputable def toDegreeOne : (n : ℕ)→C4TruncatedTop.Trunc (n+1)→+*C4TruncatedTop.Trunc 1
  | 0 => RingHom.id _
  | n+1 => (toDegreeOne n).comp (drop (n+1))

theorem toDegreeOne_q (n : ℕ) (p : PolyWord) :
    toDegreeOne n (q (n+1) p)=q 1 p := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem labels_degreeOne
    (base : E→C4TruncatedTop.Trunc 1) (hbase : Good M f 1 base)
    (hc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (n : ℕ) (e : E) :
    toDegreeOne n (labels M f base hbase hc n e)=base e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change toDegreeOne n (drop (n+1) (labels M f base hbase hc (n+1) e))=_
    rwa [labels_drop]

/-- All polynomial representatives of a coherent label retain degree
one; the condition does not depend on a representative chosen later. -/
theorem label_representative_low
    (base : E→C4TruncatedTop.Trunc 1) (hbase : Good M f 1 base)
    (hc : ∀ d≥2,IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly)
    (n : ℕ) (e : E) (p p₁ : PolyWord)
    (hp : q (n+1) p=labels M f base hbase hc n e) (hp₁ : q 1 p₁=base e) :
    Above 2 (p-p₁) := by
  apply (q_eq_iff 1 p p₁).mp
  rw [hp₁,← labels_degreeOne M f base hbase hc n e,← hp,toDegreeOne_q]

end Psc.C4WordLift
