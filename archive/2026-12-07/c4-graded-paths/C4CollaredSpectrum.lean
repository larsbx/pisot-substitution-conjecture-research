/- Whole central-tile collars: a direct finite spectral bound using two
   seam channels. No equality of graph cohomology is assumed. -/
import C4SpectralAlgebra
import C4TensorSpectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Psc.C4CollaredSpectrum

open Function Polynomial Module Psc.C4SpectrumCore

abbrev Triple (α : Type*) := α × α × α

def middle {α : Type*} (c : Triple α) : α := c.2.1
def leftSeam {α : Type*} (c : Triple α) : α×α := (c.1,c.2.1)
def rightSeam {α : Type*} (c : Triple α) : α×α := (c.2.1,c.2.2)

/-- Attach the true adjacent letters to each occurrence in a word.
The outside letters are used only at the two respective ends. -/
def decorate {α : Type*} : α → List α → α → List (Triple α)
  | _, [], _ => []
  | l, [a], r => [(l,a,r)]
  | l, a::b::w, r => (l,a,b)::decorate a (b::w) r

def seams {α : Type*} (w : List α) : List (α×α) := List.zip w w.tail

def decorSum {α : Type*} (g : Triple α→ℚ) (l : α) (w : List α) (r : α) : ℚ :=
  ((decorate l w r).map g).sum

theorem decorate_middle {α : Type*} (l r : α) (w : List α) :
    (decorate l w r).map middle=w := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b t => simp [decorate,middle,ih]

/-- With at least two children the first and last dependencies are
separable. This identity fails for general one-letter images. -/
theorem rectangle {α : Type*} (g : Triple α→ℚ) (l l₀ r r₀ : α)
    (w : List α) (hw : 2≤w.length) :
    decorSum g l w r + decorSum g l₀ w r₀ =
      decorSum g l w r₀ + decorSum g l₀ w r := by
  cases w with
  | nil => simp at hw
  | cons a w =>
    cases w with
    | nil => simp at hw
    | cons b t =>
      simp only [decorSum,decorate,List.map_cons,List.sum_cons]
      ring

theorem decor_left {α : Type*} (g : α×α→ℚ) (l r : α)
    (w : List α) (hw : w≠[]) :
    decorSum (g ∘ leftSeam) l w r =
      g (l,w.head hw)+((seams w).map g).sum := by
  induction w generalizing l with
  | nil => exact False.elim (hw rfl)
  | cons a w ih =>
    cases w with
    | nil => simp [decorSum,decorate,leftSeam,seams]
    | cons b t =>
      simp only [decorSum,decorate,List.map_cons,List.sum_cons,Function.comp_apply,
        leftSeam,List.head_cons]
      have h := ih a (List.cons_ne_nil b t)
      simp only [decorSum,List.head_cons] at h
      rw [h]
      simp [seams,List.zip,add_assoc]

theorem decor_right {α : Type*} (g : α×α→ℚ) (l r : α)
    (w : List α) (hw : w≠[]) :
    decorSum (g ∘ rightSeam) l w r =
      ((seams w).map g).sum+g (w.getLast hw,r) := by
  induction w generalizing l with
  | nil => exact False.elim (hw rfl)
  | cons a w ih =>
    cases w with
    | nil => simp [decorSum,decorate,rightSeam,seams]
    | cons b t =>
      simp only [decorSum,decorate,List.map_cons,List.sum_cons,Function.comp_apply,
        rightSeam,List.getLast_cons_cons]
      have h := ih a (List.cons_ne_nil b t)
      simp only [decorSum] at h
      rw [h]
      simp [seams,List.zip,add_assoc]

/-- Pull back cochains through literal occurrence lists, not sets of
children or abelianized path identifiers. -/
def wordPull {E F : Type*} (f : E→List F) : (F→ℚ)→ₗ[ℚ](E→ℚ) where
  toFun x e := ((f e).map x).sum
  map_add' x y := by
    funext e
    exact List.sum_map_add ..
  map_smul' k x := by
    funext e
    change ((f e).map (fun a=>k*x a)).sum=k*((f e).map x).sum
    exact List.sum_map_mul_left ..

section Collars
variable {α : Type*} (σ : α→List α) (hne : ∀ a,σ a≠[])

def seamMap (p : α×α) : α×α :=
  ((σ p.1).getLast (hne p.1),(σ p.2).head (hne p.2))

def collaredWord (c : Triple α) : List (Triple α) :=
  decorate ((σ c.1).getLast (hne c.1)) (σ c.2.1) ((σ c.2.2).head (hne c.2.2))

theorem collared_raw (c : Triple α) :
    (collaredWord σ hne c).map middle=σ (middle c) :=
  decorate_middle _ _ _

abbrev TileCo (α : Type*) := α→ℚ
abbrev SeamCo (α : Type*) := α×α→ℚ
abbrev Aux (α : Type*) := TileCo α × (SeamCo α × SeamCo α)

def collarCo : Module.End ℚ (Triple α→ℚ) := wordPull (collaredWord σ hne)
def tileCo : Module.End ℚ (TileCo α) := wordPull σ
def internalCo : SeamCo α→ₗ[ℚ]TileCo α := wordPull (fun a=>seams (σ a))
def seamCo : Module.End ℚ (SeamCo α) := pullFunction (seamMap σ hne)

/-- These sums may have a kernel on the legal alphabet. We do not
require a direct sum of their images or make a dimension assumption. -/
def liftCo : Aux α→ₗ[ℚ](Triple α→ℚ) where
  toFun u c := u.1 (middle c)+u.2.1 (leftSeam c)+u.2.2 (rightSeam c)
  map_add' u v := by funext c; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]; ring
  map_smul' k u := by
    funext c
    change k*u.1 (middle c)+k*u.2.1 (leftSeam c)+k*u.2.2 (rightSeam c)=
      k*(u.1 (middle c)+u.2.1 (leftSeam c)+u.2.2 (rightSeam c))
    ring

/-- Auxiliary action: raw incidence in the central block, independent
finite seam actions in the two other blocks, with interior seam sums
feeding the central block. -/
def auxOp : Module.End ℚ (Aux α) where
  toFun u := (tileCo σ u.1+internalCo σ u.2.1+internalCo σ u.2.2,
    (seamCo σ hne u.2.1,seamCo σ hne u.2.2))
  map_add' u v := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,map_add]; abel
    · apply Prod.ext <;> simp
  map_smul' k u := by
    apply Prod.ext
    · simp [smul_add]
    · apply Prod.ext <;> simp

theorem lift_intertwine (u : Aux α) :
    liftCo (auxOp σ hne u) = collarCo σ hne (liftCo u) := by
  funext c
  let l := (σ c.1).getLast (hne c.1)
  let r := (σ c.2.2).head (hne c.2.2)
  let w := σ c.2.1
  have hm : ((decorate l w r).map (u.1 ∘ middle)).sum=(w.map u.1).sum := by
    rw [← List.map_map,decorate_middle]
  have hl := decor_left u.2.1 l r w (hne c.2.1)
  have hr := decor_right u.2.2 l r w (hne c.2.1)
  change ((w.map u.1).sum + ((seams w).map u.2.1).sum +
    ((seams w).map u.2.2).sum) +
    u.2.1 (l,w.head (hne c.2.1)) + u.2.2 (w.getLast (hne c.2.1),r) =
      ((decorate l w r).map (fun a => u.1 (middle a)+u.2.1 (leftSeam a)+u.2.2 (rightSeam a))).sum
  simp only [List.sum_map_add]
  change _ = ((decorate l w r).map (u.1 ∘ middle)).sum +
    decorSum (u.2.1 ∘ leftSeam) l w r + decorSum (u.2.2 ∘ rightSeam) l w r
  rw [hm,hl,hr]
  ring

variable [Nonempty α]

/-- The entire image of one collar pullback has additive left/right
dependence. The Cartesian product of all triples is only an algebraic
auxiliary alphabet; geometric legality is imposed separately. -/
theorem collar_image_lift (hlen : ∀ a,2≤(σ a).length) (g : Triple α→ℚ) :
    ∃ u : Aux α, liftCo u=collarCo σ hne g := by
  let z : α := Classical.choice inferInstance
  let t (a : α) : ℚ := decorSum g z (σ a) z
  let L (p : α×α) : ℚ := decorSum g ((σ p.1).getLast (hne p.1)) (σ p.2) z-t p.2
  let R (p : α×α) : ℚ := decorSum g z (σ p.1) ((σ p.2).head (hne p.2))-t p.1
  refine ⟨(t,(L,R)),?_⟩
  funext c
  change t c.2.1+L (c.1,c.2.1)+R (c.2.1,c.2.2)=_
  change _ = decorSum g ((σ c.1).getLast (hne c.1)) (σ c.2.1) ((σ c.2.2).head (hne c.2.2))
  have h := rectangle g ((σ c.1).getLast (hne c.1)) z ((σ c.2.2).head (hne c.2.2)) z
    (σ c.2.1) (hlen c.2.1)
  dsimp [L,R,t]
  linarith

variable [Fintype α] [DecidableEq α]

/-- The two independent seam factors admit one common peripheral
annihilator. The central block is the actual incidence pullback. -/
theorem aux_ann :
    ∃ m k : ℕ, 0<k ∧
    aeval (auxOp σ hne) ((tileCo σ).charpoly*peripheral m k)=0 := by
  obtain ⟨m,k,hk,hper⟩ := finite_function_ann (seamMap σ hne)
  let J := seamCo σ hne
  let D := J.prodMap J
  have hD : aeval D (peripheral m k)=0 := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change (LinearMap.fst ℚ (SeamCo α) (SeamCo α)) (aeval D (peripheral m k) v)=0
      rw [eval_intertwine_apply (LinearMap.fst ℚ (SeamCo α) (SeamCo α))
        (A:=D) (B:=J) (fun _=>rfl),show aeval J (peripheral m k)=0 from hper]
      rfl
    · change (LinearMap.snd ℚ (SeamCo α) (SeamCo α)) (aeval D (peripheral m k) v)=0
      rw [eval_intertwine_apply (LinearMap.snd ℚ (SeamCo α) (SeamCo α))
        (A:=D) (B:=J) (fun _=>rfl),show aeval J (peripheral m k)=0 from hper]
      rfl
  refine ⟨m,k,hk,?_⟩
  let f := LinearMap.inl ℚ (TileCo α) (SeamCo α×SeamCo α)
  let g := LinearMap.snd ℚ (TileCo α) (SeamCo α×SeamCo α)
  apply ann_exact (A:=tileCo σ) (B:=auxOp σ hne) (C:=D) f g
  · intro x
    apply Prod.ext <;> simp [f,auxOp] <;> rfl
  · intro x; rfl
  · ext x
    constructor
    · rintro ⟨v,rfl⟩
      rfl
    · intro hx
      refine ⟨x.1,Prod.ext rfl ?_⟩
      exact (LinearMap.mem_ker.mp hx).symm
  · exact LinearMap.aeval_self_charpoly _
  · exact hD

/-- The whole collar operator adds only finite-seam roots and a zero
channel for its possibly nontrivial joint-neighbor kernel. -/
theorem collar_ann (hlen : ∀ a,2≤(σ a).length) :
    ∃ m k : ℕ, 0<k ∧
      aeval (collarCo σ hne) ((tileCo σ).charpoly*peripheral m k*X)=0 := by
  obtain ⟨m,k,hk,hp⟩ := aux_ann σ hne
  refine ⟨m,k,hk,?_⟩
  apply LinearMap.ext
  intro g
  obtain ⟨u,hu⟩ := collar_image_lift σ hne hlen g
  rw [map_mul,aeval_X,Module.End.mul_apply,← hu,
    ← eval_intertwine_apply liftCo (lift_intertwine σ hne),hp]
  simp

end Collars

section Restriction
variable {E : Type*} (f : E→List E) (A : Set E)
variable (closed : ∀ e∈A,∀ c∈f e,c∈A)

/-- Actual legal restrictions are closed occurrence languages, not
unverified collections of independently permitted coordinates. -/
def restrictedWord (e : A) : List A :=
  (f e.val).attach.map (fun c=>⟨c.val,closed e.val e.property c.val c.property⟩)

theorem restricted_literal (e : A) :
    (restrictedWord f A closed e).map Subtype.val=f e.val := by
  simp [restrictedWord,List.map_map]

def restrictCo : (E→ℚ)→ₗ[ℚ](A→ℚ) where
  toFun x a := x a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_surj : Surjective (restrictCo A) := by
  classical
  intro g
  refine ⟨fun e=>if h:e∈A then g ⟨e,h⟩ else 0,?_⟩
  funext a
  simp [restrictCo,a.property]

theorem legal_ann {p : ℚ[X]} (hp : aeval (wordPull f) p=0) :
    aeval (wordPull (restrictedWord f A closed)) p=0 := by
  apply ann_of_surj (restrictCo A) _ (restrict_surj A) hp
  intro x
  funext e
  change ((f e.val).map x).sum =
    ((restrictedWord f A closed e).map (x ∘ Subtype.val)).sum
  rw [← List.map_map,restricted_literal]

end Restriction

section MatrixBinding
open Matrix Psc.C4TensorSpectrum

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Columns count every occurrence of an image word. -/
def wordMatrix (f : E→List E) : Matrix E E ℚ :=
  fun i j=>(f j).count i

theorem sum_basis_count (w : List E) (a : E) :
    (w.map (Pi.basisFun ℚ E a)).sum=(w.count a:ℚ) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : x=a
    · subst x
      rw [List.count_cons_self,Nat.cast_add,Nat.cast_one,Pi.basisFun_apply]
      simp only [Pi.single_eq_same]
      ring
    · rw [List.count_cons_of_ne h,Pi.basisFun_apply]
      simp [Pi.single_eq_of_ne h]

theorem wordPull_transpose (f : E→List E) :
    LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E) (wordPull f)=
      (wordMatrix f)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Matrix.transpose_apply]
  exact sum_basis_count (f i) j

theorem wordPull_charpoly (f : E→List E) :
    (wordPull f).charpoly=(wordMatrix f).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℚ E),wordPull_transpose,
    Matrix.charpoly_transpose]

/-- Evaluate a polynomial on an actual eigenvector of a matrix. This
is the standard eigenvector identity, with no root-count assumption. -/
theorem eigen_polynomial {L : Type*} [Field L] {N : Matrix E E L}
    {v : E→L} {z : L} (h : N *ᵥ v=z • v) (p : L[X]) :
    (aeval N p)*ᵥv=p.eval z • v := by
  have hpow (n : ℕ) : (N^n)*ᵥv=z^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,h,smul_smul,pow_succ,mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,add_mulVec,hp,hq,eval_add,add_smul]
  | monomial n a =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      smul_mulVec,hpow,eval_monomial,smul_smul]

/-- A rational polynomial annihilator bounds all characteristic roots
over arbitrary extension fields. -/
theorem matrix_ann_root {L : Type*} [Field L] [Algebra ℚ L] (M : Matrix E E ℚ)
    {p : ℚ[X]} (hp : aeval M p=0) {z : L} (hz : aeval z M.charpoly=0) :
    aeval z p=0 := by
  let N := M.map (algebraMap ℚ L)
  have hN : aeval N p=0 := by
    change aeval ((Algebra.ofId ℚ L).mapMatrix M) p=0
    rw [aeval_algHom_apply,hp,map_zero]
  have hroot : N.toLin'.charpoly.IsRoot z := by
    rw [Matrix.charpoly_toLin',IsRoot.def]
    change (M.map (algebraMap ℚ L)).charpoly.eval z=0
    rw [Matrix.charpoly_map,eval_map_algebraMap]
    exact hz
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly N.toLin' z).mpr hroot).exists_hasEigenvector
  have he : N *ᵥ v=z • v := by
    rw [← Matrix.toLin'_apply]
    exact Module.End.mem_eigenspace_iff.mp hv.1
  have hmap : aeval N (p.map (algebraMap ℚ L))=aeval N p :=
    (Polynomial.aeval_eq_aeval_map (φ:=algebraMap ℚ L)
      (IsScalarTower.algebraMap_eq ℚ L (Matrix E E L)).symm p N).symm
  have h := eigen_polynomial he (p.map (algebraMap ℚ L))
  rw [hmap,hN,zero_mulVec,eval_map_algebraMap] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hv.2

theorem wordMatrix_ann_root {L : Type*} [Field L] [Algebra ℚ L] (f : E→List E)
    {p : ℚ[X]} (hp : aeval (wordPull f) p=0) {z : L}
    (hz : aeval z (wordMatrix f).charpoly=0) : aeval z p=0 := by
  let Q := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℚ E) (wordPull f)
  have hQ : aeval Q p=0 := by
    change aeval (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℚ E) (wordPull f)) p=0
    rw [aeval_algHom_apply,hp,map_zero]
  have hchar : Q.charpoly=(wordMatrix f).charpoly := by
    change (LinearMap.toMatrix (Pi.basisFun ℚ E) (Pi.basisFun ℚ E) (wordPull f)).charpoly=_
    rw [wordPull_transpose,Matrix.charpoly_transpose]
  exact matrix_ann_root Q hQ (hchar.symm ▸ hz)

end MatrixBinding

section LegalCollar
open Psc.C4TensorSpectrum
variable (σ : Fin 3→List (Fin 3)) (hne : ∀ a,σ a≠[])
  (hlen : ∀ a,2≤(σ a).length)
variable (A : Set (Triple (Fin 3))) [Fintype A] [DecidableEq A]
  (hclosed : ∀ e∈A,∀ c∈collaredWord σ hne e,c∈A)

include hlen

/-- For any *closed legal* triple language, the literal occurrence
matrix has only original incidence roots and peripheral roots. -/
theorem legal_collar_root {L : Type*} [Field L] [Algebra ℚ L] {z : L}
    (hz : aeval z (wordMatrix (restrictedWord (collaredWord σ hne) A hclosed)).charpoly=0) :
    aeval z (wordMatrix σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1 := by
  obtain ⟨m,k,hk,hann⟩ := collar_ann σ hne hlen
  have hp := legal_ann (collaredWord σ hne) A hclosed hann
  have h := wordMatrix_ann_root _ hp hz
  simp only [map_mul,aeval_X] at h
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with hm|hm
    · exact Or.inl (by simpa [tileCo,wordPull_charpoly] using hm)
    · exact Or.inr (peripheral_root hk hm)
  · exact Or.inr (Or.inl h)

/-- The collared whole-tile operator satisfies the all-degree Sylvester
spectral condition without invoking an unproved return-graph topology. -/
theorem legal_collar_tensor_coprime
    (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1 < |(wordMatrix σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (wordMatrix (restrictedWord (collaredWord σ hne) A hclosed)).charpoly
      (tensorPower (wordMatrix σ) d).charpoly := by
  apply tensor_coprime (wordMatrix σ) hi hn _ ?_ d hd
  intro L _ _ z hz
  exact legal_collar_root σ hne hlen A hclosed hz

end LegalCollar

section Control
/-- The mixed-neighbor term is real when an image has only one child.
This is a concrete refusal of the overstrong rectangle identity. -/
theorem singleton_rectangle_fails :
    ∃ g : Triple Bool→ℚ,
      decorSum g false [false] false + decorSum g true [false] true ≠
        decorSum g false [false] true + decorSum g true [false] false := by
  refine ⟨fun c=>if c.1=c.2.2 then 1 else 0,?_⟩
  norm_num [decorSum,decorate]

end Control
end Psc.C4CollaredSpectrum
