/- Construct the exact rational coordinates of physical edge widths.
The left length eigenvector, not a numerical length fit, is used. -/
import C4DegreeOneBinding
import C4ActualEigenphases
import C4StackBondingClosure
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Psc.C4LengthCoordinates
open Function Set Matrix Polynomial Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.C4CollaredSpectrum Psc.C4DegreeOneBinding
open Psc.PeriodicPartnerRealization Psc.C4LengthGrid

variable (S : LengthSubst (Fin 3))

/-- Evaluation in the actual physical length vector is Q-linear. -/
noncomputable def evalLength : (Fin 3→ℚ)→ₗ[ℚ]ℝ where
  toFun v := ∑ i, v i • S.ℓ i
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul,Finset.smul_sum]

theorem eval_sum (v : Fin 3→ℚ) :
    evalLength S v=∑ i,(v i:ℝ)*S.ℓ i := by
  simp [evalLength,Rat.smul_def]

theorem eval_letter (a : Fin 3) : evalLength S (letterVec a)=S.ℓ a := by
  classical
  change (∑ i : Fin 3, ((Pi.single a 1 : Fin 3→ℚ) i) • S.ℓ i)=_
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem eval_list {E : Type*} (v : E→Fin 3→ℚ) (p : List E) :
    evalLength S ((p.map v).sum)=(p.map (fun e=>evalLength S (v e))).sum := by
  induction p with
  | nil => simp
  | cons e p ih => simp only [List.map_cons,List.sum_cons,map_add,ih]

theorem column_length (a : Fin 3) :
    (∑ i : Fin 3, ((wordMatrix S.σ) i a : ℝ)*S.ℓ i)=S.β*S.ℓ a := by
  have he := eval_list S letterVec (S.σ a)
  rw [eval_sum] at he
  simp only [sum_letterVec,eval_letter] at he
  rw [← S.eigen]
  exact he

theorem eval_mulVec (v : Fin 3→ℚ) :
    evalLength S ((wordMatrix S.σ)*ᵥv)=S.β*evalLength S v := by
  rw [eval_sum,eval_sum,Finset.mul_sum]
  simp only [Matrix.mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i : Fin 3, ((wordMatrix S.σ i j:ℝ)*(v j:ℝ))*S.ℓ i)=
        (v j:ℝ)*(∑ i : Fin 3, (wordMatrix S.σ i j:ℝ)*S.ℓ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=S.β*((v j:ℝ)*S.ℓ j) := by rw [column_length]; ring

/-- Left eigenvector, with the identical rational incidence matrix
used by the ordered tensor algebra. -/
theorem left_eigen :
    ((wordMatrix S.σ)ᵀ.map (algebraMap ℚ ℝ))*ᵥS.ℓ=S.β • S.ℓ := by
  funext a
  exact column_length S a

theorem length_root :
    (wordMatrix S.σ).charpoly.eval₂ (algebraMap ℚ ℝ) S.β=0 := by
  rw [← Matrix.charpoly_transpose (wordMatrix S.σ)]
  rw [← Polynomial.eval_map,← Matrix.charpoly_map,Matrix.eval_charpoly]
  by_contra hn
  let N := (wordMatrix S.σ)ᵀ.map (algebraMap ℚ ℝ)
  have hzero : (Matrix.scalar (Fin 3) S.β-N)*ᵥS.ℓ=0 := by
    rw [Matrix.sub_mulVec,left_eigen S]
    have hs : Matrix.scalar (Fin 3) S.β *ᵥ S.ℓ = S.β • S.ℓ := by
      funext a
      simp [Matrix.mulVec,dotProduct,Matrix.scalar,Matrix.diagonal]
    rw [hs,sub_self]
  have he := Matrix.eq_zero_of_mulVec_eq_zero hn hzero
  exact (ne_of_gt (S.ℓ_pos 0)) (congrFun he 0)

/-- Irreducibility plus positive actual lengths gives an independent
Q-basis of the three-dimensional length span. Its span is closed
under multiplying by beta and contains three independent scaled
powers of the cubic root. No independence of arbitrary real
translations, or of the right Perron frequencies, is a premise. -/
theorem independent_lengths (hi : Irreducible (wordMatrix S.σ).charpoly) :
    LinearIndependent ℚ S.ℓ := by
  let W := Submodule.span ℚ (range S.ℓ)
  have hm (i : Fin 3) : S.ℓ i ∈ W := Submodule.subset_span (mem_range_self i)
  have hβW (i : Fin 3) : S.β*S.ℓ i ∈ W := by
    rw [← column_length]
    apply W.sum_mem
    intro j _
    have h := W.smul_mem (wordMatrix S.σ j i) (hm j)
    simpa [Rat.smul_def] using h
  have hstable : ∀ x ∈ W,S.β*x∈W := by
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
  have hi0 : S.ℓ 0≠0 := ne_of_gt (S.ℓ_pos 0)
  have hp : LinearIndependent ℚ (fun n : Fin 3=>S.β^n.val) :=
    Psc.C4ActualEigenphases.independent_powers hi
      (by simp [Matrix.charpoly_natDegree_eq_dim]) (length_root S)
  have hscaled : LinearIndependent ℚ (fun n : Fin 3=>S.β^n.val*S.ℓ 0) := by
    rw [Fintype.linearIndependent_iff] at hp ⊢
    intro q hq j
    have hq' : (∑ n : Fin 3,q n • S.β^n.val)*S.ℓ 0=0 := by
      rw [Finset.sum_mul]
      simpa [Rat.smul_def,mul_assoc] using hq
    exact hp q ((mul_eq_zero.mp hq').resolve_right hi0) j
  have hmem (n : ℕ) : S.β^n*S.ℓ 0∈W := by
    induction n with
    | zero => simpa using hm 0
    | succ n ih => rw [pow_succ',mul_assoc];exact hstable _ ih
  let g : Fin 3→W := fun n=>⟨S.β^n.val*S.ℓ 0,hmem n.val⟩
  have hgi : LinearIndependent ℚ g :=
    LinearIndependent.of_comp W.subtype hscaled
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (finite_range _)
  have hlow := hgi.fintype_card_le_finrank
  have hhigh : Module.finrank ℚ W≤Fintype.card (Fin 3) := finrank_range_le_card S.ℓ
  exact linearIndependent_iff_card_eq_finrank_span.mpr (le_antisymm hlow hhigh)

/-- Rational-coordinate equality follows from physical-length equality
in precisely the irreducible regime. -/
theorem eval_injective (hi : Irreducible (wordMatrix S.σ).charpoly) :
    Injective (evalLength S) := by
  have h := independent_lengths S hi
  rw [Fintype.linearIndependent_iff] at h
  intro v w he
  have hz : evalLength S (v-w)=0 := by rw [map_sub,he,sub_self]
  funext i
  have hh := h (v-w) hz i
  exact sub_eq_zero.mp hh

/-- A witness that the actual width belongs to the positive-denominator
integer length module. No numerical rational reconstruction is used. -/
def GridWitness (d : ℕ) (x : ℝ) : Prop :=
  ∃ z : Fin 3→ℤ, (∑ i : Fin 3,(z i:ℝ)*S.ℓ i)=(d:ℝ)*x

/-- Exact correspondence with the predecessor's actual divided
length subgroup. The existential real lattice coordinates can be
recovered as integers coordinatewise; the converse does not require
a positive denominator. -/
theorem actual_grid_iff {d : ℕ} {x : ℝ} :
    x∈grid S d ↔ GridWitness S d x := by
  constructor
  · rintro ⟨v,hv,he⟩
    change ∀ i : Fin 3,v i∈range ((↑):ℤ→ℝ) at hv
    choose z hz using hv
    refine ⟨z,?_⟩
    rw [← he]
    change (∑ i : Fin 3,(z i:ℝ)*S.ℓ i)=∑ i : Fin 3,S.ℓ i*v i
    apply Finset.sum_congr rfl
    intro i _
    rw [hz i,mul_comm]
  · rintro ⟨z,hz⟩
    refine ⟨fun i=>(z i:ℝ),fun i=>⟨z i,rfl⟩,?_⟩
    simpa [dotProduct,mul_comm] using hz

theorem rational_of_grid {d : ℕ} (hd : 0<d) {x : ℝ} (hg : GridWitness S d x) :
    ∃ v : Fin 3→ℚ,evalLength S v=x := by
  obtain ⟨z,hz⟩ := hg
  have hd' : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  refine ⟨fun i=>(z i:ℚ)/(d:ℚ),?_⟩
  rw [eval_sum]
  simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  calc
    (∑ i : Fin 3,((z i:ℝ)/(d:ℝ))*S.ℓ i)=
        (∑ i : Fin 3,(z i:ℝ)*S.ℓ i)/(d:ℝ) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=x := (div_eq_iff hd').mpr (by rw [hz];ring)

theorem unique_of_grid (hi : Irreducible (wordMatrix S.σ).charpoly)
    {d : ℕ} (hd : 0<d) {x : ℝ} (hg : GridWitness S d x) :
    ∃! v : Fin 3→ℚ,evalLength S v=x := by
  obtain ⟨v,hv⟩ := rational_of_grid S hd hg
  exact ⟨v,hv,fun w hw=>eval_injective S hi (hw.trans hv.symm)⟩

/-- A single coordinate map works on all refined edges. Literal
expanded path lengths and whole-tile lengths imply the two vector
equations required by the conditional interval theorem, retaining
each repeated edge occurrence. -/
theorem construct_vectors {E C : Type*} (width : E→ℝ)
    (word : E→List E) (q : C→List E) (center : C→Fin 3)
    (hi : Irreducible (wordMatrix S.σ).charpoly)
    {d : ℕ} (hd : 0<d) (hg : ∀ e,GridWitness S d (width e))
    (hbond : ∀ e,((word e).map width).sum=S.β*width e)
    (hwhole : ∀ c,((q c).map width).sum=S.ℓ (center c)) :
    ∃ v : E→Fin 3→ℚ,
      (∀ e,evalLength S (v e)=width e) ∧
      (∀ e,((word e).map v).sum=(wordMatrix S.σ)*ᵥ(v e)) ∧
      (∀ c,((q c).map v).sum=letterVec (center c)) := by
  classical
  choose v hv using fun e=>rational_of_grid S hd (hg e)
  refine ⟨v,hv,?_,?_⟩
  · intro e
    apply eval_injective S hi
    rw [eval_list,eval_mulVec,hv]
    simp only [hv,hbond]
  · intro c
    apply eval_injective S hi
    rw [eval_list,eval_letter]
    simp only [hv,hwhole]

/-- Denominator zero makes the grid condition vacuous, so it cannot
be silently used for the rational lift. -/
theorem zero_denominator_control (x : ℝ) : GridWitness S 0 x :=
  ⟨fun _=>0,by simp⟩

/-- Positive and expanding does not imply independent lengths if the
incidence irreducibility premise is discarded. -/
def repeatedLetter : LengthSubst (Fin 3) where
  σ a := [a,a]
  ne_nil _ := by simp
  ℓ _ := 1
  ℓ_pos _ := zero_lt_one
  β := 2
  eigen _ := by norm_num

theorem repeated_lengths_not_injective : ¬Injective (evalLength repeatedLetter) := by
  intro h
  have he : evalLength repeatedLetter (letterVec 0)=evalLength repeatedLetter (letterVec 1) := by
    rw [eval_letter,eval_letter]
    rfl
  have hv := congrFun (h he) (0:Fin 3)
  norm_num [letterVec,Pi.single_apply] at hv

end Psc.C4LengthCoordinates
