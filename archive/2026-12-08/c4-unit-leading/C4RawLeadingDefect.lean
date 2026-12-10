/- Determinant-independent L0. The labels are literal products of
(1 + X_a), not the coprime coherent labels of C4StrictLeadingDefect. -/
import C4StrictLiteralBinding

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Psc.C4RawLeadingDefect
open Function Matrix MonoidAlgebra
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity
open Psc.C4TruncatedTop Psc.C4TensorSpectrum Psc.C4CollaredSpectrum
open Psc.C4TensorAction Psc.C4StrictLeadingDefect
open Psc.Binomial

abbrev Letter := Fin 3

noncomputable def X (a : Letter) : PolyWord := single (FreeMonoid.of a) 1
noncomputable def raw (w : List Letter) : PolyWord :=
  pathProduct (fun a => 1 + X a) w

theorem raw_append (u v : List Letter) : raw (u ++ v) = raw u * raw v := by
  simp [raw, pathProduct, List.map_append, List.prod_append]

theorem product_X (w : List Letter) :
    pathProduct X w = single (FreeMonoid.ofList w) 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change X a * pathProduct X w = _
    rw [ih, X, single_mul_single, FreeMonoid.ofList_cons, mul_one]

/-- Coefficients count selections of positions, not distinct subsequence values. -/
theorem raw_coeff (w x : List Letter) :
    (raw w).coeff (FreeMonoid.ofList x) = (w.sublists'.count x : ℚ) := by
  have hk (a : Letter) : Above 2 (X a - single (FreeMonoid.of a) 1) := by
    simpa [X] using (above_zero (α := Letter) 2)
  rw [raw, coeff_pathProduct X hk]
  simp [product_X]

theorem count_empty (w : List Letter) : w.sublists'.count [] = 1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    rw [List.sublists'_cons, List.count_append, ih]
    have hz : (w.sublists'.map (List.cons a)).count [] = 0 := by
      apply List.count_eq_zero_of_not_mem
      simp
    rw [hz, Nat.add_zero]

theorem count_one (w : List Letter) (a : Letter) :
    w.sublists'.count [a] = w.count a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.sublists'_cons, List.count_append, ih]
    by_cases he : b = a
    · subst b
      rw [List.count_cons_self]
      congr 1
      rw [← count_empty w]
      exact List.count_map_of_injective _ (List.cons a) (fun _ _ h => (List.cons.inj h).2) []
    · rw [List.count_cons_of_ne he, Nat.add_eq_left]
      apply List.count_eq_zero_of_not_mem
      intro hh
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hh
      exact he (List.cons.inj hx).1

theorem raw_constant (w : List Letter) : Above 1 (raw w - 1) := by
  intro m hm
  have hlist : m.toList = [] := List.length_eq_zero_iff.mp (by omega)
  have he : m = FreeMonoid.ofList [] := by
    rw [← hlist, FreeMonoid.ofList_toList]
  rw [he, coeff_sub, Finsupp.sub_apply, raw_coeff, count_empty]
  simp [MonoidAlgebra.one_def]

theorem raw_above_of_lower {d : ℕ} {u v : List Letter}
    (h : ∀ w : List Letter, w.length < d → u.sublists'.count w = v.sublists'.count w) :
    Above d (raw u - raw v) := by
  intro m hm
  rw [← FreeMonoid.ofList_toList m, coeff_sub, Finsupp.sub_apply, raw_coeff, raw_coeff,
    h m.toList hm, sub_self]

/-- The nonlinear literal substitution sends each generator to the
positive-degree part of its full image. -/
noncomputable def image (σ : Letter → List Letter) (a : Letter) : PolyWord := raw (σ a) - 1

noncomputable def literalSubst (σ : Letter → List Letter) : PolyWord →ₐ[ℚ] PolyWord :=
  MonoidAlgebra.lift ℚ PolyWord (FreeMonoid Letter) (FreeMonoid.lift (image σ))

theorem literalSubst_X (σ : Letter → List Letter) (a : Letter) :
    literalSubst σ (X a) = image σ a := by
  simp [literalSubst, X, FreeMonoid.lift_eval_of]

theorem literalSubst_raw (σ : Letter → List Letter) (w : List Letter) :
    literalSubst σ (raw w) = raw (w.flatMap σ) := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    change literalSubst σ ((1 + X a) * raw w) = raw (σ a ++ w.flatMap σ)
    rw [map_mul, map_add, map_one, literalSubst_X, ih, raw_append, image]
    congr 1
    abel

/-- Literal singleton coefficients equal incidence columns. -/
theorem linear_part (σ : Letter → List Letter) (a : Letter) :
    Above 2 (image σ a - generator (wordMatrix σ) a) := by
  classical
  intro m hm
  cases hw : m.toList with
  | nil =>
    have he := raw_constant (σ a) m (by rw [hw]; simp)
    rw [coeff_sub, Finsupp.sub_apply, image, he]
    unfold generator
    simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, coeff_single,
      Finsupp.single_apply]
    have hn (b : Letter) : FreeMonoid.of b ≠ m := by
      intro hb
      have hh := congrArg FreeMonoid.toList hb
      rw [hw] at hh
      simp at hh
    simp [hn]
  | cons b l =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by rw [hw, List.length_cons] at hm; omega)
    subst l
    have he : m = FreeMonoid.of b := by
      rw [← FreeMonoid.ofList_toList m, hw]
      rfl
    rw [he, coeff_sub, Finsupp.sub_apply, image, coeff_sub, Finsupp.sub_apply]
    change (raw (σ a)).coeff (FreeMonoid.ofList [b]) - (1 : PolyWord).coeff (FreeMonoid.of b) - _ = 0
    rw [raw_coeff, count_one]
    have h1 : (1 : PolyWord).coeff (FreeMonoid.of b) = 0 := by
      simp [MonoidAlgebra.one_def, FreeMonoid.of_ne_one]
    rw [h1, sub_zero]
    unfold generator
    simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, coeff_single,
      Finsupp.single_apply, smul_eq_mul]
    have he (c : Letter) : FreeMonoid.of c = FreeMonoid.of b ↔ c = b :=
      FreeMonoid.of_injective.eq_iff
    simp [he, wordMatrix]

private theorem generator_above (M : Matrix Letter Letter ℚ) (a : Letter) :
    Above 1 (generator M a) := by
  intro m hm
  unfold generator
  rw [coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => above_smul (above_single (FreeMonoid.of i)) (M i a) m hm

theorem product_above {g : Letter → PolyWord} (hg : ∀ a, Above 1 (g a))
    (w : List Letter) : Above w.length (pathProduct g w) := by
  induction w with
  | nil => exact above_deg_zero _
  | cons a w ih =>
    change Above (w.length+1) (g a * pathProduct g w)
    simpa [Nat.add_comm] using (hg a).mul ih

/-- One extra degree in a generator error is one extra degree in
every word of generators. Order is never commuted. -/
theorem product_linear_part (σ : Letter → List Letter) (w : List Letter) :
    Above (w.length + 1)
      (pathProduct (image σ) w - pathProduct (generator (wordMatrix σ)) w) := by
  induction w with
  | nil => simpa [pathProduct] using (above_zero (α := Letter) 1)
  | cons a w ih =>
    change Above (w.length+2)
      (image σ a * pathProduct (image σ) w -
        generator (wordMatrix σ) a * pathProduct (generator (wordMatrix σ)) w)
    have h :
        image σ a * pathProduct (image σ) w -
          generator (wordMatrix σ) a * pathProduct (generator (wordMatrix σ)) w =
        (image σ a - generator (wordMatrix σ) a) * pathProduct (image σ) w +
          generator (wordMatrix σ) a *
            (pathProduct (image σ) w - pathProduct (generator (wordMatrix σ)) w) := by noncomm_ring
    rw [h]
    exact (((linear_part σ a).mul (product_above (fun b => raw_constant (σ b)) w)).mono
      (by omega)).add (((generator_above _ a).mul ih).mono (by omega))

private theorem lift_word (g : Letter → PolyWord) (w : List Letter) :
    FreeMonoid.lift g (FreeMonoid.ofList w) = pathProduct g w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, pathProduct]

theorem literalSubst_above (σ : Letter → List Letter) {d : ℕ} {p : PolyWord}
    (hp : Above d p) : Above d (literalSubst σ p) := by
  classical
  rw [literalSubst, MonoidAlgebra.lift_apply]
  unfold Finsupp.sum
  intro w hw
  rw [coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have hd : d ≤ m.toList.length := by
    by_contra! hh
    exact (Finsupp.mem_support_iff.mp hm) (hp m hh)
  have hl : Above m.toList.length (FreeMonoid.lift (image σ) m) := by
    rw [← FreeMonoid.ofList_toList m, lift_word]
    exact product_above (fun a => raw_constant (σ a)) m.toList
  exact above_smul (hl.mono hd) (p.coeff m) w hw

theorem literalSubst_linear_part (σ : Letter → List Letter) {d : ℕ} {p : PolyWord}
    (hp : Above d p) :
    Above (d+1) (literalSubst σ p - C4TensorAction.subst (wordMatrix σ) p) := by
  classical
  rw [literalSubst, C4TensorAction.subst, MonoidAlgebra.lift_apply, MonoidAlgebra.lift_apply]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  intro w hw
  rw [coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have hd : d ≤ m.toList.length := by
    by_contra! hh
    exact (Finsupp.mem_support_iff.mp hm) (hp m hh)
  have hl : Above (m.toList.length+1)
      (FreeMonoid.lift (image σ) m - FreeMonoid.lift (generator (wordMatrix σ)) m) := by
    rw [← FreeMonoid.ofList_toList m, lift_word, lift_word]
    exact product_linear_part σ m.toList
  rw [← smul_sub]
  exact above_smul (hl.mono (by omega)) (p.coeff m) w hw

noncomputable def truncLiteral (σ : Letter → List Letter) (d : ℕ) : Trunc d →+* Trunc d :=
  Ideal.Quotient.lift _ ((q d).comp (literalSubst σ).toRingHom) (by
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (literalSubst_above σ hp))

theorem truncLiteral_q (σ : Letter → List Letter) (d : ℕ) (p : PolyWord) :
    truncLiteral σ d (q d p) = q d (literalSubst σ p) := rfl

theorem truncLiteral_top (σ : Letter → List Letter) (d : ℕ) (v : TensorIndex d → ℚ) :
    truncLiteral σ d (top d v) = top d ((tensorPower (wordMatrix σ) d).toLin' v) := by
  rw [← truncSubst_top]
  change q d (literalSubst σ (embed d v)) = q d (C4TensorAction.subst (wordMatrix σ) (embed d v))
  exact (q_eq_iff d _ _).mpr (literalSubst_linear_part σ (embed_above d v))

/-- The actual raw difference vector, in the complete ordered index. -/
def defect (d : ℕ) (u v : List Letter) : TensorIndex d → ℚ :=
  fun i => (u.sublists'.count (indexWord d i) : ℚ) - (v.sublists'.count (indexWord d i) : ℚ)

theorem defect_swap (d : ℕ) (u v : List Letter) :
    defect d v u = -defect d u v := by
  funext i
  simp [defect, neg_sub]

theorem defect_top {d : ℕ} {u v : List Letter}
    (hlow : ∀ w : List Letter, w.length < d → u.sublists'.count w = v.sublists'.count w) :
    top d (defect d u v) = q d (raw u - raw v) := by
  change q d (embed d (defect d u v)) = q d (raw u - raw v)
  apply (q_eq_iff d _ _).mpr
  intro m hm
  rw [coeff_sub, Finsupp.sub_apply]
  rcases lt_or_ge m.toList.length d with hlt | hge
  · rw [embed_above d _ m hlt, raw_above_of_lower hlow m hlt, sub_zero]
  · have heq : m.toList.length = d := by omega
    obtain ⟨i, hi⟩ := indexWord_surj_length m.toList heq
    have he : m = FreeMonoid.ofList (indexWord d i) := by rw [hi, FreeMonoid.ofList_toList]
    rw [he, embed_coeff, coeff_sub, Finsupp.sub_apply, raw_coeff, raw_coeff]
    exact sub_self _

/-- Determinant-independent first layer for one word pair.
All lower coefficients (not just unordered Parikh counts) must agree. -/
theorem substitute_defect (σ : Letter → List Letter) {d : ℕ} {u v : List Letter}
    (hlow : ∀ w : List Letter, w.length < d → u.sublists'.count w = v.sublists'.count w) :
    defect d (u.flatMap σ) (v.flatMap σ) = (tensorPower (wordMatrix σ) d).toLin' (defect d u v) := by
  have hlow' : Above d (raw (u.flatMap σ) - raw (v.flatMap σ)) := by
    rw [← literalSubst_raw, ← literalSubst_raw, ← map_sub]
    exact literalSubst_above σ (raw_above_of_lower hlow)
  have hcount : ∀ w : List Letter, w.length < d →
      (u.flatMap σ).sublists'.count w = (v.flatMap σ).sublists'.count w := by
    intro w hw
    have h := hlow' (FreeMonoid.ofList w) (by simpa using hw)
    rw [coeff_sub, Finsupp.sub_apply, raw_coeff, raw_coeff, sub_eq_zero] at h
    exact_mod_cast h
  apply top_injective d
  rw [defect_top hcount, ← truncLiteral_top, defect_top hlow, truncLiteral_q]
  congr 1
  rw [map_sub, literalSubst_raw, literalSubst_raw]

end Psc.C4RawLeadingDefect
