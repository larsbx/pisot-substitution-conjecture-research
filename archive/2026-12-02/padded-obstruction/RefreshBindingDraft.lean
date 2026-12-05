/- Candidate only, outside the governed proof bank. Compile after LeadingCoefficientDraft.
   Refresh binding: for any endomorphism `φ` of the free group, the leading coefficient of `φ g`
   is the ordered tensor of the abelianized incidence of `φ`, applied to that of `g`. -/
import LeadingCoefficientDraft

namespace Psc.RefreshBindingDraft
open Matrix Psc.CutBandDraft Psc.PaddedObstructionDraft Psc.LeadingCoefficientDraft

variable {α : Type*} [DecidableEq α]

/-! ### Words of a given length -/

section Words
variable [Fintype α]

/-- All words of length `k`. -/
def wordsOf : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => (Finset.univ ×ˢ wordsOf k).image fun p => p.1 :: p.2

theorem mem_wordsOf : ∀ {k : ℕ} {u : List α}, u ∈ wordsOf k ↔ u.length = k
  | 0, u => by cases u <;> simp [wordsOf]
  | k + 1, [] => by simp [wordsOf]
  | k + 1, a :: u => by simp [wordsOf, mem_wordsOf]

theorem sum_wordsOf_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : List α → M) :
    ∑ u ∈ wordsOf (k + 1), f u = ∑ a, ∑ u ∈ wordsOf k, f (a :: u) := by
  rw [wordsOf, Finset.sum_image (by
    intro p _ q _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2), Finset.sum_product]

end Words

/-! ### Tight paths through strictly upper triangular factors -/

theorem band_tight_mul {n p q : ℕ} {A B : Mat ℚ n} (hA : Band p A) (hB : Band q B)
    (i t j : Cut n) (hit : t.val = i.val + p) (htj : j.val = t.val + q) :
    (A * B) i j = A i t * B t j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · intro u _ hne
    have hv : u.val ≠ t.val := fun e => hne (Fin.ext e)
    by_cases h : u.val < t.val
    · rw [hA i u (by omega), zero_mul]
    · rw [hB u j (by omega), mul_zero]
  · simp

/-- The corner of a product of `k` strictly upper triangular factors across `k` cuts is the
product of their first superdiagonal entries. -/
theorem band_tight_prod {ι : Type*} {n : ℕ} (F : ι → Mat ℚ n) (hF : ∀ a, Band 1 (F a))
    (u : List ι) (i j : Cut n) (hij : j.val = i.val + u.length) :
    ((u.map F).prod) i j = pathWeight F i.val u := by
  induction u generalizing i j with
  | nil =>
    have he : j = i := Fin.ext (by simpa using hij)
    subst j
    simp [pathWeight, Matrix.one_apply]
  | cons a u ih =>
    let t : Cut n := ⟨i.val + 1, by have := j.isLt; simp at hij; omega⟩
    have htj : j.val = t.val + u.length := by simp only [List.length_cons] at hij; simp [t]; omega
    simp only [List.map_cons, List.prod_cons, pathWeight]
    rw [band_tight_mul (hF a) (band_prod F hF u) i t j rfl htj, ih t j htj]
    simp [step, t, t.isLt]

/-! ### The coefficient expansion of any unitriangular representation -/

theorem coeff_of_mul_cons (a b : α) (h : FreeGroup α) (u : List α) :
    coeff (FreeGroup.of a * h) (b :: u) = coeff h (b :: u) + if b = a then coeff h u else 0 := by
  have h1 : (1 : Cut (b :: u).length) ≤ Fin.last _ := Fin.le_def.mpr (by simp)
  have he := E_entry (b :: u) h 1 (Fin.last _) h1
  have hs : sub (b :: u) (1 : Cut (b :: u).length).val
      ((Fin.last _ : Cut (b :: u).length).val - (1 : Cut (b :: u).length).val) = u := by
    simp [LeadingCoefficientDraft.sub]
  rw [hs] at he
  unfold coeff
  rw [map_mul, Units.val_mul, E_of, letter_val, add_mul, one_mul, Matrix.add_apply,
    Matrix.mul_apply, Finset.sum_eq_single (1 : Cut (b :: u).length)]
  · rw [he]
    by_cases hb : b = a <;> simp [shift, hb] <;> rfl
  · intro t _ ht
    have hn : ¬ (t.val = (0 : Cut (b :: u).length).val + 1 ∧
        (b :: u)[(0 : Cut (b :: u).length).val]? = some a) :=
      fun e => ht (Fin.ext (by rw [e.1]; simp))
    simp only [shift]
    rw [if_neg hn, zero_mul]
  · simp

theorem coeff_of_mul_nil (a : α) (h : FreeGroup α) :
    coeff (FreeGroup.of a * h) [] = coeff h [] := by
  rw [coeff_nil, coeff_nil]

section Series
variable [Fintype α] {n : ℕ}

/-- The degree-`k` part of a coefficient function, evaluated at the letters `N`. -/
def grade (N : α → Mat ℚ n) (c : List α → ℚ) (k : ℕ) : Mat ℚ n :=
  ∑ u ∈ wordsOf k, c u • (u.map N).prod

/-- The coefficient function evaluated at `N`, through the band cap. -/
def series (N : α → Mat ℚ n) (c : List α → ℚ) : Mat ℚ n :=
  ∑ k ∈ Finset.range (n + 1), grade N c k

theorem grade_zero (N : α → Mat ℚ n) (c : List α → ℚ) : grade N c 0 = c [] • 1 := by
  simp [grade, wordsOf]

theorem grade_of_mul (N : α → Mat ℚ n) (a : α) (h : FreeGroup α) (k : ℕ) :
    grade N (coeff (FreeGroup.of a * h)) (k + 1) =
      grade N (coeff h) (k + 1) + N a * grade N (coeff h) k := by
  simp only [grade, sum_wordsOf_succ, coeff_of_mul_cons, add_smul, Finset.sum_add_distrib,
    List.map_cons, List.prod_cons, Finset.mul_sum, mul_smul_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [ite_smul]

theorem mul_grade_top (N : α → Mat ℚ n) (hN : ∀ a, Band 1 (N a)) (a : α) (c : List α → ℚ) :
    N a * grade N c n = 0 := by
  rw [grade, Finset.mul_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [mul_smul_comm, ← List.prod_cons, ← List.map_cons,
    prod_zero_of_cap N hN (a :: u) (by simp [mem_wordsOf.mp hu]), smul_zero]

/-- Left multiplication by a positive letter. -/
theorem series_of_mul (N : α → Mat ℚ n) (hN : ∀ a, Band 1 (N a)) (a : α) (h : FreeGroup α) :
    series N (coeff (FreeGroup.of a * h)) = (1 + N a) * series N (coeff h) := by
  have h1 : series N (coeff (FreeGroup.of a * h)) = ∑ k ∈ Finset.range n,
      (grade N (coeff h) (k + 1) + N a * grade N (coeff h) k) + grade N (coeff h) 0 := by
    rw [series, Finset.sum_range_succ']
    simp only [grade_of_mul, grade_zero, coeff_of_mul_nil]
  have h2 : series N (coeff h) =
      ∑ k ∈ Finset.range n, grade N (coeff h) (k + 1) + grade N (coeff h) 0 :=
    Finset.sum_range_succ' _ _
  have h3 : N a * series N (coeff h) = ∑ k ∈ Finset.range n, N a * grade N (coeff h) k := by
    rw [series, Finset.sum_range_succ, mul_add, mul_grade_top N hN, add_zero, Finset.mul_sum]
  rw [h1, add_mul, one_mul, h3, h2, Finset.sum_add_distrib]
  abel

theorem series_one (N : α → Mat ℚ n) : series N (coeff (1 : FreeGroup α)) = 1 := by
  rw [series, Finset.sum_range_succ', grade_zero, coeff_nil, one_smul, add_eq_right]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun u hu => ?_
  rw [coeff_one (by rw [mem_wordsOf.mp hu]; omega), zero_smul]

/-- **Expansion.** A representation of the free group by unitriangular matrices is the
evaluation of the coefficients at its letters minus one. -/
theorem expand (ψ : FreeGroup α →* (Mat ℚ n)ˣ)
    (hN : ∀ a, Band 1 ((ψ (FreeGroup.of a) : Mat ℚ n) - 1)) (g : FreeGroup α) :
    (ψ g : Mat ℚ n) = series (fun a => (ψ (FreeGroup.of a) : Mat ℚ n) - 1) (coeff g) := by
  set N : α → Mat ℚ n := fun a => (ψ (FreeGroup.of a) : Mat ℚ n) - 1
  have hOf : ∀ a, (ψ (FreeGroup.of a) : Mat ℚ n) = 1 + N a := fun a => by simp [N]
  suffices H : ∀ L, (ψ (FreeGroup.mk L) : Mat ℚ n) = series N (coeff (FreeGroup.mk L)) by
    rw [← FreeGroup.mk_toWord (x := g)]
    exact H _
  intro L
  induction L with
  | nil =>
    rw [show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl, map_one, Units.val_one]
    exact (series_one N).symm
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    rw [show FreeGroup.mk ((a, b) :: L) = FreeGroup.mk [(a, b)] * FreeGroup.mk L by
      rw [FreeGroup.mul_mk]; rfl]
    cases b with
    | true =>
      change (ψ (FreeGroup.of a * FreeGroup.mk L) : Mat ℚ n) =
        series N (coeff (FreeGroup.of a * FreeGroup.mk L))
      rw [map_mul, Units.val_mul, ih, series_of_mul N hN, hOf]
    | false =>
      have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]
        rfl
      have hx := series_of_mul N hN a ((FreeGroup.of a)⁻¹ * FreeGroup.mk L)
      rw [mul_inv_cancel_left] at hx
      rw [hinv, map_mul, map_inv, Units.val_mul, ih, hx, ← hOf, ← mul_assoc, Units.inv_mul,
        one_mul]

end Series

/-! ### Endomorphisms: the refresh -/

/-- The abelianized incidence of `φ`: `inc φ b a` is the exponent sum of `b` in `φ a`. -/
noncomputable def inc (φ : FreeGroup α →* FreeGroup α) (b a : α) : ℚ :=
  coeff (φ (FreeGroup.of a)) [b]

/-- The letters of the refresh on the target `w`: `E w (φ a) − 1`. -/
noncomputable def refreshLetter (φ : FreeGroup α →* FreeGroup α) (w : List α) (a : α) :
    Mat ℚ w.length :=
  (E w (φ (FreeGroup.of a)) : Mat ℚ w.length) - 1

theorem refreshLetter_band (φ : FreeGroup α →* FreeGroup α) (w : List α) (a : α) :
    Band 1 (refreshLetter φ w a) :=
  E_sub_one_band w _

/-- Ordered tensor entry of `M`: input word `u`, output word `v`. -/
def tw (M : α → α → ℚ) : List α → List α → ℚ
  | [], [] => 1
  | a :: u, b :: v => M b a * tw M u v
  | _, _ => 0

omit [DecidableEq α] in
theorem take_one_drop {w : List α} {i : ℕ} (hi : i < w.length) : (w.drop i).take 1 = [w[i]] := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem step_refreshLetter (φ : FreeGroup α →* FreeGroup α) (w : List α) (a : α) (i : ℕ)
    (hi : i < w.length) : step (refreshLetter φ w) a i = inc φ w[i] a := by
  have hb : i + 1 < w.length + 1 := by omega
  let ci : Cut w.length := ⟨i, by omega⟩
  let cj : Cut w.length := ⟨i + 1, hb⟩
  have hle : ci ≤ cj := Fin.le_def.mpr (by simp [ci, cj])
  have hne : ci ≠ cj := fun e => by have := congrArg Fin.val e; simp [ci, cj] at this
  have he := E_entry w (φ (FreeGroup.of a)) ci cj hle
  have hs : sub w ci.val (cj.val - ci.val) = [w[i]] := by
    simp only [LeadingCoefficientDraft.sub, ci, cj, Nat.add_sub_cancel_left]
    exact take_one_drop hi
  rw [hs] at he
  simp only [step, dif_pos hb, refreshLetter, Matrix.sub_apply]
  change (E w (φ (FreeGroup.of a)) : Mat ℚ w.length) ci cj - (1 : Mat ℚ w.length) ci cj = _
  rw [he, Matrix.one_apply_ne hne, sub_zero, inc]

theorem pathWeight_refresh (φ : FreeGroup α →* FreeGroup α) (w : List α) :
    ∀ (u : List α) (i : ℕ), i + u.length = w.length →
      pathWeight (refreshLetter φ w) i u = tw (inc φ) u (w.drop i)
  | [], i, h => by
    rw [List.drop_eq_nil_of_le (by simp at h; omega)]
    rfl
  | a :: u, i, h => by
    have hi : i < w.length := by simp at h; omega
    rw [List.drop_eq_getElem_cons hi, pathWeight, tw,
      step_refreshLetter φ w a i hi, pathWeight_refresh φ w u (i + 1) (by simp at h; omega)]

variable [Fintype α]

/-- **Coefficient expansion of `φ g`.** Every coefficient of `φ g` is a combination of
coefficients of `g` of at most the same degree. -/
theorem coeff_map_expand (φ : FreeGroup α →* FreeGroup α) (g : FreeGroup α) (w : List α) :
    coeff (φ g) w = ∑ k ∈ Finset.range (w.length + 1), ∑ u ∈ wordsOf k,
      coeff g u * ((u.map (refreshLetter φ w)).prod) 0 (Fin.last _) := by
  have h := expand ((E w).comp φ) (fun a => refreshLetter_band φ w a) g
  unfold coeff
  rw [show (E w (φ g) : Mat ℚ w.length) = ((E w).comp φ g : Mat ℚ w.length) from rfl, h]
  simp only [series, grade, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem refresh_low_term (φ : FreeGroup α →* FreeGroup α) {g : FreeGroup α} {w : List α}
    {d : ℕ} (hw : 0 < w.length) (hg : Low g d) (k : ℕ) (hk : k < d) (u : List α)
    (hu : u ∈ wordsOf k) :
    coeff g u * ((u.map (refreshLetter φ w)).prod) 0 (Fin.last _) = 0 := by
  have hl := mem_wordsOf.mp hu
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [List.length_eq_zero_iff.mp hl]
    simp [Matrix.one_apply_ne (zero_ne_last hw)]
  · rw [hg u (by omega) (by omega), zero_mul]

/-- The refresh keeps the low coefficients zero. -/
theorem low_map (φ : FreeGroup α →* FreeGroup α) {g : FreeGroup α} {d : ℕ} (hg : Low g d) :
    Low (φ g) d := by
  intro w hw hlt
  rw [coeff_map_expand]
  exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun u hu =>
    refresh_low_term φ hw hg k (by have := Finset.mem_range.mp hk; omega) u hu

/-- **Refresh binding.** At the leading degree, the coefficient vector of `φ g` is the ordered
tensor of the abelianized incidence of `φ` applied to that of `g`. -/
theorem map_leading (φ : FreeGroup α →* FreeGroup α) {g : FreeGroup α} {w : List α}
    (hw : 0 < w.length) (hg : Low g w.length) :
    coeff (φ g) w = ∑ u ∈ wordsOf w.length, coeff g u * tw (inc φ) u w := by
  rw [coeff_map_expand, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hl := mem_wordsOf.mp hu
    rw [band_tight_prod _ (refreshLetter_band φ w) u 0 (Fin.last _) (by simp [hl]), Fin.val_zero,
      pathWeight_refresh φ w u 0 (by simp [hl]), List.drop_zero]
  · exact fun k hk => Finset.sum_eq_zero fun u hu =>
      refresh_low_term φ hw hg k (Finset.mem_range.mp hk) u hu

/-- The leading coefficient vector, transported one step. -/
noncomputable def refresh (φ : FreeGroup α →* FreeGroup α) (c : List α → ℚ) (w : List α) : ℚ :=
  ∑ u ∈ wordsOf w.length, c u * tw (inc φ) u w

/-- **Iterated refresh.** For `g` without coefficients below degree `d > 0`, so is `φ^[p] g`,
and its degree-`d` coefficients are the `p`-fold refresh of those of `g`. -/
theorem iterate_leading (φ : FreeGroup α →* FreeGroup α) {g : FreeGroup α} {d : ℕ}
    (hd : 0 < d) (hg : Low g d) (p : ℕ) :
    Low (φ^[p] g) d ∧
      ∀ w : List α, w.length = d → coeff (φ^[p] g) w = (refresh φ)^[p] (coeff g) w := by
  induction p with
  | zero => exact ⟨hg, fun w _ => rfl⟩
  | succ p ih =>
    obtain ⟨hl, hc⟩ := ih
    refine ⟨by rw [Function.iterate_succ_apply']; exact low_map φ hl, fun w hw => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_leading φ (hw ▸ hd) (hw ▸ hl), refresh]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hc u ((mem_wordsOf.mp hu).trans hw)]

end Psc.RefreshBindingDraft
