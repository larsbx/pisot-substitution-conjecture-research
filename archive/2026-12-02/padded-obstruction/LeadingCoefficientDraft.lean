/- Candidate only, outside the governed proof bank. Compile after FreeGroupBindingDraft.
   The minimal homogeneous coefficient of a free-group element, read from cut matrices:
   the coefficient of a word `v` is the extreme corner of the evaluation on the target `v`. -/
import FreeGroupBindingDraft

namespace Psc.LeadingCoefficientDraft
open Matrix Psc.CutBandDraft Psc.SignedRunDetectorDraft Psc.LiteralRunBindingDraft
  Psc.FreeGroupBindingDraft

/-! ### Bands and the corner -/

section Band
variable {n : ℕ}

theorem band_add {k : ℕ} {A B : Mat ℚ n} (hA : Band k A) (hB : Band k B) : Band k (A + B) :=
  fun i j h => by rw [Matrix.add_apply, hA i j h, hB i j h, add_zero]

theorem band_mono {k l : ℕ} {A : Mat ℚ n} (hA : Band k A) (hl : l ≤ k) : Band l A :=
  fun i j h => hA i j (by omega)

theorem corner_band (hn : 0 < n) (c : ℚ) : Band 1 (corner n c) := by
  intro i j h
  simp only [corner]
  exact if_neg fun e => by omega

theorem corner_add (c c' : ℚ) : corner n c + corner n c' = corner n (c + c') := by
  ext i j
  simp only [Matrix.add_apply, corner]
  split_ifs <;> simp

theorem corner_zero : corner n (0 : ℚ) = 0 := by
  ext i j
  simp [corner]

theorem one_add_corner_mul (hn : 0 < n) (c c' : ℚ) :
    (1 + corner n c) * (1 + corner n c') = 1 + corner n (c + c') := by
  rw [← corner_add]
  simp only [add_mul, mul_add, one_mul, mul_one, corner_mul_strict c (corner_band hn c'), add_zero]
  abel

theorem zero_ne_last (hn : 0 < n) : (0 : Cut n) ≠ Fin.last n := fun e => by
  have := congrArg Fin.val e
  simp at this
  omega

/-- The corner entry of `1 + c·corner` is `c`. -/
theorem one_add_corner_read (hn : 0 < n) (c : ℚ) :
    (1 + corner n c) 0 (Fin.last n) = c := by
  simp [Matrix.add_apply, corner, Matrix.one_apply_ne (zero_ne_last hn)]

end Band

/-! ### The cut-matrix evaluation on an arbitrary target -/

variable {α : Type*} [DecidableEq α]

theorem shift_band (v : List α) (a : α) : Band 1 (shift (R := ℚ) v a) := by
  intro i j h
  simp only [shift]
  exact if_neg fun e => absurd e.1 (by omega)

theorem band_neg {n : ℕ} {k : ℕ} {A : Mat ℚ n} (hA : Band k A) : Band k (-A) :=
  fun i j h => by rw [Matrix.neg_apply, hA i j h, neg_zero]

/-- The band cap: a strictly upper triangular matrix is nilpotent. -/
theorem pow_cap {n : ℕ} {A : Mat ℚ n} (hA : Band 1 A) : A ^ (n + 1) = 0 := by
  have h := prod_zero_of_cap (fun _ : Unit => A) (fun _ => hA) (List.replicate (n + 1) ())
    (by simp)
  simpa [List.map_replicate, List.prod_replicate] using h

theorem geom_left {n : ℕ} (X : Mat ℚ n) (m : ℕ) :
    (1 + X) * ∑ k ∈ Finset.range m, (-X) ^ k = 1 - (-X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    generalize (-X) ^ m = Y
    noncomm_ring

theorem geom_right {n : ℕ} (X : Mat ℚ n) (m : ℕ) :
    (∑ k ∈ Finset.range m, (-X) ^ k) * (1 + X) = 1 - (-X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    generalize (-X) ^ m = Y
    noncomm_ring

/-- The letter unit `1 + X_a` on any target, with the finite geometric inverse. -/
def letter (v : List α) (a : α) : (Mat ℚ v.length)ˣ where
  val := 1 + shift v a
  inv := ∑ k ∈ Finset.range (v.length + 1), (-shift v a) ^ k
  val_inv := by rw [geom_left, pow_cap (band_neg (shift_band v a)), sub_zero]
  inv_val := by rw [geom_right, pow_cap (band_neg (shift_band v a)), sub_zero]

theorem letter_val (v : List α) (a : α) : (letter v a : Mat ℚ v.length) = 1 + shift v a := rfl

theorem band_pow {n : ℕ} {A : Mat ℚ n} (hA : Band 0 A) (k : ℕ) : Band 0 (A ^ k) := by
  induction k with
  | zero => exact band_one n
  | succ k ih => rw [pow_succ]; exact band_mul ih hA

theorem band_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Mat ℚ n}
    (hf : ∀ k ∈ s, Band 0 (f k)) : Band 0 (∑ k ∈ s, f k) :=
  Finset.sum_induction _ (Band 0) (fun _ _ => band_add) (fun i j _ => rfl) hf

/-- The evaluation on the target `v`. Unlike `evalHom`, `v` may repeat letters. -/
noncomputable def E (v : List α) : FreeGroup α →* (Mat ℚ v.length)ˣ :=
  FreeGroup.lift (letter v)

theorem E_of (v : List α) (a : α) : E v (FreeGroup.of a) = letter v a := FreeGroup.lift_apply_of

/-- **The coefficient of the word `v` in `g`**: the extreme corner of its evaluation on `v`.
All contributions of the signed letters to the monomial `X_v` are aggregated there. -/
noncomputable def coeff (g : FreeGroup α) (v : List α) : ℚ :=
  (E v g : Mat ℚ v.length) 0 (Fin.last _)

/-- On a target without repeats, `E` is the literal evaluation `evalHom`. -/
theorem E_eq_evalHom (v : List α) (h : NoRepeat v) : E v = evalHom v h :=
  FreeGroup.ext_hom _ _ fun a => Units.ext (by
    rw [E_of, evalHom, FreeGroup.lift_apply_of, letter_val, letterUnit_val]
    simp [letterValue])

/-! ### Upper triangularity -/

/-- Every evaluation and its inverse are upper triangular. -/
theorem E_band_both (v : List α) (g : FreeGroup α) :
    Band 0 (E v g : Mat ℚ v.length) ∧ Band 0 ((E v g)⁻¹ : (Mat ℚ v.length)ˣ).val := by
  induction g using FreeGroup.induction_on with
  | one => simp only [map_one, inv_one, Units.val_one]; exact ⟨band_one _, band_one _⟩
  | of a =>
    rw [E_of]
    refine ⟨band_add (band_one _) (band_mono (shift_band v a) (Nat.zero_le _)), ?_⟩
    change Band 0 (∑ k ∈ Finset.range (v.length + 1), (-shift (R := ℚ) v a) ^ k)
    exact band_sum _ fun k _ => band_pow (band_mono (band_neg (shift_band v a)) (Nat.zero_le _)) k
  | inv_of a h => rw [map_inv, inv_inv]; exact ⟨h.2, h.1⟩
  | mul a b ha hb =>
    rw [map_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact ⟨band_mul ha.1 hb.1, band_mul hb.2 ha.2⟩

theorem E_band (v : List α) (g : FreeGroup α) : Band 0 (E v g : Mat ℚ v.length) :=
  (E_band_both v g).1

/-! ### Restriction to a factor of the target -/

/-- The factor of `v` of length at most `m` starting at cut `i`. -/
def sub (v : List α) (i m : ℕ) : List α := (v.drop i).take m

theorem length_sub (v : List α) (i m : ℕ) : (sub v i m).length = min m (v.length - i) := by
  simp [sub]

/-- The cuts `i, i+1, …` of `v` that bound the factor `sub v i m`. -/
def slot (v : List α) (i : Cut v.length) (m : ℕ) : Cut (sub v i m).length → Cut v.length :=
  fun k => ⟨i.val + k.val, by
    have := k.isLt; have := i.isLt; have := length_sub v i m; omega⟩

theorem slot_val (v : List α) (i : Cut v.length) (m : ℕ) (k : Cut (sub v i m).length) :
    (slot v i m k).val = i.val + k.val := rfl

theorem getElem?_sub (v : List α) (i m k : ℕ) :
    (sub v i m)[k]? = if k < m then v[i + k]? else none := by
  unfold sub
  rw [List.getElem?_take, List.getElem?_drop]

theorem slot_injective (v : List α) (i : Cut v.length) (m : ℕ) :
    Function.Injective (slot v i m) := fun a b h => Fin.ext (by
  have := congrArg Fin.val h
  simp only [slot_val] at this
  omega)

/-- Restriction to an interval of cuts is multiplicative on upper triangular matrices. -/
theorem restrict_mul (v : List α) (i : Cut v.length) (m : ℕ) {A B : Mat ℚ v.length}
    (hA : Band 0 A) (hB : Band 0 B) :
    (A * B).submatrix (slot v i m) (slot v i m) =
      A.submatrix (slot v i m) (slot v i m) * B.submatrix (slot v i m) (slot v i m) := by
  ext k l
  simp only [submatrix_apply, mul_apply]
  have e := Finset.sum_map Finset.univ ⟨_, slot_injective v i m⟩
    (fun t => A (slot v i m k) t * B t (slot v i m l))
  simp only [Function.Embedding.coeFn_mk] at e
  rw [← e]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
  rcases lt_or_ge t.val (i.val + k.val) with h | h
  · rw [hA _ _ (by rw [slot_val]; omega), zero_mul]
  rcases lt_or_ge (i.val + l.val) t.val with h' | h'
  · rw [hB _ _ (by rw [slot_val]; omega), mul_zero]
  · exact absurd (Finset.mem_map.mpr ⟨⟨t.val - i.val, by have := l.isLt; omega⟩,
      Finset.mem_univ _, Fin.ext (by simp only [Function.Embedding.coeFn_mk, slot_val]; omega)⟩) ht

theorem restrict_one (v : List α) (i : Cut v.length) (m : ℕ) :
    (1 : Mat ℚ v.length).submatrix (slot v i m) (slot v i m) = 1 := by
  exact submatrix_one _ (slot_injective v i m)

theorem restrict_shift (v : List α) (i : Cut v.length) (m : ℕ) (a : α) :
    (shift (R := ℚ) v a).submatrix (slot v i m) (slot v i m) = shift (sub v i m) a := by
  ext k l
  have hl : l.val ≤ min m (v.length - i.val) := by
    have := l.isLt; have := length_sub v i m; omega
  rw [submatrix_apply]
  simp only [shift, slot_val]
  by_cases h : l.val = k.val + 1
  · rw [getElem?_sub, if_pos (show k.val < m by omega)]
    simp [h, Nat.add_assoc]
  · have h1 : ¬ (i.val + l.val = i.val + k.val + 1) := fun e => h (by omega)
    simp [h1, h]

/-- **Restriction.** The evaluation on `v`, restricted to the cuts of a factor, is the
evaluation on that factor. -/
theorem restrict_E (v : List α) (i : Cut v.length) (m : ℕ) (g : FreeGroup α) :
    (E v g : Mat ℚ v.length).submatrix (slot v i m) (slot v i m) =
      (E (sub v i m) g : Mat ℚ (sub v i m).length) := by
  induction g using FreeGroup.induction_on with
  | one => simp only [map_one, Units.val_one, restrict_one]
  | of a =>
    rw [E_of, E_of, letter_val, letter_val, ← restrict_one v i m, ← restrict_shift v i m a]
    rfl
  | inv_of a h =>
    rw [map_inv, map_inv]
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [← h, ← restrict_mul v i m (E_band_both v _).2 (E_band_both v _).1, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, restrict_one]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, restrict_mul v i m (E_band v a)
      (E_band v b), ha, hb]

theorem E_nil (g : FreeGroup α) : E ([] : List α) g = 1 := by
  have h : E ([] : List α) = 1 := FreeGroup.ext_hom _ _ fun a => Units.ext (by
    rw [E_of, letter_val, MonoidHom.one_apply, Units.val_one]
    ext i j
    simp [shift])
  rw [h, MonoidHom.one_apply]

theorem coeff_nil (g : FreeGroup α) : coeff g [] = 1 := by
  simp [coeff, E_nil]

/-- **Entries are coefficients.** Above the diagonal, the entry `(i, j)` of the evaluation on
`v` is the coefficient of the factor of `v` between those cuts. -/
theorem E_entry (v : List α) (g : FreeGroup α) (i j : Cut v.length) (hij : i ≤ j) :
    (E v g : Mat ℚ v.length) i j = coeff g (sub v i (j.val - i.val)) := by
  have h := congrFun (congrFun (restrict_E v i (j.val - i.val) g) 0) (Fin.last _)
  rw [submatrix_apply] at h
  have hj := j.isLt
  have hij' : i.val ≤ j.val := hij
  have h0 : slot v i (j.val - i.val) 0 = i := Fin.ext (by simp [slot_val])
  have hl : slot v i (j.val - i.val) (Fin.last _) = j := Fin.ext (by
    rw [slot_val, Fin.val_last, length_sub]
    omega)
  rw [h0, hl] at h
  exact h

theorem length_sub_entry (v : List α) (i j : Cut v.length) (hij : i ≤ j) :
    (sub v i (j.val - i.val)).length = j.val - i.val := by
  have hj := j.isLt
  rw [length_sub]
  omega

/-- The evaluation is unitriangular. -/
theorem E_sub_one_band (v : List α) (g : FreeGroup α) :
    Band 1 ((E v g : Mat ℚ v.length) - 1) := by
  intro i j h
  rw [Matrix.sub_apply]
  rcases lt_or_ge j i with h' | h'
  · rw [E_band v g i j (by simpa using h'), Matrix.one_apply_ne (ne_of_lt h').symm, sub_zero]
  · have e : i = j := le_antisymm h' (Fin.le_def.mpr (by omega))
    subst e
    rw [E_entry v g i i le_rfl, Nat.sub_self]
    simp [sub, coeff_nil]

/-! ### Low coefficients and the leading form -/

/-- All coefficients of positive degree below `d` vanish. -/
def Low (g : FreeGroup α) (d : ℕ) : Prop :=
  ∀ u : List α, 0 < u.length → u.length < d → coeff g u = 0

theorem Low.mono {g : FreeGroup α} {d e : ℕ} (h : Low g d) (he : e ≤ d) : Low g e :=
  fun u hu hlt => h u hu (by omega)

/-- **Leading form.** If the coefficients of `g` vanish below the length of `v`, its evaluation
on `v` is the identity plus its coefficient at `v` in the extreme corner. -/
theorem E_leading {g : FreeGroup α} {v : List α} (hv : 0 < v.length) (hg : Low g v.length) :
    (E v g : Mat ℚ v.length) = 1 + corner v.length (coeff g v) := by
  ext i j
  simp only [Matrix.add_apply, corner]
  rcases lt_or_ge j i with h | h
  · have h' : j.val < i.val := h
    rw [E_band v g i j (by simpa using h'), Matrix.one_apply_ne (ne_of_lt h).symm,
      if_neg fun e => by omega, add_zero]
  have hij : i.val ≤ j.val := h
  have hj := j.isLt
  rw [E_entry v g i j h]
  by_cases e : i = j
  · subst e
    rw [Nat.sub_self, Matrix.one_apply_eq, if_neg fun e => by omega, add_zero]
    simp [sub, coeff_nil]
  have e' : i.val ≠ j.val := fun h => e (Fin.ext h)
  rw [Matrix.one_apply_ne e, zero_add]
  by_cases c : i.val = 0 ∧ j.val = v.length
  · rw [if_pos c, c.1, c.2, Nat.sub_zero]
    simp [sub]
  · rw [if_neg c]
    exact hg _ (by rw [length_sub_entry v i j h]; omega)
      (by rw [length_sub_entry v i j h]; omega)

/-- Conjugation fixes the leading coefficient: the corner commutes with unitriangular matrices. -/
theorem coeff_conj (h g : FreeGroup α) {v : List α} (hv : 0 < v.length)
    (hg : Low g v.length) : coeff (h * g * h⁻¹) v = coeff g v := by
  have hc := corner_commutes_unitriangular (coeff g v) (E_sub_one_band v h)
  rw [show (1 : Mat ℚ v.length) + ((E v h : Mat ℚ v.length) - 1) = E v h by abel] at hc
  have key : (E v (h * g * h⁻¹) : Mat ℚ v.length) = 1 + corner v.length (coeff g v) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, E_leading hv hg, ← hc,
      mul_assoc, Units.mul_inv, mul_one]
  rw [coeff, key, one_add_corner_read hv]

theorem coeff_mul {g g' : FreeGroup α} {v : List α} (hv : 0 < v.length)
    (hg : Low g v.length) (hg' : Low g' v.length) :
    coeff (g * g') v = coeff g v + coeff g' v := by
  rw [coeff, map_mul, Units.val_mul, E_leading hv hg, E_leading hv hg', one_add_corner_mul hv,
    one_add_corner_read hv]

theorem coeff_inv {g : FreeGroup α} {v : List α} (hv : 0 < v.length) (hg : Low g v.length) :
    coeff g⁻¹ v = -coeff g v := by
  have h : (E v g : Mat ℚ v.length) * (1 + corner v.length (-coeff g v)) = 1 := by
    rw [E_leading hv hg, one_add_corner_mul hv, add_neg_cancel, corner_zero, add_zero]
  rw [coeff, map_inv, Units.inv_eq_of_mul_eq_one_right h, one_add_corner_read hv]

theorem coeff_one {v : List α} (hv : 0 < v.length) : coeff (1 : FreeGroup α) v = 0 := by
  simp [coeff, Matrix.one_apply_ne (zero_ne_last hv)]

/-- **Dimension subgroups.** The elements with no coefficient of positive degree below `d`
form a normal subgroup. -/
def dimSub (d : ℕ) : Subgroup (FreeGroup α) where
  carrier := {g | Low g d}
  one_mem' := fun u hu _ => coeff_one hu
  mul_mem' := fun {g g'} hg hg' u hu hlt => by
    rw [coeff_mul hu (hg.mono hlt.le) (hg'.mono hlt.le), hg u hu hlt, hg' u hu hlt, add_zero]
  inv_mem' := fun {g} hg u hu hlt => by
    rw [coeff_inv hu (hg.mono hlt.le), hg u hu hlt, neg_zero]

theorem dimSub_normal (d : ℕ) : (dimSub (α := α) d).Normal :=
  ⟨fun g hg h u hu hlt => by rw [coeff_conj h g hu (hg.mono hlt.le)]; exact hg u hu hlt⟩

theorem coeff_pow {g : FreeGroup α} {v : List α} (hv : 0 < v.length) (hg : Low g v.length)
    (k : ℕ) : coeff (g ^ k) v = k * coeff g v := by
  induction k with
  | zero => rw [pow_zero, coeff_one hv, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hk : Low (g ^ k) v.length := (dimSub (α := α) v.length).pow_mem hg k
    rw [pow_succ, coeff_mul hv hk hg, ih, Nat.cast_succ, add_mul, one_mul]

/-! ### The band cap and the minimal degree -/

/-- At the cut word, the coefficient is the product of the signed run exponents. -/
theorem coeff_cutWord (g : FreeGroup α) :
    coeff g (cutWord g) = ((compress g.toWord).map weight).prod := by
  have hr := reduced_toWord g
  have hm : Matches (cutWord g) 0 ((((compress g.toWord).map weighted)).map Prod.fst) := by
    simpa [cutWord, labels, weighted, List.map_map, Function.comp_def] using
      matches_self (cutWord g)
  have hc := run_corner (cutWord g) ((compress g.toWord).map weighted)
    (by simp [cutWord, labels]) hm
  rw [coeff, E_eq_evalHom _ (cutWord_noRepeat g), evalHom_apply, eval_unit_val]
  rw [show eval (letterValue (cutWord g)) g.toWord =
      (((compress g.toWord).map weighted).map (factor (cutWord g))).prod from
    literal_binding g.toWord hr, hc]
  simp [weighted, List.map_map, Function.comp_def]

/-- A nontrivial element has a nonzero coefficient of positive degree at most its number of
runs. -/
theorem exists_coeff_ne_zero {g : FreeGroup α} (hg : g ≠ 1) :
    ∃ u : List α, 0 < u.length ∧ u.length ≤ (cutWord g).length ∧ coeff g u ≠ 0 := by
  have hne := evalHom_ne_one hg
  rw [← E_eq_evalHom] at hne
  by_contra hall
  push Not at hall
  apply hne
  apply Units.ext
  ext i j
  rw [Units.val_one]
  rcases lt_or_ge j i with h | h
  · rw [E_band _ g i j (by simpa using h), Matrix.one_apply_ne (ne_of_lt h).symm]
  have hj := j.isLt
  have hij : i.val ≤ j.val := h
  rw [E_entry _ g i j h]
  by_cases e : i = j
  · subst e
    rw [Nat.sub_self, Matrix.one_apply_eq]
    simp [sub, coeff_nil]
  have e' : i.val ≠ j.val := fun h => e (Fin.ext h)
  rw [Matrix.one_apply_ne e]
  exact hall _ (by rw [length_sub_entry _ i j h]; omega) (by rw [length_sub_entry _ i j h]; omega)

/-- **Minimal homogeneous coefficient.** A nontrivial element has a least positive degree `d`
carrying a nonzero coefficient; `d` is at most its number of runs, and all coefficients of
positive degree below `d` vanish. -/
theorem exists_leading_degree {g : FreeGroup α} (hg : g ≠ 1) :
    ∃ d, 0 < d ∧ d ≤ (cutWord g).length ∧ Low g d ∧
      ∃ v : List α, v.length = d ∧ coeff g v ≠ 0 := by
  classical
  have hex : ∃ d, ∃ u : List α, 0 < u.length ∧ u.length = d ∧ coeff g u ≠ 0 := by
    obtain ⟨u, hu, -, hc⟩ := exists_coeff_ne_zero hg
    exact ⟨_, u, hu, rfl, hc⟩
  obtain ⟨u, hu, hud, hc⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hud ▸ hu, ?_, ?_, u, hud, hc⟩
  · obtain ⟨u', hu', hle, hc'⟩ := exists_coeff_ne_zero hg
    exact (Nat.find_min' hex ⟨u', hu', rfl, hc'⟩).trans hle
  · intro w hw hlt
    by_contra hne
    exact Nat.find_min hex hlt ⟨w, hw, rfl, hne⟩

end Psc.LeadingCoefficientDraft
