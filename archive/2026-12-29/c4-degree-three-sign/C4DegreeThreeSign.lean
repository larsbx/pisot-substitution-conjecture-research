/- Sign structure of the degree-three determinant sector on the actual strict carrier.
A `det M`-harmonic integral coordinate that never changes sign is identically zero on
every strict component: the Perron length gives `det M ≥ β` otherwise, against
`|det M| < β`.  No unit, nonunit, swap-closure or geometric premise. -/
import C4RawDegreeThree
import PscVerif.SectorBridge
import PscVerif.Degree4Floor

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Psc.C4DegreeThreeSign
open Function Matrix
open Psc.Binomial Psc.Incidence Psc.Reduction Psc.StrictSystem Psc.C4StrictLiteralBinding
open Psc.C4RawDegreeThree Psc.C4TensorSpectrum

/-! ### Perron length of the actual carrier -/

/-- The Perron length of a word: the sum of the left Perron weights of its letters. -/
noncomputable def len (ℓ : Letter → ℝ) (u : List Letter) : ℝ := (u.map ℓ).sum

theorem len_pos {ℓ : Letter → ℝ} (hℓ : ∀ a, 0 < ℓ a) {u : List Letter} (hu : u ≠ []) :
    0 < len ℓ u := by
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  simp only [len, List.map_cons, List.sum_cons]
  exact add_pos_of_pos_of_nonneg (hℓ a) (List.sum_nonneg fun x hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact (hℓ b).le)

theorem len_flatMap (ℓ : Letter → ℝ) {β : Type*} (g : β → List Letter) (l : List β) :
    len ℓ (l.flatMap g) = (l.map fun b => len ℓ (g b)).sum := by
  simp only [len] at *
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **A letter image has `r` times its weight**: `ℓ ᵥ* M = r ℓ` read on `σ a`. -/
theorem len_image {σ : Letter → List Letter} {r : ℝ} {ℓ : Letter → ℝ}
    (hℓ : ℓ ᵥ* (inc σ).map (Nat.cast : ℕ → ℝ) = r • ℓ) (a : Letter) :
    len ℓ (σ a) = r * ℓ a := by
  have h := congrFun hℓ a
  simp only [vecMul, dotProduct, map_apply, inc_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h, len, Finset.sum_list_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => ?_) |>.trans ?_
  · rw [List.count_eq_zero.2 (fun hm => hb (List.mem_toFinset.2 hm)), zero_smul]
  · exact Finset.sum_congr rfl fun b _ => by rw [nsmul_eq_mul, mul_comm]

/-- **The children of a state carry `r` times its length.** -/
theorem len_children {σ : Letter → List Letter} {C : Finset Pair} (h : StrictSystem σ C)
    {r : ℝ} {ℓ : Letter → ℝ} (hℓ : ℓ ᵥ* (inc σ).map (Nat.cast : ℕ → ℝ) = r • ℓ)
    (p : States C) :
    ((children h p).map fun q => len ℓ q.val.1).sum = r * len ℓ p.val.1 := by
  rw [← len_flatMap, child_top h p, len_flatMap]
  simp_rw [len_image hℓ]
  rw [len, List.sum_map_mul_left]

/-- **Sharpness control.**  The Perron length is a strictly positive `r`-harmonic function on
every strict system, so the strict inequality `d < r` of `le_of_pos` cannot be weakened to
`d ≤ r`: positivity alone gives no contradiction at `d = r`. -/
theorem perron_length_control {σ : Letter → List Letter} {C : Finset Pair}
    (h : StrictSystem σ C) {r : ℝ} {ℓ : Letter → ℝ} (hℓp : ∀ a, 0 < ℓ a)
    (hℓ : ℓ ᵥ* (inc σ).map (Nat.cast : ℕ → ℝ) = r • ℓ) :
    (∀ p : States C, 0 < len ℓ p.val.1) ∧
      ∀ p : States C, ((children h p).map fun q => len ℓ q.val.1).sum = r * len ℓ p.val.1 :=
  ⟨fun p => len_pos hℓp (h.isBlock p.val p.property).1, len_children h hℓ⟩

/-- A function of the actual child states read on the literal reduction list. -/
theorem map_children {σ : Letter → List Letter} {C : Finset Pair} (h : StrictSystem σ C)
    {γ : Type*} (g : Pair → γ) (p : States C) :
    (children h p).map (fun q => g q.val) = (red (subst σ p.val.1) (subst σ p.val.2)).map g := by
  rw [← children_literal h p, List.map_map]; rfl

/-! ### Abstract sign lemmas for harmonic coordinates on pairs -/

section Abstract

/-- `f` is `d`-harmonic on the actual ordered child lists of `C`. -/
def Harmonic (σ : Letter → List Letter) (C : Finset Pair) (d : ℤ) (f : Pair → ℤ) : Prop :=
  ∀ T ∈ C, ((red (subst σ T.1) (subst σ T.2)).map f).sum = d * f T

variable {σ : Letter → List Letter} {C : Finset Pair} {d : ℤ} {f : Pair → ℤ}

/-- **The zero set of a nonnegative harmonic coordinate is child-closed.** -/
theorem zero_child (h : StrictSystem σ C) (hf : Harmonic σ C d f)
    (hnn : ∀ T ∈ C, 0 ≤ f T) {T U : Pair} (hT : T ∈ C) (h0 : f T = 0)
    (hTU : Psc.Descendants.Child σ T U) : U ∈ C ∧ f U = 0 := by
  have hsum := hf T hT
  rw [h0, mul_zero] at hsum
  have hU : U ∈ C := h.closed T hT U hTU
  have hle := List.single_le_sum (fun x hx => by
    obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hx
    exact hnn V (h.closed T hT V hV)) _ (List.mem_map_of_mem (f := f) hTU)
  rw [hsum] at hle
  exact ⟨hU, le_antisymm hle (hnn U hU)⟩

theorem zero_transGen (h : StrictSystem σ C) (hf : Harmonic σ C d f)
    (hnn : ∀ T ∈ C, 0 ≤ f T) {T U : Pair} (hT : T ∈ C) (h0 : f T = 0)
    (hTU : Relation.TransGen (Psc.Descendants.Child σ) T U) : U ∈ C ∧ f U = 0 := by
  induction hTU with
  | single hV => exact zero_child h hf hnn hT h0 hV
  | tail _ hVU ih => exact zero_child h hf hnn ih.1 ih.2 hVU

/-- **A strictly positive harmonic coordinate forces `d ≥ r`.**  Minimise `f / len`
over the states; the children of a minimiser carry `r` times its length. -/
theorem le_of_pos (h : StrictSystem σ C) (hf : Harmonic σ C d f)
    {r : ℝ} {ℓ : Letter → ℝ} (hℓp : ∀ a, 0 < ℓ a)
    (hℓ : ℓ ᵥ* (inc σ).map (Nat.cast : ℕ → ℝ) = r • ℓ) (hpos : ∀ T ∈ C, 0 < f T) :
    r ≤ d := by
  classical
  have hL : ∀ p : States C, 0 < len ℓ p.val.1 := fun p =>
    len_pos hℓp (h.isBlock p.val p.property).1
  obtain ⟨T0, hT0⟩ := h.nonempty
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (States C))
    (fun q => (f q.val : ℝ) / len ℓ q.val.1) ⟨⟨T0, hT0⟩, Finset.mem_univ _⟩
  set m := (f p.val : ℝ) / len ℓ p.val.1 with hm
  have hge : ∀ q : States C, m * len ℓ q.val.1 ≤ f q.val := fun q =>
    (le_div_iff₀ (hL q)).1 (hp q (Finset.mem_univ _))
  have hharm : ((children h p).map fun q => (f q.val : ℝ)).sum = d * f p.val := by
    rw [map_children h (fun T => (f T : ℝ))]
    have e : (fun T => (f T : ℝ)) = (Int.cast : ℤ → ℝ) ∘ f := rfl
    rw [e, ← List.map_map, ← Int.cast_list_sum, hf p.val p.property, Int.cast_mul]
  have hsum : m * (r * len ℓ p.val.1) ≤ d * f p.val := by
    rw [← hharm, ← len_children h hℓ p, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun q _ => hge q
  have hmL : m * len ℓ p.val.1 = f p.val := div_mul_cancel₀ _ (hL p).ne'
  have hfp : (0 : ℝ) < f p.val := by exact_mod_cast hpos p.val p.property
  have hrd : r * f p.val ≤ d * f p.val := by
    calc r * f p.val = m * (r * len ℓ p.val.1) := by rw [← hmL]; ring
      _ ≤ d * f p.val := hsum
  exact le_of_mul_le_mul_right hrd hfp

theorem sum_map_neg {β : Type*} (g : β → ℤ) (l : List β) :
    (l.map fun x => - g x).sum = - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

/-- **Sign rigidity on a strict component.**  Let `f` be `d`-harmonic, antisymmetric
under side swap, and `d < r`.  If `f ≥ 0` on a strict component then `f = 0` there. -/
theorem eq_zero_of_nonneg (hc : StrictComponent σ C) (hf : Harmonic σ C d f)
    (hswap : ∀ T, f T.swap = - f T) {r : ℝ} {ℓ : Letter → ℝ} (hℓp : ∀ a, 0 < ℓ a)
    (hℓ : ℓ ᵥ* (inc σ).map (Nat.cast : ℕ → ℝ) = r • ℓ) (hd : (d : ℝ) < r)
    (hnn : ∀ T ∈ C, 0 ≤ f T) : ∀ T ∈ C, f T = 0 := by
  have h := hc.toStrictSystem
  by_contra hne
  push Not at hne
  obtain ⟨U, hU, hU0⟩ := hne
  have hUp : 0 < f U := lt_of_le_of_ne (hnn U hU) (Ne.symm hU0)
  by_cases hz : ∃ Z ∈ C, f Z = 0
  · obtain ⟨Z, hZ, hZ0⟩ := hz
    rcases hc.connected Z hZ U hU with hZU | hZU
    · exact hU0 (zero_transGen h hf hnn hZ hZ0 hZU).2
    · have := (zero_transGen h hf hnn hZ hZ0 hZU).2
      rw [hswap] at this
      exact hU0 (neg_eq_zero.1 this)
  · push Not at hz
    exact absurd (le_of_pos h hf hℓp hℓ fun T hT =>
      lt_of_le_of_ne (hnn T hT) (Ne.symm (hz T hT))) (not_le.2 hd)

/-- **Both signs or none.**  Under the hypotheses of `eq_zero_of_nonneg` (without a
sign premise) `f` vanishes on the component or takes both strict signs on it. -/
theorem zero_or_both (hc : StrictComponent σ C) (hf : Harmonic σ C d f)
    (hswap : ∀ T, f T.swap = - f T) {r : ℝ} {ℓ : Letter → ℝ} (hℓp : ∀ a, 0 < ℓ a)
    (hℓ : ℓ ᵥ* (inc σ).map (Nat.cast : ℕ → ℝ) = r • ℓ) (hd : (d : ℝ) < r) :
    (∀ T ∈ C, f T = 0) ∨ ((∃ T ∈ C, 0 < f T) ∧ ∃ T ∈ C, f T < 0) := by
  have hneg : Harmonic σ C d (fun T => - f T) := fun T hT => by
    show ((red (subst σ T.1) (subst σ T.2)).map fun T => - f T).sum = d * - f T
    rw [sum_map_neg, hf T hT, mul_neg]
  by_cases hpos : ∃ T ∈ C, 0 < f T
  · by_cases hn : ∃ T ∈ C, f T < 0
    · exact Or.inr ⟨hpos, hn⟩
    · push Not at hn
      exact Or.inl (eq_zero_of_nonneg hc hf hswap hℓp hℓ hd hn)
  · push Not at hpos
    refine Or.inl fun T hT => neg_eq_zero.1 ?_
    exact eq_zero_of_nonneg hc hneg (fun T => by rw [hswap]) hℓp hℓ hd
      (fun T hT => neg_nonneg.2 (hpos T hT)) T hT

end Abstract

/-! ### The degree-three determinant sector -/

section Sector

variable {σ : Letter → List Letter} {C : Finset Pair}
  (hdeg : defectDegree C = 3)
  (hprim : ∃ k ≥ 1, ∀ a c, 0 < (inc σ ^ k) a c)
  (hM : Irreducible ((inc σ).map (Nat.cast : ℕ → ℚ)).charpoly) {β : ℂ}
  (hβ : Polynomial.aeval β ((inc σ).map (Nat.cast : ℕ → ℚ)).charpoly = 0)
  (hpisot : ∀ z : ℂ, Polynomial.aeval z ((inc σ).map (Nat.cast : ℕ → ℚ)).charpoly = 0 →
    z ≠ β → ‖z‖ < 1)

/-- The determinant of the actual incidence matrix, as an integer. -/
abbrev detZ (σ : Letter → List Letter) : ℤ := ((inc σ).map (Nat.cast : ℕ → ℤ)).det

theorem kx_swap (w : List Letter) (T : Pair) : Kx T.swap.1 T.swap.2 w = - Kx T.1 T.2 w := by
  simp [Kx]

include hdeg hprim hM hβ hpisot in
/-- **Every degree-three coordinate is `det M`-harmonic on pairs**: the literal form of
`C4RawDegreeThree.harmonic`, over `red (σ T.1) (σ T.2)` for every `T ∈ C`. -/
theorem harmonic_pairs (h : StrictSystem σ C) (w : List Letter) (hw : w.length = 3) :
    Harmonic σ C (detZ σ) (fun T => Kx T.1 T.2 w) := fun T hT => by
  have := harmonic h hdeg hprim hM hβ hpisot w hw ⟨T, hT⟩
  rw [map_children h (fun q : Pair => Kx q.1 q.2 w)] at this
  exact this

include hM hβ hpisot in
/-- **`det M < r`** for the Perron root `r = β` of an irreducible Pisot incidence. -/
theorem det_lt (r : ℝ) (hr0 : 0 < r) (hr : (r : ℂ) = β) : ((detZ σ : ℤ) : ℝ) < r := by
  obtain ⟨α, γ, hα, hγ, hβα, hβγ, hαγ, -⟩ :=
    Psc.Degree4Floor.exists_other_roots _ hM hβ
  have hα1 := hpisot α hα hβα.symm
  have hγ1 := hpisot γ hγ hβγ.symm
  have hdet := Psc.SectorBridge.det_eq_mul_roots _ hβ hα hγ hβα hβγ hαγ
  have hq : ((detZ σ : ℤ) : ℚ) = ((inc σ).map (Nat.cast : ℕ → ℚ)).det := by
    rw [detZ, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
    congr 1
  have hcast : (((detZ σ : ℤ) : ℝ) : ℂ) =
      ((((inc σ).map (Nat.cast : ℕ → ℚ)).det : ℚ) : ℂ) := by
    rw [← hq]; simp
  have hn : ‖((((detZ σ : ℤ) : ℝ) : ℂ))‖ < r := by
    rw [hcast, hdet, ← hr, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
    have : ‖α‖ * ‖γ‖ < 1 := by nlinarith [norm_nonneg α, norm_nonneg γ]
    nlinarith [mul_nonneg (norm_nonneg α) (norm_nonneg γ)]
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans_lt hn

include hdeg hprim hM hβ hpisot in
/-- **Degree-three sign rigidity on a strict component.**  For every word `w = abc`, the
canonical coordinate `T ↦ K₃(T)(abc)` either vanishes on the component or takes a strictly
positive and a strictly negative value there.  Any determinant. -/
theorem sign_rigidity (hc : StrictComponent σ C) (w : List Letter) (hw : w.length = 3) :
    (∀ T ∈ C, Kx T.1 T.2 w = 0) ∨
      ((∃ T ∈ C, 0 < Kx T.1 T.2 w) ∧ ∃ T ∈ C, Kx T.1 T.2 w < 0) := by
  have h := hc.toStrictSystem
  have hs := nonerasing_of_irreducible hM
  obtain ⟨⟨r, ℓ, u, hP, hr⟩, -⟩ := h.deg23_iii hdeg hprim hM hβ hpisot (h.lexNorm hs)
  exact zero_or_both hc (harmonic_pairs hdeg hprim hM hβ hpisot h w hw) (kx_swap w)
    hP.left_pos hP.left (det_lt hM hβ hpisot r hP.pos hr)

include hdeg hprim hM hβ hpisot in
/-- **The determinant sector is realised with both signs.**  On a strict component of first
defect degree three some coordinate `abc` takes both strict signs. -/
theorem exists_both_signs (hc : StrictComponent σ C) :
    ∃ w : List Letter, w.length = 3 ∧
      (∃ T ∈ C, 0 < Kx T.1 T.2 w) ∧ ∃ T ∈ C, Kx T.1 T.2 w < 0 := by
  obtain ⟨⟨T, hT, w, hw, hK⟩, -⟩ := (defectDegree_eq_iff (C := C) (by norm_num)).1 hdeg
  refine ⟨w, hw, ?_⟩
  rcases sign_rigidity hdeg hprim hM hβ hpisot hc w hw with h0 | hb
  · exact absurd (h0 T hT) hK
  · exact hb

include hdeg hprim hM hβ hpisot in
/-- **Sign-definite coordinates die on every reachable component.**  On a strict system
of first defect degree three, if `K₃(·)(abc) ≥ 0` on `C`, then every state reaches a strict
component `C' ⊆ C` on which this coordinate vanishes identically. -/
theorem nonneg_vanishes_downstream (h : StrictSystem σ C) (w : List Letter)
    (hw : w.length = 3) (hnn : ∀ T ∈ C, 0 ≤ Kx T.1 T.2 w) {T : Pair} (hT : T ∈ C) :
    ∃ C' ⊆ C, StrictComponent σ C' ∧
      (∀ U ∈ C', Relation.ReflTransGen (Psc.Descendants.Child σ) T U) ∧
      ∀ U ∈ C', Kx U.1 U.2 w = 0 := by
  have hs := nonerasing_of_irreducible hM
  obtain ⟨C', hsub, hc, hreach, -⟩ := h.exists_strictComponent_reachable hs hT
  obtain ⟨⟨r, ℓ, u, hP, hr⟩, -⟩ := h.deg23_iii hdeg hprim hM hβ hpisot (h.lexNorm hs)
  refine ⟨C', hsub, hc, hreach, ?_⟩
  exact eq_zero_of_nonneg hc (fun U hU => harmonic_pairs hdeg hprim hM hβ hpisot h w hw U
      (hsub hU)) (kx_swap w) hP.left_pos hP.left (det_lt hM hβ hpisot r hP.pos hr)
    (fun U hU => hnn U (hsub hU))

end Sector

end Psc.C4DegreeThreeSign
