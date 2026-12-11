/- Bind the determinant-independent raw literal first layer of #705 to the
canonical degree-three sector (`Psc.Degree3Sector`, `StrictSystem.deg23_iii`).
No unit, nonunit, swap-closure, periodic-injectivity or geometric premise. -/
import C4RawLiteralCarrier
import PscVerif.StrictSystem

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Psc.C4RawDegreeThree
open Function Matrix Module
open Psc.Binomial Psc.Incidence Psc.StrictSystem Psc.C4StrictLiteralBinding
open Psc.C4TensorSpectrum Psc.C4TruncatedTop Psc.C4CollaredSpectrum
open Psc.C4RawLeadingDefect Psc.C4RawLiteralCarrier Psc.PeriodicPartnerGradedLift

/-! ### Raw coefficients are the canonical scattered-count defects -/

/-- A raw coordinate is the canonical defect `K(u,v)` at the indexed word. -/
theorem defect_eq_kx (d : ℕ) (u v : List Letter) (i : TensorIndex d) :
    defect d u v i = ((Kx u v (indexWord d i) : ℤ) : ℚ) := by
  simp [defect, Kx, nsub_eq_count_sublists']

/-- A nonzero raw layer at degree `d` is the canonical `K_d ≠ 0`. -/
theorem defect_ne_zero_iff (d : ℕ) (u v : List Letter) :
    defect d u v ≠ 0 ↔ KNe d u v := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨indexWord d i, indexWord_length d i, fun hK => hi ?_⟩
    rw [defect_eq_kx, hK]
    rfl
  · rintro ⟨x, hx, hK⟩ h0
    obtain ⟨i, rfl⟩ := indexWord_surj_length x hx
    have := congrFun h0 i
    rw [defect_eq_kx, Pi.zero_apply] at this
    exact hK (by exact_mod_cast this)

/-- Lower-degree agreement of all ordered counts is the absence of a lower
canonical defect. -/
theorem lower_iff (d : ℕ) (u v : List Letter) :
    (∀ w : List Letter, w.length < d → u.sublists'.count w = v.sublists'.count w) ↔
      ∀ k < d, ¬ KNe k u v := by
  constructor
  · rintro h k hk ⟨x, hx, hK⟩
    apply hK
    simp [Kx, nsub_eq_count_sublists', h x (hx ▸ hk)]
  · intro h w hw
    by_contra hne
    exact h _ hw ⟨w, rfl, by simpa [Kx, nsub_eq_count_sublists', sub_eq_zero] using hne⟩

/-- **The literal first raw degree is the canonical first defect degree.**
`Lower` and a nonzero literal column at `d` hold exactly when
`defectDegree C = d`; every state is quantified, no state is chosen. -/
theorem defectDegree_eq_iff_raw {C : Finset Pair} {d : ℕ} (hd : 0 < d) :
    defectDegree C = d ↔
      Lower (fun p : States C => p.val.1) (fun p => p.val.2) d ∧
        ∃ c : States C, defect d c.val.1 c.val.2 ≠ 0 := by
  rw [defectDegree_eq_iff hd]
  constructor
  · rintro ⟨⟨T, hT, hK⟩, hlt⟩
    refine ⟨fun c => (lower_iff d _ _).2 fun k hk hKc => hlt k hk ⟨c.val, c.property, hKc⟩,
      ⟨⟨T, hT⟩, (defect_ne_zero_iff d _ _).2 hK⟩⟩
  · rintro ⟨hlow, c, hc⟩
    exact ⟨⟨c.val, c.property, (defect_ne_zero_iff d _ _).1 hc⟩,
      fun k hk ⟨T, hT, hK⟩ => (lower_iff d _ _).1 (hlow ⟨T, hT⟩) k hk hK⟩

/-! ### Degree three: raw coordinates and the canonical `Φ₃` -/

/-- The ordered index `abc` of the full cube. -/
def idx (a b c : Fin 3) : TensorIndex 3 := (a, b, c, ())

theorem indexWord_idx (a b c : Fin 3) : indexWord 3 (idx a b c) = [a, b, c] := rfl

/-- Degree-three coordinates of a full tensor vector. -/
def vec3 : (TensorIndex 3 → ℚ) →ₗ[ℚ] Lie3.Vec3 ℚ where
  toFun f := fun a b c => f (idx a b c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vec3_injective : Injective vec3 := by
  intro f g h
  funext ⟨a, b, c, u⟩
  cases u
  exact congrFun (congrFun (congrFun h a) b) c

/-- The raw degree-three column is `Lie3.k3Vec`. -/
theorem vec3_defect (u v : List Letter) : vec3 (defect 3 u v) = Lie3.k3Vec u v := by
  funext a b c
  show defect 3 u v (idx a b c) = _
  rw [defect_eq_kx, indexWord_idx, kx_three]
  rfl

theorem wordMatrix_eq_inc (σ : Letter → List Letter) :
    wordMatrix σ = (inc σ).map (Nat.cast : ℕ → ℚ) := by
  ext a b
  simp [wordMatrix, inc]

theorem det_cast (σ : Letter → List Letter) :
    (wordMatrix σ).det = (((inc σ).map (Nat.cast : ℕ → ℤ)).det : ℚ) := by
  rw [wordMatrix_eq_inc, show (inc σ).map (Nat.cast : ℕ → ℚ) =
    ((inc σ).map (Nat.cast : ℕ → ℤ)).map (Int.cast : ℤ → ℚ) by ext; simp]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).symm

/-- The full ordered Kronecker cube is `Lie3.phi3` in coordinates. -/
theorem vec3_tensor (M : Matrix (Fin 3) (Fin 3) ℚ) (f : TensorIndex 3 → ℚ) :
    vec3 ((tensorPower M 3).toLin' f) = Lie3.phi3 M (vec3 f) := by
  funext a b c
  change (∑ j : Fin 3 × (Fin 3 × (Fin 3 × Unit)),
      (M a j.1 * (M b j.2.1 * (M c j.2.2.1 * (1 : Matrix Unit Unit ℚ) () j.2.2.2))) * f j) =
    ∑ x, ∑ y, ∑ z, M a x * M b y * M c z * f (x, (y, (z, ())))
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq, mul_one]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  simp only [mul_assoc]
  rfl

/-! ### The determinant sector on the actual literal carrier -/

section Strict

variable {σ : Letter → List Letter} {C : Finset Pair} (h : StrictSystem σ C)
  (hdeg : defectDegree C = 3)
  (hprim : ∃ k ≥ 1, ∀ a c, 0 < (inc σ ^ k) a c)
  (hM : Irreducible ((inc σ).map (Nat.cast : ℕ → ℚ)).charpoly) {β : ℂ}
  (hβ : Polynomial.aeval β ((inc σ).map (Nat.cast : ℕ → ℚ)).charpoly = 0)
  (hpisot : ∀ z : ℂ, Polynomial.aeval z ((inc σ).map (Nat.cast : ℕ → ℚ)).charpoly = 0 →
    z ≠ β → ‖z‖ < 1)

include h hdeg hprim hM hβ hpisot in
/-- **Every actual literal degree-three column is a `det M` eigenvector of the
full ordered cube**: `M^{⊗3} D₃(p) = det M · D₃(p)` for every state `p`. -/
theorem column_det (p : States C) :
    (tensorPower (wordMatrix σ) 3).toLin' (defect 3 p.val.1 p.val.2) =
      (wordMatrix σ).det • defect 3 p.val.1 p.val.2 := by
  classical
  have hs := nonerasing_of_irreducible hM
  have hk := (h.deg23_iii hdeg hprim hM hβ hpisot (h.lexNorm hs)).2.2.2.2.2.2.2 p.val p.property
  apply vec3_injective
  rw [vec3_tensor, map_smul, vec3_defect, wordMatrix_eq_inc]
  exact hk

include h hdeg hprim hM hβ hpisot in
/-- **The literal raw map is `det M`-equivariant**: `D₃ ∘ N = det M · D₃`, with `N` the
actual ordered occurrence operator (all repeated red children). -/
theorem rawMap_det (x : States C → ℚ) :
    rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3 (edgeOp ℚ (children h) x) =
      (wordMatrix σ).det • rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3 x := by
  classical
  have hlow := ((defectDegree_eq_iff_raw (C := C) (by norm_num)).1 hdeg).1
  rw [rawMap_intertwines _ _ σ (children h) (by norm_num) hlow (child_top h) (child_bottom h)]
  have hcol : ∀ c : States C, (tensorPower (wordMatrix σ) 3).toLin'
      (rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3 (Pi.basisFun ℚ _ c)) =
      (wordMatrix σ).det • rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3 (Pi.basisFun ℚ _ c) := by
    intro c
    rw [rawMap_basis]
    exact column_det h hdeg hprim hM hβ hpisot c
  have he : (tensorPower (wordMatrix σ) 3).toLin' ∘ₗ
      rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3 =
      (wordMatrix σ).det • rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3 :=
    (Pi.basisFun ℚ (States C)).ext fun c => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply]; exact hcol c
  exact LinearMap.congr_fun he x

include h hdeg hprim hM hβ hpisot in
/-- **Integral `det M`-harmonic occurrence coordinates.**  For every word
`w = abc`, the canonical defect `y(p) = K(p)(abc)` satisfies
`Σ_{q ∈ red(σp)} y(q) = det M · y(p)` over the actual ordered child list. -/
theorem harmonic (w : List Letter) (hw : w.length = 3) (p : States C) :
    ((children h p).map fun q => Kx q.val.1 q.val.2 w).sum =
      ((inc σ).map (Nat.cast : ℕ → ℤ)).det * Kx p.val.1 p.val.2 w := by
  classical
  have hlow := ((defectDegree_eq_iff_raw (C := C) (by norm_num)).1 hdeg).1
  obtain ⟨i, rfl⟩ := indexWord_surj_length w hw
  have hc := ordered_columns (fun q : States C => q.val.1) (fun q => q.val.2) σ (children h)
    (by norm_num) hlow (child_top h) (child_bottom h) p
  rw [column_det h hdeg hprim hM hβ hpisot p] at hc
  have hci := congrFun hc i
  have hsum : ∀ l : List (States C), (l.map fun q => defect 3 q.val.1 q.val.2).sum i =
      (((l.map fun q => Kx q.val.1 q.val.2 (indexWord 3 i)).sum : ℤ) : ℚ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.map_cons, List.sum_cons,
        Int.cast_add, defect_eq_kx]
  rw [hsum, Pi.smul_apply, smul_eq_mul, defect_eq_kx, det_cast] at hci
  exact_mod_cast hci

include h hdeg hprim hM hβ hpisot in
/-- **The literal degree-three image has rank one or two**, exactly the bound of
`thm:deg23` (iii), now for the full actual carrier and its raw map. -/
theorem rank_rawMap :
    1 ≤ finrank ℚ (LinearMap.range
      (rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3)) ∧
    finrank ℚ (LinearMap.range
      (rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3)) ≤ 2 := by
  classical
  have hs := nonerasing_of_irreducible hM
  let P := h.lexNorm hs
  have hbal := h.swapSystem_equiv2 hs hdeg
  obtain ⟨-, -, -, -, -, hle, -, -⟩ := h.deg23_iii hdeg hprim hM hβ hpisot P
  set D := rawMap (fun p : States C => p.val.1) (fun p => p.val.2) 3
  set W : Submodule ℚ (Lie3.Vec3 ℚ) :=
    (LinearMap.range (Psc.SectorBridge.Q3m P hbal)).map (Psc.SectorBridge.Lie3Q).subtype
  have hcol : ∀ p : States C, vec3 (defect 3 p.val.1 p.val.2) ∈ W := by
    intro p
    have hT := h.mem_swapSystem hs p.property
    let j := repOf P hT
    have hj : Lie3.k3Vec j.1.1 j.1.2 ∈ W :=
      ⟨Psc.SectorBridge.Q3m P hbal (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, by
        simp [Psc.SectorBridge.Q3m, Psc.SectorBridge.k3Lie]⟩
    rw [vec3_defect]
    rcases repOf_spec P hT with e | e
    · rw [e] at hj; exact hj
    · rw [e, Prod.fst_swap, Prod.snd_swap, k3Vec_swap] at hj
      simpa using W.neg_mem hj
  have hmap : (LinearMap.range D).map vec3 ≤ W := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hx : x = ∑ c, x c • Pi.basisFun ℚ (States C) c := (Pi.basisFun ℚ _).sum_repr x |>.symm
    rw [hx, map_sum, map_sum]
    exact W.sum_mem fun c _ => by
      rw [map_smul, map_smul, rawMap_basis]
      exact W.smul_mem _ (hcol c)
  have hfin : finrank ℚ (LinearMap.range D) = finrank ℚ ((LinearMap.range D).map vec3) :=
    (LinearEquiv.finrank_eq ((LinearMap.range D).equivMapOfInjective vec3 vec3_injective))
  have hW : finrank ℚ W ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans hle
  refine ⟨?_, hfin ▸ (Submodule.finrank_mono hmap).trans hW⟩
  obtain ⟨c, hc⟩ := ((defectDegree_eq_iff_raw (C := C) (by norm_num)).1 hdeg).2
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply hc
  have : D (Pi.basisFun ℚ _ c) ∈ LinearMap.range D := ⟨_, rfl⟩
  rw [h0, Submodule.mem_bot, rawMap_basis] at this
  exact this

end Strict

/-! ### Controls -/

section Controls
open Psc.Degree3Sector

/-- One literal inflation of the census state over `011 / 2 / 120` (det `+1`):
the canonical coordinate `001` becomes `2`. -/
theorem census_inflated_001 :
    Psc.Intertwiner3.K3 (subst censusSubst censusPair.1) (subst censusSubst censusPair.2)
      0 0 1 = 2 := by
  decide +kernel

/-- **The harmonic conclusion is a genuine constraint.**  The census state is `∼₂`
with `K₃ ≠ 0` over a primitive irreducible Pisot unit substitution, yet the
`001` coordinate of its literal inflation is not `det M · K₃(001) = 0`.  Hence
it is in no strict system over `censusSubst` with first degree three (compare
`Psc.Degree3Sector.census_not_mem`); this is a refusal control, not a carrier. -/
theorem census_not_harmonic :
    Psc.Intertwiner3.K3 (subst censusSubst censusPair.1) (subst censusSubst censusPair.2)
      0 0 1 ≠ 1 * Psc.Intertwiner3.K3 censusPair.1 censusPair.2 0 0 1 := by
  rw [census_inflated_001, census_k3_001]
  decide

/-- Lower-degree omission: a Parikh-balanced pair with `K₂ ≠ 0` has no
degree-three first layer (`¬ Lower 3`), so `defectDegree_eq_iff_raw` refuses it. -/
theorem k2_pair_not_lower3 :
    ¬ ∀ w : List Letter, w.length < 3 →
      ([0, 1] : List Letter).sublists'.count w = ([1, 0] : List Letter).sublists'.count w := by
  intro h
  have := h [0, 1] (by decide)
  revert this
  decide

end Controls

end Psc.C4RawDegreeThree
