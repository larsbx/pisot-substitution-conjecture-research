/- Candidate only, outside the governed proof bank. Compile after RectangleOriginDraft.
   EventualRange from its cohomological core. Under primitivity the vertex fields of
   `EventualRange` (Lemma 7(2)) are combinatorial: every letter has legal neighbours, and iterated
   flaps carry a seam to periodic letters. An irreducible incidence makes `Mᵀ` injective, so H3's
   step 4 turns the cycle field into `dim BDH1 ≥ 4`. Theorem R's even determinant discharges the
   `|det| > 1` premise of #692's consumer (`no_rank_two_residue`), so the inputs of the
   direct nonunit route are the twin and either the finite cycle bound or, with a connected
   eventual-range graph, that dimension bound. -/
import RectangleOriginDraft
import PscVerif.BargeDiamondConnected

namespace Psc.ResidueAssemblyDraft
open Function Module Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.BDCohomology Psc.GraphCohomology Psc.RectangleOriginDraft

section Words
variable {α : Type*}

/-- A word with two different letters has a first letter and a nonempty rest. -/
theorem cons_of_two {w : List α} {a₀ a₁ : α} (h0 : a₀ ∈ w) (h1 : a₁ ∈ w) (hne : a₀ ≠ a₁) :
    ∃ x r, w = x :: r ∧ r ≠ [] :=
  match w, h0, h1 with
  | [_], h0, h1 => absurd ((List.mem_singleton.mp h0).trans (List.mem_singleton.mp h1).symm) hne
  | x :: y :: r, _, _ => ⟨x, y :: r, rfl, List.cons_ne_nil y r⟩

/-- Consecutive letters of a word are among its pairs. -/
theorem getElem_mem_pairs : ∀ (w : List α) (i : ℕ) (h : i + 1 < w.length),
    (w[i], w[i + 1]) ∈ pairs w
  | x :: y :: r, 0, _ => by simp [pairs]
  | x :: y :: r, i + 1, h => by
    have := getElem_mem_pairs (y :: r) i (by simpa using h)
    simpa [pairs] using Or.inr this

/-- A letter of `u` has a successor in `u ++ v` when `v` is nonempty. -/
theorem exists_succ_pair {b : α} {u v : List α} (hb : b ∈ u) (hv : v ≠ []) :
    ∃ c, (b, c) ∈ pairs (u ++ v) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hlen : i + 1 < (u ++ v).length := by
    simp only [List.length_append]; have := List.length_pos_iff.mpr hv; omega
  refine ⟨(u ++ v)[i + 1], ?_⟩
  have := getElem_mem_pairs (u ++ v) i hlen
  rwa [List.getElem_append_left hi] at this

/-- A letter of `v` has a predecessor in `u ++ v` when `u` is nonempty. -/
theorem exists_pred_pair {a : α} {u v : List α} (ha : a ∈ v) (hu : u ≠ []) :
    ∃ c, (c, a) ∈ pairs (u ++ v) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hu0 := List.length_pos_iff.mpr hu
  have hlen : u.length - 1 + j + 1 < (u ++ v).length := by simp only [List.length_append]; omega
  refine ⟨(u ++ v)[u.length - 1 + j], ?_⟩
  have := getElem_mem_pairs (u ++ v) (u.length - 1 + j) hlen
  have key : (u ++ v)[u.length - 1 + j + 1] = v[j] := by
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  rwa [key] at this

end Words

section Seams
variable {α : Type*} [Fintype α] (S : LengthSubst α)

omit [Fintype α] in
/-- `σ^(k+k)(c)` is the concatenation of the blocks `σ^k(x)` over the letters `x` of `σ^k(c)`. -/
theorem iterWord_add (k : ℕ) (c : α) :
    S.iterWord (k + k) c = (S.iterWord k c).flatMap (S.iterWord k) := by
  rw [Psc.PeriodicPartnerEvenTails.flatMap_iterWord, iterWord, iterWord, iterate_add_apply]

/-- Under primitivity every letter has a legal successor. -/
theorem exists_succ_seam (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c) {a₀ a₁ : α}
    (hne : a₀ ≠ a₁) (b : α) (c : α) : ∃ d, (b, d) ∈ legalSeams S := by
  obtain ⟨k, hk⟩ := hprim
  obtain ⟨x, r, hw, hr⟩ := cons_of_two (hk c a₀) (hk c a₁) hne
  obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  have hsplit : S.iterWord (k + k) c = S.iterWord k x ++ (y :: r').flatMap (S.iterWord k) := by
    rw [iterWord_add, hw, List.flatMap_cons]
  have hne : (y :: r').flatMap (S.iterWord k) ≠ [] := by
    rw [List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (Psc.PeriodicPartnerEvenTails.iterWord_ne_nil k y) _
  obtain ⟨d, hd⟩ := exists_succ_pair (hk x b) hne
  exact ⟨d, pairs_iterWord_mem_legalSeams S (k + k) c _ (hsplit ▸ hd)⟩

/-- Under primitivity every letter has a legal predecessor. -/
theorem exists_pred_seam (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c) {a₀ a₁ : α}
    (hne : a₀ ≠ a₁) (a : α) (c : α) : ∃ d, (d, a) ∈ legalSeams S := by
  obtain ⟨k, hk⟩ := hprim
  obtain ⟨x, r, hw, hr⟩ := cons_of_two (hk c a₀) (hk c a₁) hne
  have hsplit : S.iterWord (k + k) c =
      (S.iterWord k x ++ r.dropLast.flatMap (S.iterWord k)) ++ S.iterWord k (r.getLast hr) := by
    rw [iterWord_add, hw]
    conv_lhs => rw [← List.dropLast_append_getLast hr]
    simp [List.flatMap_append, List.flatMap_cons]
  have hne : S.iterWord k x ++ r.dropLast.flatMap (S.iterWord k) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (Psc.PeriodicPartnerEvenTails.iterWord_ne_nil k x) _
  obtain ⟨d, hd⟩ := exists_pred_pair (hk (r.getLast hr) a) hne
  exact ⟨d, pairs_iterWord_mem_legalSeams S (k + k) c _ (hsplit ▸ hd)⟩

/-- Iterated flaps of a legal seam are legal. -/
theorem flap_iterate_mem {b a : α} (h : (b, a) ∈ legalSeams S) (n : ℕ) :
    (S.lastLetter^[n] b, S.firstLetter^[n] a) ∈ legalSeams S := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [iterate_succ_apply'] using flap_mem_legalSeams S ih

end Seams

section Determinant

/-- An irreducible characteristic polynomial has nonzero constant term. -/
theorem det_ne_zero_of_irreducible {A : Matrix (Fin 3) (Fin 3) ℚ} (h : Irreducible A.charpoly) :
    A.det ≠ 0 := by
  intro h0
  have hc : A.charpoly.coeff 0 = 0 := by
    have := A.det_eq_sign_charpoly_coeff
    rw [h0] at this
    simpa using this.symm
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc
  rcases h.isUnit_or_isUnit hq with hX | hu
  · exact Polynomial.not_isUnit_X hX
  · have h3 := A.charpoly_natDegree_eq_dim
    rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hu] at h3
    simp at h3

/-- An even determinant with irreducible characteristic polynomial has absolute value above one. -/
theorem one_lt_norm_det {S : LengthSubst (Fin 3)}
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (heven : Even (S.incidence.map (Nat.castRingHom ℤ)).det) :
    1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖ := by
  have e : (S.incidence.map (Nat.cast : ℕ → ℚ)).det =
      ((S.incidence.map (Nat.castRingHom ℤ)).det : ℚ) := by
    rw [show S.incidence.map (Nat.cast : ℕ → ℚ) =
        (Int.castRingHom ℚ).mapMatrix (S.incidence.map (Nat.castRingHom ℤ)) by ext; simp]
    exact ((Int.castRingHom ℚ).map_det _).symm
  obtain ⟨k, hk⟩ := heven
  generalize (S.incidence.map (Nat.castRingHom ℤ)).det = d at e hk
  have hd : d ≠ 0 := fun h => det_ne_zero_of_irreducible hM (by rw [e, h]; simp)
  have h2 : (2 : ℤ) ≤ |d| := by rcases abs_cases d with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rw [h1] <;> omega
  have h2' : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h2
  rw [e, show ((d : ℚ) : ℂ) = (d : ℂ) by push_cast; rfl, Complex.norm_intCast]
  linarith

/-- **No rank-two residue on the hull.** Under the twin and eventual-range inputs, a ternary
length substitution with `β > 1` does not have an irreducible incidence. Theorem R supplies an even
determinant; irreducibility makes it nonzero, so `|det| ≥ 2`, which is #692's nonunit hypothesis. -/
theorem no_rank_two_residue {S : LengthSubst (Fin 3)} (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly) (tw : Twin S)
    (hER : EventualRange S) : False := by
  obtain ⟨-, -, -, -, -, -, hdet2, -⟩ := theoremR hβ tw hER
  exact no_twin_eventualRange_nonunit hβ hM (one_lt_norm_det hM hdet2) tw hER

end Determinant

section Fin3
variable (S : LengthSubst (Fin 3))

/-- On three letters, the sixth iterate lands on periodic letters. -/
theorem iterate_six_periodic : ∀ (g : Fin 3 → Fin 3) (c : Fin 3), g^[6] (g^[6] c) = g^[6] c := by
  decide

theorem mem_periodicLetters_iff (g : Fin 3 → Fin 3) (c : Fin 3) :
    c ∈ periodicLetters g ↔ g^[6] c = c := by
  simp [periodicLetters, mem_fixedLetters, Fintype.card_fin, Nat.factorial]

theorem iterate_mem_periodicLetters (g : Fin 3 → Fin 3) (c : Fin 3) :
    g^[6] c ∈ periodicLetters g :=
  (mem_periodicLetters_iff g _).mpr (iterate_six_periodic g c)

/-- **Lemma 7(2), left vertices.** -/
theorem left_vertices (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c) :
    (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).image Prod.fst =
      periodicLetters S.lastLetter := by
  ext b
  simp only [Finset.mem_image, eventualEdges, Finset.mem_inter, Finset.mem_product]
  constructor
  · rintro ⟨e, ⟨⟨hb, -⟩, -⟩, rfl⟩
    exact hb
  · intro hb
    obtain ⟨d, hd⟩ := exists_succ_seam S hprim (a₀ := 0) (a₁ := 1) (by decide) b 0
    have h6 := flap_iterate_mem S hd 6
    rw [(mem_periodicLetters_iff _ _).mp hb] at h6
    exact ⟨_, ⟨⟨hb, iterate_mem_periodicLetters _ d⟩, h6⟩, rfl⟩

/-- **Lemma 7(2), right vertices.** -/
theorem right_vertices (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c) :
    (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).image Prod.snd =
      periodicLetters S.firstLetter := by
  ext a
  simp only [Finset.mem_image, eventualEdges, Finset.mem_inter, Finset.mem_product]
  constructor
  · rintro ⟨e, ⟨⟨-, ha⟩, -⟩, rfl⟩
    exact ha
  · intro ha
    obtain ⟨d, hd⟩ := exists_pred_seam S hprim (a₀ := 0) (a₁ := 1) (by decide) a 0
    have h6 := flap_iterate_mem S hd 6
    rw [(mem_periodicLetters_iff _ _).mp ha] at h6
    exact ⟨_, ⟨⟨iterate_mem_periodicLetters _ d, ha⟩, h6⟩, rfl⟩

/-- `Mᵀ` of the model is the transposed incidence acting on coordinate vectors. -/
theorem incT_eq_mulVec (t : Fin 3 → ℚ) :
    incT (ofSubst S) t = (S.incidence.map (Nat.cast : ℕ → ℚ)).transpose.mulVec t := by
  ext a
  simp only [incT, LinearMap.coe_mk, AddHom.coe_mk, ofSubst_σ, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.map_apply, LengthSubst.incidence]
  induction S.σ a with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, Nat.cast_add,
      add_mul, Finset.sum_add_distrib]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring

/-- **An irreducible incidence makes `Mᵀ` injective.** -/
theorem incT_injective (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly) :
    Injective (incT (ofSubst S)) := by
  have hdet := det_ne_zero_of_irreducible hM
  intro s t h
  rw [incT_eq_mulVec, incT_eq_mulVec] at h
  have hu : IsUnit (S.incidence.map (Nat.cast : ℕ → ℚ)).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  exact Matrix.mulVec_injective_iff_isUnit.mpr hu h

/-- **EventualRange from the cycle bound.** Under primitivity the vertex fields hold, so the
cycle bound `|L| + |R| ≤ |E|`, a finite condition on the legal seams, is all that is left. -/
theorem eventualRange_of_cycle (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c)
    (hcycle : (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card) : EventualRange S where
  left_vertices := left_vertices S hprim
  right_vertices := right_vertices S hprim
  cycle := hcycle

/-- **EventualRange from its cohomological core.** With injective `Mᵀ` and a connected eventual
range, H3's step 4 turns `dim BDH1 ≥ 4` into the cycle bound. -/
theorem eventualRange_of_finrank (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S)))
    (h4 : 4 ≤ finrank ℚ (BDH1 (ofSubst S))) : EventualRange S :=
  eventualRange_of_cycle S hprim ((ofSubst_cycle_iff' S
    (by obtain ⟨k, hk⟩ := hprim; exact ⟨k, 0, hk 0⟩) (incT_injective S hM) hER).mpr h4)

/-- **No twin under the cycle bound.** A primitive ternary length substitution with `β > 1`,
irreducible incidence and the cycle bound has no twin. Every hypothesis but `β > 1` is finite. -/
theorem no_twin_of_cycle (hβ : 1 < S.β) (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hcycle : (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card) (tw : Twin S) : False :=
  no_rank_two_residue hβ hM tw (eventualRange_of_cycle S hprim hcycle)

/-- **The rank-two residue, assembled.** A primitive ternary length substitution with `β > 1`,
irreducible incidence, connected eventual-range graph and `dim BDH1 ≥ 4` has no twin. -/
theorem no_twin (hβ : 1 < S.β) (hprim : ∃ k, ∀ c a, a ∈ S.iterWord k c)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S)))
    (h4 : 4 ≤ finrank ℚ (BDH1 (ofSubst S))) (tw : Twin S) : False :=
  no_rank_two_residue hβ hM tw (eventualRange_of_finrank S hprim hM hER h4)

end Fin3
end Psc.ResidueAssemblyDraft
