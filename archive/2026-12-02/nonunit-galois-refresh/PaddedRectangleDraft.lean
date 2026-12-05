/- Candidate only, outside the governed proof bank. Compile after PeriodicConjugacyDraft.
   Literal padding: a rectangle of positive words padded by a substitution power with irreducible
   nonunit incidence has trivial loop, so it factors literally and is not branch-normalized. -/
import PeriodicConjugacyDraft
import PscVerif.PeriodicPartnerEvenTails
import Mathlib.Tactic.Group

namespace Psc.PaddedRectangleDraft
open FreeGroup Psc.PeriodicConjugacyDraft Psc.RefreshBindingDraft Psc.LeadingCoefficientDraft

section Words
variable {α : Type*}

/-- A positive word as an element of the free group. -/
def pos (w : List α) : FreeGroup α := mk (w.map fun a => (a, true))

theorem pos_nil : pos ([] : List α) = 1 := rfl

theorem pos_append (u v : List α) : pos (u ++ v) = pos u * pos v := by
  simp [pos, mul_mk]

theorem pos_cons (a : α) (w : List α) : pos (a :: w) = of a * pos w := by
  rw [show a :: w = [a] ++ w from rfl, pos_append]; rfl

theorem inv_pos (w : List α) : (pos w)⁻¹ = mk (w.reverse.map fun a => (a, false)) := by
  simp [pos, inv_mk, invRev, List.map_reverse, Function.comp_def]

/-- A positive word followed by an inverted positive word is reduced when the two words end in
different letters. -/
theorem isReduced_pos_neg (x y : List α) (h : ∀ a ∈ x.getLast?, ∀ b ∈ y.getLast?, a ≠ b) :
    FreeGroup.IsReduced (x.map (fun a => (a, true)) ++ y.reverse.map fun a => (a, false)) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_append]
  refine ⟨List.Pairwise.isChain ?_, List.Pairwise.isChain ?_, ?_⟩
  · exact List.pairwise_map.2 (List.Pairwise.imp (fun _ _ => rfl) (List.pairwise_of_forall
      (R := fun _ _ => True) fun _ _ => trivial))
  · exact List.pairwise_map.2 (List.Pairwise.imp (fun _ _ => rfl) (List.pairwise_of_forall
      (R := fun _ _ => True) fun _ _ => trivial))
  · intro p hp q hq
    simp only [List.getLast?_map, List.head?_map, List.head?_reverse, Option.mem_def,
      Option.map_eq_some_iff] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    exact fun e => absurd e (h a ha b hb)

theorem exists_common_prefix [DecidableEq α] : ∀ x y : List α, ∃ c x' y',
    x = c ++ x' ∧ y = c ++ y' ∧ ∀ a ∈ x'.head?, ∀ b ∈ y'.head?, a ≠ b
  | a :: x, b :: y => by
    by_cases h : a = b
    · subst h
      obtain ⟨c, x', y', hx, hy, hd⟩ := exists_common_prefix x y
      exact ⟨a :: c, x', y', by simp [hx], by simp [hy], hd⟩
    · exact ⟨[], a :: x, b :: y, rfl, rfl, by simpa using h⟩
  | [], y => ⟨[], [], y, rfl, rfl, by simp⟩
  | a :: x, [] => ⟨[], a :: x, [], rfl, rfl, by simp⟩

theorem exists_common_suffix [DecidableEq α] (x y : List α) : ∃ s x' y',
    x = x' ++ s ∧ y = y' ++ s ∧ ∀ a ∈ x'.getLast?, ∀ b ∈ y'.getLast?, a ≠ b := by
  obtain ⟨c, x', y', hx, hy, hd⟩ := exists_common_prefix x.reverse y.reverse
  refine ⟨c.reverse, x'.reverse, y'.reverse, ?_, ?_, ?_⟩
  · rw [← List.reverse_append, ← hx, List.reverse_reverse]
  · rw [← List.reverse_append, ← hy, List.reverse_reverse]
  · simpa [List.getLast?_reverse] using hd

/-- The reduced word of `x y⁻¹` for positive `x, y`: strip the longest common suffix. -/
theorem toWord_pos_div [DecidableEq α] (x y : List α) : ∃ s x' y', x = x' ++ s ∧ y = y' ++ s ∧
    toWord (pos x * (pos y)⁻¹) =
      x'.map (fun a => (a, true)) ++ y'.reverse.map fun a => (a, false) := by
  obtain ⟨s, x', y', hx, hy, hd⟩ := exists_common_suffix x y
  refine ⟨s, x', y', hx, hy, ?_⟩
  have e : pos x * (pos y)⁻¹ = pos x' * (pos y')⁻¹ := by
    rw [hx, hy, pos_append, pos_append]; group
  rw [e, inv_pos, pos, mul_mk, toWord_mk, isReduced_iff_reduce_eq.1 (isReduced_pos_neg x' y' hd)]

/-- **Literal normal form.** If `x y⁻¹ = z w⁻¹` for positive words, then `x, z` share a prefix and
`y, w` share another, with common suffixes `s` for `x, y` and `t` for `z, w`. -/
theorem pos_div_eq [DecidableEq α] {x y z w : List α}
    (h : pos x * (pos y)⁻¹ = pos z * (pos w)⁻¹) :
    ∃ p q s t, x = p ++ s ∧ y = q ++ s ∧ z = p ++ t ∧ w = q ++ t := by
  obtain ⟨s, x', y', hx, hy, h1⟩ := toWord_pos_div x y
  obtain ⟨t, z', w', hz, hw, h2⟩ := toWord_pos_div z w
  have e := congrArg toWord h
  rw [h1, h2] at e
  have ep := congrArg (fun L => (L.filter (·.2)).map Prod.fst) e
  have en := congrArg (fun L => (L.filter (fun p => !p.2)).map Prod.fst) e
  simp [List.filter_append, List.filter_map, Function.comp_def] at ep en
  subst ep en
  exact ⟨x', y', s, t, hx, hy, hz, hw⟩

end Words

section Rectangle
variable {α : Type*}

/-- The loop of a rectangle of words `u i j` (row `i`, column `j`): `u00 u10⁻¹ u11 u01⁻¹`. -/
def loop (u : Fin 2 → Fin 2 → List α) : FreeGroup α :=
  pos (u 0 0) * (pos (u 1 0))⁻¹ * pos (u 1 1) * (pos (u 0 1))⁻¹

/-- **Padding is conjugation.** If an endomorphism pads every word of the rectangle by a row word
on the left and a column word on the right, it conjugates the loop by the first row's pad. -/
theorem loop_pad (φ : FreeGroup α →* FreeGroup α) {u : Fin 2 → Fin 2 → List α}
    (l r : Fin 2 → List α) (hpad : ∀ i j, φ (pos (u i j)) = pos (l i ++ u i j ++ r j)) :
    φ (loop u) = pos (l 0) * loop u * (pos (l 0))⁻¹ := by
  simp only [loop, _root_.map_mul, _root_.map_inv, hpad, pos_append]
  group

/-- **A trivial loop factors literally**: `u i j = p i ++ q j`. -/
theorem loop_factor [DecidableEq α] {u : Fin 2 → Fin 2 → List α} (h : loop u = 1) :
    ∃ p q : Fin 2 → List α, ∀ i j, u i j = p i ++ q j := by
  have h' : pos (u 0 0) * (pos (u 1 0))⁻¹ = pos (u 0 1) * (pos (u 1 1))⁻¹ := by
    calc
      _ = loop u * (pos (u 0 1) * (pos (u 1 1))⁻¹) := by unfold loop; group
      _ = _ := by rw [h, one_mul]
  obtain ⟨p0, p1, s, t, h00, h10, h01, h11⟩ := pos_div_eq h'
  refine ⟨![p0, p1], ![s, t], fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using h10
  · simpa using h11

/-- Branch normalization: the words of each row begin with different letters, and the words of
each column end with different letters. -/
structure Branched (u : Fin 2 → Fin 2 → List α) : Prop where
  row : ∀ i, (u i 0).head? ≠ (u i 1).head?
  col : ∀ j, (u 0 j).getLast? ≠ (u 1 j).getLast?

/-- A literally factored rectangle is not branch-normalized. -/
theorem not_branched_of_factor {u : Fin 2 → Fin 2 → List α} {p q : Fin 2 → List α}
    (h : ∀ i j, u i j = p i ++ q j) (hb : Branched u) : False := by
  have hp : ∀ i, p i = [] := by
    intro i
    by_contra hne
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
    exact hb.row i (by rw [h i 0, h i 1, ht]; rfl)
  exact hb.col 0 (by rw [h 0 0, h 1 0, hp 0, hp 1])

end Rectangle

section Substitution
variable {α : Type*}

/-- The endomorphism of the free group induced by a substitution. -/
def substHom (σ : α → List α) : FreeGroup α →* FreeGroup α := FreeGroup.lift fun a => pos (σ a)

/-- The `n`-th power of a substitution on words. -/
def iter (σ : α → List α) (n : ℕ) : List α → List α := (fun w => w.flatMap σ)^[n]

theorem substHom_pos (σ : α → List α) (w : List α) : substHom σ (pos w) = pos (w.flatMap σ) := by
  induction w with
  | nil => simp [pos_nil]
  | cons a w ih =>
    rw [pos_cons, _root_.map_mul, ih, List.flatMap_cons, pos_append, substHom, FreeGroup.lift_apply_of]

theorem substHom_iterate (σ : α → List α) (n : ℕ) (w : List α) :
    (substHom σ)^[n] (pos w) = pos (iter σ n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, substHom_pos, ih]; rfl

theorem iterate_hom {G : Type*} [Group G] (f : G →* G) : ∀ n : ℕ, ∃ ψ : G →* G, ⇑ψ = f^[n]
  | 0 => ⟨MonoidHom.id G, rfl⟩
  | n + 1 => by
    obtain ⟨ψ, h⟩ := iterate_hom f n
    exact ⟨f.comp ψ, by rw [Function.iterate_succ', ← h]; rfl⟩

theorem coeff_pos_single [DecidableEq α] (w : List α) (b : α) :
    coeff (pos w) [b] = (w.count b : ℚ) := by
  induction w with
  | nil => rw [pos_nil, coeff_one (by simp)]; simp
  | cons a w ih =>
    rw [pos_cons, coeff_of_mul_cons, ih, coeff_nil, List.count_cons]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The rational incidence of a substitution: entry `(b, a)` counts `b` in `σ a`. -/
def incQ [DecidableEq α] (σ : α → List α) : Matrix α α ℚ :=
  Matrix.of fun b a => ((σ a).count b : ℚ)

/-- The abelianized incidence of the induced endomorphism is the incidence of the substitution. -/
theorem incMat_substHom [Fintype α] [DecidableEq α] (σ : α → List α) :
    incMat (substHom σ) = incQ σ := by
  ext b a
  simp only [incMat, incQ, Matrix.of_apply, inc]
  rw [substHom, FreeGroup.lift_apply_of, coeff_pos_single]

end Substitution

section Composition

/-- **Padded loops are trivial.** For a substitution on three letters with irreducible nonunit
incidence, a rectangle padded by a positive power, `σⁿ(u i j) = l i ++ u i j ++ r j`, has trivial
loop. -/
theorem padded_loop_trivial (σ : Fin 3 → List (Fin 3)) (hM : Irreducible (incQ σ).charpoly)
    (hdet : 1 < ‖((incQ σ).det : ℂ)‖) {n : ℕ} (hn : 0 < n) {u : Fin 2 → Fin 2 → List (Fin 3)}
    (l r : Fin 2 → List (Fin 3)) (hpad : ∀ i j, iter σ n (u i j) = l i ++ u i j ++ r j) :
    loop u = 1 := by
  rw [← incMat_substHom] at hM hdet
  obtain ⟨ψ, hψ⟩ := iterate_hom (substHom σ) n
  refine no_periodic_conjugacy (substHom σ) hM hdet hn (h := pos (l 0)) ?_
  rw [← hψ]
  exact loop_pad ψ l r fun i j => by rw [hψ, substHom_iterate, hpad]

/-- **Padded rectangles factor literally.** -/
theorem padded_rectangle_factors (σ : Fin 3 → List (Fin 3)) (hM : Irreducible (incQ σ).charpoly)
    (hdet : 1 < ‖((incQ σ).det : ℂ)‖) {n : ℕ} (hn : 0 < n) {u : Fin 2 → Fin 2 → List (Fin 3)}
    (l r : Fin 2 → List (Fin 3)) (hpad : ∀ i j, iter σ n (u i j) = l i ++ u i j ++ r j) :
    ∃ p q : Fin 2 → List (Fin 3), ∀ i j, u i j = p i ++ q j :=
  loop_factor (padded_loop_trivial σ hM hdet hn l r hpad)

/-- **No branch-normalized padded rectangle** under an irreducible nonunit incidence. -/
theorem no_branched_padded_rectangle (σ : Fin 3 → List (Fin 3))
    (hM : Irreducible (incQ σ).charpoly) (hdet : 1 < ‖((incQ σ).det : ℂ)‖) {n : ℕ} (hn : 0 < n)
    {u : Fin 2 → Fin 2 → List (Fin 3)} (l r : Fin 2 → List (Fin 3))
    (hpad : ∀ i j, iter σ n (u i j) = l i ++ u i j ++ r j) (hb : Branched u) : False := by
  obtain ⟨p, q, h⟩ := padded_rectangle_factors σ hM hdet hn l r hpad
  exact not_branched_of_factor h hb

open Psc.PeriodicPartnerHull in
/-- The same, stated for a length substitution of the hull and its power words `iterWord`. -/
theorem no_branched_padded_rectangle_hull (L : LengthSubst (Fin 3))
    (hM : Irreducible (L.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((L.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) {n : ℕ} (hn : 0 < n)
    {u : Fin 2 → Fin 2 → List (Fin 3)} (l r : Fin 2 → List (Fin 3))
    (hpad : ∀ i j, (u i j).flatMap (L.iterWord n) = l i ++ u i j ++ r j) (hb : Branched u) :
    False := by
  have e : L.incidence.map (Nat.cast : ℕ → ℚ) = incQ L.σ := by
    ext b a; simp [incQ, LengthSubst.incidence]
  rw [e] at hM hdet
  exact no_branched_padded_rectangle L.σ hM hdet hn l r
    (fun i j => by rw [iter, ← Psc.PeriodicPartnerEvenTails.flatMap_iterWord, hpad]) hb

end Composition
end Psc.PaddedRectangleDraft
