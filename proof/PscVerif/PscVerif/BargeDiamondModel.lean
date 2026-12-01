/-
# The Barge–Diamond model of first cohomology

Layer H2 of `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md`.

**Stationary direct limits.** For an endomorphism `A` of a finite-dimensional rational space
`M`, `Lim A` is the direct limit of `M → M → ⋯` with every transition `A`.
* `eventualRange A = ⨅ n, range (Aⁿ)`, and `A` restricts to an automorphism `eventualAut A`
  of it.
* `limEquiv : Lim A ≃ₗ[ℚ] eventualRange A` and `finrank_lim`: the limit is the eventual range.

**The Barge–Diamond complex** of a one-dimensional substitution with two-letter language `L`.
* The vertices are a start point and an end point per letter (`BDVertex`).
* The edges are one tile per letter, from its start to its end, and one vertex flap per legal
  word `ba`, from the end of `b` to the start of `a` (`BDEdge`).
* The substitution induces cochain maps `bdMap₀` and `bdMap₁`. A tile goes to the path of
  tiles and flaps of its image word, and a flap `ba` goes to the flap of
  `last (σ b) · first (σ a)`.
* `bdMap_commute`: they commute with the coboundary, so they induce `bdH1Map` on `H¹`.
* `BDH1 := Lim bdH1Map`, the direct-limit model of `H¹(Ω; ℚ)`.
* `finrank_BDH1`: its dimension is that of the eventual range of `bdH1Map`.
* `finrank_bdH1`: on a connected complex, `dim H¹(K_BD) = |L| − |α| + 1`.
* `finrank_BDH1_le`: so the model's dimension is at most `|L| − |α| + 1`.
* Control: for the Fibonacci substitution the complex is connected and `dim H¹(K_BD) = 2`
  (`fib_finrank_bdH1`).

The model is not identified with Čech cohomology of the hull (layer H4), and the formula
`3 + β₁(ER)` (layer H3) is not derived.

Source decision: `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md`.
-/
import PscVerif.GraphCohomology
import Mathlib.Algebra.Colimit.Module
import Mathlib.RingTheory.Artinian.Module

namespace Psc.BDCohomology

open Module

/-! ## Stationary direct limits -/

section Stationary

variable {M : Type*} [AddCommGroup M] [Module ℚ M] (A : M →ₗ[ℚ] M)

/-- The transition `i → j` of the stationary system is `A ^ (j - i)`. -/
def step (i j : ℕ) (_ : i ≤ j) : M →ₗ[ℚ] M := A ^ (j - i)

instance directedSystem : DirectedSystem (fun _ : ℕ => M) (fun i j h => step A i j h) where
  map_self i x := by simp [step]
  map_map {k j i} hij hjk x := by
    simp only [step, ← Module.End.mul_apply, ← pow_add]
    congr 2
    omega

/-- The direct limit `M →A M →A ⋯`. -/
abbrev Lim := Module.DirectLimit (fun _ : ℕ => M) (step A)

/-- The eventual range `⋂ₙ range (Aⁿ)`. -/
def eventualRange : Submodule ℚ M := ⨅ n, LinearMap.range (A ^ n)

variable [FiniteDimensional ℚ M]

theorem exists_eventualRange_eq : ∃ N, ∀ n, N ≤ n → eventualRange A = LinearMap.range (A ^ n) :=
  Filter.eventually_atTop.mp A.eventually_iInf_range_pow_eq

/-- A stabilization index. -/
noncomputable def stab : ℕ := (exists_eventualRange_eq A).choose

theorem eventualRange_eq {n : ℕ} (h : stab A ≤ n) :
    eventualRange A = LinearMap.range (A ^ n) :=
  (exists_eventualRange_eq A).choose_spec n h

theorem mapsTo_eventualRange {x : M} (hx : x ∈ eventualRange A) : A x ∈ eventualRange A := by
  rw [eventualRange_eq A (Nat.le_succ _)]
  rw [eventualRange_eq A le_rfl] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, by rw [pow_succ', Module.End.mul_apply]⟩

/-- `A` restricted to its eventual range. -/
def eventualRestrict : eventualRange A →ₗ[ℚ] eventualRange A :=
  A.restrict fun _ hx => mapsTo_eventualRange A hx

theorem eventualRestrict_surjective : Function.Surjective (eventualRestrict A) := by
  rintro ⟨r, hr⟩
  have hr' := hr
  rw [eventualRange_eq A (Nat.le_succ _)] at hr'
  obtain ⟨y, rfl⟩ := hr'
  refine ⟨⟨(A ^ stab A) y, ?_⟩, ?_⟩
  · rw [eventualRange_eq A le_rfl]; exact LinearMap.mem_range_self _ y
  · apply Subtype.ext
    change A ((A ^ stab A) y) = (A ^ (stab A + 1)) y
    rw [pow_succ', Module.End.mul_apply]

/-- `A` is an automorphism of its eventual range. -/
noncomputable def eventualAut : eventualRange A ≃ₗ[ℚ] eventualRange A :=
  LinearEquiv.ofBijective (eventualRestrict A)
    ⟨LinearMap.injective_iff_surjective.mpr (eventualRestrict_surjective A),
      eventualRestrict_surjective A⟩

theorem coe_restrict_pow (k : ℕ) (y : eventualRange A) :
    ((eventualRestrict A ^ k) y : M) = (A ^ k) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    rfl

/-- `Aᴺ`, as a map into the eventual range. -/
noncomputable def proj : M →ₗ[ℚ] eventualRange A :=
  (A ^ stab A).codRestrict (eventualRange A) fun x => by
    rw [eventualRange_eq A le_rfl]; exact LinearMap.mem_range_self _ x

theorem proj_pow (k : ℕ) (x : M) :
    proj A ((A ^ k) x) = (eventualRestrict A ^ k) (proj A x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    apply Subtype.ext
    change (A ^ stab A) (A ((A ^ k) x)) = A ((A ^ stab A) ((A ^ k) x))
    rw [← Module.End.mul_apply (A ^ stab A), ← pow_succ, pow_succ', Module.End.mul_apply]

/-- The inverse of the restricted automorphism, as an endomorphism. -/
noncomputable def inv : eventualRange A →ₗ[ℚ] eventualRange A :=
  (eventualAut A).symm.toLinearMap

theorem inv_mul : inv A * eventualRestrict A = 1 := by
  ext x
  exact congrArg Subtype.val ((eventualAut A).symm_apply_apply x)

theorem mul_inv : eventualRestrict A * inv A = 1 := by
  ext x
  exact congrArg Subtype.val ((eventualAut A).apply_symm_apply x)

theorem inv_commute : Commute (inv A) (eventualRestrict A) :=
  (inv_mul A).trans (mul_inv A).symm

theorem inv_pow_mul (a b : ℕ) (y : eventualRange A) :
    (inv A ^ (a + b)) ((eventualRestrict A ^ b) y) = (inv A ^ a) y := by
  rw [pow_add, Module.End.mul_apply, ← Module.End.mul_apply (inv A ^ b),
    ← (inv_commute A).mul_pow, inv_mul, one_pow, Module.End.one_apply]

theorem pow_inv_pow (n : ℕ) (y : eventualRange A) :
    (eventualRestrict A ^ n) ((inv A ^ n) y) = y := by
  rw [← Module.End.mul_apply, ← (inv_commute A).symm.mul_pow, mul_inv, one_pow,
    Module.End.one_apply]

/-- The `i`-th component of the comparison map: `x ↦ A|ᴿ^{-(i+N)} (Aᴺ x)`. -/
noncomputable def comp (i : ℕ) : M →ₗ[ℚ] eventualRange A := (inv A ^ (i + stab A)) ∘ₗ proj A

/-- The comparison map from the limit to the eventual range. -/
noncomputable def toRange : Lim A →ₗ[ℚ] eventualRange A :=
  Module.DirectLimit.lift ℚ ℕ (fun _ => M) (step A) (comp A) fun i j hij x => by
    simp only [comp, LinearMap.coe_comp, Function.comp_apply, step, proj_pow]
    have : j + stab A = (i + stab A) + (j - i) := by omega
    rw [this, inv_pow_mul]

theorem toRange_of (i : ℕ) (x : M) :
    toRange A (Module.DirectLimit.of ℚ ℕ (fun _ => M) (step A) i x) = comp A i x :=
  Module.DirectLimit.lift_of _ _ _

theorem toRange_surjective : Function.Surjective (toRange A) := by
  intro r
  refine ⟨Module.DirectLimit.of ℚ ℕ (fun _ => M) (step A) 0 r, ?_⟩
  rw [toRange_of, comp, LinearMap.comp_apply, zero_add]
  have : proj A r = (eventualRestrict A ^ stab A) r :=
    Subtype.ext (coe_restrict_pow A _ r).symm
  have h := inv_pow_mul A 0 (stab A) r
  rw [zero_add, pow_zero, Module.End.one_apply] at h
  rw [this, h]

theorem toRange_injective : Function.Injective (toRange A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
  rw [toRange_of, comp, LinearMap.comp_apply] at hz
  have hp : proj A x = 0 := by
    have h := congrArg (eventualRestrict A ^ (i + stab A)) hz
    rwa [map_zero, pow_inv_pow] at h
  have hx : (A ^ stab A) x = 0 := congrArg Subtype.val hp
  rw [← Module.DirectLimit.of_f (hij := Nat.le_add_right i (stab A))]
  simp [step, hx]

/-- **The stationary limit is the eventual range.** -/
noncomputable def limEquiv : Lim A ≃ₗ[ℚ] eventualRange A :=
  LinearEquiv.ofBijective (toRange A) ⟨toRange_injective A, toRange_surjective A⟩

theorem finrank_lim : finrank ℚ (Lim A) = finrank ℚ (eventualRange A) :=
  (limEquiv A).finrank_eq

end Stationary

/-! ## The Barge–Diamond complex -/

section Complex

open Psc.GraphCohomology

variable {α : Type*}

/-- The consecutive two-letter subwords of a word. -/
def pairs : List α → List (α × α)
  | x :: y :: r => (x, y) :: pairs (y :: r)
  | _ => []

/-- Telescoping along a word: tiles and the flaps between them sum to end minus start. -/
theorem telescope (s t : α → ℚ) : ∀ (w : List α) (h : w ≠ []),
    (w.map fun x => t x - s x).sum + ((pairs w).map fun p => s p.2 - t p.1).sum =
      t (w.getLast h) - s (w.head h)
  | [x], _ => by simp [pairs]
  | x :: y :: r, _ => by
    have ih := telescope s t (y :: r) (List.cons_ne_nil _ _)
    simp only [pairs, List.map_cons, List.sum_cons, List.getLast_cons_cons,
      List.head_cons] at ih ⊢
    linarith

variable [Fintype α] [DecidableEq α]

/-- A substitution on a finite alphabet with a two-letter language `L` that holds the
two-letter subwords of every image word and is closed under the flap map
`ba ↦ last (σ b) · first (σ a)`. -/
structure Data (α : Type*) [Fintype α] [DecidableEq α] where
  σ : α → List α
  ne : ∀ a, σ a ≠ []
  L : Finset (α × α)
  interior : ∀ a, ∀ p ∈ pairs (σ a), p ∈ L
  flap : ∀ p ∈ L, ((σ p.1).getLast (ne p.1), (σ p.2).head (ne p.2)) ∈ L

variable (D : Data α)

namespace Data

/-- The first letter of `σ a`. -/
def first (a : α) : α := (D.σ a).head (D.ne a)

/-- The last letter of `σ a`. -/
def last (a : α) : α := (D.σ a).getLast (D.ne a)

end Data

/-- Vertices: `inl a` is the start of tile `a`, `inr a` its end. -/
abbrev BDVertex (α : Type*) := α ⊕ α

/-- Edges: `inl a` is the tile `a`, `inr ba` the vertex flap of the legal word `ba`. -/
abbrev BDEdge := α ⊕ ↥D.L

/-- A tile starts at its start point; a flap `ba` starts at the end of `b`. -/
def bdSrc : BDEdge D → BDVertex α
  | .inl a => .inl a
  | .inr p => .inr p.1.1

/-- A tile ends at its end point; a flap `ba` ends at the start of `a`. -/
def bdTgt : BDEdge D → BDVertex α
  | .inl a => .inr a
  | .inr p => .inl p.1.2

/-- A 1-cochain's value on the flap of `p`, and `0` off the language. -/
def flapVal (φ : BDEdge D → ℚ) (p : α × α) : ℚ :=
  if h : p ∈ D.L then φ (.inr ⟨p, h⟩) else 0

theorem flapVal_add (φ ψ : BDEdge D → ℚ) (p : α × α) :
    flapVal D (φ + ψ) p = flapVal D φ p + flapVal D ψ p := by
  unfold flapVal; split_ifs <;> simp

theorem flapVal_smul (c : ℚ) (φ : BDEdge D → ℚ) (p : α × α) :
    flapVal D (c • φ) p = c * flapVal D φ p := by
  unfold flapVal; split_ifs <;> simp

/-- The substitution on 0-cochains: a start goes to the start of the image's first letter,
an end to the end of its last letter. -/
def bdMap₀ : (BDVertex α → ℚ) →ₗ[ℚ] (BDVertex α → ℚ) where
  toFun ψ v := match v with
    | .inl a => ψ (.inl (D.first a))
    | .inr a => ψ (.inr (D.last a))
  map_add' ψ χ := by ext (a | a) <;> rfl
  map_smul' c ψ := by ext (a | a) <;> rfl

/-- The substitution on 1-cochains: a tile `a` pulls back the sum over the path of tiles and
flaps of `σ a`; a flap `ba` pulls back the flap `last (σ b) · first (σ a)`. -/
def bdMap₁ : (BDEdge D → ℚ) →ₗ[ℚ] (BDEdge D → ℚ) where
  toFun φ e := match e with
    | .inl a => ((D.σ a).map fun x => φ (.inl x)).sum + ((pairs (D.σ a)).map (flapVal D φ)).sum
    | .inr p => flapVal D φ (D.last p.1.1, D.first p.1.2)
  map_add' φ ψ := by
    ext (a | p)
    · simp only [Pi.add_apply, show flapVal D (φ + ψ) = fun p => flapVal D φ p + flapVal D ψ p
        from funext (flapVal_add D φ ψ), List.sum_map_add]; ring
    · exact flapVal_add D φ ψ _
  map_smul' c φ := by
    ext (a | p)
    · simp only [Pi.smul_apply, smul_eq_mul, show flapVal D (c • φ) = fun p => c * flapVal D φ p
        from funext (flapVal_smul D c φ), List.sum_map_mul_left, RingHom.id_apply]; ring
    · exact flapVal_smul D c φ _

theorem flapVal_coboundary (ψ : BDVertex α → ℚ) {p : α × α} (h : p ∈ D.L) :
    flapVal D (coboundary (bdSrc D) (bdTgt D) ψ) p = ψ (.inl p.2) - ψ (.inr p.1) := by
  simp [flapVal, h, coboundary, bdSrc, bdTgt]

/-- **The substitution maps commute with the coboundary.** -/
theorem bdMap_commute :
    coboundary (bdSrc D) (bdTgt D) ∘ₗ bdMap₀ D = bdMap₁ D ∘ₗ coboundary (bdSrc D) (bdTgt D) := by
  apply LinearMap.ext
  intro ψ
  funext e
  rcases e with a | ⟨⟨b, a⟩, h⟩
  · change ψ (.inr (D.last a)) - ψ (.inl (D.first a)) =
      ((D.σ a).map fun x => ψ (.inr x) - ψ (.inl x)).sum +
        ((pairs (D.σ a)).map (flapVal D (coboundary (bdSrc D) (bdTgt D) ψ))).sum
    rw [List.map_congr_left (fun p hp => flapVal_coboundary D ψ (D.interior a p hp)),
      telescope (fun x => ψ (.inl x)) (fun x => ψ (.inr x)) (D.σ a) (D.ne a)]
    rfl
  · change ψ (.inl (D.first a)) - ψ (.inr (D.last b)) =
      flapVal D (coboundary (bdSrc D) (bdTgt D) ψ) (D.last b, D.first a)
    have hf : (D.last b, D.first a) ∈ D.L := D.flap _ h
    rw [flapVal_coboundary D ψ hf]

/-- The induced map on `H¹` of the complex. -/
noncomputable def bdH1Map : H1 (bdSrc D) (bdTgt D) →ₗ[ℚ] H1 (bdSrc D) (bdTgt D) :=
  Submodule.mapQ _ _ (bdMap₁ D) fun _ ⟨ψ, hψ⟩ =>
    ⟨bdMap₀ D ψ, by rw [← hψ]; exact LinearMap.congr_fun (bdMap_commute D) ψ⟩

/-- **The Barge–Diamond model of `H¹(Ω; ℚ)`**: the direct limit of `H¹` of the complex
under the induced map. -/
abbrev BDH1 := Lim (bdH1Map D)

/-- The model is the eventual range of the induced map. -/
theorem finrank_BDH1 :
    finrank ℚ (BDH1 D) = finrank ℚ (eventualRange (bdH1Map D)) :=
  finrank_lim _

/-- On a connected complex, `dim H¹(K_BD) = |L| − |α| + 1`. -/
theorem finrank_bdH1 [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D)) :
    finrank ℚ (H1 (bdSrc D) (bdTgt D)) + Fintype.card α = D.L.card + 1 := by
  have h := finrank_H1 hc
  simp only [Fintype.card_sum, Fintype.card_coe] at h
  omega

/-- On a connected complex the model has dimension at most `|L| − |α| + 1`. -/
theorem finrank_BDH1_le [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D)) :
    finrank ℚ (BDH1 D) + Fintype.card α ≤ D.L.card + 1 := by
  rw [finrank_BDH1, ← finrank_bdH1 D hc]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

end Complex

/-! ## Control: the Fibonacci substitution -/

section Fibonacci

open Psc.GraphCohomology

/-- `a ↦ ab`, `b ↦ a`, with language `{ab, ba, aa}` (`a = 0`, `b = 1`). -/
def fib : Data (Fin 2) where
  σ := ![[0, 1], [0]]
  ne := by decide
  L := {(0, 1), (1, 0), (0, 0)}
  interior := by decide
  flap := by decide

private theorem edge (e : BDEdge fib) :
    Relation.EqvGen (fun a b => ∃ e, bdSrc fib e = a ∧ bdTgt fib e = b)
      (bdSrc fib e) (bdTgt fib e) :=
  .rel _ _ ⟨e, rfl, rfl⟩

theorem fib_connected : Connected (bdSrc fib) (bdTgt fib) := by
  have a₀ : ∀ v, Relation.EqvGen (fun a b => ∃ e, bdSrc fib e = a ∧ bdTgt fib e = b)
      v (.inl 0) := by
    have t0 := edge (.inl 0)
    have t1 := edge (.inl 1)
    have f01 := edge (.inr ⟨(0, 1), by decide⟩)
    rintro (v | v) <;> fin_cases v
    · exact .refl _
    · exact (t0.trans _ _ _ f01).symm
    · exact t0.symm
    · exact (t1.symm.trans _ _ _ f01.symm).trans _ _ _ t0.symm
  exact fun v w => (a₀ v).trans _ _ _ (a₀ w).symm

/-- The Fibonacci Barge–Diamond complex has `dim H¹ = 2`. -/
theorem fib_finrank_bdH1 : finrank ℚ (H1 (bdSrc fib) (bdTgt fib)) = 2 := by
  have h := finrank_bdH1 fib fib_connected
  have hL : fib.L.card = 3 := rfl
  simp only [Fintype.card_fin, hL] at h
  omega

end Fibonacci

end Psc.BDCohomology
