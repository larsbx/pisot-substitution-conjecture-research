/-
# The Barge–Diamond model: stable exactness and the relative sequence

Layers H3 (relative form) and the Fibonacci limit endpoint of
`docs/c4-rank-two-research-path-and-foundations-2026-11-30.md` (§7, steps 1–3), following the
written derivation `docs/c4-bd-relative-cohomology-h3-2026-12-01.md`.

**Stable exactness.** For equivariant linear maps of finite-dimensional rational spaces,
eventual ranges preserve exactness.
* `ker_inf_eventualRange`: if `range f = ker g`, then `ker g ⊓ R_B = f(R_A)`.
* `map_eventualRange_eq`: `g(R_B) = R_C ⊓ range g`.
* `finrank_eventualRange_five`: along `0 → V₁ → ⋯ → V₅ → 0`, `e₁ + e₃ + e₅ = e₂ + e₄`.

**Fibonacci limit.** `fib_bdH1Map_surjective`: the induced map is onto, hence bijective, so
`fib_finrank_BDH1 : dim BDH1(fib) = 2`.

**The relative sequence** of the flap subgraph `S ⊆ K` (all vertices, flap edges only):
`0 → H⁰(K) → H⁰(S) → ℚ^α → H¹(K) → H¹(S) → 0`, with the inclusion, the tile coboundary, the
class of a tile cochain, and restriction to the flaps (`rel₁`–`rel₄`). It is exact
(`rel₁_injective`, `rel_exact₂`–`rel_exact₄`, `rel₄_surjective`) and equivariant for `bdMap₀`,
the transposed incidence `incT`, `bdH1Map` and the flap map (`rel₁_equiv`–`rel₄_equiv`).
* `finrank_BDH1_relative`: on a connected complex,
  `dim BDH1 + e₀(S) = rank_∞(Mᵀ) + e₁(S) + 1`.
* `finrank_BDH1_nonsingular`: with injective `Mᵀ`, `dim BDH1 + e₀(S) = |α| + e₁(S) + 1`.

Here `e_q(S)` is the dimension of the eventual range of the flap map on `H^q(S)`. Identifying
`e_q(S)` with `β_q(ER)` (the eventual-range graph comparison), the formula `3 + β₁(ER)`, and
the Čech identification (layer H4) are not done here.
-/
import PscVerif.BargeDiamondModel

namespace Psc.BDCohomology

open Module

section StableExactness

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

theorem eventualRange_eq_top_of_surjective {A : V →ₗ[ℚ] V} (h : Function.Surjective A) :
    eventualRange A = ⊤ :=
  eq_top_iff.mpr fun x _ => (Submodule.mem_iInf _).mpr fun n => by
    have hn : Function.Surjective (A ^ n) := by rw [Module.End.coe_pow]; exact h.iterate n
    obtain ⟨y, hy⟩ := hn x
    exact ⟨y, hy⟩

/-- On an invariant subspace of the eventual range, every power of `A` is onto. -/
theorem exists_pow_preimage [FiniteDimensional ℚ V] (A : V →ₗ[ℚ] V) {S : Submodule ℚ V}
    (hS : ∀ x ∈ S, A x ∈ S)
    (hSR : S ≤ eventualRange A) (n : ℕ) {y : V} (hy : y ∈ S) :
    ∃ x ∈ S, (A ^ n) x = y := by
  have hinj : Function.Injective (A.restrict hS) := fun x y hxy => by
    have h1 : A x = A y := congrArg Subtype.val hxy
    have : eventualAut A ⟨x, hSR x.2⟩ = eventualAut A ⟨y, hSR y.2⟩ := Subtype.ext h1
    have h2 := congrArg Subtype.val ((eventualAut A).injective this)
    exact Subtype.ext h2
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  induction n generalizing y with
  | zero => exact ⟨y, hy, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx, rfl⟩ := ih hy
    obtain ⟨⟨x', hx'⟩, hxx⟩ := hsurj ⟨x, hx⟩
    refine ⟨x', hx', ?_⟩
    rw [pow_succ, Module.End.mul_apply]
    exact congrArg _ (congrArg Subtype.val hxx)

/-- Equivariant maps send eventual range into eventual range. -/
theorem map_eventualRange_le {A : U →ₗ[ℚ] U} {B : V →ₗ[ℚ] V} {f : U →ₗ[ℚ] V}
    (hf : B ∘ₗ f = f ∘ₗ A) : (eventualRange A).map f ≤ eventualRange B := by
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.mem_iInf _ |>.mpr fun n => ?_
  obtain ⟨y, rfl⟩ := (Submodule.mem_iInf _).mp hx n
  exact ⟨f y, LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hf n) y⟩

/-- **Stable exactness in the middle.** If `range f = ker g`, then on eventual ranges the
kernel of `g` is the image of `f`. -/
theorem ker_inf_eventualRange [FiniteDimensional ℚ U] [FiniteDimensional ℚ V]
    {A : U →ₗ[ℚ] U} {B : V →ₗ[ℚ] V} {C : W →ₗ[ℚ] W}
    {f : U →ₗ[ℚ] V} {g : V →ₗ[ℚ] W} (hf : B ∘ₗ f = f ∘ₗ A) (hg : C ∘ₗ g = g ∘ₗ B)
    (hex : LinearMap.range f = LinearMap.ker g) :
    LinearMap.ker g ⊓ eventualRange B = (eventualRange A).map f := by
  refine le_antisymm ?_ (le_inf ?_ (map_eventualRange_le hf))
  · rintro y ⟨hy, hyR⟩
    have hS : ∀ x ∈ LinearMap.ker g ⊓ eventualRange B, B x ∈ LinearMap.ker g ⊓ eventualRange B :=
      fun x ⟨hk, hr⟩ => ⟨by
        change g (B x) = 0
        change g x = 0 at hk
        rw [← LinearMap.comp_apply, ← hg, LinearMap.comp_apply, hk, map_zero],
        mapsTo_eventualRange B hr⟩
    obtain ⟨y₀, ⟨hy₀, -⟩, rfl⟩ := exists_pow_preimage B hS inf_le_right (stab A) ⟨hy, hyR⟩
    obtain ⟨x₀, rfl⟩ := hex.ge hy₀
    refine ⟨(A ^ stab A) x₀, ?_, ?_⟩
    · rw [eventualRange_eq A le_rfl]; exact LinearMap.mem_range_self _ _
    · exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hf _) x₀).symm
  · rw [← hex]; exact LinearMap.map_le_range

/-- **Stable exactness at the end.** On eventual ranges the image of `g` is the eventual
range of `C` within the range of `g`. -/
theorem map_eventualRange_eq [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    {B : V →ₗ[ℚ] V} {C : W →ₗ[ℚ] W} {g : V →ₗ[ℚ] W} (hg : C ∘ₗ g = g ∘ₗ B) :
    (eventualRange B).map g = eventualRange C ⊓ LinearMap.range g := by
  refine le_antisymm (le_inf (map_eventualRange_le hg) LinearMap.map_le_range) ?_
  intro y hy
  have hS : ∀ z ∈ eventualRange C ⊓ LinearMap.range g, C z ∈ eventualRange C ⊓ LinearMap.range g :=
    fun z ⟨hr, v, hv⟩ => ⟨mapsTo_eventualRange C hr,
      B v, by rw [← LinearMap.comp_apply, ← hg, LinearMap.comp_apply, hv]⟩
  obtain ⟨z, ⟨-, v, rfl⟩, rfl⟩ := exists_pow_preimage C hS inf_le_left (stab B) hy
  refine ⟨(B ^ stab B) v, ?_, ?_⟩
  · rw [eventualRange_eq B le_rfl]; exact LinearMap.mem_range_self _ _
  · exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hg _) v).symm

/-- **Dimension at an exact position.** If `range f = ker g`, the eventual range of `B` splits
as the image of the eventual range of `A` plus its own image under `g`. -/
theorem finrank_eventualRange_split [FiniteDimensional ℚ U] [FiniteDimensional ℚ V]
    {A : U →ₗ[ℚ] U} {B : V →ₗ[ℚ] V} {C : W →ₗ[ℚ] W}
    {f : U →ₗ[ℚ] V} {g : V →ₗ[ℚ] W} (hf : B ∘ₗ f = f ∘ₗ A) (hg : C ∘ₗ g = g ∘ₗ B)
    (hex : LinearMap.range f = LinearMap.ker g) :
    finrank ℚ (eventualRange B) =
      finrank ℚ ((eventualRange A).map f) + finrank ℚ ((eventualRange B).map g) := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict (eventualRange B))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hk : (LinearMap.ker g).comap (eventualRange B).subtype =
      (LinearMap.ker g ⊓ eventualRange B).comap (eventualRange B).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  rw [hk, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq,
    ker_inf_eventualRange hf hg hex] at h
  omega

/-- An injective map preserves the dimension of a subspace. -/
theorem finrank_map_of_injective {f : U →ₗ[ℚ] V} (hf : Function.Injective f) (S : Submodule ℚ U) :
    finrank ℚ (S.map f) = finrank ℚ S :=
  (Submodule.equivMapOfInjective f hf S).finrank_eq.symm

/-- **Alternating dimensions along a five-term exact sequence** of equivariant maps
`0 → V₁ → V₂ → V₃ → V₄ → V₅ → 0`: the eventual ranges satisfy
`e₁ + e₃ + e₅ = e₂ + e₄`. -/
theorem finrank_eventualRange_five
    {V₁ V₂ V₃ V₄ V₅ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    [AddCommGroup V₃] [Module ℚ V₃] [AddCommGroup V₄] [Module ℚ V₄] [AddCommGroup V₅] [Module ℚ V₅]
    [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] [FiniteDimensional ℚ V₃]
    [FiniteDimensional ℚ V₄] [FiniteDimensional ℚ V₅]
    {A₁ : V₁ →ₗ[ℚ] V₁} {A₂ : V₂ →ₗ[ℚ] V₂} {A₃ : V₃ →ₗ[ℚ] V₃} {A₄ : V₄ →ₗ[ℚ] V₄}
    {A₅ : V₅ →ₗ[ℚ] V₅}
    {f₁ : V₁ →ₗ[ℚ] V₂} {f₂ : V₂ →ₗ[ℚ] V₃} {f₃ : V₃ →ₗ[ℚ] V₄} {f₄ : V₄ →ₗ[ℚ] V₅}
    (h₁ : A₂ ∘ₗ f₁ = f₁ ∘ₗ A₁) (h₂ : A₃ ∘ₗ f₂ = f₂ ∘ₗ A₂) (h₃ : A₄ ∘ₗ f₃ = f₃ ∘ₗ A₃)
    (h₄ : A₅ ∘ₗ f₄ = f₄ ∘ₗ A₄)
    (inj : Function.Injective f₁) (e₂ : LinearMap.range f₁ = LinearMap.ker f₂)
    (e₃ : LinearMap.range f₂ = LinearMap.ker f₃) (e₄ : LinearMap.range f₃ = LinearMap.ker f₄)
    (surj : Function.Surjective f₄) :
    finrank ℚ (eventualRange A₁) + finrank ℚ (eventualRange A₃) + finrank ℚ (eventualRange A₅) =
      finrank ℚ (eventualRange A₂) + finrank ℚ (eventualRange A₄) := by
  have d₂ := finrank_eventualRange_split h₁ h₂ e₂
  have d₃ := finrank_eventualRange_split h₂ h₃ e₃
  have d₄ := finrank_eventualRange_split h₃ h₄ e₄
  have d₁ := finrank_map_of_injective inj (eventualRange A₁)
  have d₅ : (eventualRange A₄).map f₄ = eventualRange A₅ := by
    rw [map_eventualRange_eq h₄, LinearMap.range_eq_top.mpr surj, inf_top_eq]
  rw [d₅] at d₄
  omega

end StableExactness

section Complex

variable {α : Type*} [Fintype α] [DecidableEq α] (D : Data α)

@[simp] theorem bdMap₁_inl (φ : BDEdge D → ℚ) (a : α) :
    bdMap₁ D φ (.inl a) =
      ((D.σ a).map fun x => φ (.inl x)).sum + ((pairs (D.σ a)).map (flapVal D φ)).sum := rfl

@[simp] theorem bdMap₁_inr (φ : BDEdge D → ℚ) (p : ↥D.L) :
    bdMap₁ D φ (.inr p) = flapVal D φ (D.last p.1.1, D.first p.1.2) := rfl

end Complex

section Fibonacci

open Psc.GraphCohomology

private abbrev eab : BDEdge fib := .inr ⟨(0, 1), by decide⟩
private abbrev eba : BDEdge fib := .inr ⟨(1, 0), by decide⟩
private abbrev eaa : BDEdge fib := .inr ⟨(0, 0), by decide⟩

private theorem fib_edge_cases (e : BDEdge fib) :
    e = .inl 0 ∨ e = .inl 1 ∨ e = eab ∨ e = eba ∨ e = eaa := by
  rcases e with a | ⟨p, hp⟩
  · fin_cases a <;> simp
  · simp only [fib, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp


private theorem cob (ψ : BDVertex (Fin 2) → ℚ) (e : BDEdge fib) :
    coboundary (bdSrc fib) (bdTgt fib) ψ e = ψ (bdTgt fib e) - ψ (bdSrc fib e) := rfl

/-- The Fibonacci cochain map is onto modulo coboundaries: `bdMap₁ φ'` hits
`φ − δψ`, where `ψ` corrects the `ab` flap to agree with the `aa` flap. -/
theorem fib_bdH1Map_surjective : Function.Surjective (bdH1Map fib) := by
  intro q
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let ψ : BDVertex (Fin 2) → ℚ := fun v => if v = .inl 1 then φ eaa - φ eab else 0
  let φ' : BDEdge fib → ℚ := Sum.elim ![φ (.inl 1) + (φ eab - φ eaa), 0] fun p =>
    if p.1 = (0, 1) then φ (.inl 0) - φ (.inl 1) - φ eab + φ eaa
    else if p.1 = (1, 0) then φ eaa else φ eba
  refine ⟨Submodule.Quotient.mk φ', ?_⟩
  rw [bdH1Map, Submodule.mapQ_apply, Submodule.Quotient.eq]
  refine ⟨ψ, ?_⟩
  funext e
  rcases fib_edge_cases e with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [cob, Pi.sub_apply, bdMap₁_inl, bdMap₁_inr]
    simp [φ', ψ, fib, pairs, Data.first, Data.last, bdSrc, bdTgt, flapVal]
    try linarith

theorem fib_finrank_BDH1 : finrank ℚ (BDH1 fib) = 2 := by
  rw [finrank_BDH1, eventualRange_eq_top_of_surjective fib_bdH1Map_surjective, finrank_top,
    fib_finrank_bdH1]

end Fibonacci


/-! ## The relative sequence of the flap subgraph -/

section Relative

open Psc.GraphCohomology

variable {α : Type*} [Fintype α] [DecidableEq α] (D : Data α)

/-- The flap subgraph `S`: all vertices, flap edges only. -/
def flapSrc (p : ↥D.L) : BDVertex α := .inr p.1.1
/-- A flap `ba` ends at the start of `a`. -/
def flapTgt (p : ↥D.L) : BDVertex α := .inl p.1.2

/-- The coboundary of the whole complex `K`. -/
abbrev δK := coboundary (bdSrc D) (bdTgt D)
/-- The coboundary of the flap subgraph `S`. -/
abbrev δS := coboundary (flapSrc D) (flapTgt D)
/-- The tile part of the coboundary: `ψ ↦ (a ↦ ψ(end a) − ψ(start a))`. -/
abbrev tileCob : (BDVertex α → ℚ) →ₗ[ℚ] (α → ℚ) :=
  coboundary (fun a : α => (.inl a : BDVertex α)) (fun a => .inr a)

/-- The transposed incidence `Mᵀ`: `t ↦ (a ↦ Σ_{x ∈ σ a} t x)`. -/
def incT : (α → ℚ) →ₗ[ℚ] (α → ℚ) where
  toFun t a := ((D.σ a).map t).sum
  map_add' _ _ := funext fun _ => List.sum_map_add ..
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

/-- A tile cochain, extended by zero on flaps. -/
def tileExt : (α → ℚ) →ₗ[ℚ] (BDEdge D → ℚ) where
  toFun t := Sum.elim t 0
  map_add' s t := by ext (a | p) <;> simp
  map_smul' c t := by ext (a | p) <;> simp

/-- A flap cochain, extended by zero on tiles. -/
def flapExt : (↥D.L → ℚ) →ₗ[ℚ] (BDEdge D → ℚ) where
  toFun g := Sum.elim 0 g
  map_add' s t := by ext (a | p) <;> simp
  map_smul' c t := by ext (a | p) <;> simp

/-- Restriction of a cochain to the flaps. -/
def flapRes : (BDEdge D → ℚ) →ₗ[ℚ] (↥D.L → ℚ) where
  toFun φ p := φ (.inr p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The flap map `F (b, a) = (last σ b, first σ a)` on legal words. -/
def flapF (p : ↥D.L) : ↥D.L := ⟨(D.last p.1.1, D.first p.1.2), D.flap p.1 p.2⟩

/-- Pullback along the flap map. -/
def flapMap : (↥D.L → ℚ) →ₗ[ℚ] (↥D.L → ℚ) where
  toFun g p := g (flapF D p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flapVal_of_mem (φ : BDEdge D → ℚ) (p : ↥D.L) : flapVal D φ p.1 = φ (.inr p) := by
  simp [flapVal, p.2]

theorem flapRes_δK : flapRes D ∘ₗ δK D = δS D := rfl

theorem flapMap_δS : flapMap D ∘ₗ δS D = δS D ∘ₗ bdMap₀ D := rfl

theorem flapRes_bdMap₁ : flapRes D ∘ₗ bdMap₁ D = flapMap D ∘ₗ flapRes D := by
  exact LinearMap.ext fun φ => funext fun p => flapVal_of_mem D φ (flapF D p)

theorem bdMap₁_tileExt : bdMap₁ D ∘ₗ tileExt D = tileExt D ∘ₗ incT D := by
  have hz : ∀ (t : α → ℚ) (p : α × α), flapVal D (tileExt D t) p = 0 := fun t p => by
    unfold flapVal; split_ifs <;> rfl
  refine LinearMap.ext fun t => funext fun e => ?_
  rcases e with a | p
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, bdMap₁_inl,
      show flapVal D (tileExt D t) = fun _ => 0 from funext (hz t)]
    simp [List.map_const', tileExt, incT]
  · exact hz t _

/-- On `ker δS`, the incidence commutes with the tile coboundary (telescoping, with every
interior flap difference zero). -/
theorem incT_tileCob {ψ : BDVertex α → ℚ} (hψ : δS D ψ = 0) :
    incT D (tileCob ψ) = tileCob (bdMap₀ D ψ) := by
  funext a
  have hfl : ∀ p ∈ pairs (D.σ a), ψ (.inl p.2) - ψ (.inr p.1) = 0 := fun p hp =>
    congrFun hψ ⟨p, D.interior a p hp⟩
  have ht := telescope (fun x => ψ (.inl x)) (fun x => ψ (.inr x)) (D.σ a) (D.ne a)
  rw [List.map_congr_left hfl, List.map_const', List.sum_replicate, smul_zero, add_zero] at ht
  exact ht

/-! ### The five spaces and their endomorphisms -/

theorem ker_δK_le : LinearMap.ker (δK D) ≤ LinearMap.ker (δS D) := fun ψ hψ => by
  rw [LinearMap.mem_ker] at hψ ⊢
  rw [← flapRes_δK, LinearMap.comp_apply, hψ, map_zero]

/-- `H⁰(K) → H⁰(S)`: inclusion. -/
def rel₁ : LinearMap.ker (δK D) →ₗ[ℚ] LinearMap.ker (δS D) := Submodule.inclusion (ker_δK_le D)

/-- `H⁰(S) → ℚ^α`: the tile coboundary. -/
def rel₂ : LinearMap.ker (δS D) →ₗ[ℚ] (α → ℚ) := tileCob ∘ₗ (LinearMap.ker (δS D)).subtype

/-- `ℚ^α → H¹(K)`: a tile cochain's class. -/
def rel₃ : (α → ℚ) →ₗ[ℚ] H1 (bdSrc D) (bdTgt D) := (LinearMap.range (δK D)).mkQ ∘ₗ tileExt D

/-- `H¹(K) → H¹(S)`: restriction to the flaps. -/
def rel₄ : H1 (bdSrc D) (bdTgt D) →ₗ[ℚ] H1 (flapSrc D) (flapTgt D) :=
  Submodule.mapQ _ _ (flapRes D) fun _ ⟨ψ, hψ⟩ => ⟨ψ, by rw [← hψ]; rfl⟩

/-- `bdMap₀` on `H⁰(K)`. -/
def end₁ : LinearMap.ker (δK D) →ₗ[ℚ] LinearMap.ker (δK D) :=
  (bdMap₀ D).restrict fun ψ hψ => by
    rw [LinearMap.mem_ker] at hψ ⊢
    rw [← LinearMap.comp_apply, bdMap_commute, LinearMap.comp_apply, hψ, map_zero]

/-- `bdMap₀` on `H⁰(S)`. -/
def end₂ : LinearMap.ker (δS D) →ₗ[ℚ] LinearMap.ker (δS D) :=
  (bdMap₀ D).restrict fun ψ hψ => by
    rw [LinearMap.mem_ker] at hψ ⊢
    rw [← LinearMap.comp_apply, ← flapMap_δS, LinearMap.comp_apply, hψ, map_zero]

/-- The flap map on `H¹(S)`. -/
noncomputable def end₅ : H1 (flapSrc D) (flapTgt D) →ₗ[ℚ] H1 (flapSrc D) (flapTgt D) :=
  Submodule.mapQ _ _ (flapMap D) fun _ ⟨ψ, hψ⟩ =>
    ⟨bdMap₀ D ψ, by rw [← hψ, ← LinearMap.comp_apply, ← flapMap_δS]; rfl⟩

/-! ### Equivariance -/

theorem rel₁_equiv : end₂ D ∘ₗ rel₁ D = rel₁ D ∘ₗ end₁ D := rfl

theorem rel₂_equiv : incT D ∘ₗ rel₂ D = rel₂ D ∘ₗ end₂ D := by
  refine LinearMap.ext fun ψ => funext fun a => ?_
  exact congrFun (incT_tileCob D (LinearMap.mem_ker.mp ψ.2)) a

theorem rel₃_equiv : bdH1Map D ∘ₗ rel₃ D = rel₃ D ∘ₗ incT D := by
  refine LinearMap.ext fun t => ?_
  simp only [rel₃, bdH1Map, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  rw [← LinearMap.comp_apply (bdMap₁ D), bdMap₁_tileExt]
  rfl

theorem rel₄_equiv : end₅ D ∘ₗ rel₄ D = rel₄ D ∘ₗ bdH1Map D := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun φ => ?_
  simp only [rel₄, end₅, bdH1Map, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply]
  rw [← LinearMap.comp_apply (flapRes D), flapRes_bdMap₁]
  rfl

/-! ### Exactness -/

theorem δK_inl (ψ : BDVertex α → ℚ) (a : α) : δK D ψ (.inl a) = tileCob ψ a := rfl
theorem δK_inr (ψ : BDVertex α → ℚ) (p : ↥D.L) : δK D ψ (.inr p) = δS D ψ p := rfl

theorem rel₁_injective : Function.Injective (rel₁ D) := Submodule.inclusion_injective _

theorem rel_exact₂ : LinearMap.range (rel₁ D) = LinearMap.ker (rel₂ D) := by
  ext ψ
  rw [rel₁, Submodule.range_inclusion, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.mem_ker, LinearMap.mem_ker, rel₂, LinearMap.comp_apply, Submodule.subtype_apply]
  have hS := LinearMap.mem_ker.mp ψ.2
  constructor
  · intro h; funext a; exact (δK_inl D ψ a).symm.trans (congrFun h _)
  · intro h; funext e; rcases e with a | p
    · exact (δK_inl D ψ a).trans (congrFun h a)
    · exact (δK_inr D ψ p).trans (congrFun hS p)

theorem rel_exact₃ : LinearMap.range (rel₂ D) = LinearMap.ker (rel₃ D) := by
  ext t
  rw [LinearMap.mem_ker, rel₃, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ, funext fun e => ?_⟩
    rcases e with a | p
    · rfl
    · exact (δK_inr D ψ p).trans (congrFun (LinearMap.mem_ker.mp ψ.2) p)
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ, LinearMap.mem_ker.mpr (funext fun p => ?_)⟩, funext fun a => ?_⟩
    · exact (δK_inr D ψ p).symm.trans (congrFun hψ (.inr p))
    · exact (δK_inl D ψ a).symm.trans (congrFun hψ (.inl a))

theorem rel_exact₄ : LinearMap.range (rel₃ D) = LinearMap.ker (rel₄ D) := by
  ext x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, rel₄, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨t, ht⟩
    rw [rel₃, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at ht
    obtain ⟨ψ, hψ⟩ := ht
    refine ⟨-ψ, funext fun p => ?_⟩
    have := congrFun hψ (.inr p)
    simp only [map_neg, Pi.neg_apply]
    rw [← δK_inr, this]
    simp [flapRes, tileExt]
  · rintro ⟨ψ, hψ⟩
    refine ⟨fun a => φ (.inl a) - tileCob ψ a, ?_⟩
    rw [rel₃, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-ψ, funext fun e => ?_⟩
    rcases e with a | p
    · simp [tileExt, δK_inl]
    · have := congrFun hψ p
      simp only [map_neg, Pi.neg_apply, Pi.sub_apply, δK_inr]
      simp [tileExt, this, flapRes]

theorem rel₄_surjective : Function.Surjective (rel₄ D) := by
  intro x
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk (flapExt D g), by rw [rel₄, Submodule.mapQ_apply]; rfl⟩

/-- **The relative sequence in eventual ranges.** Along
`0 → H⁰(K) → H⁰(S) → ℚ^α → H¹(K) → H¹(S) → 0`, the eventual ranges have alternating
dimension sum zero. -/
theorem finrank_relative :
    finrank ℚ (eventualRange (end₁ D)) + finrank ℚ (eventualRange (incT D)) +
        finrank ℚ (eventualRange (end₅ D)) =
      finrank ℚ (eventualRange (end₂ D)) + finrank ℚ (eventualRange (bdH1Map D)) :=
  finrank_eventualRange_five (rel₁_equiv D) (rel₂_equiv D) (rel₃_equiv D) (rel₄_equiv D)
    (rel₁_injective D) (rel_exact₂ D) (rel_exact₃ D) (rel_exact₄ D) (rel₄_surjective D)

/-- On a connected complex the substitution fixes `H⁰(K)`, the constants, so its eventual
range is one-dimensional. -/
theorem finrank_eventualRange_end₁ [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D)) :
    finrank ℚ (eventualRange (end₁ D)) = 1 := by
  have hid : ∀ ψ, end₁ D ψ = ψ := fun ψ => by
    have hψ := (ker_coboundary hc).mp ψ.2
    refine Subtype.ext (funext fun v => ?_)
    rcases v with a | a
    · exact hψ _ _
    · exact hψ _ _
  rw [eventualRange_eq_top_of_surjective fun ψ => ⟨ψ, hid ψ⟩, finrank_top]
  exact finrank_ker_coboundary hc

/-- Nonsingular incidence: the eventual range of `Mᵀ` is everything. -/
theorem finrank_eventualRange_incT (hM : Function.Injective (incT D)) :
    finrank ℚ (eventualRange (incT D)) = Fintype.card α := by
  rw [eventualRange_eq_top_of_surjective (LinearMap.injective_iff_surjective.mp hM),
    finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **H3, relative form.** On a connected complex,
`dim BDH1 + e₀(S) = rank_∞(Mᵀ) + e₁(S) + 1`, where `e_q(S)` is the dimension of the eventual
range of the flap map on `H^q` of the flap subgraph and `rank_∞` is the stable rank. -/
theorem finrank_BDH1_relative [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D)) :
    finrank ℚ (BDH1 D) + finrank ℚ (eventualRange (end₂ D)) =
      finrank ℚ (eventualRange (incT D)) + finrank ℚ (eventualRange (end₅ D)) + 1 := by
  have h := finrank_relative D
  rw [finrank_eventualRange_end₁ D hc] at h
  rw [finrank_BDH1]
  omega

/-- **H3 with nonsingular incidence.** On a connected complex with injective `Mᵀ`,
`dim BDH1 + e₀(S) = |α| + e₁(S) + 1`. -/
theorem finrank_BDH1_nonsingular [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D))
    (hM : Function.Injective (incT D)) :
    finrank ℚ (BDH1 D) + finrank ℚ (eventualRange (end₂ D)) =
      Fintype.card α + finrank ℚ (eventualRange (end₅ D)) + 1 := by
  rw [finrank_BDH1_relative D hc, finrank_eventualRange_incT D hM]

/-! ### Control: Fibonacci -/

theorem fib_incT_injective : Function.Injective (incT fib) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp [incT, fib] at h0 h1
  funext i
  fin_cases i
  · exact h1
  · simpa [h1] using h0

/-- With `dim BDH1 = 2` computed directly, the relative formula forces
`e₀(S) = e₁(S) + 1` for Fibonacci. -/
theorem fib_relative :
    finrank ℚ (eventualRange (end₂ fib)) = finrank ℚ (eventualRange (end₅ fib)) + 1 := by
  have h := finrank_BDH1_nonsingular fib fib_connected fib_incT_injective
  rw [fib_finrank_BDH1, Fintype.card_fin] at h
  omega

end Relative

end Psc.BDCohomology
