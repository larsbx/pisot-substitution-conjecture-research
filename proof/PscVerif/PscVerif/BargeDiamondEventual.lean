/-
# The Barge–Diamond model: the eventual-range graph and H3

Step 3 of `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md` §7, completing the
written derivation `docs/c4-bd-relative-cohomology-h3-2026-12-01.md` (ER comparison).

**Graph morphisms.** `GHom` is a morphism of finite graphs; it pulls back `H⁰ = ker δ`
(`GHom.pull₀`) and `H¹ = coker δ` (`GHom.pull₁`), functorially (`pull₀_comp`, `pull₁_comp`,
`pull₀_iter`, `pull₁_iter`).

**The eventual subgraph.** A self-map of a finite type has an idempotent positive iterate
(`exists_idempotent_iterate`); for a graph endomorphism one iterate `e` serves vertices and edges
(`exists_idempotent_iter`). Its image is the eventual subgraph (`EvV`, `EvE`, `evSrc`, `evTgt`),
whose vertices and edges are exactly the periodic ones (`mem_evV_iff`, `mem_evE_iff`). The graph
retracts onto it (`evProj`, `evIncl`), so `e*` factors through `H^q` of the subgraph with a left
inverse, and the eventual range of the pullback on `H^q(G)` has the dimension of `H^q` of the
eventual subgraph (`finrank_eventualRange_pull₀`, `finrank_eventualRange_pull₁`).

**H3.** For the flap subgraph of the Barge–Diamond complex (`flapHom`), the eventual subgraph is
the eventual-range graph `ER`, and
* `finrank_BDH1_ER`: on a connected complex, `dim BDH1 + β₀(ER) = rank_∞(Mᵀ) + β₁(ER) + 1`;
* `finrank_BDH1_eq`: with injective `Mᵀ` and connected `ER`, `dim BDH1 = |α| + β₁(ER)`, which is
  `3 + β₁(ER)` on a ternary alphabet.

The model is not identified with Čech cohomology of the hull (layer H4), and `ER` here is not yet
matched with `EventualRange` of Theorem R (step 4).
-/
import PscVerif.BargeDiamondRelative

namespace Psc.BDCohomology

open Module Psc.GraphCohomology

/-! ## An idempotent iterate of a self-map of a finite type -/

theorem exists_idempotent_iterate {X : Type*} [Finite X] (g : X → X) :
    ∃ n, 0 < n ∧ g^[n] ∘ g^[n] = g^[n] := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => g^[n]
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  set p := b - a
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have step : ∀ m, a ≤ m → g^[m + p] = g^[m] := fun m hm => by
    have : m + p = (m - a) + b := by omega
    rw [this, Function.iterate_add, ← he, ← Function.iterate_add, Nat.sub_add_cancel hm]
  have steps : ∀ j m, a ≤ m → g^[m + j * p] = g^[m] := fun j => by
    induction j with
    | zero => intro m _; simp
    | succ j ih =>
      intro m hm
      rw [show m + (j + 1) * p = (m + j * p) + p by ring, step _ (by omega), ih m hm]
  refine ⟨(a + 1) * p, Nat.mul_pos (Nat.succ_pos a) hp, ?_⟩
  rw [← Function.iterate_add, steps _ _ (Nat.le_mul_of_pos_right _ hp |>.trans' (by omega))]


/-- The image of an idempotent positive iterate is the set of periodic points. -/
theorem mem_range_iterate_iff {X : Type*} (g : X → X) {N : ℕ} (hN : 0 < N)
    (hi : g^[N] ∘ g^[N] = g^[N]) (x : X) :
    x ∈ Set.range g^[N] ↔ ∃ k, 0 < k ∧ g^[k] x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨N, hN, congrFun hi y⟩
  · rintro ⟨k, hk, hx⟩
    have hkN : ∀ j, g^[k * j] x = x := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, hx, ih]
    refine ⟨g^[k * N - N] x, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left N hk), hkN]

/-! ## Pullback along graph morphisms -/

section Pullback

variable {V E V' E' V'' E'' : Type*}
  {s t : E → V} {s' t' : E' → V'} {s'' t'' : E'' → V''}

/-- A morphism of graphs `(s, t) → (s', t')`. -/
structure GHom (s t : E → V) (s' t' : E' → V') where
  fV : V → V'
  fE : E → E'
  hs : ∀ e, s' (fE e) = fV (s e)
  ht : ∀ e, t' (fE e) = fV (t e)

/-- Composition of graph morphisms. -/
def GHom.comp (g : GHom s' t' s'' t'') (f : GHom s t s' t') : GHom s t s'' t'' where
  fV := g.fV ∘ f.fV
  fE := g.fE ∘ f.fE
  hs e := by simp [g.hs, f.hs]
  ht e := by simp [g.ht, f.ht]

/-- The identity morphism. -/
def GHom.id (s t : E → V) : GHom s t s t := ⟨_root_.id, _root_.id, fun _ => rfl, fun _ => rfl⟩

/-- The `n`-th iterate of an endomorphism. -/
def GHom.iter (f : GHom s t s t) (n : ℕ) : GHom s t s t where
  fV := f.fV^[n]
  fE := f.fE^[n]
  hs e := by
    induction n generalizing e with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f.hs]
  ht e := by
    induction n generalizing e with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, f.ht]

variable [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [Fintype V''] [Fintype E'']

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
theorem GHom.cob_comm (f : GHom s t s' t') :
    coboundary s t ∘ₗ LinearMap.funLeft ℚ ℚ f.fV =
      LinearMap.funLeft ℚ ℚ f.fE ∘ₗ coboundary s' t' := by
  refine LinearMap.ext fun ψ => funext fun e => ?_
  change ψ (f.fV (t e)) - ψ (f.fV (s e)) = ψ (t' (f.fE e)) - ψ (s' (f.fE e))
  rw [f.hs, f.ht]

/-- Pullback on `H⁰ = ker δ`. -/
def GHom.pull₀ (f : GHom s t s' t') :
    LinearMap.ker (coboundary s' t') →ₗ[ℚ] LinearMap.ker (coboundary s t) :=
  (LinearMap.funLeft ℚ ℚ f.fV).restrict fun ψ hψ => by
    rw [LinearMap.mem_ker] at hψ ⊢
    rw [← LinearMap.comp_apply, f.cob_comm, LinearMap.comp_apply, hψ, map_zero]

/-- Pullback on `H¹ = coker δ`. -/
noncomputable def GHom.pull₁ (f : GHom s t s' t') : H1 s' t' →ₗ[ℚ] H1 s t :=
  Submodule.mapQ _ _ (LinearMap.funLeft ℚ ℚ f.fE) fun _ ⟨ψ, hψ⟩ =>
    ⟨LinearMap.funLeft ℚ ℚ f.fV ψ, by rw [← hψ, ← LinearMap.comp_apply, f.cob_comm]; rfl⟩

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [Fintype V''] [Fintype E''] in
theorem GHom.pull₀_comp (g : GHom s' t' s'' t'') (f : GHom s t s' t') :
    (g.comp f).pull₀ = f.pull₀ ∘ₗ g.pull₀ := rfl

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [Fintype V''] [Fintype E''] in
theorem GHom.pull₁_comp (g : GHom s' t' s'' t'') (f : GHom s t s' t') :
    (g.comp f).pull₁ = f.pull₁ ∘ₗ g.pull₁ := by
  apply Submodule.linearMap_qext
  rfl

omit [Fintype V] [Fintype E] in
theorem GHom.pull₀_id : (GHom.id s t).pull₀ = LinearMap.id := rfl

omit [Fintype V] [Fintype E] in
theorem GHom.pull₁_id : (GHom.id s t).pull₁ = LinearMap.id := by
  apply Submodule.linearMap_qext
  rfl

omit [Fintype V] [Fintype E] in
theorem GHom.pull₀_iter (f : GHom s t s t) (n : ℕ) : (f.iter n).pull₀ = f.pull₀ ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ← ih]
    refine LinearMap.ext fun ψ => Subtype.ext (funext fun v => ?_)
    change ψ.1 (f.fV^[n + 1] v) = ψ.1 (f.fV^[n] (f.fV v))
    rw [Function.iterate_succ_apply]

omit [Fintype V] [Fintype E] in
theorem GHom.pull₁_iter (f : GHom s t s t) (n : ℕ) : (f.iter n).pull₁ = f.pull₁ ^ n := by
  induction n with
  | zero => exact GHom.pull₁_id
  | succ n ih =>
    rw [pow_succ', ← ih]
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun φ => congrArg Submodule.Quotient.mk (funext fun e => ?_)
    change φ (f.fE^[n + 1] e) = φ (f.fE^[n] (f.fE e))
    rw [Function.iterate_succ_apply]

end Pullback

/-! ## Retractions and idempotent powers -/

section Retract

variable {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- If `a ∘ b = id`, the composite `b ∘ a` has rank `dim Y`. -/
theorem finrank_range_of_retract [FiniteDimensional ℚ Y] (a : X →ₗ[ℚ] Y) (b : Y →ₗ[ℚ] X)
    (h : a ∘ₗ b = LinearMap.id) : finrank ℚ (LinearMap.range (b ∘ₗ a)) = finrank ℚ Y := by
  have hs : LinearMap.range a = ⊤ := LinearMap.range_eq_top.mpr fun y =>
    ⟨b y, LinearMap.congr_fun h y⟩
  have hi : Function.Injective b := fun y z hyz => by
    have h1 := LinearMap.congr_fun h y
    have h2 := LinearMap.congr_fun h z
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hyz]
  rw [LinearMap.range_comp_of_range_eq_top _ hs, LinearMap.finrank_range_of_inj hi]

/-- If a positive power of `A` is idempotent, the eventual range is its range. -/
theorem eventualRange_eq_of_idempotent [FiniteDimensional ℚ X] (A : X →ₗ[ℚ] X) {N : ℕ}
    (hN : 0 < N) (hi : A ^ N * A ^ N = A ^ N) : eventualRange A = LinearMap.range (A ^ N) := by
  have hk : ∀ k, A ^ (N * (k + 1)) = A ^ N := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [show N * (k + 1 + 1) = N * (k + 1) + N by ring, pow_add, ih, hi]
  rw [eventualRange_eq A (show stab A ≤ N * (stab A + 1) by nlinarith), hk]

/-- **Eventual range through a retraction.** If a positive power of `A` factors as `b ∘ a`
with `a ∘ b = id`, the eventual range of `A` has the dimension of `Y`. -/
theorem finrank_eventualRange_of_retract [FiniteDimensional ℚ X] [FiniteDimensional ℚ Y]
    (A : X →ₗ[ℚ] X) {N : ℕ} (hN : 0 < N) (a : X →ₗ[ℚ] Y) (b : Y →ₗ[ℚ] X)
    (hA : A ^ N = b ∘ₗ a) (h : a ∘ₗ b = LinearMap.id) :
    finrank ℚ (eventualRange A) = finrank ℚ Y := by
  have hi : A ^ N * A ^ N = A ^ N := by
    rw [hA]
    refine LinearMap.ext fun x => ?_
    simp only [Module.End.mul_apply, LinearMap.comp_apply]
    exact congrArg b (LinearMap.congr_fun h (a x))
  rw [eventualRange_eq_of_idempotent A hN hi, hA]
  exact finrank_range_of_retract a b h

end Retract

/-! ## The eventual subgraph of a graph endomorphism -/

section Eventual

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {s t : E → V} (f : GHom s t s t)

/-- A common idempotent iterate on vertices and edges. -/
theorem exists_idempotent_iter : ∃ n, 0 < n ∧ f.fV^[n] ∘ f.fV^[n] = f.fV^[n] ∧
    f.fE^[n] ∘ f.fE^[n] = f.fE^[n] := by
  obtain ⟨n, hn, h⟩ := exists_idempotent_iterate (Sum.map f.fV f.fE)
  have hmap : ∀ m, (Sum.map f.fV f.fE)^[m] = Sum.map f.fV^[m] f.fE^[m] := fun m => by
    induction m with
    | zero => funext x; cases x <;> rfl
    | succ m ih => rw [Function.iterate_succ, ih, Sum.map_comp_map]; rfl
  rw [hmap, Sum.map_comp_map] at h
  exact ⟨n, hn, funext fun v => by simpa using congrFun h (.inl v),
    funext fun e => by simpa using congrFun h (.inr e)⟩

/-- The idempotent period. -/
noncomputable def idemN : ℕ := (exists_idempotent_iter f).choose

theorem idemN_pos : 0 < idemN f := (exists_idempotent_iter f).choose_spec.1

/-- The idempotent power `e = f^N`. -/
noncomputable def idem : GHom s t s t := f.iter (idemN f)

theorem idem_V (v : V) : (idem f).fV ((idem f).fV v) = (idem f).fV v :=
  congrFun (exists_idempotent_iter f).choose_spec.2.1 v

theorem idem_E (e : E) : (idem f).fE ((idem f).fE e) = (idem f).fE e :=
  congrFun (exists_idempotent_iter f).choose_spec.2.2 e

/-- Vertices of the eventual subgraph: the image of `e`. -/
abbrev EvV := Set.range (idem f).fV
/-- Edges of the eventual subgraph. -/
abbrev EvE := Set.range (idem f).fE


/-- Eventual vertices are exactly the periodic vertices. -/
theorem mem_evV_iff (v : V) : v ∈ EvV f ↔ ∃ k, 0 < k ∧ f.fV^[k] v = v :=
  mem_range_iterate_iff f.fV (idemN_pos f) (exists_idempotent_iter f).choose_spec.2.1 v

/-- Eventual edges are exactly the periodic edges. -/
theorem mem_evE_iff (e : E) : e ∈ EvE f ↔ ∃ k, 0 < k ∧ f.fE^[k] e = e :=
  mem_range_iterate_iff f.fE (idemN_pos f) (exists_idempotent_iter f).choose_spec.2.2 e

/-- Source in the eventual subgraph. -/
def evSrc (x : EvE f) : EvV f :=
  ⟨s x.1, by obtain ⟨e, he⟩ := x.2; exact ⟨s e, by rw [← he, (idem f).hs]⟩⟩
/-- Target in the eventual subgraph. -/
def evTgt (x : EvE f) : EvV f :=
  ⟨t x.1, by obtain ⟨e, he⟩ := x.2; exact ⟨t e, by rw [← he, (idem f).ht]⟩⟩

/-- The retraction `G → G_ev`. -/
noncomputable def evProj : GHom s t (evSrc f) (evTgt f) where
  fV v := ⟨(idem f).fV v, v, rfl⟩
  fE e := ⟨(idem f).fE e, e, rfl⟩
  hs e := Subtype.ext ((idem f).hs e)
  ht e := Subtype.ext ((idem f).ht e)

/-- The inclusion `G_ev → G`. -/
def evIncl : GHom (evSrc f) (evTgt f) s t := ⟨Subtype.val, Subtype.val, fun _ => rfl, fun _ => rfl⟩

theorem pull₀_idem : (idem f).pull₀ = (evProj f).pull₀ ∘ₗ (evIncl f).pull₀ := rfl

theorem pull₁_idem : (idem f).pull₁ = (evProj f).pull₁ ∘ₗ (evIncl f).pull₁ := by
  rw [← GHom.pull₁_comp]; apply Submodule.linearMap_qext; rfl

theorem pull₀_retract : (evIncl f).pull₀ ∘ₗ (evProj f).pull₀ = LinearMap.id := by
  refine LinearMap.ext fun ψ => Subtype.ext (funext fun ⟨v, w, hw⟩ => ?_)
  change ψ.1 ⟨(idem f).fV v, _⟩ = ψ.1 ⟨v, _⟩
  exact congrArg ψ.1 (Subtype.ext (by subst hw; exact idem_V f w))

theorem pull₁_retract : (evIncl f).pull₁ ∘ₗ (evProj f).pull₁ = LinearMap.id := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun φ => congrArg Submodule.Quotient.mk (funext fun ⟨e, w, hw⟩ => ?_)
  change φ ⟨(idem f).fE e, _⟩ = φ ⟨e, _⟩
  exact congrArg φ (Subtype.ext (by subst hw; exact idem_E f w))

/-- **Eventual comparison on `H⁰`.** The eventual range of the pullback on `H⁰(G)` has the
dimension of `H⁰` of the eventual subgraph. -/
theorem finrank_eventualRange_pull₀ :
    finrank ℚ (eventualRange f.pull₀) =
      finrank ℚ (LinearMap.ker (coboundary (evSrc f) (evTgt f))) :=
  finrank_eventualRange_of_retract _ (idemN_pos f) _ _
    ((GHom.pull₀_iter f _).symm.trans (pull₀_idem f)) (pull₀_retract f)

/-- **Eventual comparison on `H¹`.** -/
theorem finrank_eventualRange_pull₁ :
    finrank ℚ (eventualRange f.pull₁) = finrank ℚ (H1 (evSrc f) (evTgt f)) :=
  finrank_eventualRange_of_retract _ (idemN_pos f) _ _
    ((GHom.pull₁_iter f _).symm.trans (pull₁_idem f)) (pull₁_retract f)

end Eventual

/-! ## The eventual-range graph of the Barge–Diamond complex -/

section BDEventual

variable {α : Type*} [Fintype α] [DecidableEq α] (D : Data α)

/-- The substitution on the flap subgraph: `Sum.map first last` on vertices and the flap map
on flaps. -/
def flapHom : GHom (flapSrc D) (flapTgt D) (flapSrc D) (flapTgt D) where
  fV := Sum.map D.first D.last
  fE := flapF D
  hs _ := rfl
  ht _ := rfl

theorem end₂_eq : end₂ D = (flapHom D).pull₀ :=
  LinearMap.ext fun ψ => Subtype.ext (funext fun v => by cases v <;> rfl)

theorem end₅_eq : end₅ D = (flapHom D).pull₁ := by
  apply Submodule.linearMap_qext; rfl

/-- The eventual-range graph `ER`: the image of an idempotent power of the substitution on
the flap subgraph. Its vertices are the periodic endpoints and its edges the periodic flaps. -/
abbrev erSrcBD := evSrc (flapHom D)
/-- Targets in `ER`. -/
abbrev erTgtBD := evTgt (flapHom D)

/-- `β₀(ER)`. -/
noncomputable abbrev betti₀ER : ℕ := finrank ℚ (LinearMap.ker (coboundary (erSrcBD D) (erTgtBD D)))
/-- `β₁(ER)`. -/
noncomputable abbrev betti₁ER : ℕ := finrank ℚ (H1 (erSrcBD D) (erTgtBD D))

/-- **H3.** On a connected complex,
`dim BDH1 + β₀(ER) = rank_∞(Mᵀ) + β₁(ER) + 1`. -/
theorem finrank_BDH1_ER [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D)) :
    finrank ℚ (BDH1 D) + betti₀ER D =
      finrank ℚ (eventualRange (incT D)) + betti₁ER D + 1 := by
  have h := finrank_BDH1_relative D hc
  rw [end₂_eq, finrank_eventualRange_pull₀, end₅_eq, finrank_eventualRange_pull₁] at h
  exact h

instance [Nonempty α] : Nonempty (EvV (flapHom D)) :=
  ⟨⟨_, Classical.arbitrary (BDVertex α), rfl⟩⟩

/-- **H3, the formula `|α| + β₁(ER)`.** With a connected complex, injective incidence and a
connected eventual-range graph, `dim BDH1 = |α| + β₁(ER)`; for a ternary alphabet,
`3 + β₁(ER)`. -/
theorem finrank_BDH1_eq [Nonempty α] (hc : Connected (bdSrc D) (bdTgt D))
    (hM : Function.Injective (incT D)) (hER : Connected (erSrcBD D) (erTgtBD D)) :
    finrank ℚ (BDH1 D) = Fintype.card α + betti₁ER D := by
  have h := finrank_BDH1_ER D hc
  rw [finrank_eventualRange_incT D hM, betti₀ER, finrank_ker_coboundary hER] at h
  omega

end BDEventual

end Psc.BDCohomology
