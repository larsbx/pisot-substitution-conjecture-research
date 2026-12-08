import PscVerif.ParikhRank
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace Psc.KernelCofactor
open Matrix Polynomial
-- Verbatim source: proof/PscVerif/PscVerif/KernelCofactor.lean SHA256 63ea80d49fcc0a30df25878460f00662f6c3ff78c10090f7778933cb9c9d86c4
section Quotient

variable {F V Y W : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- A block upper-triangular endomorphism `(w, y) ↦ (A w + D y, B y)` of `W × Y`
has characteristic polynomial `χ_A χ_B`. -/
theorem charpoly_triangular (A : W →ₗ[F] W) (D : Y →ₗ[F] W) (B : Y →ₗ[F] Y) :
    (A.prodMap B + LinearMap.inl F W Y ∘ₗ D ∘ₗ LinearMap.snd F W Y).charpoly =
      A.charpoly * B.charpoly := by
  set bW := Module.finBasis F W
  set bY := Module.finBasis F Y
  rw [← LinearMap.charpoly_toMatrix _ (bW.prod bY), ← LinearMap.charpoly_toMatrix A bW,
    ← LinearMap.charpoly_toMatrix B bY,
    ← Matrix.charpoly_fromBlocks_zero₂₁ _ (LinearMap.toMatrix bY bW D)]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply]

omit [FiniteDimensional F V] [FiniteDimensional F Y] in
/-- `ker p` is invariant under every `n` with `p ∘ n = m ∘ p`. -/
theorem ker_invariant {p : V →ₗ[F] Y} {n : V →ₗ[F] V} {m : Y →ₗ[F] Y}
    (h : p ∘ₗ n = m ∘ₗ p) : ∀ x ∈ LinearMap.ker p, n x ∈ LinearMap.ker p := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, hx, map_zero]

/-- **The cofactor.**  If `p : V → Y` is onto and `p ∘ n = m ∘ p`, then
`χ_n = χ_m · χ_{n | ker p}`. -/
theorem charpoly_eq_mul_restrict (p : V →ₗ[F] Y) (hp : Function.Surjective p)
    (n : V →ₗ[F] V) (m : Y →ₗ[F] Y) (h : p ∘ₗ n = m ∘ₗ p) :
    n.charpoly = m.charpoly * (n.restrict (ker_invariant h)).charpoly := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  have hs' : ∀ y, p (s y) = y := fun y => LinearMap.congr_fun hs y
  have hpn : ∀ v, p (n v) = m (p v) := fun v => LinearMap.congr_fun h v
  set K := LinearMap.ker p
  have hK : ∀ v, v - s (p v) ∈ K := fun v => by simp [K, hs']
  let f : K × Y →ₗ[F] V := K.subtype.coprod s
  let g : V →ₗ[F] K × Y := (LinearMap.codRestrict K (LinearMap.id - s ∘ₗ p) hK).prod p
  have hfg : f ∘ₗ g = LinearMap.id := by ext v; simp [f, g]
  have hgf : g ∘ₗ f = LinearMap.id :=
    LinearMap.ext fun ⟨k, y⟩ => Prod.ext
      (Subtype.ext (by simp [f, g, hs', LinearMap.mem_ker.1 k.2]))
      (by simp [f, g, hs', LinearMap.mem_ker.1 k.2])
  let e : (K × Y) ≃ₗ[F] V := LinearEquiv.ofLinearMap f g hfg hgf
  have hD : ∀ y, n (s y) - s (m y) ∈ K := fun y => by simp [K, hpn, hs']
  let D : Y →ₗ[F] K := LinearMap.codRestrict K (n ∘ₗ s - s ∘ₗ m) hD
  have hconj : e.symm.conj n = (n.restrict (ker_invariant h)).prodMap m +
      LinearMap.inl F K Y ∘ₗ D ∘ₗ LinearMap.snd F K Y :=
    LinearMap.ext fun ⟨k, y⟩ => Prod.ext (Subtype.ext (by
      simp [e, f, g, D, LinearEquiv.conj_apply, hpn, hs', LinearMap.mem_ker.1 k.2]))
      (by simp [e, f, g, D, LinearEquiv.conj_apply, hpn, hs', LinearMap.mem_ker.1 k.2])
  rw [← LinearEquiv.charpoly_conj e.symm n, hconj, charpoly_triangular, mul_comm]

end Quotient

-- Verbatim source: proof/PscVerif/PscVerif/KernelCofactor.lean SHA256 63ea80d49fcc0a30df25878460f00662f6c3ff78c10090f7778933cb9c9d86c4
section Matrix

variable {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {M : Matrix κ κ F} {P : Matrix κ ι F} {N : Matrix ι ι F}

/-- `P N = M P` as linear maps. -/
theorem mulVecLin_comp_toLin' (h : P * N = M * P) :
    P.mulVecLin ∘ₗ Matrix.toLin' N = Matrix.toLin' M ∘ₗ P.mulVecLin :=
  LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, h]

/-- The restriction `N|ker P` of `N` to its invariant subspace `ker P`. -/
abbrev kerRestrict (h : P * N = M * P) :
    LinearMap.ker P.mulVecLin →ₗ[F] LinearMap.ker P.mulVecLin :=
  (Matrix.toLin' N).restrict (ker_invariant (mulVecLin_comp_toLin' h))

/-- **(a) `χ_N = χ_M · χ_{N | ker P}`** for an onto intertwiner `P N = M P`. -/
theorem charpoly_eq_mul_kerRestrict (h : P * N = M * P)
    (hP : Function.Surjective P.mulVecLin) :
    N.charpoly = M.charpoly * (kerRestrict h).charpoly := by
  have := charpoly_eq_mul_restrict _ hP _ _ (mulVecLin_comp_toLin' h)
  rwa [Matrix.charpoly_toLin', Matrix.charpoly_toLin'] at this


end Matrix
end Psc.KernelCofactor
