/- Subdivision invariance of degree-one cellular rational cohomology.
   Edge identities and orientation survive subdivision; parallel edges
   are never identified by their endpoints. -/
import PscVerif.BargeDiamondModel

set_option autoImplicit false

namespace Psc.H4Subdivision
open Function Set Module Psc.GraphCohomology
open scoped BigOperators

variable {V E : Type*} (src tgt : E → V) (n : ℕ)

abbrev SubV (V E : Type*) (n : ℕ) := V ⊕ (E × Fin n)
abbrev SubE (E : Type*) (n : ℕ) := E × Fin (n+1)

def vertexAt (e : E) (k : ℕ) : SubV V E n :=
  if h : k = 0 then .inl (src e)
  else if h' : k ≤ n then .inr (e,⟨k-1,by omega⟩)
  else .inl (tgt e)

def subSrc (p : SubE E n) : SubV V E n := vertexAt src tgt n p.1 p.2
def subTgt (p : SubE E n) : SubV V E n := vertexAt src tgt n p.1 (p.2+1)

def edgeValue (φ : SubE E n → ℚ) (e : E) (k : ℕ) : ℚ :=
  if h : k < n+1 then φ (e,⟨k,h⟩) else 0

theorem sum_edgeValue (φ : SubE E n → ℚ) (e : E) :
    ∑ k : Fin (n+1), φ (e,k) = ∑ k ∈ Finset.range (n+1), edgeValue n φ e k := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [edgeValue,k.isLt]

theorem telescoping (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (k+1)-f k) = f m-f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; ring

/-- Integration over the oriented subedges. -/
def sumSub : (SubE E n → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun φ e := ∑ k : Fin (n+1), φ (e,k)
  map_add' φ ψ := by ext e; simp [Finset.sum_add_distrib]
  map_smul' a φ := by ext e; simp [Finset.mul_sum]

theorem sum_coboundary (ψ : SubV V E n → ℚ) :
    sumSub n (coboundary (subSrc src tgt n) (subTgt src tgt n) ψ) =
      coboundary src tgt (ψ ∘ Sum.inl) := by
  funext e
  change ∑ k : Fin (n+1), (ψ (vertexAt src tgt n e (k+1))-ψ (vertexAt src tgt n e k)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => ψ (vertexAt src tgt n e (k+1))-ψ (vertexAt src tgt n e k))]
  rw [telescoping (fun k => ψ (vertexAt src tgt n e k)) (n+1)]
  simp [vertexAt,coboundary]

/-- Cochains supported on the last subedge provide a right inverse. -/
def lastLift (φ : E → ℚ) (p : SubE E n) : ℚ := if (p.2:ℕ)=n then φ p.1 else 0

theorem sum_lastLift (φ : E → ℚ) : sumSub n (lastLift n φ) = φ := by
  funext e
  change (∑ k : Fin (n+1), lastLift n φ (e,k)) = φ e
  let z : Fin (n+1) := ⟨n,by omega⟩
  rw [Finset.sum_eq_single z]
  · simp [lastLift,z]
  · intro k hk hne
    have h : (k:ℕ) ≠ n := fun he => hne (Fin.ext he)
    simp [lastLift,h]
  · simp

/-- Prefix integration from the zero potential at each original vertex. -/
def prefixPotential (φ : SubE E n → ℚ) : SubV V E n → ℚ
  | .inl _ => 0
  | .inr (e,k) => ∑ i ∈ Finset.range (k+1), edgeValue n φ e i

theorem prefix_at (φ : SubE E n → ℚ) (h : sumSub n φ = 0) (e : E) (k : ℕ) (hk : k ≤ n+1) :
    prefixPotential n φ (vertexAt src tgt n e k) = ∑ i ∈ Finset.range k, edgeValue n φ e i := by
  by_cases hk0 : k = 0
  · subst k; simp [vertexAt,prefixPotential]
  · by_cases hkn : k ≤ n
    · have he : k-1+1 = k := by omega
      simp [vertexAt,hk0,hkn,prefixPotential,he]
    · have he : k = n+1 := by omega
      subst k
      have hz : ∑ i : Fin (n+1), φ (e,i) = 0 := congrFun h e
      rw [sum_edgeValue n φ e] at hz
      simp [vertexAt,prefixPotential,hz]

theorem sum_zero_exact (φ : SubE E n → ℚ) (h : sumSub n φ = 0) :
    coboundary (subSrc src tgt n) (subTgt src tgt n) (prefixPotential n φ) = φ := by
  funext p
  rcases p with ⟨e,k⟩
  change prefixPotential n φ (vertexAt src tgt n e (k+1))-
    prefixPotential n φ (vertexAt src tgt n e k) = _
  rw [prefix_at src tgt n φ h e (k+1) (by omega),prefix_at src tgt n φ h e k (by omega),
    Finset.sum_range_succ]
  simp [edgeValue,k.isLt]

noncomputable def sumH1 : H1 (subSrc src tgt n) (subTgt src tgt n) →ₗ[ℚ] H1 src tgt :=
  (LinearMap.range (coboundary (subSrc src tgt n) (subTgt src tgt n))).mapQ
    (LinearMap.range (coboundary src tgt)) (sumSub n) (by
      rintro _ ⟨ψ,rfl⟩
      exact ⟨ψ ∘ Sum.inl,(sum_coboundary src tgt n ψ).symm⟩)

theorem sumH1_surjective : Surjective (sumH1 src tgt n) := by
  intro z
  obtain ⟨φ,rfl⟩ := (LinearMap.range (coboundary src tgt)).mkQ_surjective z
  refine ⟨Submodule.Quotient.mk (lastLift n φ),?_⟩
  rw [sumH1,Submodule.mapQ_apply,sum_lastLift,Submodule.mkQ_apply]

theorem sumH1_injective : Injective (sumH1 src tgt n) := by
  intro x y hxy
  obtain ⟨φ,rfl⟩ := (LinearMap.range (coboundary (subSrc src tgt n) (subTgt src tgt n))).mkQ_surjective x
  obtain ⟨χ,rfl⟩ := (LinearMap.range (coboundary (subSrc src tgt n) (subTgt src tgt n))).mkQ_surjective y
  simp only [sumH1,Submodule.mkQ_apply,Submodule.mapQ_apply,Submodule.Quotient.eq] at hxy ⊢
  obtain ⟨ψ,hψ⟩ := hxy
  let Ψ : SubV V E n → ℚ := fun v => match v with
    | .inl a => ψ a
    | .inr (e,_) => ψ (src e)
  let θ := φ-χ-coboundary (subSrc src tgt n) (subTgt src tgt n) Ψ
  have ht : sumSub n θ = 0 := by
    dsimp [θ]
    rw [map_sub,map_sub,sum_coboundary,show Ψ ∘ Sum.inl = ψ from rfl,hψ,sub_self]
  have he := sum_zero_exact src tgt n θ ht
  refine ⟨prefixPotential n θ + Ψ,?_⟩
  rw [map_add,he]
  dsimp [θ]
  abel

/-- Subdivision by any fixed number of internal vertices preserves cellular
H¹ by oriented path summation, including loops and parallel edges. -/
noncomputable def subdivisionEquiv : H1 (subSrc src tgt n) (subTgt src tgt n) ≃ₗ[ℚ] H1 src tgt :=
  LinearEquiv.ofBijective (sumH1 src tgt n) ⟨sumH1_injective src tgt n,sumH1_surjective src tgt n⟩

end Psc.H4Subdivision
