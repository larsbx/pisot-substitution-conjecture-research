import C4AffineSegments

namespace Psc.C4AffineChains
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineSegments.Actual
open Psc.C4StackRelation Psc.C4CollarStackLink Psc.C4CollarChainBound
open Psc.C4BoundedChainQuotient
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

def Valid (x : Mark S×ℝ) : Prop := x.2∈interval ε x.1

noncomputable def pmark (x : Mark S×ℝ) : Collar S ε :=
  markProject ε hβ hprim x.1 x.2

theorem mark_cover (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (z : Collar S ε) :
    ∃ x : Mark S×ℝ, Valid ε x ∧ pmark ε hβ hprim x=z := by
  obtain ⟨⟨m,r⟩,hr⟩ := cellProject_surjective S ε hε hsmall hβ hprim z
  cases m with
  | inl a =>
    let t := tileParam S ε a r
    refine ⟨(.inl a,t),?_,hr⟩
    change ε≤t ∧ t≤S.ℓ a-ε
    constructor
    · dsimp [t,tileParam]
      nlinarith [r.2.1,hsmall a]
    · dsimp [t,tileParam]
      nlinarith [r.2.2,hsmall a,mul_nonneg (sub_nonneg.mpr r.2.2)
        (sub_nonneg.mpr (hsmall a).le)]
  | inr p =>
    let t := seamParam ε r
    refine ⟨(.inr p,t),?_,hr⟩
    change -ε≤t ∧ t≤ε
    constructor <;> dsimp [t,seamParam] <;> nlinarith [r.2.1,r.2.2]

def MarkedChain (x y : Mark S×ℝ) : Prop :=
  Valid ε x ∧ Valid ε y ∧ CollarChain P hR ε (pmark ε hβ hprim x) (pmark ε hβ hprim y)

/-- For each positive number of links, a finite set of affine segments
represents exactly the reachable projected collar points, respecting
multiple representations of boundary vertices. -/
theorem finite_markedReach (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a) (k : ℕ) :
    ∃ F : Set (Segment (Mark S)), F.Finite ∧ ∀ x y,
      (Valid ε x ∧ Valid ε y ∧ Reach (CollarLink P hR ε) (k+1)
        (pmark ε hβ hprim x) (pmark ε hβ hprim y)) ↔ Segment.RelSet F x y := by
  obtain ⟨G,hG,hGrel⟩ := finite_direct_segments P hR ε hβ hprim hε hsmall
  induction k with
  | zero =>
    refine ⟨G,hG,fun x y => ?_⟩
    rw [← hGrel]
    constructor
    · rintro ⟨hx,hy,z,hz,hzy⟩
      change pmark ε hβ hprim x=z at hz
      rw [← hz] at hzy
      exact ⟨hx,hy,hzy⟩
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,pmark ε hβ hprim x,rfl,h⟩
  | succ k ih =>
    obtain ⟨F,hF,hFrel⟩ := ih
    refine ⟨Segment.comps F G,Segment.comps_finite hF hG,fun x y => ?_⟩
    rw [Segment.relSet_comp]
    constructor
    · rintro ⟨hx,hy,z,hxz,hzy⟩
      obtain ⟨w,hw,he⟩ := mark_cover ε hβ hprim hε hsmall z
      rw [← he] at hxz hzy
      exact ⟨w,(hFrel _ _).mp ⟨hx,hw,hxz⟩,(hGrel _ _).mp ⟨hw,hy,hzy⟩⟩
    · rintro ⟨w,hxw,hwy⟩
      obtain ⟨hx,hw,hxz⟩ := (hFrel _ _).mpr hxw
      obtain ⟨_,hy,hzy⟩ := (hGrel _ _).mpr hwy
      exact ⟨hx,hy,pmark ε hβ hprim w,hxz,hzy⟩

/-- Uniformly bounded actual collar-chain components give a finite affine
representation of the entire equivalence relation, not merely of its
generating links. -/
theorem finite_chain_segments (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    ∃ F : Set (Segment (Mark S)), F.Finite ∧ ∀ x y,
      MarkedChain P hR ε hβ hprim x y ↔ Segment.RelSet F x y := by
  obtain ⟨N,hN⟩ := chain_components_finite P hR hε hno
  have hr : ∀ x : Collar S ε, CollarLink P hR ε x x := by
    intro x
    obtain ⟨A,hA⟩ := project_surjective S ε x
    exact ⟨A,A,stack_reflexive P hR A,hA,hA⟩
  have hs : ∀ x y : Collar S ε, CollarLink P hR ε x y → CollarLink P hR ε y x :=
    fun _ _ h=>collarLink_symm P hR ε h
  obtain ⟨F,hF,hrel⟩ := finite_markedReach P hR ε hβ hprim hε hsmall N
  refine ⟨F,hF,fun x y => ?_⟩
  rw [← hrel]
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy,reach_succ_of_reach _ hr ((chain_bounded _ hr hs N hN _ _).mp h)⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy,reach_to_chain _ h⟩

end Psc.C4AffineChains
