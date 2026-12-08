/- Same complete solenoid history for periodic track pairs.
   The torus coordinate alone is NOT asserted injective in the nonunit case. -/
import C4TrackExpansion
import PscVerif.PeriodicPartnerRealization

set_option autoImplicit false
namespace Psc.C4PeriodicTrackFibre
open Function Filter Matrix Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.C4TrackExpansion
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
variable {S : LengthSubst A} (P : PisotData S)
variable (hR : Bijective (inflateH (S:=S)))

/-- A simultaneous positive inflation period makes the difference of
origin starts usable along arbitrarily late actual desubstitution levels. -/
theorem torus_eq_of_periodic_lattice_difference
    {T U : S.Hull} {p : ℕ} (hp : 0 < p)
    (hT : inflateH^[p] T = T) (hU : inflateH^[p] U = U)
    {v : A → ℝ} (hv : v ∈ lattice A)
    (hpos : (origin U).2 = (origin T).2 + S.ℓ ⬝ᵥ v) :
    torusRealize P hR U = torusRealize P hR T := by
  have hlevel (V : S.Hull) (hV : inflateH^[p] V = V) : level hR p V = V := by
    conv_lhs => rw [← hV]
    exact level_inflate_iterate hR p V
  have hmul (V : S.Hull) (hV : inflateH^[p] V = V) (j : ℕ) :
      level hR (p*j) V = V := by
    rw [level,iterate_mul]
    exact iterate_fixed (hlevel V hV) j
  have hsub : Tendsto (fun j : ℕ => p*j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun j hj => hj.trans (Nat.le_mul_of_pos_left j hp)⟩
  have hs := P.tendsto_pow_proj_zero (d := fun _ => v)
    (K := ‖P.proj v‖) (fun _ => le_rfl)
  have hlim := (((P.tendsto_psum (x := xs hR U) (cs_bound P hR U)).sub
      (P.tendsto_psum (x := xs hR T) (cs_bound P hR T))).sub hs).comp hsub
  have hlim' : Tendsto (fun j : ℕ =>
      P.psum (xs hR U) (cs hR U) (p*j) -
      P.psum (xs hR T) (cs hR T) (p*j) -
      (mat S ^ (p*j)) *ᵥ P.proj v) atTop
      (𝓝 (realVec P hR U - realVec P hR T)) := by
    simpa only [Function.comp_def,realVec,sub_zero] using hlim
  have hmem : realVec P hR U - realVec P hR T ∈ lattice A := by
    refine isClosed_lattice.mem_of_tendsto hlim' (Eventually.of_forall fun j => ?_)
    have hh := sub_mem (sub_mem
      (P.partial_sub_mem (xs_succ hR U) (cs_mem hR U) (p*j))
      (P.partial_sub_mem (xs_succ hR T) (cs_mem hR T) (p*j)))
      (pow_mulVec_mem_lattice S hv (p*j))
    have he : P.psum (xs hR U) (cs hR U) (p*j) -
        P.psum (xs hR T) (cs hR T) (p*j) -
        (mat S ^ (p*j)) *ᵥ P.proj v =
      (P.psum (xs hR U) (cs hR U) (p*j) -
        (-((S.β ^ (p*j) * xs hR U (p*j)) • P.u))) -
      (P.psum (xs hR T) (cs hR T) (p*j) -
        (-((S.β ^ (p*j) * xs hR T (p*j)) • P.u))) -
      (mat S ^ (p*j)) *ᵥ v := by
      rw [P.pow_mulVec_proj]
      simp only [xs,hmul U hU,hmul T hT,hpos,mul_add,add_smul]
      abel
    rwa [he]
  rw [torusRealize,torusRealize,QuotientAddGroup.eq]
  convert neg_mem hmem using 1
  abel

/-- On pairs with a common positive period, equality of zero coordinates
determines every coordinate. No injectivity of torusMap is required. -/
theorem realize_eq_of_periodic_torus_eq
    {T U : S.Hull} {p : ℕ} (hp : 0 < p)
    (hT : inflateH^[p] T = T) (hU : inflateH^[p] U = U)
    (hzero : torusRealize P hR U = torusRealize P hR T) :
    realize P hR U = realize P hR T := by
  have hlevel (V : S.Hull) (hV : inflateH^[p] V = V) : level hR p V = V := by
    conv_lhs => rw [← hV]
    exact level_inflate_iterate hR p V
  have hmul (V : S.Hull) (hV : inflateH^[p] V = V) (j : ℕ) :
      level hR (p*j) V = V := by
    rw [level,iterate_mul]
    exact iterate_fixed (hlevel V hV) j
  apply Subtype.ext
  funext n
  have hn : n ≤ p*n := Nat.le_mul_of_pos_left n hp
  have he : n+(p*n-n) = p*n := by omega
  have hcoord (V : S.Hull) (hV : inflateH^[p] V = V) :
      (realize P hR V).val n = (torusMap S)^[p*n-n] (torusRealize P hR V) := by
    have hh := iterate_coord S (realize P hR V) (p*n-n) n
    rw [he] at hh
    change (torusMap S)^[p*n-n] (torusRealize P hR (level hR (p*n) V)) =
      (realize P hR V).val n at hh
    rw [hmul V hV n] at hh
    exact hh.symm
  rw [hcoord U hU,hcoord T hT,hzero]

theorem same_realize_of_periodic_lattice_difference
    {T U : S.Hull} {p : ℕ} (hp : 0 < p)
    (hT : inflateH^[p] T = T) (hU : inflateH^[p] U = U)
    {v : A → ℝ} (hv : v ∈ lattice A)
    (hpos : (origin U).2 = (origin T).2 + S.ℓ ⬝ᵥ v) :
    realize P hR U = realize P hR T :=
  realize_eq_of_periodic_torus_eq P hR hp hT hU
    (torus_eq_of_periodic_lattice_difference P hR hp hT hU hv hpos)

omit [Nonempty A] in
/-- Any two actual tracks of one carrier tiling have origin locations
differing by an integral length vector: both origin tiles belong to
the very same carrier interval containing zero. -/
theorem origin_difference_of_tracks {C : Type*} (D : LengthSubst C)
    (f g : C → List A)
    (hf : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hg : ∀ c, ((g c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hfw : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (hgw : ∀ c, (D.σ c).flatMap g = (g c).flatMap S.σ)
    (hfs : SeedLegal S f) (hgs : SeedLegal S g)
    (T : D.Hull) :
    ∃ v : A → ℝ, v ∈ lattice A ∧
      (origin (track S D g hg hβ hgw hgs T)).2 =
      (origin (track S D f hf hβ hfw hfs T)).2 + S.ℓ ⬝ᵥ v := by
  let F := track S D f hf hβ hfw hfs T
  let G := track S D g hg hβ hgw hgs T
  obtain ⟨hF,hzF⟩ := tileAt_spec F 0
  obtain ⟨hG,hzG⟩ := tileAt_spec G 0
  change origin F ∈ expand S f T.val at hF
  change origin G ∈ expand S g T.val at hG
  obtain ⟨p,hp,hFp⟩ := hF
  obtain ⟨q,hq,hGq⟩ := hG
  have he : p = q := (T.property.1 0).unique
    ⟨hp,sub_support S D f hf hFp hzF⟩ ⟨hq,sub_support S D g hg hGq hzG⟩
  subst q
  obtain ⟨u,_,hu⟩ := place_prefix hFp
  obtain ⟨w,_,hw⟩ := place_prefix hGq
  refine ⟨ab w-ab u,sub_mem (ab_mem_lattice _) (ab_mem_lattice _),?_⟩
  change (origin G).2 = (origin F).2 + S.ℓ ⬝ᵥ (ab w-ab u)
  rw [dotProduct_sub,dot_ab,dot_ab,hu,hw]
  ring

/-- Periodic track pairs belong to the same complete solenoid fibre.
This does not assert equality for arbitrary (nonperiodic) expansions. -/
theorem periodic_tracks_same_fibre {C : Type*} [Nonempty C]
    (D : LengthSubst C) (f g : C → List A)
    (hf : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hg : ∀ c, ((g c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hfw : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (hgw : ∀ c, (D.σ c).flatMap g = (g c).flatMap S.σ)
    (hfs : SeedLegal S f) (hgs : SeedLegal S g)
    (T : D.Hull) {p : ℕ} (hp : 0 < p)
    (hT : (inflateH (S:=D))^[p] T = T) :
    realize P hR (track S D f hf hβ hfw hfs T) =
      realize P hR (track S D g hg hβ hgw hgs T) := by
  have hfper := (track_semiconj S D f hf hβ hfw hfs).iterate_right p T
  have hgper := (track_semiconj S D g hg hβ hgw hgs).iterate_right p T
  rw [hT] at hfper hgper
  obtain ⟨v,hv,hpos⟩ := origin_difference_of_tracks D f g hf hg hβ hfw hgw hfs hgs T
  exact (same_realize_of_periodic_lattice_difference P hR hp hfper.symm hgper.symm hv hpos).symm

end Psc.C4PeriodicTrackFibre
