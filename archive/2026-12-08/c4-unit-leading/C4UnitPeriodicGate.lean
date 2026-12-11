/- Conditional TT/NI on the actual powered literal carrier.
Unit geometry/extraction problems are not assumed solved. -/
import C4UnitCoordinateSupport
import C4LiteralTrackLegality

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Psc.C4UnitPeriodicGate

open Function Set Matrix Polynomial Module
open Psc.Binomial Psc.ParikhIntertwiner Psc.ParikhRank Psc.SignedCocycle
open Psc.StrictSystem Psc.C4StrictLiteralBinding Psc.C4CollaredSpectrum
open Psc.C4PoweredStrictCofactor Psc.C4IntegralCofactor Psc.KernelCofactor
open Psc.C4ActualPeriodicCounting Psc.C4PeriodicForkGate
open Psc.C4LiteralTrackPlacement Psc.C4LiteralTrackLegality
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.C4RawLiteralCarrier Psc.C4SwapOddCofactor Psc.C4TensorSpectrum
open Psc.C4UnitResonance Psc.C4UnitTensor Psc.C4UnitCoordinateSupport

variable {B : Finset Pair}
variable (S : LengthSubst (Fin 3)) (P : ℕ)
variable (strict : StrictSystem (S.pow P).σ B)
variable [Nonempty (States B)]
local notation "T" => S.pow P
local notation "A" => strict.toChildSystem (LengthSubst.ne_nil (S.pow P))
local notation "H" => carrier T strict

/-- Both literal seed tracks must be legal. -/
structure LegalTracks (S : LengthSubst (Fin 3)) (B : Finset Pair) : Prop where
  top : ∀ c : States B,seedLegal S (topWord c)
  bottom : ∀ c : States B,seedLegal S (bottomWord c)

variable (legal : LegalTracks S B)

abbrev actualTop := topTrack S P strict (top_legal_of_words S P strict legal.top)
abbrev actualBottom := bottomTrack S P strict (bottom_legal_of_words S P strict legal.bottom)

theorem actualTop_comm :
    Semiconj (actualTop S P strict legal) (inflateH (S:=H)) ((inflateH (S:=S))^[P]) :=
  topTrack_semiconj S P strict (top_legal_of_words S P strict legal.top)

theorem actualBottom_comm :
    Semiconj (actualBottom S P strict legal) (inflateH (S:=H)) ((inflateH (S:=S))^[P]) :=
  bottomTrack_semiconj S P strict (bottom_legal_of_words S P strict legal.bottom)

def PeriodicInjective : Prop :=
  ∀ n : ℕ,0<n →
    Injective (fixedTrack (actualTop S P strict legal) P n (actualTop_comm S P strict legal))

/-- Actual trace surplus with both endpoint corrections retained. -/
theorem bounded_surplus (hP : 0<P) (hβ : 1<S.β)
    (hinj : PeriodicInjective S P strict legal) :
    ∀ n : ℕ,0<n →
      (((H).incidence^n).trace : ℝ) ≤ (((T).incidence^n).trace : ℝ) +
        (2*Fintype.card (States B)+9 : ℕ) := by
  intro n hn
  have hβH : 1<(H).β := by
    change 1<S.β^P
    exact one_lt_pow₀ hβ hP.ne'
  have hb := actual_surplus_bound (actualTop S P strict legal) P n hP hn hβH hβ
    (actualTop_comm S P strict legal) (hinj n hn)
  rw [powered_incidence, ← pow_mul]
  have hb' : ((H).incidence^n).trace ≤
      (S.incidence^(P*n)).trace+(2*Fintype.card (States B)+9) := by
    simpa [add_assoc] using hb
  exact_mod_cast hb'

/-- TT on the integral cofactor, not the full incidence spectrum. -/
theorem neutral_kernel (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hinj : PeriodicInjective S P strict legal) (z : ℂ)
    (hz : aeval z (kerRestrict (pcQ_ncQ A)).charpoly=0) :
    z=0 ∨ Torsion z := by
  obtain ⟨f,hf,hfactor,hker⟩ := carrier_cofactor T strict hi
  rw [← hker] at hz
  have hz' : aeval z f = 0 := by
    simpa only [← algebraMap_int_eq,Polynomial.aeval_map_algebraMap] using hz
  exact integral_root_neutral f hf
    (cofactor_closed_disk (T).incidence (H).incidence f hf hfactor _
      (bounded_surplus S P strict legal hP hβ hinj)) z hz'

theorem flat_kernel_or_incidence (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hinj : PeriodicInjective S P strict legal) (z : ℂ)
    (hz : aeval z (NcQ A).charpoly=0) :
    aeval z ((wordMatrix S.σ)^P).charpoly=0 ∨ z=0 ∨ Torsion z := by
  obtain ⟨f,hf,hfactor,_⟩ := carrier_cofactor T strict hi
  have he : ((H).incidence.map (Nat.cast : ℕ → ℚ)) = NcQ A := by
    rw [carrier_incidence T strict]
    rfl
  rw [← he] at hz
  have hh := support_of_surplus (T).incidence (H).incidence f hf hfactor _
    (bounded_surplus S P strict legal hP hβ hinj) z hz
  change aeval z (wordMatrix (T).σ).charpoly=0 ∨ z=0 ∨ Torsion z at hh
  rwa [powered_wordMatrix] at hh

private theorem actual_raw_intertwines (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d) :
    ∀ x,D A d ((NcQ A).toLin' x) =
      (tensorPower ((wordMatrix S.σ)^P) d).toLin' (D A d x) := by
  intro x
  rw [← actual_edgeOp T strict,← powered_wordMatrix]
  exact rawMap_intertwines _ _ (T).σ (children strict) hd hlo (child_top strict) (child_bottom strict) x

variable (R : UnitRoots (wordMatrix S.σ))
variable (V : Matrix (Fin 3) (Fin 3) ℂ)
variable (hV : IsUnit V.det)
variable (hdiag : (wordMatrix S.σ).map (algebraMap ℚ ℂ)=V*diagonal R.x*V⁻¹)
include R hV hdiag

/-- Flat: equal-weight or genuine powered incidence resonance. -/
theorem flat_coordinate_resonance (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hinj : PeriodicInjective S P strict legal)
    (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d)
    (v : State A→ℚ) (i : TensorIndex d)
    (hne : coords V d (D A d v) i≠0) :
    (counts d i 0=counts d i 1 ∧ counts d i 1=counts d i 2) ∨
      ∃ a : Fin 3,∃ m : ℕ,(∀ b : Fin 3,counts d i b=m+if b=a then 1 else 0) ∧
        (algebraMap ℚ ℂ (wordMatrix S.σ).det)^(m*P)=1 := by
  have hr := intertwiner_coordinate_root (NcQ A).toLin' ((wordMatrix S.σ)^P)
    (fun a=>R.x a^P) V hV (powered_diagonal R V hV hdiag P) d (D A d)
    (actual_raw_intertwines S P strict d hd hlo) v i hne
  rw [Matrix.charpoly_toLin'] at hr
  rcases flat_kernel_or_incidence S P strict legal hP hβ hi hinj _ hr with h | h | h
  · obtain ⟨a,ha⟩ := powered_incidence_roots R V hV hdiag P _ h
    exact Or.inr ⟨a,(powered_incidence_eq R P d hP i a).mp ha⟩
  · rw [weight_pow] at h
    exact (pow_ne_zero _ (weight_ne_zero R d i) h).elim
  · exact Or.inl ((powered_weight_torsion R P d hP i).mp h)

theorem flat_degree_resonance (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hinj : PeriodicInjective S P strict legal)
    (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d)
    (hne : D A d≠0) : d%3=0 ∨ d%3=1 := by
  obtain ⟨v,i,hvi⟩ := nonzero_coordinate V hV d (D A d) hne
  rcases flat_coordinate_resonance S P strict legal R V hV hdiag hP hβ hi hinj d hd hlo v i hvi
    with h | ⟨a,m,hm,_⟩
  · have hsum := counts_total d i
    omega
  · obtain ⟨n,hn⟩ := shape_degree (show IncidenceShape d i a from ⟨m,hm⟩)
    omega

/-- Swap-symmetric: all nonzero coordinates are cofactor roots. -/
theorem odd_coordinate_resonance (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hswap : ∀ p∈B,p.swap∈B)
    (hinj : PeriodicInjective S P strict legal)
    (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d)
    (v : State A→ℚ) (i : TensorIndex d)
    (hne : coords V d (D A d v) i≠0) :
    counts d i 0=counts d i 1 ∧ counts d i 1=counts d i 2 := by
  let N := strict.lexNormOf (T).ne_nil hswap
  let w := oddKer A N (strict.toChildSystem_equiv1 (T).ne_nil) v
  have he : Dker A d w = D A d v := Dker_odd A N (strict.toChildSystem_equiv1 (T).ne_nil) d v
  have hQ : ∀ x,Dker A d (kerRestrict (pcQ_ncQ A) x) =
      (tensorPower ((wordMatrix S.σ)^P) d).toLin' (Dker A d x) :=
    fun x=>actual_raw_intertwines S P strict d hd hlo x.val
  have hr := intertwiner_coordinate_root (kerRestrict (pcQ_ncQ A)) ((wordMatrix S.σ)^P)
    (fun a=>R.x a^P) V hV (powered_diagonal R V hV hdiag P) d (Dker A d) hQ w i
    (by rwa [he])
  rcases neutral_kernel S P strict legal hP hβ hi hinj _ hr with hz | ht
  · rw [weight_pow] at hz
    exact (pow_ne_zero _ (weight_ne_zero R d i) hz).elim
  · exact (powered_weight_torsion R P d hP i).mp ht

theorem odd_degree_resonance (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hswap : ∀ p∈B,p.swap∈B)
    (hinj : PeriodicInjective S P strict legal)
    (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d)
    (hne : D A d≠0) : 3∣d := by
  obtain ⟨v,i,hvi⟩ := nonzero_coordinate V hV d (D A d) hne
  have he := odd_coordinate_resonance S P strict legal R V hV hdiag hP hβ hi hswap hinj d hd hlo v i hvi
  have hsum := counts_total d i
  exact ⟨counts d i 0,by omega⟩

omit hV hdiag in
/-- Construct the first differing degree, retaining all prerequisites. -/
theorem unit_NI (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hswap : ∀ p∈B,p.swap∈B)
    (hinj : PeriodicInjective S P strict legal) :
    ∃ d : ℕ, 2≤d ∧ Lower (fun p : State A=>p.val.1) (fun p=>p.val.2) d ∧
      D A d≠0 ∧ 3∣d ∧
      ∃ V : Matrix (Fin 3) (Fin 3) ℂ,IsUnit V.det ∧
        (wordMatrix S.σ).map (algebraMap ℚ ℂ)=V*diagonal R.x*V⁻¹ ∧
        ∀ v : State A→ℚ,∀ i : TensorIndex d,coords V d (D A d v) i≠0 →
          counts d i 0=counts d i 1 ∧ counts d i 1=counts d i 2 := by
  obtain ⟨d,hd,hlo,hne,_⟩ := literal_first strict
  obtain ⟨U,hU,hdiagU⟩ := diagonalization_of_roots _ R.x R.distinct R.root
  exact ⟨d,hd,hlo,hne,odd_degree_resonance S P strict legal R U hU hdiagU hP hβ hi hswap hinj
    d (by omega) hlo hne,U,hU,hdiagU,
    odd_coordinate_resonance S P strict legal R U hU hdiagU hP hβ hi hswap hinj d (by omega) hlo⟩

omit hV hdiag in
/-- A forbidden degree gives a positive-period actual top collision. -/
theorem forbidden_odd_degree_collision (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hswap : ∀ p∈B,p.swap∈B)
    (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d)
    (hne : D A d≠0) (hforbid : ¬3∣d) :
    ∃ n : ℕ,0<n ∧ ¬Injective (fixedTrack (actualTop S P strict legal) P n
      (actualTop_comm S P strict legal)) := by
  by_contra! h
  have hinj : PeriodicInjective S P strict legal := h
  obtain ⟨U,hU,hdiagU⟩ := diagonalization_of_roots _ R.x R.distinct R.root
  exact hforbid (odd_degree_resonance S P strict legal R U hU hdiagU hP hβ hi hswap hinj d hd hlo hne)

omit hV hdiag in
/-- Distinct partners additionally require actual ordered-pair recovery
and the geometric relation. -/
theorem forbidden_odd_degree_fork (hP : 0<P) (hβ : 1<S.β)
    (hi : Irreducible (wordMatrix (T).σ).charpoly)
    (hswap : ∀ p∈B,p.swap∈B)
    (d : ℕ) (hd : 0<d)
    (hlo : Lower (fun p : State A => p.val.1) (fun p => p.val.2) d)
    (hne : D A d≠0) (hforbid : ¬3∣d)
    (rel : S.Hull → S.Hull → Prop)
    (hpair : Injective (fun x => (actualTop S P strict legal x,actualBottom S P strict legal x)))
    (hrel : ∀ x, rel (actualTop S P strict legal x) (actualBottom S P strict legal x)) :
    ∃ n : ℕ,0<n ∧
      ∃ A₀ B₀ E₀ : ↥(fixedPoints ((inflateH (S:=S))^[P*n])),
        rel A₀.val B₀.val ∧ rel A₀.val E₀.val ∧ B₀.val≠E₀.val := by
  obtain ⟨n,hn,hni⟩ := forbidden_odd_degree_collision S P strict legal R hP hβ hi hswap d hd hlo hne hforbid
  let t := fixedTrack (actualTop S P strict legal) P n (actualTop_comm S P strict legal)
  let b := fixedTrack (actualBottom S P strict legal) P n (actualBottom_comm S P strict legal)
  have hinj : Injective (fun x => (t x,b x)) := by
    intro x y he
    apply Subtype.ext
    apply hpair
    exact Prod.ext (congrArg (fun p => p.1.val) he) (congrArg (fun p => p.2.val) he)
  obtain ⟨X,Y,Z,hXY,hXZ,hYZ⟩ := fork_of_noninjective_top
    (fun a b=>rel a.val b.val) t b hinj (fun x=>hrel x.val) hni
  exact ⟨n,hn,X,Y,Z,hXY,hXZ,fun he=>hYZ (Subtype.ext he)⟩

end Psc.C4UnitPeriodicGate
