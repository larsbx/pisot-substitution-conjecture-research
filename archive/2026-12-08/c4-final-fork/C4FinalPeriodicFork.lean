/- Compose the exact December 8 powered trace obstruction with the
   retained common-cut and periodic-solenoid proof bodies. The carrier
   below is the very same literal occurrence carrier used in TT. -/
import C4PoweredTraceIdentity
import C4LiteralTrackLegality
import C4TrackControls

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4FinalPeriodicFork

open Set Function Matrix Polynomial Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.PeriodicPartnerRealization
open Psc.Binomial Psc.StrictSystem
open Psc.C4CollaredSpectrum Psc.C4PoweredStrictCofactor
open Psc.C4LiteralTrackPlacement Psc.C4LiteralTrackLegality
open Psc.C4TrackExpansion Psc.C4TrackPairRecovery Psc.C4PeriodicTrackFibre

abbrev StateSet (C : Finset (List (Fin 3) × List (Fin 3))) :=
  Psc.C4StrictLiteralBinding.States C

/-! ### The powered length functional is rationally injective -/

noncomputable def lengthEval (S : LengthSubst (Fin 3)) :
    (Fin 3 → ℚ) →ₗ[ℚ] ℝ where
  toFun v := ∑ i, v i • S.ℓ i
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul,Finset.smul_sum]

theorem length_eval_dot (S : LengthSubst (Fin 3)) (v : Fin 3→ℚ) :
    lengthEval S v = S.ℓ ⬝ᵥ (fun i => (v i:ℝ)) := by
  simp [lengthEval,Rat.smul_def,dotProduct,mul_comm]

/-- Use the existing real length eigen-equation on exactly the rational
incidence matrix consumed by the strict tensor calculation. -/
theorem length_eval_intertwine (S : LengthSubst (Fin 3)) (v : Fin 3 → ℚ) :
    lengthEval S ((wordMatrix S.σ)*ᵥv) = S.β * lengthEval S v := by
  have he : (fun i => (((wordMatrix S.σ)*ᵥv) i:ℝ)) =
      (mat S)*ᵥ(fun i => (v i:ℝ)) := by
    ext i
    simp [Matrix.mulVec,dotProduct,wordMatrix,mat,Rat.cast_sum,Rat.cast_mul]
  rw [length_eval_dot,he,dot_mat_mulVec,← length_eval_dot]

/-- No independent-length hypothesis: the positive length functional
has a proper, incidence-invariant kernel, hence trivial kernel by
irreducibility of the actual ternary incidence. -/
theorem length_independent_of_irreducible (S : LengthSubst (Fin 3))
    (hi : Irreducible (wordMatrix S.σ).charpoly) :
    LinearIndependent ℚ S.ℓ := by
  have hs : ∀ v ∈ LinearMap.ker (lengthEval S),
      (wordMatrix S.σ)*ᵥv ∈ LinearMap.ker (lengthEval S) := by
    intro v hv
    rw [LinearMap.mem_ker, length_eval_intertwine, LinearMap.mem_ker.mp hv, mul_zero]
  have hnot : LinearMap.ker (lengthEval S) ≠ ⊤ := by
    intro ht
    have hmem : (Pi.single 0 1 : Fin 3→ℚ) ∈ LinearMap.ker (lengthEval S) := by
      rw [ht]
      trivial
    have hz := LinearMap.mem_ker.mp hmem
    have hval : lengthEval S (Pi.single 0 1) = S.ℓ 0 := by
      change (∑ i : Fin 3, ((Pi.single 0 1 : Fin 3→ℚ) i) • S.ℓ i) = _
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hval] at hz
    exact (ne_of_gt (S.ℓ_pos 0)) hz
  have hk := (Psc.Cyclicity.invariant_eq_bot_or_top (wordMatrix S.σ) hi _ hs).resolve_right hnot
  rw [Fintype.linearIndependent_iff]
  intro q hq i
  have hm : q ∈ LinearMap.ker (lengthEval S) := hq
  rw [hk,Submodule.mem_bot] at hm
  exact congrFun hm i

theorem exact_lengths_of_power_irreducible (S : LengthSubst (Fin 3)) (k : ℕ)
    (hi : Irreducible (wordMatrix (S.pow k).σ).charpoly) :
    Psc.C4StrictTrackRealization.ExactLengths S :=
  Psc.C4TrackControls.exact_lengths_of_independent S
    (show LinearIndependent ℚ S.ℓ from length_independent_of_irreducible (S.pow k) hi)

/-! ### Actual pair recovery and disjointness on the literal carrier -/

section Tracks
variable {C : Finset (List (Fin 3) × List (Fin 3))}
variable (S : LengthSubst (Fin 3)) (P : ℕ)
variable (strict : StrictSystem (S.pow P).σ C)
local notation "D" => carrier (S.pow P) strict

variable (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
variable (ht : ∀ c : StateSet C, seedLegal S (topWord c))
variable (hb : ∀ c : StateSet C, seedLegal S (bottomWord c))

local notation "F" => topTrack S P strict (top_legal_of_words S P strict ht)
local notation "G" => bottomTrack S P strict (bottom_legal_of_words S P strict hb)

include strict hi in
/-- Common cut identification is transferred using equality of the
physical placement at a power, not a different hull or alphabet. -/
theorem literal_common_start : CommonStart S (topWord (C:=C)) bottomWord := by
  have hex := exact_lengths_of_power_irreducible S P hi
  have hc := Psc.C4StrictTrackRealization.local_common_start (S.pow P) strict
    (show Psc.C4StrictTrackRealization.ExactLengths (S.pow P) from hex)
  intro c o z ha hb'
  apply hc c o z
  · simpa only [place_pow, Psc.C4StrictTrackRealization.topWord] using ha
  · simpa only [place_pow, Psc.C4StrictTrackRealization.bottomWord] using hb'

include strict hi in
theorem literal_local_disjoint (c : StateSet C) (o : ℝ) (q : Fin 3 × ℝ) :
    q ∈ S.place (topWord c) o → q ∉ S.place (bottomWord c) o := by
  have hex := exact_lengths_of_power_irreducible S P hi
  have hc := Psc.C4StrictTrackRealization.local_disjoint (S.pow P) strict
    (show Psc.C4StrictTrackRealization.ExactLengths (S.pow P) from hex) c o q
  simpa only [place_pow, Psc.C4StrictTrackRealization.topWord,
    Psc.C4StrictTrackRealization.bottomWord] using hc

include hi in
/-- The actual ordered pair of raw tilings recovers the literal
carrier point, not merely its state labels. -/
theorem literal_pair_injective :
    Injective (fun X : (D).Hull => (F X,G X)) := by
  intro X Y hxy
  apply Subtype.ext
  apply pair_set_recovery S D topWord bottomWord (fun _=>rfl)
    (fun c=>(bottom_length S P strict c).symm) (literal_common_start S P strict hi)
    (fun c d he=>Subtype.ext he) X.property.1 Y.property.1
  · exact congrArg Subtype.val (congrArg Prod.fst hxy)
  · exact congrArg Subtype.val (congrArg Prod.snd hxy)

include hi in
theorem literal_pair_disjoint (X : (D).Hull) : Disjoint (F X).val (G X).val := by
  rw [Set.disjoint_left]
  exact fun q hq => no_shared_track_tile S D topWord bottomWord (fun _=>rfl)
    (fun c=>(bottom_length S P strict c).symm) (literal_local_disjoint S P strict hi)
    X.property.1 q hq

/-- Both actual origin tiles come from one carrier interval; their
starts differ by a length of an integer Parikh vector. -/
theorem literal_origin_difference (X : (D).Hull) :
    ∃ v : Fin 3→ℝ, v ∈ lattice (Fin 3) ∧
      (origin (G X)).2 = (origin (F X)).2 + S.ℓ ⬝ᵥ v := by
  obtain ⟨hF,hzF⟩ := tileAt_spec (F X) 0
  obtain ⟨hG,hzG⟩ := tileAt_spec (G X) 0
  change origin (F X) ∈ placedTrack S topWord X.val at hF
  change origin (G X) ∈ placedTrack S bottomWord X.val at hG
  obtain ⟨p,hp,hFp⟩ := hF
  obtain ⟨q,hq,hGq⟩ := hG
  have he : p = q := (X.property.1 0).unique
    ⟨hp,sub_support S D topWord (fun _=>rfl) hFp hzF⟩
    ⟨hq,sub_support S D bottomWord (fun c=>(bottom_length S P strict c).symm) hGq hzG⟩
  subst q
  obtain ⟨u,_,hu⟩ := place_prefix hFp
  obtain ⟨w,_,hw⟩ := place_prefix hGq
  refine ⟨ab w-ab u,sub_mem (ab_mem_lattice _) (ab_mem_lattice _),?_⟩
  rw [dotProduct_sub,dot_ab,dot_ab,hu,hw]
  ring

variable [Nonempty (StateSet C)]

/-- A positive carrier period fixes the actual raw top and bottom at
the identical exponent P*n. -/
theorem literal_fixed_top {X : (D).Hull} {n : ℕ}
    (hX : (inflateH (S:=D))^[n] X = X) :
    (inflateH (S:=S))^[P*n] (F X) = F X := by
  have he := (topTrack_semiconj S P strict (top_legal_of_words S P strict ht)).iterate_right n X
  rw [hX,← iterate_mul] at he
  exact he.symm

theorem literal_fixed_bottom {X : (D).Hull} {n : ℕ}
    (hX : (inflateH (S:=D))^[n] X = X) :
    (inflateH (S:=S))^[P*n] (G X) = G X := by
  have he := (bottomTrack_semiconj S P strict (bottom_legal_of_words S P strict hb)).iterate_right n X
  rw [hX,← iterate_mul] at he
  exact he.symm

/-- The periodic lattice argument gives equality of the complete
realization of the BASE substitution. No injectivity of the zeroth
torus coordinate is assumed in the nonunit case. -/
theorem literal_periodic_same_fibre (data : PisotData S)
    (hR : Bijective (inflateH (S:=S))) (hP : 0<P)
    {X : (D).Hull} {n : ℕ} (hn : 0<n)
    (hX : (inflateH (S:=D))^[n] X = X) :
    realize data hR (F X) = realize data hR (G X) := by
  obtain ⟨v,hv,hpos⟩ := literal_origin_difference S P strict ht hb X
  exact (same_realize_of_periodic_lattice_difference data hR (Nat.mul_pos hP hn)
    (literal_fixed_top S P strict ht hX) (literal_fixed_bottom S P strict hb hX) hv hpos).symm

/-- One common tile always supplies a common child, because the raw
images are nonempty. This exact forward persistence, not a claim of
backward recognizability of coincidences, bridges intermediate levels. -/
theorem common_tile_inflate (A B : S.Hull) (h : (A.val∩B.val).Nonempty) :
    ((inflateH A).val∩(inflateH B).val).Nonempty := by
  obtain ⟨q,hA,hB⟩ := h
  obtain ⟨a,w,hw⟩ := List.exists_cons_of_ne_nil (S.ne_nil q.1)
  let r := (a,S.β*q.2)
  have hr : r ∈ S.place (S.σ q.1) (S.β*q.2) := by simp [r,hw,LengthSubst.place]
  exact ⟨r,⟨q,hA,hr⟩,⟨q,hB,hr⟩⟩

theorem common_tile_iterate (A B : S.Hull) (h : (A.val∩B.val).Nonempty) (k : ℕ) :
    ((((inflateH (S:=S))^[k] A).val)∩(((inflateH (S:=S))^[k] B).val)).Nonempty := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact common_tile_inflate S _ _ ih

theorem disjoint_of_later (A B : S.Hull) (k : ℕ)
    (h : Disjoint (((inflateH (S:=S))^[k] A).val) (((inflateH (S:=S))^[k] B).val)) :
    Disjoint A.val B.val := by
  rw [Set.disjoint_left]
  intro q hA hB
  obtain ⟨r,hrA,hrB⟩ := common_tile_iterate S A B ⟨q,hA,hB⟩ k
  exact Set.disjoint_left.mp h hrA hrB

include hi in
/-- Disjointness at all multiples of P implies disjointness at every
raw level. A shared tile at an intermediate level would persist to a
later multiple of the positive power. -/
theorem literal_disjoint_all_raw_levels (hP : 0<P) (X : (D).Hull) (k : ℕ) :
    Disjoint (((inflateH (S:=S))^[k] (F X)).val)
      (((inflateH (S:=S))^[k] (G X)).val) := by
  have hT := (topTrack_semiconj S P strict (top_legal_of_words S P strict ht)).iterate_right k X
  have hU := (bottomTrack_semiconj S P strict (bottom_legal_of_words S P strict hb)).iterate_right k X
  rw [← iterate_mul] at hT hU
  have hd : Disjoint (((inflateH (S:=S))^[P*k] (F X)).val)
      (((inflateH (S:=S))^[P*k] (G X)).val) := by
    rw [← hT,← hU]
    exact literal_pair_disjoint S P strict hi ht hb _
  have hle : k ≤ P*k := Nat.le_mul_of_pos_left _ hP
  have hsum : P*k-k+k=P*k := Nat.sub_add_cancel hle
  apply disjoint_of_later S _ _ (P*k-k)
  rw [← iterate_add_apply,← iterate_add_apply,hsum]
  exact hd

theorem realize_iterates_eq (data : PisotData S)
    (hR : Bijective (inflateH (S:=S))) {A B : S.Hull}
    (he : realize data hR A = realize data hR B) (k : ℕ) :
    realize data hR ((inflateH^[k]) A) = realize data hR ((inflateH^[k]) B) := by
  induction k with
  | zero => simpa using he
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',realize_inflate,realize_inflate,ih]

include hi in
/-- The actual fibre-disjoint relation at every raw level of a periodic
strict pair. This is the data of C4RankTwoAnchor.StableRel on the exact
hull carrier, not a regional-proximality assertion. -/
theorem literal_stable_pair (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (hP : 0<P) {X : (D).Hull} {n : ℕ} (hn : 0<n)
    (hX : (inflateH (S:=D))^[n] X = X) (k : ℕ) :
    realize data hR (inflateH^[k] (F X)) = realize data hR (inflateH^[k] (G X)) ∧
      Disjoint ((inflateH^[k] (F X)).val) ((inflateH^[k] (G X)).val) :=
  ⟨realize_iterates_eq S data hR (literal_periodic_same_fibre S P strict ht hb data hR hP hn hX) k,
    literal_disjoint_all_raw_levels S P strict hi ht hb hP X k⟩

/-- The exact raw stable-pair predicate. The binding to the existing
ordinary-hull StableRel is a separate source-bound theorem. -/
def RawStable (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (A B : S.Hull) : Prop :=
  ∀ k : ℕ, realize data hR (inflateH^[k] A) = realize data hR (inflateH^[k] B) ∧
    Disjoint ((inflateH^[k] A).val) ((inflateH^[k] B).val)

include strict hi ht hb in
omit [Nonempty (StateSet C)] in
/-- THE FINAL FORK. The actual unbounded literal trace surplus forces a
collision at an actual positive period. The earlier pair recovery
makes the two bottoms distinct; their complete BASE realization and
all-raw-level disjointness are proved, not supplied as relation premises. -/
theorem final_periodic_fork (data : PisotData S) (hR : Bijective (inflateH (S:=S)))
    (hP : 0<P) (hβ : 1<S.β) (hnonunit : 1< |(wordMatrix S.σ).det|) :
    ∃ n : ℕ, 0<n ∧ ∃ A B E : S.Hull, B≠E ∧
      (inflateH^[P*n]) A=A ∧ (inflateH^[P*n]) B=B ∧ (inflateH^[P*n]) E=E ∧
      RawStable S data hR A B ∧ RawStable S data hR A E := by
  have : Nonempty (StateSet C) := carrier_nonempty (S.pow P) strict
  obtain ⟨n,hn,hni⟩ := literal_collision_of_words S P strict hP hβ hi hnonunit ht
  obtain ⟨X,Y,hxy,hne⟩ := Function.not_injective_iff.mp hni
  have he : F X.val = F Y.val := congrArg Subtype.val hxy
  refine ⟨n,hn,F X.val,G X.val,G Y.val,?_,?_,?_,?_,?_,?_⟩
  · intro hg
    exact hne (Subtype.ext (literal_pair_injective S P strict hi ht hb (Prod.ext he hg)))
  · exact literal_fixed_top S P strict ht X.property
  · exact literal_fixed_bottom S P strict hb X.property
  · exact literal_fixed_bottom S P strict hb Y.property
  · exact literal_stable_pair S P strict hi ht hb data hR hP hn X.property
  · rw [he]
    exact literal_stable_pair S P strict hi ht hb data hR hP hn Y.property

end Tracks
end Psc.C4FinalPeriodicFork
