import C4HullPacketRealization
import PscVerif.PeriodicPartnerOrdinaryProximal
import PscVerif.PeriodicPartnerLocalRealization

/-! # Uniform finite-depth bridge to actual full-solenoid fibre proximality

The finite carrier consists of possible bounded integral differences of
actual vector lifts, with two origin labels. A path depth for each
strict packet is obtained from potential productivity. At arbitrarily
deep parent levels of an actual same-history pair, the same finite
carrier applies; after one selected first hit, the remaining inflation
expands a shared tile to any requested common window. This is a direct
geometric transfer and does not use rank-two periodic twins or PDS. -/
namespace Psc.C4HullQuantitativeProximal

open Function Matrix Set
open Psc.Binomial Psc.Incidence Psc.OccurrenceTransport
open Psc.C4HullPacketRealization
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerProximal Psc.PeriodicPartnerOrdinaryProximal
open Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerEvenTails (hull_iterate_val)
open scoped BigOperators

variable (S : LengthSubst (Fin 3))
variable (P : PisotData S) (hR : Bijective (inflateH (S := S)))

/-- A finite possible packet carrier contains the actual origin packet
of every same-torus-coordinate pair. It is filtered by strict positive
overlap, not merely closure of tile supports. -/
theorem exists_finite_origin_packets :
    ∃ F : Set Packet, F.Finite ∧
      (∀ p ∈ F, p.Interior S.ℓ) ∧
      ∀ T U : S.Hull, torusRealize P hR T = torusRealize P hR U →
        ∃ p ∈ F, Realizes S T.1 U.1 p := by
  classical
  obtain ⟨K, hK⟩ := exists_realVec_bound P hR
  let I := Finset.Icc (-⌈2*K⌉ : ℤ) ⌈2*K⌉
  let code : (Fin 3 × Fin 3 × (Fin 3 → I)) → Packet := fun j =>
    ⟨j.1, j.2.1, fun a => (j.2.2 a).val⟩
  let F := range code ∩ {p : Packet | p.Interior S.ℓ}
  have hF : F.Finite := (finite_range code).subset fun _ hp => hp.1
  refine ⟨F, hF, fun p hp => hp.2, fun T U heq => ?_⟩
  obtain ⟨d, hd, hstart⟩ := origin_integral_displacement S P hR heq
  let p : Packet := ⟨(origin T).1, (origin U).1, d⟩
  have hp := origin_packet_realizes S (T:=T) (U:=U) hstart
  have hI (a : Fin 3) : d a ∈ I := by
    have hnorm : ‖realVec P hR U - realVec P hR T‖ ≤ 2*K :=
      (norm_sub_le _ _).trans (by linarith [hK U, hK T])
    have ha : |(d a : ℝ)| ≤ 2*K := by
      rw [hd a, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (f := realVec P hR U - realVec P hR T) a).trans hnorm
    have hc : 2*K ≤ (⌈2*K⌉ : ℝ) := Int.le_ceil _
    have hb := abs_le.mp (ha.trans hc)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  refine ⟨p, ⟨?_, hp.2⟩, hp.1⟩
  exact ⟨((origin T).1, (origin U).1, fun a => ⟨d a, hI a⟩), rfl⟩

/-- Finiteness here is the actual bounded vector-lift carrier, not an
assertion that a balanced-pair reduction or every arbitrary graph is
finite. The lemma obtains a uniform positive-hit depth bound for actual
pairs, retaining hit depth rather than padding through artificial edges. -/
theorem uniform_same_torus_common_tile
    (hproductive : ∀ p : Packet, p.Interior S.ℓ →
      ∃ q, Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q ∧ q.Diagonal) :
    ∃ D : ℕ, ∀ T U : S.Hull, torusRealize P hR T = torusRealize P hR U →
      ∃ n ≤ D, ((inflateH^[n] T).1 ∩ (inflateH^[n] U).1).Nonempty := by
  classical
  obtain ⟨F, hF, hi, hsource⟩ := exists_finite_origin_packets S P hR
  let : Fintype F := hF.fintype
  choose depth hdepth using fun p : F =>
    depth_of_productive S (hproductive p.val (hi p.val p.property))
  let D := Finset.univ.sup depth
  refine ⟨D, fun T U heq => ?_⟩
  obtain ⟨p, hpF, hr⟩ := hsource T U heq
  let i : F := ⟨p, hpF⟩
  refine ⟨depth i, Finset.le_sup (f := depth) (Finset.mem_univ i), ?_⟩
  simpa only [hull_iterate_val] using hdepth i T.1 U.1 hr

private theorem inflate_iterate_level (n : ℕ) (T : S.Hull) :
    inflateH^[n] (level hR n T) = T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, inflateH_level_succ, ih]

/-- Productive potential strict packets imply arbitrary exact common
translation windows for actual same-full-history pairs. The proof uses the
nonunit-safe compatible history, not injectivity of its zeroth coordinate. -/
theorem same_history_exactProximal_of_productive
    (hβ : 1 < S.β)
    (hproductive : ∀ p : Packet, p.Interior S.ℓ →
      ∃ q, Relation.ReflTransGen (InteriorStep S.σ S.ℓ) p q ∧ q.Diagonal)
    {T U : S.Hull} (hTU : realize P hR T = realize P hR U) :
    ExactProximal S T U := by
  obtain ⟨D, hD⟩ := uniform_same_torus_common_tile S P hR hproductive
  intro R hRpos
  let r := minLen S / 2
  have hr : 0 < r := half_pos (minLen_pos (S:=S))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R/r) hβ
  have hRm : R ≤ S.β ^ m * r := ((div_lt_iff₀ hr).mp hm).le
  let L := D + m
  let A := level hR L T
  let B := level hR L U
  have hAB : torusRealize P hR A = torusRealize P hR B :=
    congrArg (fun z : Solenoid S => z.1 L) hTU
  obtain ⟨d, hd, q, hqA, hqB⟩ := hD A B hAB
  let e := L - d
  have hdl : d ≤ L := hd.trans (Nat.le_add_right D m)
  have he : e + d = L := Nat.sub_add_cancel hdl
  have hem : m ≤ e := by dsimp [e,L]; omega
  have hlargeR : R ≤ S.β ^ e * r := hRm.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ.le hem) hr.le)
  let c := q.2 + S.ℓ q.1 / 2
  have hsmall : Agree r (translate c (inflateH^[d] A))
      (translate c (inflateH^[d] B)) :=
    agree_mono (agree_at_common_tile S hqA hqB)
      (div_le_div_of_nonneg_right (minLen_le (S:=S) q.1) (by norm_num))
  have hlarge := (agreementData (S:=S)).agreement_iterate S.β_pos hr hsmall e
  change Agree (S.β ^ e * r) (inflateH^[e] (translate c (inflateH^[d] A)))
      (inflateH^[e] (translate c (inflateH^[d] B))) at hlarge
  simp only [inflateH_iterate_translate, ← iterate_add_apply, he] at hlarge
  change Agree (S.β ^ e * r)
    (translate (S.β ^ e*c) (inflateH^[L] (level hR L T)))
    (translate (S.β ^ e*c) (inflateH^[L] (level hR L U))) at hlarge
  rw [inflate_iterate_level S hR L T, inflate_iterate_level S hR L U] at hlarge
  exact ⟨S.β ^ e * c, agree_mono hlarge hlargeR⟩

end Psc.C4HullQuantitativeProximal
