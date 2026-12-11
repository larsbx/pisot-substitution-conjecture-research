/- The analytic part of TT, without any trigonometric or
diagonalizable-carrier premise. Work with squared complex moduli and
even power sums, so no square-root normalization is necessary. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Psc.C4PowerSumBound
open Function Set
open scoped ComplexConjugate

theorem coordinate_bounds {x b : ℝ} (hb : 0≤b) (h : x*x≤b*b) :
    -b≤x ∧ x≤b := by
  constructor
  · by_contra! hx
    have hm := mul_pos (show 0< -b-x by linarith) (show 0<b-x by linarith)
    nlinarith
  · by_contra! hx
    have hm := mul_pos (show 0<x-b by linarith) (show 0<x+b by linarith)
    nlinarith

theorem unit_coordinates {z : ℂ} (h : Complex.normSq z=1) :
    (-1≤z.re ∧ z.re≤1) ∧ (-1≤z.im ∧ z.im≤1) := by
  have hr := Complex.re_sq_le_normSq z
  have hi := Complex.im_sq_le_normSq z
  rw [h] at hr hi
  exact ⟨coordinate_bounds (by norm_num) (by simpa using hr),
    coordinate_bounds (by norm_num) (by simpa using hi)⟩

/-- A unit-circle coordinate is in one of five half-unit floor bins.
The last bin includes the endpoint 1. -/
theorem cell_bounds {x : ℝ} (hx : -1≤x ∧ x≤1) :
    ⌊2*x⌋∈Icc (-2:ℤ) 2 := by
  have hl : (-2:ℝ)≤2*x := by linarith [hx.1]
  have hu : 2*x≤(2:ℝ) := by linarith [hx.2]
  have ha := Int.floor_le_floor hl
  have hb := Int.floor_le_floor hu
  norm_num at ha hb
  exact ⟨ha,hb⟩

theorem same_cell {x y : ℝ} (h : ⌊2*x⌋=⌊2*y⌋) :
    -(1/2:ℝ)<x-y ∧ x-y<1/2 := by
  have hx := Int.floor_le (2*x)
  have hx' := Int.lt_floor_add_one (2*x)
  have hy := Int.floor_le (2*y)
  have hy' := Int.lt_floor_add_one (2*y)
  rw [h] at hx hx'
  exact ⟨by linarith,by linarith⟩

theorem square_small {x : ℝ} (h : -(1/2:ℝ)<x ∧ x<1/2) :
    x*x<1/4 := by
  have hh := mul_pos (show 0<(1/2:ℝ)-x by linarith [h.2])
    (show 0<(1/2:ℝ)+x by linarith [h.1])
  nlinarith

/-- Arbitrarily late common positive power returns on finitely many
unit complex numbers. Pigeonhole the real and imaginary coordinates
of powers at multiples of m, and subtract the two exponents. -/
theorem common_phase {ι : Type*} [Finite ι] (u : ι→ℂ)
    (hu : ∀ i,Complex.normSq (u i)=1) (m : ℕ) (hm : 0<m) :
    ∃ n : ℕ,m≤n ∧ ∀ i,(1/2:ℝ)≤(u i^n).re := by
  classical
  let Box := ↥(Icc (-2:ℤ) 2)
  letI : Finite Box := (Set.finite_Icc (-2:ℤ) 2).to_subtype
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Fintype Box := Fintype.ofFinite Box
  have hunit (k : ℕ) (i : ι) : Complex.normSq (u i^k)=1 := by
    rw [map_pow,hu,one_pow]
  let code (k : ℕ) : ι→Box×Box := fun i=>
    let h := unit_coordinates (hunit (m*k) i)
    (⟨⌊2*(u i^(m*k)).re⌋,cell_bounds h.1⟩,
      ⟨⌊2*(u i^(m*k)).im⌋,cell_bounds h.2⟩)
  obtain ⟨a,b,hab,hcode⟩ := Finite.exists_ne_map_eq_of_infinite code
  have hex : ∃ a b : ℕ,a<b ∧ code a=code b := by
    rcases lt_or_gt_of_ne hab with he|he
    · exact ⟨a,b,he,hcode⟩
    · exact ⟨b,a,he,hcode.symm⟩
  obtain ⟨a,b,hab,hcode⟩ := hex
  let n := m*(b-a)
  have hn : m≤n := by
    dsimp [n]
    simpa using Nat.mul_le_mul_left m (show 1≤b-a by omega)
  have hba : m*b=n+m*a := by
    dsimp [n]
    rw [← Nat.mul_add,Nat.sub_add_cancel hab.le]
  refine ⟨n,hn,?_⟩
  intro i
  let p := u i^(m*a)
  let q := u i^(m*b)
  have hpair := congrFun hcode i
  have hreal := congrArg (fun y : Box×Box=>y.1.val) hpair
  have himag := congrArg (fun y : Box×Box=>y.2.val) hpair
  change ⌊2*p.re⌋=⌊2*q.re⌋ at hreal
  change ⌊2*p.im⌋=⌊2*q.im⌋ at himag
  have hr := square_small (same_cell hreal.symm)
  have hi := square_small (same_cell himag.symm)
  have hp : Complex.normSq p=1 := hunit (m*a) i
  have hq : Complex.normSq q=1 := hunit (m*b) i
  have hprod : q*conj p=u i^n := by
    dsimp [p,q]
    rw [hba,pow_add,mul_assoc,Complex.mul_conj,hunit]
    simp
  have hdiff : Complex.normSq (q-p)<(1/2:ℝ) := by
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    linarith
  rw [Complex.normSq_sub,hq,hp,hprod] at hdiff
  linarith

/-- Any finite complex root multiset with a root outside the closed
unit disc has unbounded-above real power sums. In fact even powers
suffice. Normalize z_i² by the largest squared modulus rho, apply the
common-phase lemma to all maximal roots, and uniformly bound the
subleading roots by a geometric tail. -/
theorem power_sum_unbounded {ι : Type*} [Fintype ι] (z : ι→ℂ)
    (hlarge : ∃ j,1<Complex.normSq (z j)) (M : ℝ) :
    ∃ n : ℕ,0<n ∧ M<∑ i,(z i^n).re := by
  classical
  obtain ⟨j,hj⟩ := hlarge
  letI : Nonempty ι := ⟨j⟩
  obtain ⟨i₀,hmax⟩ := Finite.exists_max (fun i=>Complex.normSq (z i))
  let R := Complex.normSq (z i₀)
  have hR : 1<R := hj.trans_le (hmax j)
  have hR0 : 0<R := zero_lt_one.trans hR
  let w (i : ι) := (z i)^2/(R:ℂ)
  have hnorm (i : ι) :
      Complex.normSq (w i)=(Complex.normSq (z i)/R)^2 := by
    change Complex.normSq ((z i)^2/(R:ℂ))=_
    rw [Complex.normSq_div,map_pow,Complex.normSq_ofReal,div_pow,pow_two R]
  have hwle (i : ι) : Complex.normSq (w i)≤1 := by
    rw [hnorm]
    exact pow_le_one₀ (div_nonneg (Complex.normSq_nonneg _) hR0.le)
      ((div_le_one hR0).mpr (hmax i))
  have hmaxunit : Complex.normSq (w i₀)=1 := by
    rw [hnorm]
    change (R/R)^2=1
    simp [hR0.ne']
  let k : ℕ := Fintype.card ι
  have hk : 0<k := Fintype.card_pos
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  let ε : ℝ := 1/(4*(k:ℝ))
  have hε : 0<ε := div_pos zero_lt_one (mul_pos (by norm_num) hk')
  have heps : (k:ℝ)*ε=1/4 := by
    dsimp [ε]
    field_simp [hk'.ne']
    <;> ring
  have htail (i : ι) : ∃ n : ℕ,Complex.normSq (w i)<1 →
      (Complex.normSq (w i))^n<ε*ε := by
    by_cases h : Complex.normSq (w i)<1
    · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (mul_pos hε hε) h
      exact ⟨n,fun _=>hn⟩
    · exact ⟨0,fun he=>False.elim (h he)⟩
  choose N hN using htail
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (4*max M 0) hR
  let B : ℕ := 1+(∑ i,N i)+J
  have hB : 0<B := by dsimp [B];omega
  let Lead := {i : ι // Complex.normSq (w i)=1}
  obtain ⟨n,hn,hphase⟩ := common_phase (fun i : Lead=>w i.val) (fun i=>i.property) B hB
  have hnpos : 0<n := hB.trans_le hn
  have hlow (i : ι) : -ε≤(w i^n).re := by
    by_cases he : Complex.normSq (w i)=1
    · have ht := hphase (⟨i,he⟩ : Lead)
      change (1/2:ℝ)≤(w i^n).re at ht
      linarith
    · have hlt := lt_of_le_of_ne (hwle i) he
      have hN' : N i≤n := by
        have hh : N i≤∑ j,N j :=
          Finset.single_le_sum (fun j _=>Nat.zero_le (N j)) (Finset.mem_univ i)
        dsimp [B] at hn
        omega
      have hsmall : Complex.normSq (w i^n)≤ε*ε := by
        rw [map_pow]
        exact ((pow_le_pow_of_le_one (Complex.normSq_nonneg _) (hwle i) hN').trans_lt
          (hN i hlt)).le
      exact (coordinate_bounds hε.le ((Complex.re_sq_le_normSq _).trans hsmall)).1
  have hbig := hphase (⟨i₀,hmaxunit⟩ : Lead)
  change (1/2:ℝ)≤(w i₀^n).re at hbig
  have hsum' : (w i₀^n).re+ε≤∑ i,((w i^n).re+ε) :=
    Finset.single_le_sum (f := fun i => (w i^n).re+ε)
      (fun i _=>by linarith [hlow i]) (Finset.mem_univ i₀)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum'
  change (w i₀^n).re+ε≤(∑ i,(w i^n).re)+(k:ℝ)*ε at hsum'
  rw [heps] at hsum'
  have hsum : (1/4:ℝ)≤∑ i,(w i^n).re := by linarith
  have hJn : J≤n := by dsimp [B] at hn;omega
  have hpower := hJ.trans_le (pow_le_pow_right₀ hR.le hJn)
  have hscale (i : ι) : (z i^(2*n)).re=R^n*(w i^n).re := by
    have he : z i^2=(R:ℂ)*w i := by
      dsimp [w]
      rw [mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR0.ne')]
    rw [pow_mul,he,mul_pow,← Complex.ofReal_pow,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine ⟨2*n,by omega,?_⟩
  simp only [hscale,← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hsum (pow_nonneg hR0.le n)
  linarith [le_max_left M 0]

/-- The precise analytic conclusion; unlike a two-sided absolute
trace estimate, only a real upper bound on all positive powers is
required. Multiplicities are represented by repeated indices. -/
theorem roots_in_closed_disk {ι : Type*} [Fintype ι] (z : ι→ℂ) (M : ℝ)
    (h : ∀ n : ℕ,0<n→(∑ i,(z i^n).re)≤M) :
    ∀ i,Complex.normSq (z i)≤1 := by
  intro i
  by_contra! he
  obtain ⟨n,hn,h'⟩ := power_sum_unbounded z ⟨i,he⟩ M
  exact (not_lt_of_ge (h n hn)) h'

/-- Trace subtraction is the exact interface to the integral cofactor:
the root multiset must have the real power sums of the trace difference,
not merely contain the incidence roots. -/
theorem cofactor_disk_of_surplus {ι : Type*} [Fintype ι] (z : ι→ℂ)
    (a b : ℕ → ℝ) (K : ℝ)
    (htrace : ∀ n : ℕ,0<n → (∑ i,(z i^n).re)=a n-b n)
    (hbound : ∀ n : ℕ,0<n → a n≤b n+K) :
    ∀ i,Complex.normSq (z i)≤1 :=
  roots_in_closed_disk z K (fun n hn => by rw [htrace n hn]; linarith [hbound n hn])

end Psc.C4PowerSumBound
