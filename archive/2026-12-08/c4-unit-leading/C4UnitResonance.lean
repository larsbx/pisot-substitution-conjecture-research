/- Exact cubic Pisot-unit resonance using transitive Galois action.
The maximum-exponent argument avoids logarithmic approximations. -/
import PscVerif.GaloisOrbit
import C4TensorSpectrum
import Mathlib.Analysis.Complex.Norm

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Psc.C4UnitResonance
open Function Polynomial Matrix
open Psc.GaloisOrbit Psc.C4TensorSpectrum

def Torsion (z : ℂ) : Prop := ∃ k : ℕ, 0 < k ∧ z ^ k = 1

theorem torsion_norm {z : ℂ} (h : Torsion z) : ‖z‖ = 1 := by
  obtain ⟨k,hk,he⟩ := h
  have hh := congrArg norm he
  rw [norm_pow,norm_one] at hh
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hk.ne').mp hh

theorem torsion_ne_zero {z : ℂ} (h : Torsion z) : z ≠ 0 := by
  intro he
  simpa [he] using torsion_norm h

theorem torsion_pow_iff {z : ℂ} {P : ℕ} (hP : 0 < P) :
    Torsion (z ^ P) ↔ Torsion z := by
  constructor
  · rintro ⟨k,hk,he⟩
    refine ⟨P*k,Nat.mul_pos hP hk,?_⟩
    rw [pow_mul,he]
  · rintro ⟨k,hk,he⟩
    refine ⟨k,hk,?_⟩
    rw [← pow_mul,Nat.mul_comm,pow_mul,he,one_pow]

theorem torsion_mul {z w : ℂ} (hz : Torsion z) (hw : Torsion w) :
    Torsion (z*w) := by
  obtain ⟨k,hk,he⟩ := hz
  obtain ⟨l,hl,hf⟩ := hw
  exact ⟨k*l,Nat.mul_pos hk hl,by rw [mul_pow,pow_mul,he,one_pow,Nat.mul_comm,pow_mul,hf,one_pow,mul_one]⟩

theorem torsion_zpow {z : ℂ} (hz : Torsion z) (n : ℤ) : Torsion (z ^ n) := by
  obtain ⟨k,hk,he⟩ := hz
  refine ⟨k,hk,?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]

theorem torsion_inv {z : ℂ} (hz : Torsion z) : Torsion z⁻¹ := by
  simpa using torsion_zpow hz (-1)

theorem torsion_mul_iff {z w : ℂ} (hw : Torsion w) : Torsion (z*w) ↔ Torsion z := by
  constructor
  · intro h
    have h' := torsion_mul h (torsion_inv hw)
    rwa [mul_assoc,mul_inv_cancel₀ (torsion_ne_zero hw),mul_one] at h'
  · exact fun h => torsion_mul h hw

theorem max_head_equal {x y z : ℂ} (hxy : ‖x*y*z‖=1)
    (hy : ‖y‖<1) (hz : ‖z‖<1) (a b c : ℕ)
    (hb : b≤a) (hc : c≤a) (ht : Torsion (x^a*y^b*z^c)) :
    a=b ∧ a=c := by
  have hprod0 : x*y*z ≠ 0 := by
    intro he
    rw [he,norm_zero] at hxy
    norm_num at hxy
  have hx0 : 0<‖x‖ := norm_pos_iff.mpr (fun h => hprod0 (by simp [h]))
  have hy0 : 0<‖y‖ := norm_pos_iff.mpr (fun h => hprod0 (by simp [h]))
  have hz0 : 0<‖z‖ := norm_pos_iff.mpr (fun h => hprod0 (by simp [h]))
  have hU : ‖x‖^a * ‖y‖^a * ‖z‖^a = 1 := by
    rw [← norm_pow, ← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul,
      ← mul_pow, ← mul_pow, norm_pow,hxy,one_pow]
  have hT := torsion_norm ht
  simp only [norm_mul,norm_pow] at hT
  have heY : ‖y‖^a ≤ ‖y‖^b := (pow_le_pow_iff_right_of_lt_one₀ hy0 hy).mpr hb
  have heZ : ‖z‖^a ≤ ‖z‖^c := (pow_le_pow_iff_right_of_lt_one₀ hz0 hz).mpr hc
  constructor
  · by_contra! hne
    have hl := pow_lt_pow_right_of_lt_one₀ hy0 hy (lt_of_le_of_ne hb (Ne.symm hne))
    have h1 := mul_lt_mul_of_pos_left hl (pow_pos hx0 a)
    have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hz0 a)
    have h3 := mul_le_mul_of_nonneg_left heZ (mul_nonneg (pow_pos hx0 a).le (pow_pos hy0 b).le)
    have h := h2.trans_le h3
    rw [hU,hT] at h
    exact (lt_irrefl _ h)
  · by_contra! hne
    have hl := pow_lt_pow_right_of_lt_one₀ hz0 hz (lt_of_le_of_ne hc (Ne.symm hne))
    have h1 := mul_le_mul_of_nonneg_left heY (pow_pos hx0 a).le
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hz0 a).le
    have h3 := mul_lt_mul_of_pos_left hl (mul_pos (pow_pos hx0 a) (pow_pos hy0 b))
    have h := h2.trans_lt h3
    rw [hU,hT] at h
    exact (lt_irrefl _ h)

section Cubic
variable {f : ℚ[X]} (hf : Irreducible f) (hdeg : f.natDegree=3)
variable {β α γ : ℂ}
variable (hβ : aeval β f=0) (hα : aeval α f=0) (hγ : aeval γ f=0)
variable (hβα : β≠α) (hβγ : β≠γ) (hαγ : α≠γ)
variable (hα1 : ‖α‖<1) (hγ1 : ‖γ‖<1)
variable (hunit : Torsion (β*α*γ))

private theorem transported {x y z : ℂ}
    (h : ∀ (q : ℚ[X]) (a b c : ℕ), aeval (β^a*α^b*γ^c) q=0 →
      aeval (x^a*y^b*z^c) q=0) (a b c : ℕ)
    (ht : Torsion (β^a*α^b*γ^c)) : Torsion (x^a*y^b*z^c) := by
  obtain ⟨k,hk,he⟩ := ht
  have hh := h (X^k-1) a b c (by simp [he])
  exact ⟨k,hk,by simpa [sub_eq_zero] using hh⟩

include hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit

/-- Put the maximum exponent on beta using transitivity; either
permutation of the other two roots works. No S3-only assumption. -/
theorem nat_torsion_equal (a b c : ℕ) :
    Torsion (β^a*α^b*γ^c) → a=b ∧ b=c := by
  intro ht
  have hU := torsion_norm hunit
  by_cases hA : b≤a ∧ c≤a
  · obtain ⟨h1,h2⟩ := max_head_equal hU hα1 hγ1 a b c hA.1 hA.2 ht
    exact ⟨h1,h1.symm.trans h2⟩
  by_cases hB : a≤b ∧ c≤b
  · obtain ⟨x,y,z,hperm,-,hy,-,htrans⟩ := exists_conj hf hdeg hβ hα hγ
      hβα hβγ hαγ hα hβ
    have hy' := hy rfl
    have hx := transported htrans a b c ht
    rcases hperm with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      simp only [h1,h2,h3] at hx hy'
    · exact (hβα hy'.symm).elim
    · exact (hβγ hy'.symm).elim
    · have ht' : Torsion (β^b*α^a*γ^c) := by simpa [mul_comm,mul_left_comm,mul_assoc] using hx
      obtain ⟨h1,h2⟩ := max_head_equal hU hα1 hγ1 b a c hB.1 hB.2 ht'
      exact ⟨h1.symm,h2⟩
    · exact (hβγ hy'.symm).elim
    · have ht' : Torsion (β^b*γ^a*α^c) := by simpa [mul_comm,mul_left_comm,mul_assoc] using hx
      have hU' : ‖β*γ*α‖=1 := by simpa [mul_comm,mul_left_comm,mul_assoc] using hU
      obtain ⟨h1,h2⟩ := max_head_equal hU' hγ1 hα1 b a c hB.1 hB.2 ht'
      exact ⟨h1.symm,h2⟩
    · exact (hβα hy'.symm).elim
  · have hC : a≤c ∧ b≤c := by omega
    obtain ⟨x,y,z,hperm,-,-,hz,htrans⟩ := exists_conj hf hdeg hβ hα hγ
      hβα hβγ hαγ hγ hβ
    have hz' := hz rfl
    have ht' := transported htrans a b c ht
    rcases hperm with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      simp only [h1,h2,h3] at ht' hz'
    · exact (hβγ hz'.symm).elim
    · exact (hβα hz'.symm).elim
    · exact (hβγ hz'.symm).elim
    · have hx : Torsion (β^c*α^a*γ^b) := by simpa [mul_comm,mul_left_comm,mul_assoc] using ht'
      obtain ⟨h1,h2⟩ := max_head_equal hU hα1 hγ1 c a b hC.1 hC.2 hx
      exact ⟨h1.symm.trans h2,h2.symm⟩
    · exact (hβα hz'.symm).elim
    · have hx : Torsion (β^c*γ^a*α^b) := by simpa [mul_comm,mul_left_comm,mul_assoc] using ht'
      have hU' : ‖β*γ*α‖=1 := by simpa [mul_comm,mul_left_comm,mul_assoc] using hU
      obtain ⟨h1,h2⟩ := max_head_equal hU' hγ1 hα1 c a b hC.1 hC.2 hx
      exact ⟨h1.symm.trans h2,h2.symm⟩

theorem nat_torsion_iff (a b c : ℕ) :
    Torsion (β^a*α^b*γ^c) ↔ a=b ∧ b=c := by
  refine ⟨nat_torsion_equal hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit a b c,?_⟩
  rintro ⟨rfl,rfl⟩
  simpa only [zpow_natCast, ← mul_pow] using torsion_zpow hunit (a:ℤ)

omit hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 in
theorem roots_ne_zero : β≠0 ∧ α≠0 ∧ γ≠0 := by
  have h := torsion_ne_zero hunit
  exact ⟨fun e=>h (by simp [e]),fun e=>h (by simp [e]),fun e=>h (by simp [e])⟩

/-- Integer exponents, including total degree zero. -/
theorem int_torsion_iff (a b c : ℤ) :
    Torsion (β^a*α^b*γ^c) ↔ a=b ∧ b=c := by
  obtain ⟨hnβ,hnα,hnγ⟩ := roots_ne_zero hunit
  constructor
  · intro ht
    let n : ℕ := a.natAbs+b.natAbs+c.natAbs
    have ha : 0≤a+(n:ℤ) := by dsimp [n]; omega
    have hb : 0≤b+(n:ℤ) := by dsimp [n]; omega
    have hc : 0≤c+(n:ℤ) := by dsimp [n]; omega
    have he : β^(a+(n:ℤ))*α^(b+(n:ℤ))*γ^(c+(n:ℤ)) =
        (β^a*α^b*γ^c)*(β*α*γ)^(n:ℤ) := by
      simp only [zpow_add₀ hnβ,zpow_add₀ hnα,zpow_add₀ hnγ,mul_zpow]
      ring
    have ht' : Torsion (β^(a+(n:ℤ))*α^(b+(n:ℤ))*γ^(c+(n:ℤ))) := by
      rw [he]
      exact torsion_mul ht (torsion_zpow hunit n)
    have ht'' : Torsion (β^(a+(n:ℤ)).toNat*α^(b+(n:ℤ)).toNat*γ^(c+(n:ℤ)).toNat) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hc]
      exact ht'
    have hh := nat_torsion_equal hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit _ _ _ ht''
    omega
  · rintro ⟨rfl,rfl⟩
    simpa only [← mul_zpow] using torsion_zpow hunit a

theorem beta_ratio_torsion (a b c : ℕ) :
    Torsion ((β^a*α^b*γ^c)/β) ↔ a=b+1 ∧ b=c := by
  obtain ⟨hb,_,_⟩ := roots_ne_zero hunit
  have he : (β^a*α^b*γ^c)/β = β^((a:ℤ)-1)*α^(b:ℤ)*γ^(c:ℤ) := by
    rw [zpow_sub₀ hb,zpow_one,zpow_natCast,zpow_natCast,zpow_natCast]
    ring
  rw [he,int_torsion_iff hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit]
  omega

theorem alpha_ratio_torsion (a b c : ℕ) :
    Torsion ((β^a*α^b*γ^c)/α) ↔ b=a+1 ∧ a=c := by
  obtain ⟨_,hb,_⟩ := roots_ne_zero hunit
  have he : (β^a*α^b*γ^c)/α = β^(a:ℤ)*α^((b:ℤ)-1)*γ^(c:ℤ) := by
    rw [zpow_sub₀ hb,zpow_one,zpow_natCast,zpow_natCast,zpow_natCast]
    ring
  rw [he,int_torsion_iff hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit]
  omega

theorem gamma_ratio_torsion (a b c : ℕ) :
    Torsion ((β^a*α^b*γ^c)/γ) ↔ c=a+1 ∧ a=b := by
  obtain ⟨_,_,hb⟩ := roots_ne_zero hunit
  have he : (β^a*α^b*γ^c)/γ = β^(a:ℤ)*α^(b:ℤ)*γ^((c:ℤ)-1) := by
    rw [zpow_sub₀ hb,zpow_one,zpow_natCast,zpow_natCast,zpow_natCast]
    ring
  rw [he,int_torsion_iff hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit]
  omega

theorem powered_torsion_iff (P a b c : ℕ) (hP : 0<P) :
    Torsion ((β^a*α^b*γ^c)^P) ↔ a=b ∧ b=c := by
  rw [torsion_pow_iff hP, nat_torsion_iff hf hdeg hβ hα hγ hβα hβγ hαγ hα1 hγ1 hunit]

end Cubic
end Psc.C4UnitResonance
