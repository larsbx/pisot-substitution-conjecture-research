import C4EigenphaseSaturation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Psc.C4PhaseClassRank
open Function Set
open Psc.C4EigenphaseSaturation
open scoped BigOperators

/-- Clear denominators at one finite rational coordinate vector. -/
theorem clear_denominators (q : Fin 3 → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : Fin 3 → ℤ, ∀ i, (m:ℚ)*q i = (k i:ℚ) := by
  let m := ∏ i : Fin 3, (q i).den
  have hm : 0 < m := Finset.prod_pos fun i _ => (q i).pos
  have hd (i : Fin 3) : (q i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose d h using hd
  refine ⟨m,hm,fun i => (d i:ℤ)*(q i).num,fun i => ?_⟩
  have hq : q i = ((q i).num:ℚ)/((q i).den:ℚ) := (Rat.num_div_den _).symm
  have hden : ((q i).den:ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  calc
    (m:ℚ)*q i = (m:ℚ)*((q i).num:ℚ)/((q i).den:ℚ) := by
      conv_lhs => rw [hq]
      ring
    _ = (((d i:ℤ)*(q i).num:ℤ):ℚ) := by
      rw [h i,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
      field_simp

variable {X : Type*} [TopologicalSpace X]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Integral linear combinations of continuous eigenphases remain
eigenphases; their frequencies are the same linear combinations. -/
theorem eigenphase_sum (act : ℝ → X → X)
    (e : Fin 3 → C(X,Circle)) (η : Fin 3 → ℝ)
    (he : ∀ i, Eigenphase act (e i) (η i)) (k : Fin 3 → ℤ) :
    Eigenphase act (∑ i, k i • e i : C(X,Circle)) (∑ i, (k i:ℝ)*η i) := by
  intro t x
  have ev (y : X) : (∑ i, k i • e i : C(X,Circle)) y = ∑ i, k i • e i y := by
    simp
  rw [ev,ev,Finset.sum_mul]
  have hsum (s : Finset (Fin 3)) :
      ((∑ i ∈ s, (k i:ℝ)*η i*t : ℝ) : Circle) =
        ∑ i ∈ s, (((k i:ℝ)*η i*t : ℝ) : Circle) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi,ih]
  rw [hsum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i,zsmul_add]
  congr 1
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
  congr 1
  ring

/-- The rank-three denominator step. The class map and its real-lift kernel
are explicit interfaces to be constructed from the actual integral/rational
Čech comparison; they are not supplied by rational dimension alone. -/
theorem multiple_eigenphase_of_basis (act : ℝ → X → X)
    (cls : C(X,Circle) →+ V)
    (kernelLift : ∀ z : C(X,Circle), cls z = 0 →
      ∃ φ : C(X,ℝ), ∀ x, z x = (φ x : Circle))
    (b : Module.Basis (Fin 3) ℚ V)
    (e : Fin 3 → C(X,Circle)) (η : Fin 3 → ℝ)
    (he : ∀ i, Eigenphase act (e i) (η i))
    (hb : ∀ i, cls (e i) = b i)
    (z : C(X,Circle)) :
    ∃ (m : ℕ) (g : C(X,Circle)) (ν : ℝ) (φ : C(X,ℝ)),
      0 < m ∧ Eigenphase act g ν ∧
        ∀ x, m • z x = g x + (φ x : Circle) := by
  obtain ⟨m,hm,k,hk⟩ := clear_denominators (fun i => b.repr (cls z) i)
  let g : C(X,Circle) := ∑ i, k i • e i
  have hcl : cls (m • z - g) = 0 := by
    rw [map_sub,map_nsmul]
    have hg : cls g = ∑ i, k i • b i := by
      dsimp [g]
      simp [hb]
    rw [hg,sub_eq_zero]
    conv_lhs => rw [← b.sum_repr (cls z), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_smul_eq_zsmul ℚ, hk]
  obtain ⟨φ,hφ⟩ := kernelLift _ hcl
  refine ⟨m,g,∑ i, (k i:ℝ)*η i,φ,hm,eigenphase_sum act e η he k,fun x => ?_⟩
  have h := hφ x
  change m • z x-g x = (φ x : Circle) at h
  exact sub_eq_iff_eq_add'.mp h

/-- With the class comparison and three independent eigenclasses supplied
as an actual basis, the anti-invariant phase obstructs dimension three.
No torsion-free-cokernel premise is added: continuous roots were proved. -/
theorem no_anti_phase_of_class_basis [PreconnectedSpace X] [Nonempty X]
    (act : ℝ → X → X) (hzero : ∀ x, act 0 x = x)
    (hact : ∀ x, Continuous (fun t => act t x))
    (ι : X → X) (hi : Involutive ι) (hc : Continuous ι)
    (hfixed : ∀ f : X → Circle, Continuous f → ∀ η, Eigenphase act f η →
      ∀ x, f (ι x) = f x)
    (cls : C(X,Circle) →+ V)
    (kernelLift : ∀ z : C(X,Circle), cls z = 0 →
      ∃ φ : C(X,ℝ), ∀ x, z x = (φ x : Circle))
    (b : Module.Basis (Fin 3) ℚ V)
    (e : Fin 3 → C(X,Circle)) (η : Fin 3 → ℝ)
    (he : ∀ i, Eigenphase act (e i) (η i))
    (hb : ∀ i, cls (e i) = b i)
    (z : C(X,Circle))
    (hanti : ∀ x, z (ι x) = z x + ((1/2:ℝ) : Circle)) : False := by
  obtain ⟨m,g,ν,φ,hm,hg,hφ⟩ := multiple_eigenphase_of_basis act cls kernelLift b e η he hb z
  exact no_anti_phase_of_multiple act hzero hact ι hi hc hfixed
    z g z.continuous hanti ν hg m hm φ φ.continuous hφ

/-- A continuous real-valued path taking only integer values and starting
at zero is identically zero. -/
theorem integer_path_zero (d : ℝ → ℝ) (hd : Continuous d)
    (h0 : d 0 = 0) (hZ : ∀ t, ∃ n : ℤ, d t = n) (t : ℝ) : d t = 0 := by
  by_contra hn
  obtain ⟨n,he⟩ := hZ t
  have hnz : n ≠ 0 := by intro h; apply hn; simp [he,h]
  have hhalf (v : ℝ) (hv : v = (1/2:ℝ) ∨ v = -1/2) : v ∉ range d := by
    rintro ⟨s,hs⟩
    obtain ⟨k,hk⟩ := hZ s
    rcases hv with hv | hv
    · have h1 : (0:ℝ) < (k:ℝ) := by linarith
      have h2 : (k:ℝ) < 1 := by linarith
      have h1' : (0:ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    · have h1 : (-1:ℝ) < (k:ℝ) := by linarith
      have h2 : (k:ℝ) < 0 := by linarith
      have h1' : (-1:ℤ) < k := by exact_mod_cast h1
      have h2' : k < 0 := by exact_mod_cast h2
      omega
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hm : (-1/2:ℝ) ∈ Icc (d t) (d 0) := ⟨by linarith,by linarith⟩
    apply hhalf (-1/2) (Or.inr rfl)
    obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value
      (mem_univ t) (mem_univ 0) hd.continuousOn hm
    exact ⟨s,hs⟩
  · have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hm : (1/2:ℝ) ∈ Icc (d 0) (d t) := ⟨by linarith,by linarith⟩
    apply hhalf (1/2) (Or.inl rfl)
    obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value
      (mem_univ 0) (mem_univ t) hd.continuousOn hm
    exact ⟨s,hs⟩

/-- On a compact flow, a real-lifted eigenphase has zero frequency. This
is the elementary winding obstruction used to prove independence of
eigenclasses, without invoking an abstract eigenclass rank theorem. -/
theorem frequency_zero_of_real_lift [CompactSpace X] [Nonempty X]
    (act : ℝ → X → X) (hzero : ∀ x, act 0 x = x)
    (hact : ∀ x, Continuous (fun t => act t x))
    (e : X → Circle) (η : ℝ) (heig : Eigenphase act e η)
    (φ : C(X,ℝ)) (hlift : ∀ x, e x = (φ x : Circle)) : η = 0 := by
  let x : X := Classical.choice inferInstance
  let d : ℝ → ℝ := fun t => φ (act t x) - φ x - η*t
  have hd : Continuous d := ((φ.continuous.comp (hact x)).sub continuous_const).sub
    (continuous_const.mul continuous_id)
  have h0 : d 0 = 0 := by simp [d,hzero]
  have hZ (t : ℝ) : ∃ n : ℤ, d t = n := by
    have he := heig t x
    rw [hlift,hlift] at he
    have hz : (d t : Circle) = 0 := by
      dsimp [d]
      rw [he]
      abel
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp hz
    rw [zsmul_eq_mul,mul_one] at hn
    exact ⟨n,hn.symm⟩
  have hlinear (t : ℝ) : φ (act t x) - φ x = η*t := by
    have h := integer_path_zero d hd h0 hZ t
    dsimp [d] at h
    linarith
  obtain ⟨B,hB⟩ := (isCompact_range φ.continuous).bddAbove
  by_contra hn
  have h := hlinear ((B - φ x + 1)/η)
  rw [mul_div_cancel₀ _ hn] at h
  have hb := hB (mem_range_self (act ((B-φ x+1)/η) x))
  linarith

/-- Three rationally independent actual frequencies give three independent
rational circle classes whenever the zero-class real-lift comparison holds. -/
theorem eigenclasses_independent [CompactSpace X] [Nonempty X]
    (act : ℝ → X → X) (hzero : ∀ x, act 0 x = x)
    (hact : ∀ x, Continuous (fun t => act t x))
    (cls : C(X,Circle) →+ V)
    (kernelLift : ∀ z : C(X,Circle), cls z = 0 →
      ∃ φ : C(X,ℝ), ∀ x, z x = (φ x : Circle))
    (e : Fin 3 → C(X,Circle)) (η : Fin 3 → ℝ)
    (he : ∀ i, Eigenphase act (e i) (η i))
    (hind : LinearIndependent ℚ η) :
    LinearIndependent ℚ (fun i => cls (e i)) := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro q hq i
  obtain ⟨m,hm,k,hk⟩ := clear_denominators q
  let g : C(X,Circle) := ∑ j, k j • e j
  have hcl : cls g = 0 := by
    dsimp [g]
    rw [map_sum]
    simp only [map_zsmul]
    have hsum : ∑ j, k j • cls (e j) = (m:ℚ) • ∑ j, q j • cls (e j) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_smul,hk,Int.cast_smul_eq_zsmul]
    rw [hsum,hq,smul_zero]
  obtain ⟨φ,hφ⟩ := kernelLift g hcl
  have hf := frequency_zero_of_real_lift act hzero hact g _ (eigenphase_sum act e η he k) φ hφ
  have hν : ∑ j, ((k j:ℤ):ℚ) • η j = 0 := by
    simpa [Rat.smul_def] using hf
  have hk0 := hind _ hν i
  have hqi := hk i
  rw [hk0] at hqi
  exact (mul_eq_zero.mp hqi).resolve_left (by exact_mod_cast hm.ne')

/-- The rank-three wall from the literal phase class comparison, with
independence deduced from the frequencies rather than assumed for classes. -/
theorem no_anti_phase_of_rank_three [CompactSpace X] [PreconnectedSpace X]
    [Nonempty X] [FiniteDimensional ℚ V]
    (act : ℝ → X → X) (hzero : ∀ x, act 0 x = x)
    (hact : ∀ x, Continuous (fun t => act t x))
    (ι : X → X) (hi : Involutive ι) (hc : Continuous ι)
    (hfixed : ∀ f : X → Circle, Continuous f → ∀ η, Eigenphase act f η →
      ∀ x, f (ι x) = f x)
    (cls : C(X,Circle) →+ V)
    (kernelLift : ∀ z : C(X,Circle), cls z = 0 →
      ∃ φ : C(X,ℝ), ∀ x, z x = (φ x : Circle))
    (hrank : Module.finrank ℚ V = 3)
    (e : Fin 3 → C(X,Circle)) (η : Fin 3 → ℝ)
    (he : ∀ i, Eigenphase act (e i) (η i))
    (hind : LinearIndependent ℚ η)
    (z : C(X,Circle))
    (hanti : ∀ x, z (ι x) = z x + ((1/2:ℝ) : Circle)) : False := by
  have hli := eigenclasses_independent act hzero hact cls kernelLift e η he hind
  have hcard : Fintype.card (Fin 3) = Module.finrank ℚ V := by simp [hrank]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb (i : Fin 3) : cls (e i) = b i := by
    exact (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i).symm
  exact no_anti_phase_of_class_basis act hzero hact ι hi hc hfixed
    cls kernelLift b e η he hb z hanti

end Psc.C4PhaseClassRank
