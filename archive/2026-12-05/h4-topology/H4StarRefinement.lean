/- Binding cofinal star covers to the cellular H¹ quotient. Exact multiples
of a subdivision refine by the preceding old vertex. The induced maps
preserve oriented edge sums, not just dimensions. -/
import H4OpenStars

set_option autoImplicit false

namespace Psc.H4OpenStars
open Function Set Module Psc.H4Cech Psc.H4Cech.Cover Psc.H4Subdivision Psc.GraphCohomology

variable {V E K : Type*} [Fintype E] [Fintype V] [TopologicalSpace K]
variable (src tgt : E → V) (P : Presentation (K := K) src tgt)
variable (n p t : ℕ)

def oldNode : SubV V E p → SubV V E n
  | .inl v => .inl v
  | .inr (e,k) => vertexAt src tgt n e (((k:ℕ)+1)/t)

theorem oldNode_at (ht : 0 < t) (hmesh : p+1 = (n+1)*t) (e : E) (k : ℕ) (hk : k ≤ p+1) :
    oldNode src tgt n p t (vertexAt src tgt p e k) = vertexAt src tgt n e (k/t) := by
  by_cases h0 : k=0
  · subst k; simp [oldNode,vertexAt]
  · by_cases hi : k≤p
    · have he : k-1+1=k := by omega
      simp [oldNode,vertexAt,h0,hi,he]
    · have he : k=p+1 := by omega
      subst k
      rw [vertexAt_end,show (p+1)/t = n+1 by rw [hmesh,Nat.mul_div_cancel _ ht],vertexAt_end]
      rfl

theorem near_divide (ht : 0<t) (hmesh : p+1=(n+1)*t) (r : ℝ) (k : ℕ)
    (h : |((p+1:ℕ):ℝ)*r-(k:ℝ)|<1) : |((n+1:ℕ):ℝ)*r-((k/t:ℕ):ℝ)|<1 := by
  have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  -- All casts here are casts of naturals, including the Euclidean quotient.
  have hq : (k:ℝ) = (t:ℝ)*((k/t:ℕ):ℝ)+((k%t:ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod k t).symm
  have hmesh' : ((p+1:ℕ):ℝ) = ((n+1:ℕ):ℝ)*(t:ℝ) := by exact_mod_cast hmesh
  have hrem' : ((k%t:ℕ):ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast Nat.mod_lt k ht
  have hr0 : 0 ≤ ((k%t:ℕ):ℝ) := Nat.cast_nonneg _
  rw [hmesh',hq,abs_lt] at h
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left (a := (t:ℝ)) _ (by positivity)
    nlinarith [h.1]
  · apply lt_of_mul_lt_mul_left (a := (t:ℝ)) _ (by positivity)
    nlinarith [h.2]

noncomputable def meshOver (ht : 0<t) (hmesh : p+1=(n+1)*t) :
    Over (starCover src tgt P n) (starCover src tgt P p) id where
  index j := Fintype.equivFin _ (oldNode src tgt n p t ((Fintype.equivFin _).symm j))
  maps j x hx := by
    let i₁ : SubV V E p ≃ Fin (starCover src tgt P p).n := Fintype.equivFin _
    let i₀ : SubV V E n ≃ Fin (starCover src tgt P n).n := Fintype.equivFin _
    change x ∈ star src tgt P p (i₁.symm j) at hx
    change x ∈ star src tgt P n (i₀.symm (i₀ (oldNode src tgt n p t (i₁.symm j))))
    rw [i₀.symm_apply_apply]
    obtain ⟨⟨e,r⟩,rfl,k,hk,hv,hr⟩ := hx
    refine ⟨⟨e,r⟩,rfl,k/t,?_,?_,near_divide n p t ht hmesh (r:ℝ) k hr⟩
    · have hh := Nat.div_le_div_right (c := t) hk
      rwa [hmesh,Nat.mul_div_cancel _ ht] at hh
    · rw [← hv,oldNode_at src tgt n p t ht hmesh e k hk]

theorem meshOver_at (ht : 0<t) (hmesh : p+1=(n+1)*t) (e : E) (k : ℕ) (hk : k≤p+1) :
    (meshOver src tgt P n p t ht hmesh).index (Fintype.equivFin _ (vertexAt src tgt p e k)) =
      Fintype.equivFin _ (vertexAt src tgt n e (k/t)) := by
  let i₁ : SubV V E p ≃ Fin (starCover src tgt P p).n := Fintype.equivFin _
  let i₀ : SubV V E n ≃ Fin (starCover src tgt P n).n := Fintype.equivFin _
  change i₀ (oldNode src tgt n p t (i₁.symm (i₁ (vertexAt src tgt p e k)))) = _
  rw [i₁.symm_apply_apply,oldNode_at src tgt n p t ht hmesh e k hk]
  rfl

/-- Stuttering repeats a vertex, so all contributions but the last one in
each block vanish. This preserves each original oriented edge sum. -/
theorem stutter_sum (c : ℕ → ℕ → ℚ) (hd : ∀ i, c i i=0) (m : ℕ) {t : ℕ} (ht : 0<t) :
    ∑ k ∈ Finset.range (m*t), c (k/t) ((k+1)/t) = ∑ k ∈ Finset.range m, c k (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    congr 1
    have hh (j : ℕ) (hj : j<t) : (m*t+j)/t=m := by
      rw [Nat.mul_comm m t,Nat.mul_add_div ht,Nat.div_eq_of_lt hj,add_zero]
    have hh' (j : ℕ) (hj : j+1<t) : (m*t+j+1)/t=m := by
      rw [Nat.add_assoc,hh _ hj]
    rw [Finset.sum_eq_single (t-1)]
    · rw [hh _ (by omega),show m*t+(t-1)+1 = (m+1)*t by
        rw [Nat.add_assoc,show t-1+1=t by omega,Nat.succ_mul],Nat.mul_div_cancel _ ht]
    · intro j hj hne
      have hlt := Finset.mem_range.mp hj
      rw [hh _ hlt,hh' _ (by omega),hd]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))

noncomputable def starIntegral (hn : 2≤n) : (starCover src tgt P n).H1 ≃ₗ[ℚ] H1 src tgt :=
  (starCellEquiv src tgt P n hn).trans (subdivisionEquiv src tgt n)

theorem starIntegral_mk (hn : 2≤n) (c : (starCover src tgt P n).Z1) :
    starIntegral src tgt P n hn (Submodule.Quotient.mk c) =
      (Submodule.Quotient.mk (fun e => ∑ k : Fin (n+1), c.val (starSrc src tgt P n (e,k))
        (starTgt src tgt P n (e,k))) : H1 src tgt) := by
  rfl

theorem integrate_refine (hn : 2≤n) (hp : 2≤p) (ht : 0<t) (hmesh : p+1=(n+1)*t)
    (z : (starCover src tgt P n).H1) :
    starIntegral src tgt P p hp (pullH1 (meshOver src tgt P n p t ht hmesh) z) =
      starIntegral src tgt P n hn z := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (starCover src tgt P n).delta).mkQ_surjective z
  rw [Submodule.mkQ_apply,pullH1_mk,starIntegral_mk,starIntegral_mk]
  congr 1
  funext e
  let i : SubV V E n ≃ Fin (starCover src tgt P n).n := Fintype.equivFin _
  let C (k l : ℕ) := c.val (i (vertexAt src tgt n e k)) (i (vertexAt src tgt n e l))
  have hdiag (k : ℕ) : C k k=0 := Psc.H4NerveGraph.diagonal _ c _
  have hv (k : Fin (p+1)) :
      (pullZ1 (meshOver src tgt P n p t ht hmesh) c).val (starSrc src tgt P p (e,k))
        (starTgt src tgt P p (e,k)) = C ((k:ℕ)/t) (((k:ℕ)+1)/t) := by
    let U := starCover src tgt P p
    have ho : U.overlap (starSrc src tgt P p (e,k)) (starTgt src tgt P p (e,k)) := by
      let i₁ : SubV V E p ≃ Fin U.n := Fintype.equivFin _
      change ∃ x, x ∈ star src tgt P p (i₁.symm (i₁ (subSrc src tgt p (e,k)))) ∧
        x ∈ star src tgt P p (i₁.symm (i₁ (subTgt src tgt p (e,k))))
      rw [i₁.symm_apply_apply,i₁.symm_apply_apply]
      apply (stars_pair src tgt P p _ _ (subedges_simple src tgt P p (e,k))).mpr
      exact ⟨(e,k),Or.inl ⟨rfl,rfl⟩⟩
    let r := meshOver src tgt P n p t ht hmesh
    change U.mask (fun j l => c.val (r.index j) (r.index l)) (starSrc src tgt P p (e,k))
      (starTgt src tgt P p (e,k)) = _
    rw [mask,if_pos ho]
    dsimp only [r]
    unfold starSrc starTgt subSrc subTgt
    rw [meshOver_at src tgt P n p t ht hmesh e k (by omega),meshOver_at src tgt P n p t ht hmesh e ((k:ℕ)+1) (by omega)]
    rfl
  calc
    _ = ∑ k : Fin (p+1), C ((k:ℕ)/t) (((k:ℕ)+1)/t) := Finset.sum_congr rfl (fun k _ => hv k)
    _ = ∑ k ∈ Finset.range (p+1), C (k/t) ((k+1)/t) := Fin.sum_univ_eq_sum_range (fun k => C (k/t) ((k+1)/t)) (p+1)
    _ = ∑ k ∈ Finset.range (n+1), C k (k+1) := by rw [hmesh,stutter_sum C hdiag (n+1) ht]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k => C k (k+1)) (n+1)).symm

theorem mesh_step_bijective (hn : 2≤n) (hp : 2≤p) (ht : 0<t) (hmesh : p+1=(n+1)*t) :
    Bijective (step (starCover src tgt P n) (starCover src tgt P p)
      ⟨meshOver src tgt P n p t ht hmesh⟩) := by
  rw [step_eq]
  have he : pullH1 (meshOver src tgt P n p t ht hmesh) =
      ((starIntegral src tgt P p hp).symm.toLinearMap).comp (starIntegral src tgt P n hn).toLinearMap := by
    apply LinearMap.ext
    intro z
    apply (starIntegral src tgt P p hp).injective
    change starIntegral src tgt P p hp (pullH1 (meshOver src tgt P n p t ht hmesh) z) =
      starIntegral src tgt P p hp ((starIntegral src tgt P p hp).symm (starIntegral src tgt P n hn z))
    rw [LinearEquiv.apply_symm_apply,integrate_refine src tgt P n p t hn hp ht hmesh]
  rw [he]
  exact (starIntegral src tgt P p hp).symm.bijective.comp (starIntegral src tgt P n hn).bijective

variable [Nonempty E]

theorem include_star_bijective (hn : 2≤n) : Bijective (includeCover (starCover src tgt P n)) := by
  apply include_bijective_of_cofinal_stable
  intro U
  obtain ⟨d,hd,hdref⟩ := star_cofinal src tgt P U
  obtain ⟨t,ht⟩ := exists_nat_gt (1/d)
  have htp : 0<t := by
    have h : (0:ℝ)<(t:ℝ) := (show 0<1/d by positivity).trans ht
    exact_mod_cast h
  let p := (n+1)*t-1
  have hmesh : p+1=(n+1)*t := by dsimp [p]; have h : 0<(n+1)*t := Nat.mul_pos (by omega) htp; omega
  have hpp : 2≤p := by
    have h : n+1 ≤ (n+1)*t := by simpa using Nat.mul_le_mul_left (n+1) (show 1≤t by omega)
    omega
  have hm : 0 < ((p+1:ℕ):ℝ) := by positivity
  have hsmall : 1/((p+1:ℕ):ℝ)<d := by
    apply (div_lt_iff₀ hm).mpr
    have ht' : 1 < (t:ℝ)*d := (div_lt_iff₀ hd).mp ht
    have hle : (t:ℝ) ≤ ((p+1:ℕ):ℝ) := by
      exact_mod_cast (show t ≤ p+1 by rw [hmesh]; simpa using Nat.mul_le_mul_right t (show 1≤n+1 by omega))
    nlinarith [mul_le_mul_of_nonneg_right hle hd.le]
  exact ⟨starCover src tgt P p,hdref p hsmall,⟨meshOver src tgt P n p t htp hmesh⟩,
    mesh_step_bijective src tgt P n p t hn hpp htp hmesh⟩

/-- The actual finite open-cover colimit of the realized graph is the
original cellular cohomology, with all its edge identifications retained. -/
noncomputable def finiteGraphCech : H1 src tgt ≃ₗ[ℚ] CechH1 K :=
  (starIntegral src tgt P 2 (by omega)).symm.trans
    (LinearEquiv.ofBijective _ (include_star_bijective src tgt P 2 (by omega)))

theorem finiteGraphCech_include_star (hn : 2≤n) (z : (starCover src tgt P n).H1) :
    finiteGraphCech src tgt P (starIntegral src tgt P n hn z) = includeCover (starCover src tgt P n) z := by
  let m := 3*(n+1)-1
  have hmesh : m+1=3*(n+1) := by dsimp [m]; omega
  have hm : 2≤m := by omega
  let r₀ := meshOver src tgt P 2 m (n+1) (by omega) hmesh
  let r₁ := meshOver src tgt P n m 3 (by omega) (by rw [hmesh]; omega)
  let z₀ := (starIntegral src tgt P 2 (by omega)).symm (starIntegral src tgt P n hn z)
  have heq : pullH1 r₀ z₀ = pullH1 r₁ z := by
    apply (starIntegral src tgt P m hm).injective
    have h0 := integrate_refine src tgt P 2 m (n+1) (by omega) hm (by omega) hmesh z₀
    have h1 := integrate_refine src tgt P n m 3 hn hm (by omega) (by rw [hmesh]; omega) z
    change starIntegral src tgt P m hm (pullH1 r₀ z₀) = _ at h0
    change starIntegral src tgt P m hm (pullH1 r₁ z) = _ at h1
    rw [h0,h1]
    exact (starIntegral src tgt P 2 (by omega)).apply_symm_apply _
  change includeCover (starCover src tgt P 2) z₀ = _
  calc
    _ = includeCover (starCover src tgt P m) (pullH1 r₀ z₀) := (include_refine r₀ z₀).symm
    _ = includeCover (starCover src tgt P m) (pullH1 r₁ z) := congrArg _ heq
    _ = _ := include_refine r₁ z

/-- The remaining naturality input for a path map is entirely at the
finite cochain level: sum the target cocycle along the images of the
oriented source subedges. The arbitrary Čech refinement choices are
already discharged by the cofinality and contiguity results. -/
theorem finiteGraphCech_natural_of_edgeSums (f : K → K) (hf : Continuous f)
    (A : H1 src tgt →ₗ[ℚ] H1 src tgt) (hn : 2≤n)
    (r : Over (starCover src tgt P 2) (starCover src tgt P n) f)
    (hsum : ∀ c : (starCover src tgt P 2).Z1,
      (Submodule.Quotient.mk (fun e => ∑ k : Fin (n+1),
        c.val (r.index (starSrc src tgt P n (e,k))) (r.index (starTgt src tgt P n (e,k)))) : H1 src tgt) =
      A (Submodule.Quotient.mk (fun e => ∑ k : Fin 3,
        c.val (starSrc src tgt P 2 (e,k)) (starTgt src tgt P 2 (e,k)))))
    (x : H1 src tgt) : finiteGraphCech src tgt P (A x) = pullCech f hf (finiteGraphCech src tgt P x) := by
  let z := (starIntegral src tgt P 2 (by omega)).symm x
  have hz : starIntegral src tgt P 2 (by omega) z = x := LinearEquiv.apply_symm_apply _ _
  have he : starIntegral src tgt P n hn (pullH1 r z) = A x := by
    rw [← hz]
    obtain ⟨c,hc⟩ := (LinearMap.range (starCover src tgt P 2).delta).mkQ_surjective z
    rw [← hc,Submodule.mkQ_apply,pullH1_mk,starIntegral_mk,starIntegral_mk,← hsum c]
    congr 1
    funext e
    apply Finset.sum_congr rfl
    intro k _
    let U := starCover src tgt P n
    let i : SubV V E n ≃ Fin U.n := Fintype.equivFin _
    have ho : U.overlap (starSrc src tgt P n (e,k)) (starTgt src tgt P n (e,k)) := by
      change ∃ x, x ∈ star src tgt P n (i.symm (i (subSrc src tgt n (e,k)))) ∧
        x ∈ star src tgt P n (i.symm (i (subTgt src tgt n (e,k))))
      rw [i.symm_apply_apply,i.symm_apply_apply]
      exact (stars_pair src tgt P n _ _ (subedges_simple src tgt P n (e,k))).mpr ⟨(e,k),Or.inl ⟨rfl,rfl⟩⟩
    change U.mask (fun a b => c.val (r.index a) (r.index b)) (starSrc src tgt P n (e,k))
      (starTgt src tgt P n (e,k)) = _
    rw [mask,if_pos ho]
  calc
    _ = finiteGraphCech src tgt P (starIntegral src tgt P n hn (pullH1 r z)) := congrArg _ he.symm
    _ = includeCover _ (pullH1 r z) := finiteGraphCech_include_star src tgt P n hn _
    _ = pullCech f hf (includeCover _ z) := (pullCech_refined hf r z).symm
    _ = _ := by rw [← finiteGraphCech_include_star src tgt P 2 (by omega) z,hz]

end Psc.H4OpenStars
