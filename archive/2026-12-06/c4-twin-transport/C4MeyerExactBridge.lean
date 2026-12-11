import C4NoSmallDenseShift

namespace Psc.C4MeyerExactBridge
open Function Set Filter Topology Matrix Uniformity
open scoped Uniformity Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationFinite
open Psc.CoincidenceRank Psc.C4NoSmallDenseShift Psc.C4LocalDensePeriods
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

theorem origin_at_start {T : S.Hull} {a : Fin 3} {x : ℝ} (h : (a,x)∈T.1) :
    origin (LengthSubst.translate x T)=(a,0) := by
  apply tileAt_eq
  · change (a,0+x)∈T.1
    simpa using h
  · exact ⟨le_rfl,by simpa using S.ℓ_pos a⟩

theorem start_displacement_lattice (hβ : 1<S.β) (K : ℝ)
    (hK : ∀ T : S.Hull, ‖realVec P hR T‖≤K)
    {T : S.Hull} {p q : Fin 3×ℝ} (hp : p∈T.1) (hq : q∈T.1) :
    ∃ v∈lattice (Fin 3), S.ℓ ⬝ᵥ v=q.2-p.2 ∧ ‖P.proj v‖≤2*K := by
  let A := LengthSubst.translate p.2 T
  let B := LengthSubst.translate q.2 T
  have hp' : origin A=(p.1,0) := origin_at_start hp
  have hq' : origin B=(q.1,0) := origin_at_start hq
  have hf : torusRealize P hR B = torusRealize P hR A +
      ((((q.2-p.2)•P.u):Fin 3→ℝ):Torus (Fin 3)) := by
    dsimp [A,B]
    rw [torusRealize_translate P hR hβ,torusRealize_translate P hR hβ]
    rw [add_assoc,← QuotientAddGroup.mk_add,sub_smul]
    congr 1
    abel
  let v := (q.2-p.2)•P.u+realVec P hR A-realVec P hR B
  have hv : v∈lattice (Fin 3) := by
    rw [torusRealize,torusRealize,← QuotientAddGroup.mk_add] at hf
    have hh := (QuotientAddGroup.eq_iff_sub_mem).mp hf.symm
    convert hh using 1
    dsimp [v]
    abel
  have hd : S.ℓ ⬝ᵥ v=q.2-p.2 := by
    simp [v,dotProduct_sub,dotProduct_add,dotProduct_smul,P.dot_u,dot_realVec,hp',hq']
  refine ⟨v,hv,hd,?_⟩
  rw [PisotData.proj,hd]
  have he : v-(q.2-p.2)•P.u=realVec P hR A-realVec P hR B := by dsimp [v]; abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hK A,hK B])

theorem proj_add (v w : Fin 3→ℝ) : P.proj (v+w)=P.proj v+P.proj w := by
  simp only [PisotData.proj,dotProduct_add,add_smul]
  abel

theorem proj_sub (v w : Fin 3→ℝ) : P.proj (v-w)=P.proj v-P.proj w := by
  simp only [PisotData.proj,dotProduct_sub,sub_smul]
  abel

/-- Uniform separation for the differences of remote starts of two
tilings whose origin starts coincide with those of one same-fibre pair.
The two new tilings need not themselves belong to the same fibre. -/
theorem remote_start_gap (hβ : 1<S.β) :
    ∃ δ>0, ∀ (A B : LocalHull S), realizeLocal P hR A=realizeLocal P hR B →
      ∀ X Y : S.Hull,
      origin A.toHull∈X.1 → origin B.toHull∈Y.1 →
      ∀ p q : Fin 3×ℝ, p∈X.1 → q∈Y.1 → |p.2-q.2|<δ → p.2=q.2 := by
  obtain ⟨K,hK⟩ := exists_realVec_bound P hR
  let H := ∑ a : Fin 3, S.ℓ a
  let J := 6*K+2*H*‖P.u‖+‖P.u‖
  have hfin := finite_lattice_ball (α:=Fin 3) J
  let D : Set ℝ := (fun v : Fin 3→ℝ => S.ℓ ⬝ᵥ v) '' {v | v∈lattice (Fin 3) ∧ ‖v‖≤J}
  have hD : D.Finite := hfin.image _
  have hclosed : IsClosed (D\{0}) := (hD.sdiff).isClosed
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 (by simp)
  let δ := min η 1
  refine ⟨δ,lt_min hη zero_lt_one,fun A B hf X Y hX hY p q hp hq hd => ?_⟩
  let v₀ := realVec P hR B.toHull-realVec P hR A.toHull
  have hv₀ : v₀∈lattice (Fin 3) := (QuotientAddGroup.eq_iff_sub_mem).mp
    (congrArg (fun z : Solenoid S => z.1 0) hf.symm)
  have hd₀ : S.ℓ ⬝ᵥ v₀=(origin A.toHull).2-(origin B.toHull).2 := by
    simp only [v₀,dotProduct_sub,dot_realVec]; ring
  have hℓH (a : Fin 3) : S.ℓ a≤H := Finset.single_le_sum (fun a _ => (S.ℓ_pos a).le) (Finset.mem_univ a)
  have hA := (tileAt_spec A.toHull 0).2
  have hB := (tileAt_spec B.toHull 0).2
  change 0∈S.supp (origin A.toHull) at hA
  change 0∈S.supp (origin B.toHull) at hB
  have ha : |(origin A.toHull).2|≤H := by
    rw [abs_of_nonpos hA.1]
    linarith [hA.2,hℓH (origin A.toHull).1]
  have hb : |(origin B.toHull).2|≤H := by
    rw [abs_of_nonpos hB.1]
    linarith [hB.2,hℓH (origin B.toHull).1]
  have hdiff : |S.ℓ ⬝ᵥ v₀|≤2*H := by rw [hd₀,sub_eq_add_neg]; have hh := abs_add_le (origin A.toHull).2 (-(origin B.toHull).2); rw [abs_neg] at hh; linarith
  have hproj₀ : ‖P.proj v₀‖≤2*K+2*H*‖P.u‖ := by
    unfold PisotData.proj
    calc
      _ ≤ ‖v₀‖+‖(S.ℓ ⬝ᵥ v₀)•P.u‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs]
        have hnorm : ‖v₀‖≤2*K := (norm_sub_le _ _).trans (by linarith [hK A.toHull,hK B.toHull])
        exact add_le_add hnorm (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
  obtain ⟨v₁,hv₁,hd₁,hproj₁⟩ := start_displacement_lattice P hR hβ K hK hX hp
  obtain ⟨v₂,hv₂,hd₂,hproj₂⟩ := start_displacement_lattice P hR hβ K hK hY hq
  let v := v₀+v₁-v₂
  have hv : v∈lattice (Fin 3) := (lattice _).sub_mem ((lattice _).add_mem hv₀ hv₁) hv₂
  have hvd : S.ℓ ⬝ᵥ v=p.2-q.2 := by simp only [v,dotProduct_add,dotProduct_sub,hd₀,hd₁,hd₂]; ring
  have hproj : ‖P.proj v‖≤6*K+2*H*‖P.u‖ := by
    rw [show P.proj v=P.proj v₀+P.proj v₁-P.proj v₂ by simp [v,proj_add,proj_sub]]
    linarith [norm_sub_le (P.proj v₀+P.proj v₁) (P.proj v₂),norm_add_le (P.proj v₀) (P.proj v₁)]
  have hbound : ‖v‖≤J := by
    have he : v=P.proj v+(S.ℓ ⬝ᵥ v)•P.u := by unfold PisotData.proj; abel
    have hd' : |S.ℓ ⬝ᵥ v|≤1 := by rw [hvd]; exact (hd.trans_le (min_le_right _ _)).le
    calc
      ‖v‖ = ‖P.proj v+(S.ℓ ⬝ᵥ v)•P.u‖ := congrArg norm he
      _ ≤ ‖P.proj v‖+‖(S.ℓ ⬝ᵥ v)•P.u‖ := norm_add_le _ _
      _ ≤ J := by rw [norm_smul,Real.norm_eq_abs]; dsimp [J]; nlinarith [norm_nonneg P.u]
  have hm : p.2-q.2∈D := ⟨v,⟨hv,hbound⟩,hvd⟩
  have hb : p.2-q.2∈Metric.ball (0:ℝ) η := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hd.trans_le (min_le_left _ _)
  by_contra hn
  exact (hball hb) ⟨hm,by simpa using sub_ne_zero.mpr hn⟩

/-- The Meyer exactification of a regional witness uses actual bounded
return lifts. It does not assume the approximating tilings lie in one
fibre. One equal-label remote tile forces the relative chart correction
to vanish, and the whole common remote window is then exact. -/
theorem exactBridge_of_RP (hβ : 1<S.β) {A B : LocalHull S}
    (hf : realizeLocal P hR A=realizeLocal P hR B)
    (hRP : @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B) :
    ExactBridge A B := by
  let := hullUniformity S
  obtain ⟨δ,hδ,hgap⟩ := remote_start_gap P hR hβ
  let ε := min (δ/8) (1/8)
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  obtain ⟨E₁,hE₁,hsub₁⟩ := UniformSpace.mem_nhds_iff.mp
    ((isOpen_patch S A ε 3).mem_nhds (mem_patch_self A hε 3))
  obtain ⟨E₂,hE₂,hsub₂⟩ := UniformSpace.mem_nhds_iff.mp
    ((isOpen_patch S B ε 3).mem_nhds (mem_patch_self B hε 3))
  let E₃ : Set (LocalHull S×LocalHull S) :=
    ⋃ T : LocalHull S, patch S T ε 3×ˢpatch S T ε 3
  have heopen : IsOpen E₃ := isOpen_iUnion fun T => (isOpen_patch S T ε 3).prod (isOpen_patch S T ε 3)
  have hdiag : diagonal (LocalHull S)⊆E₃ := by
    rintro ⟨T,U⟩ hTU
    change T=U at hTU
    subst U
    exact mem_iUnion.mpr ⟨T,mem_patch_self T hε 3,mem_patch_self T hε 3⟩
  have hE₃ : E₃∈𝓤 (LocalHull S) := by
    change E₃∈𝓝ˢ (diagonal (LocalHull S))
    exact heopen.mem_nhdsSet.mpr hdiag
  obtain ⟨A',B',t,hA,hB,hAB⟩ := hRP _ (inter_mem (inter_mem hE₁ hE₂) hE₃)
  obtain ⟨r,hr,hAr⟩ := hsub₁ hA.1.1
  obtain ⟨s,hs,hBs⟩ := hsub₂ hB.1.2
  obtain ⟨C,hCr,hCs⟩ := mem_iUnion.mp hAB.2
  obtain ⟨u,hu,hCu⟩ := hCr
  obtain ⟨v,hv,hCv⟩ := hCs
  let X := tr (-r) A'
  let Y := tr (-s) B'
  have hx : Agree 3 A.toHull X.toHull := hAr
  have hy : Agree 3 B.toHull Y.toHull := hBs
  have hX : origin A.toHull∈X.toHull.1 :=
    (hx _ ⟨0,(tileAt_spec A.toHull 0).2,by norm_num⟩).mp (tileAt_spec A.toHull 0).1
  have hY : origin B.toHull∈Y.toHull.1 :=
    (hy _ ⟨0,(tileAt_spec B.toHull 0).2,by norm_num⟩).mp (tileAt_spec B.toHull 0).1
  have hmn := hCu.symm.trans hCv
  have hshift : 2+|(u-r)|≤3 := by
    have hh := abs_add_le u (-r)
    rw [abs_neg,← sub_eq_add_neg] at hh
    have hu' := hu.trans_le (min_le_right _ _)
    have hr' := hr.trans_le (min_le_right _ _)
    linarith
  have hag := agree_translate_of_agree (u-r) (agree_mono hmn hshift)
  let d := u-r-v+s
  have hd : |d|<δ := by
    dsimp [d]
    rw [abs_lt]
    have h1 := abs_lt.mp (hr.trans_le (min_le_left _ _))
    have h2 := abs_lt.mp (hs.trans_le (min_le_left _ _))
    have h3 := abs_lt.mp (hu.trans_le (min_le_left _ _))
    have h4 := abs_lt.mp (hv.trans_le (min_le_left _ _))
    exact ⟨by linarith,by linarith⟩
  change Agree 2
    (LengthSubst.translate (u-r) (LengthSubst.translate (-u) (LengthSubst.translate t A'.toHull)))
    (LengthSubst.translate (u-r) (LengthSubst.translate (-v) (LengthSubst.translate t B'.toHull))) at hag
  repeat rw [LengthSubst.translate_translate] at hag
  have he₁ : u-r+-u+t=t+-r := by ring
  have he₂ : u-r+-v+t=t+d+-s := by dsimp [d]; ring
  rw [he₁,he₂] at hag
  have hAg : Agree 2 (tr t X).toHull (tr (t+d) Y).toHull := by
    change Agree 2 (LengthSubst.translate t (LengthSubst.translate (-r) A'.toHull))
      (LengthSubst.translate (t+d) (LengthSubst.translate (-s) B'.toHull))
    rw [LengthSubst.translate_translate,LengthSubst.translate_translate]
    exact hag
  let p := origin (tr t X).toHull
  have hp := (tileAt_spec (tr t X).toHull 0).1
  have hp' := (hAg p ⟨0,(tileAt_spec (tr t X).toHull 0).2,by norm_num⟩).mp hp
  have hpX : (p.1,p.2+t)∈X.toHull.1 := hp
  have hpY : (p.1,p.2+(t+d))∈Y.toHull.1 := hp'
  have he := hgap A B hf X.toHull Y.toHull hX hY _ _ hpX hpY (by
    change |p.2+t-(p.2+(t+d))|<δ
    rw [show p.2+t-(p.2+(t+d))= -d by ring,abs_neg]
    exact hd)
  have hd0 : d=0 := by change p.2+t=p.2+(t+d) at he; linarith
  rw [hd0,add_zero] at hAg
  exact ⟨X,Y,t,agree_mono hx (by norm_num),agree_mono hy (by norm_num),agree_mono hAg (by norm_num)⟩

theorem noSmallDenseShift_of_RP_stable (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    {A B : LocalHull S} (hstable : Psc.C4RankTwoAnchor.StableRel P hR A B)
    (hRP : @RegionallyProximal _ (hullUniformity S) (PeriodicPartnerLocalTopology.translate S) A B)
    {ε : ℝ} (hε : 0<ε) :
    Psc.C4CollarChainBound.NoSmallDenseShift S ε :=
  noSmallDenseShift_of_exactBridge P hR hβ hprim hstable
    (exactBridge_of_RP P hR hβ (hstable 0).1 hRP) hε

end Psc.C4MeyerExactBridge
