/- H4 candidate: topological inverse histories, and a cofinal cover lemma.
   This uses the exact inverse-history carrier of the December 2 archive. -/
import BargeDiamondInverseLimit
import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit false

namespace Psc.BDInverseLimit

open Function Set Topology Filter

section ClosedQuotient
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (R : Setoid X)

/-- A closed equivalence on a compact Hausdorff space has a closed quotient map. -/
theorem quotient_closedMap (hR : IsClosed {z : X × X | R.r z.1 z.2}) :
    IsClosedMap (Quotient.mk R) := by
  intro C hC
  apply (isQuotientMap_quotient_mk' (s := R)).isClosed_preimage.mp
  have he : (Quotient.mk R) ⁻¹' ((Quotient.mk R) '' C) =
      Prod.snd '' ((C ×ˢ (univ : Set X)) ∩ {z : X × X | R.r z.1 z.2}) := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨(y,x), ⟨⟨hy, mem_univ _⟩, Quotient.exact hyx⟩, rfl⟩
    · rintro ⟨⟨y,z⟩, ⟨⟨hy, _⟩, hyz⟩, rfl⟩
      exact ⟨y, hy, Quotient.sound hyz⟩
  change IsClosed ((Quotient.mk R) ⁻¹' ((Quotient.mk R) '' C))
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ ((hC.prod isClosed_univ).inter hR)

/-- Closed-equivalence quotients retain Hausdorffness, not just compactness. -/
theorem quotient_t2Space (hR : IsClosed {z : X × X | R.r z.1 z.2}) :
    T2Space (Quotient R) := by
  let q := Quotient.mk R
  have hq := quotient_closedMap R hR
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  have closedFibre (c : X) : IsClosed (q ⁻¹' {q c}) := by
    have h : q ⁻¹' {q c} = {z : X | R.r c z} := by
      ext z
      change q z = q c ↔ R.r c z
      exact ⟨fun he => Quotient.exact he.symm, fun he => (Quotient.sound he).symm⟩
    rw [h]
    exact hR.preimage (continuous_const.prodMk continuous_id)
  have hd : Disjoint (q ⁻¹' {q a}) (q ⁻¹' {q b}) := by
    rw [Set.disjoint_left]
    intro z ha hb
    exact hxy ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb))
  obtain ⟨U,V,hU,hV,ha,hb,hUV⟩ := normal_separation (closedFibre a) (closedFibre b) hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z,hz,hza⟩
    exact hz (ha (mem_singleton_iff.mpr hza))
  · rintro ⟨z,hz,hzb⟩
    exact hz (hb (mem_singleton_iff.mpr hzb))
  · rw [Set.disjoint_left]
    intro z hzU hzV
    obtain ⟨w,rfl⟩ := Quotient.exists_rep z
    exact (Set.disjoint_left.mp hUV) (by by_contra hw; exact hzU ⟨w,hw,rfl⟩)
      (by by_contra hw; exact hzV ⟨w,hw,rfl⟩)

end ClosedQuotient

section Histories
variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    (F : K → K) (e : X ≃ₜ X) (p : X → K)
    (h : ∀ x, F (p x) = p (e x))

instance : TopologicalSpace (InverseLimit F) := by
  unfold InverseLimit
  infer_instance

instance [T2Space K] : T2Space (InverseLimit F) := by
  unfold InverseLimit
  infer_instance

/-- The stage map on the actual hull, at inverse level `n`. -/
def stage (n : ℕ) (x : X) : K := p ((e.symm : X → X)^[n] x)

theorem stage_continuous (hp : Continuous p) (n : ℕ) : Continuous (stage e p n) :=
  hp.comp (e.symm.continuous.iterate n)

theorem stage_surjective (hp : Surjective p) (n : ℕ) : Surjective (stage e p n) :=
  hp.comp (e.symm.surjective.iterate n)

include h in
theorem stage_succ (x : X) (n : ℕ) : F (stage e p (n+1) x) = stage e p n x :=
  (coordinates F e.toEquiv p h x).property n

include h in
theorem stage_add (x : X) (n k : ℕ) : F^[k] (stage e p (n+k) x) = stage e p n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change F^[k+1] (stage e p (n+k+1) x) = stage e p n x
    rw [iterate_succ_apply, stage_succ F e p h, ih]

include h in
theorem stage_compare (x : X) {n N : ℕ} (hn : n ≤ N) :
    F^[N-n] (stage e p N x) = stage e p n x := by
  simpa only [Nat.add_sub_of_le hn] using stage_add F e p h x n (N-n)

theorem coordinates_continuous (hp : Continuous p) :
    Continuous (coordinates F e.toEquiv p h) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => stage_continuous e p hp n

variable [CompactSpace X] [T2Space K]

/-- The compatible closed nonempty fibres are nested, so every infinite history
is realized. This is not a finite-depth sampling argument. -/
theorem coordinates_surjective (hp : Continuous p) (hs : Surjective p) :
    Surjective (coordinates F e.toEquiv p h) := by
  intro y
  let C (n : ℕ) : Set X := {x | stage e p n x = y.val n}
  have hc (n : ℕ) : IsClosed (C n) :=
    isClosed_eq (stage_continuous e p hp n) continuous_const
  have hd (n : ℕ) : C (n+1) ⊆ C n := by
    intro x hx
    change stage e p (n+1) x = y.val (n+1) at hx
    change stage e p n x = y.val n
    rw [← stage_succ F e p h x n, hx, y.property n]
  have hn (n : ℕ) : (C n).Nonempty := stage_surjective e p hs n (y.val n)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hd hn
    (hc 0).isCompact hc
  refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
  exact mem_iInter.mp hx n

/-- The topological stationary inverse-limit presentation. -/
noncomputable def historyHomeomorph (hp : Continuous p) (hs : Surjective p)
    (hsep : ∀ x y, (∀ n, stage e p n x = stage e p n y) → x = y) :
    X ≃ₜ InverseLimit F :=
  (coordinates_continuous F e p h hp).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (coordinates F e.toEquiv p h)
      ⟨coordinates_injective F e.toEquiv p h hsep,
        coordinates_surjective F e p h hp hs⟩)

theorem historyHomeomorph_equivariant (hp : Continuous p) (hs : Surjective p)
    (hsep : ∀ x y, (∀ n, stage e p n x = stage e p n y) → x = y) (x : X) :
    historyHomeomorph F e p h hp hs hsep (e x) =
      shift F (historyHomeomorph F e p h hp hs hsep x) :=
  coordinates_equivariant F e.toEquiv p h x

include h in
/-- At any point of an open set, a whole sufficiently high stage fibre lies
in the set. Compactness and separation are both essential. -/
theorem fibre_inside_open (hp : Continuous p)
    (hsep : ∀ x y, (∀ n, stage e p n x = stage e p n y) → x = y)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ n, {y | stage e p n y = stage e p n x} ⊆ U := by
  by_contra hn
  let C (n : ℕ) : Set X := {y | stage e p n y = stage e p n x} ∩ Uᶜ
  have hc (n : ℕ) : IsClosed (C n) :=
    (isClosed_eq (stage_continuous e p hp n) continuous_const).inter hU.isClosed_compl
  have hd (n : ℕ) : C (n+1) ⊆ C n := by
    rintro y ⟨hy,hout⟩
    exact ⟨by
      change stage e p n y = stage e p n x
      rw [← stage_succ F e p h y n, ← stage_succ F e p h x n]
      exact congrArg F hy, hout⟩
  have hne (n : ℕ) : (C n).Nonempty := by
    have hn' : ¬ {y | stage e p n y = stage e p n x} ⊆ U := fun hi => hn ⟨n,hi⟩
    obtain ⟨y, hy, hyU⟩ := Set.not_subset.mp hn'
    exact ⟨y,hy,hyU⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hd hne
    (hc 0).isCompact hc
  have heq : y = x := hsep y x fun n => (mem_iInter.mp hy n).1
  exact (mem_iInter.mp hy 0).2 (heq ▸ hx)

include h in
/-- Single-stage open cylinders form a neighbourhood basis. -/
theorem cylinder_inside_open (hp : Continuous p)
    (hsep : ∀ x y, (∀ n, stage e p n x = stage e p n y) → x = y)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ (n : ℕ) (V : Set K), IsOpen V ∧ stage e p n x ∈ V ∧ stage e p n ⁻¹' V ⊆ U := by
  obtain ⟨n,hn⟩ := fibre_inside_open F e p h hp hsep hU hx
  let V := (stage e p n '' Uᶜ)ᶜ
  refine ⟨n,V,((stage_continuous e p hp n).isClosedMap _ hU.isClosed_compl).isOpen_compl,
    ?_, ?_⟩
  · rintro ⟨y,hy,hey⟩
    exact hy (hn hey)
  · intro y hy
    by_contra hout
    exact hy ⟨y,hout,rfl⟩

include h in
/-- Every open cover of the compact hull is refined by the pullback of a finite
open cover of a single stage. The construction uses one common high index,
not a cover whose different members retain different inverse levels. -/
theorem finite_stage_cover {ι : Type*} (hp : Continuous p) (hs : Surjective p)
    (hF : Continuous F)
    (hsep : ∀ x y, (∀ n, stage e p n x = stage e p n y) → x = y)
    (L : ℕ) (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ (N : ℕ) (J : Finset X) (V : X → Set K),
      L ≤ N ∧ (∀ j ∈ J, IsOpen (V j)) ∧ (∀ z : K, ∃ j ∈ J, z ∈ V j) ∧
      ∀ j ∈ J, ∃ i, stage e p N ⁻¹' V j ⊆ U i := by
  classical
  choose i hi using hc
  choose n W hW hw hsub using fun x =>
    cylinder_inside_open F e p h hp hsep (ho (i x)) (hi x)
  have hnhds (x : X) : stage e p (n x) ⁻¹' W x ∈ 𝓝 x :=
    ((hW x).preimage (stage_continuous e p hp (n x))).mem_nhds (hw x)
  obtain ⟨J,hJ⟩ := finite_cover_nhds hnhds
  let N := max L (J.sup n)
  let V (x : X) := F^[N - n x] ⁻¹' W x
  have hcomm (j : X) (hj : j ∈ J) (x : X) :
      stage e p N x ∈ V j ↔ stage e p (n j) x ∈ W j := by
    change F^[N - n j] (stage e p N x) ∈ W j ↔ _
    rw [stage_compare F e p h x (le_trans (Finset.le_sup hj) (le_max_right _ _))]
  refine ⟨N,J,V,le_max_left _ _,fun j _ => (hW j).preimage (hF.iterate _), ?_, ?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := stage_surjective e p hs N z
    have hx := Set.eq_univ_iff_forall.mp hJ x
    obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨j,hj,(hcomm j hj x).mpr hxj⟩
  · intro j hj
    exact ⟨i j, fun x hx => hsub j ((hcomm j hj x).mp hx)⟩

/-- A surjective stage pullback preserves and reflects every nerve simplex,
including edges and triples. -/
theorem pullback_intersection_nonempty {ι : Type*} (hs : Surjective p)
    (U : ι → Set K) (I : Set ι) (n : ℕ) :
    (⋂ i ∈ I, stage e p n ⁻¹' U i).Nonempty ↔ (⋂ i ∈ I, U i).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨stage e p n x, ?_⟩
    simp only [mem_iInter] at hx ⊢
    exact hx
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := stage_surjective e p hs n z
    refine ⟨x,?_⟩
    simp only [mem_iInter, mem_preimage] at hz ⊢
    exact hz

end Histories
end Psc.BDInverseLimit
