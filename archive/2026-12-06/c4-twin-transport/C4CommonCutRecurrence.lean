import C4TwinAsymptotic

namespace Psc.C4CommonCutRecurrence
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationOnto
open Psc.CoincidenceRank Psc.C4RankTwoAnchor Psc.C4StableUniqueness
open Psc.C4PhaseGeometry Psc.C4PartnerTransport

variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Literal start vertices shared by both ordered tracks. -/
def CommonCut (A B : LocalHull S) (x : ℝ) : Prop :=
  (∃ a, (a,x) ∈ A.toHull.1) ∧ (∃ b, (b,x) ∈ B.toHull.1)

theorem commonCut_translate (A B : LocalHull S) (t x : ℝ) :
    CommonCut (PeriodicPartnerLocalTopology.translate S t A)
      (PeriodicPartnerLocalTopology.translate S t B) x ↔ CommonCut A B (x+t) := Iff.rfl

include P hR in
/-- Shared cut locations are uniformly separated, by the actual vertex gap
on either of the two tracks. -/
theorem commonCut_gap (hβ : 1 < S.β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B : LocalHull S, ∀ x y : ℝ,
      CommonCut A B x → CommonCut A B y → |x-y|<δ → x=y := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_vertex_gap P hR hβ
  refine ⟨δ,hδ,fun A B x y hx hy hnear => ?_⟩
  obtain ⟨a,ha⟩ := hx.1
  obtain ⟨b,hb⟩ := hy.1
  exact hgap A A (a,x) (b,y) rfl ha hb hnear

/-- A shared cut persists close to its old location in nearby paired
ordinary patches. The two translations are equal by the fibre gap;
the two labels at the cut need not be equal. -/
theorem commonCut_neighborhood (hβ : 1 < S.β)
    (h : UniquePartner (StableRel P hR)) {A : LocalHull S}
    (ha : CommonCut A (partner h A) 0) :
    ∃ W : Set (LocalHull S), IsOpen W ∧ A ∈ W ∧
      ∀ T ∈ W, ∃ x, |x|<1 ∧ CommonCut T (partner h T) x := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_vertex_gap P hR hβ
  let ε := min (δ/3) 1
  have he : 0 < ε := lt_min (by positivity) zero_lt_one
  let W := patch S A ε 1 ∩ partner h ⁻¹' patch S (partner h A) ε 1
  refine ⟨W,(isOpen_patch S _ _ _).inter
    ((isOpen_patch S _ _ _).preimage (stable_partner_fields P hR hβ h).1),
    ⟨mem_patch_self _ he _,mem_patch_self _ he _⟩,?_⟩
  obtain ⟨⟨a,ha'⟩,⟨b,hb⟩⟩ := ha
  rintro T ⟨⟨r,hr,hA⟩,⟨s,hs,hB⟩⟩
  have hpa : (a,-r) ∈ T.toHull.1 := by
    have hm : (S.supp (a,0) ∩ Ioo (-(1:ℝ)) 1).Nonempty :=
      ⟨0,⟨le_rfl,by simpa using S.ℓ_pos a⟩,by norm_num⟩
    have hh := (hA (a,0) (by simpa using hm)).mp ha'
    change (a,0 + -r) ∈ T.toHull.1 at hh
    simpa using hh
  have hpb : (b,-s) ∈ (partner h T).toHull.1 := by
    have hm : (S.supp (b,0) ∩ Ioo (-(1:ℝ)) 1).Nonempty :=
      ⟨0,⟨le_rfl,by simpa using S.ℓ_pos b⟩,by norm_num⟩
    have hh := (hB (b,0) (by simpa using hm)).mp hb
    change (b,0 + -s) ∈ (partner h T).toHull.1 at hh
    simpa using hh
  have hnear : |(-r)-(-s)|<δ := by
    have hr' := abs_lt.mp (hr.trans_le (min_le_left (δ/3) 1))
    have hs' := abs_lt.mp (hs.trans_le (min_le_left (δ/3) 1))
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have heq := hgap T (partner h T) (a,-r) (b,-s) (partner_spec h T 0).1 hpa hpb hnear
  change -r = -s at heq
  refine ⟨-r,by rw [abs_neg]; exact hr.trans_le (min_le_right _ _),⟨a,hpa⟩,b,?_⟩
  rwa [heq]

/-- A single common vertex forces uniformly relatively dense common
vertices in every twin pair. The proof uses finite open subcover of
the actual compact hull and primitive translation minimality. -/
theorem commonCut_relatively_dense (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (h : UniquePartner (StableRel P hR))
    (hanchor : ∃ A : LocalHull S, CommonCut A (partner h A) 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : LocalHull S, ∀ x : ℝ,
      ∃ y, CommonCut T (partner h T) y ∧ |y-x|≤K := by
  classical
  let : CompactSpace (LocalHull S) := localHull_compactSpace
  obtain ⟨A,ha⟩ := hanchor
  obtain ⟨W,hW,hA,hcut⟩ := commonCut_neighborhood P hR hβ h ha
  let U (t : ℝ) : Set (LocalHull S) :=
    (PeriodicPartnerLocalTopology.translate S t) ⁻¹' W
  have hU (t : ℝ) : IsOpen (U t) :=
    hW.preimage ((continuous_translate S).comp (continuous_const.prodMk continuous_id))
  have hcover : (univ : Set (LocalHull S)) ⊆ ⋃ t, U t := by
    intro T hT
    obtain ⟨t,ht⟩ := (dense_translate hβ hprim T).exists_mem_open hW ⟨A,hA⟩
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let K : ℝ := (∑ t ∈ s, |t|)+1
  have hK : 0 < K := by
    dsimp [K]
    have hsum : 0≤∑ t ∈ s, |t| := Finset.sum_nonneg (fun t _ => abs_nonneg t)
    linarith
  refine ⟨K,hK,fun T x => ?_⟩
  let T' := PeriodicPartnerLocalTopology.translate S x T
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hs (mem_univ T'))
  obtain ⟨hts,hmem⟩ := mem_iUnion.mp ht
  have hm : PeriodicPartnerLocalTopology.translate S t T' ∈ W := hmem
  obtain ⟨v,hv,hcut'⟩ := hcut _ hm
  have hcomm (u : ℝ) (V : LocalHull S) :
      partner h (PeriodicPartnerLocalTopology.translate S u V) =
        PeriodicPartnerLocalTopology.translate S u (partner h V) :=
    ((stable_partner_fields P hR hβ h).2.2.2.2 u V).symm
  rw [hcomm] at hcut'
  have hc : CommonCut T' (partner h T') (v+t) :=
    (commonCut_translate T' (partner h T') t v).mp hcut'
  change CommonCut (PeriodicPartnerLocalTopology.translate S x T)
    (partner h (PeriodicPartnerLocalTopology.translate S x T)) (v+t) at hc
  rw [hcomm] at hc
  refine ⟨v+t+x,(commonCut_translate T (partner h T) x (v+t)).mp hc,?_⟩
  have htbound : |t|≤∑ u ∈ s, |u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg u) hts
  rw [show v+t+x-x=v+t by ring]
  exact (abs_add_le _ _).trans (by dsimp [K]; linarith)

def Consecutive (A B : LocalHull S) (a b : ℝ) : Prop :=
  a<b ∧ CommonCut A B a ∧ CommonCut A B b ∧
    ∀ x, a<x → x<b → ¬ CommonCut A B x

include P hR in
/-- A relatively dense set of common cuts with positive separation has
an actual next cut; this uses discreteness, not a choice of a limiting
vertex that might not occur in either tiling. -/
theorem exists_next_commonCut (hβ : 1 < S.β) {A B : LocalHull S}
    (K : ℝ) (_hK : 0 < K)
    (hdense : ∀ x : ℝ, ∃ y, CommonCut A B y ∧ |y-x|≤K)
    {a : ℝ} (ha : CommonCut A B a) :
    ∃ b, Consecutive A B a b := by
  obtain ⟨δ,hδ,hgap⟩ := commonCut_gap P hR hβ
  let E : Set ℝ := {x | a<x ∧ CommonCut A B x}
  have hne : E.Nonempty := by
    obtain ⟨x,hx,hnear⟩ := hdense (a+K+1)
    exact ⟨x,by linarith [(abs_le.mp hnear).1],hx⟩
  have hbdd : BddBelow E := ⟨a,fun x hx => hx.1.le⟩
  obtain ⟨b,hb,hsmall⟩ := exists_lt_of_csInf_lt hne (show sInf E<sInf E+δ by linarith)
  refine ⟨b,hb.1,ha,hb.2,fun x hax hxb hx => ?_⟩
  have hxinf : sInf E ≤ x := csInf_le hbdd ⟨hax,hx⟩
  have hn : |x-b|<δ := by rw [abs_of_neg (sub_neg.mpr hxb)]; linarith
  exact (ne_of_lt hxb) (hgap A B x b hx hb.2 hn)

/-- Consecutive common cuts are bounded uniformly by relative density. -/
theorem consecutive_gap_bound {A B : LocalHull S} (K : ℝ)
    (hdense : ∀ x : ℝ, ∃ y, CommonCut A B y ∧ |y-x|≤K)
    {a b : ℝ} (h : Consecutive A B a b) :
    b-a≤2*K := by
  by_contra! hn
  obtain ⟨y,hy,hynear⟩ := hdense ((a+b)/2)
  exact h.2.2.2 y (by linarith [(abs_le.mp hynear).1])
    (by linarith [(abs_le.mp hynear).2]) hy

end Psc.C4CommonCutRecurrence
