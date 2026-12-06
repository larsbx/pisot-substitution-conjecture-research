/- Concrete finite open-star covers for a labelled interval graph. The
   presentation requires exact endpoint gluing and no other identifications. -/
import H4NerveGraph
import H4StandardGraph

set_option autoImplicit false

namespace Psc.H4OpenStars
open Function Set Topology Module Psc.H4Subdivision Psc.H4Cech

abbrev I := Icc (0 : ℝ) 1
def zeroI : I := ⟨0,by simp⟩
def oneI : I := ⟨1,by simp⟩
abbrev Cells (E : Type*) := Σ _ : E, I

variable {V E K : Type*} [Fintype E] [Fintype V] [TopologicalSpace K]
variable (src tgt : E → V)

/-- Labelled interior coordinates are unique; the two endpoints are glued
only through the common original vertex. -/
noncomputable def cellKey (c : Cells E) : V ⊕ (E × ℝ) :=
  if (c.2 : ℝ) = 0 then .inl (src c.1)
  else if (c.2 : ℝ) = 1 then .inl (tgt c.1)
  else .inr (c.1,c.2)

structure Presentation where
  q : Cells E → K
  quotient : IsQuotientMap q
  exact_key : ∀ c d, q c = q d ↔ cellKey src tgt c = cellKey src tgt d
  no_loop : ∀ e, src e ≠ tgt e
  vertex_incident : ∀ v, ∃ e, src e = v ∨ tgt e = v

variable (P : Presentation (K := K) src tgt) (n : ℕ)

theorem vertexAt_zero (e : E) : vertexAt src tgt n e 0 = .inl (src e) := by simp [vertexAt]
theorem vertexAt_end (e : E) : vertexAt src tgt n e (n+1) = .inl (tgt e) := by simp [vertexAt]
theorem vertexAt_inner (e : E) (k : Fin n) :
    vertexAt src tgt n e (k+1) = .inr (e,k) := by
  simp [vertexAt,show (k:ℕ)+1 ≤ n from k.isLt]

include P in
theorem vertexAt_injective_on (e : E) (k l : ℕ) (hk : k ≤ n+1) (hl : l ≤ n+1)
    (h : vertexAt src tgt n e k = vertexAt src tgt n e l) : k = l := by
  have hne := P.no_loop e
  unfold vertexAt at h
  split_ifs at h <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.mk.injEq,true_and,ne_eq] <;>
    first | contradiction | exact False.elim (hne (by symm; assumption)) | omega

def near (c : Cells E) (v : SubV V E n) : Prop :=
  ∃ k : ℕ, k ≤ n+1 ∧ vertexAt src tgt n c.1 k = v ∧
    |((n+1 : ℕ) : ℝ)*(c.2:ℝ) - (k:ℝ)| < 1

theorem near_zero (e : E) (v : SubV V E n) :
    near src tgt n ⟨e,zeroI⟩ v ↔ v = .inl (src e) := by
  constructor
  · rintro ⟨k,hk,hv,hr⟩
    have hlt : (k:ℝ) < 1 := by simpa [zeroI,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] using hr
    have h' : k < 1 := by exact_mod_cast hlt
    have h0 : k=0 := by omega
    subst k
    simpa [vertexAt] using hv.symm
  · rintro rfl
    exact ⟨0,by omega,by simp [vertexAt],by simp [zeroI]⟩

theorem near_one (e : E) (v : SubV V E n) :
    near src tgt n ⟨e,oneI⟩ v ↔ v = .inl (tgt e) := by
  constructor
  · rintro ⟨k,hk,hv,hr⟩
    have hkr : (k:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hk
    change |((n+1:ℕ):ℝ)*1 - (k:ℝ)| < 1 at hr
    rw [mul_one,abs_of_nonneg (sub_nonneg.mpr hkr)] at hr
    have h' : n+1 < k+1 := by
      have h' : ((n+1:ℕ):ℝ) < (k:ℝ)+1 := by linarith
      exact_mod_cast h'
    have he : k=n+1 := by omega
    subst k
    simpa [vertexAt] using hv.symm
  · rintro rfl
    exact ⟨n+1,le_rfl,by simp [vertexAt],by simp [oneI]⟩

theorem near_fibre (c d : Cells E) (h : P.q c = P.q d) (v : SubV V E n) :
    near src tgt n c v ↔ near src tgt n d v := by
  have hk := (P.exact_key c d).mp h
  rcases c with ⟨e,r⟩
  rcases d with ⟨f,s⟩
  have hz : ∀ t : I, (t:ℝ) = 0 → t = zeroI := fun t ht => Subtype.ext ht
  have ho : ∀ t : I, (t:ℝ) = 1 → t = oneI := fun t ht => Subtype.ext ht
  by_cases hr0 : (r:ℝ) = 0
  · obtain rfl := hz r hr0
    by_cases hs0 : (s:ℝ) = 0
    · obtain rfl := hz s hs0
      simp [cellKey,zeroI] at hk
      simp [near_zero,hk]
    · by_cases hs1 : (s:ℝ) = 1
      · obtain rfl := ho s hs1
        simp [cellKey,zeroI,oneI] at hk
        simp [near_zero,near_one,hk]
      · simp [cellKey,zeroI,hs0,hs1] at hk
  · by_cases hr1 : (r:ℝ) = 1
    · obtain rfl := ho r hr1
      by_cases hs0 : (s:ℝ) = 0
      · obtain rfl := hz s hs0
        simp [cellKey,oneI,zeroI] at hk
        simp [near_one,near_zero,hk]
      · by_cases hs1 : (s:ℝ) = 1
        · obtain rfl := ho s hs1
          simp [cellKey,oneI] at hk
          simp [near_one,hk]
        · simp [cellKey,oneI,hs0,hs1] at hk
    · by_cases hs0 : (s:ℝ) = 0
      · simp [cellKey,hr0,hr1,hs0] at hk
      · by_cases hs1 : (s:ℝ) = 1
        · simp [cellKey,hr0,hr1,hs0,hs1] at hk
        · simp [cellKey,hr0,hr1,hs0,hs1] at hk
          rcases hk with ⟨rfl,hh⟩
          have he : r=s := Subtype.ext hh
          subst s
          rfl

/-- The open star consists of all open subedges incident with its vertex
and the vertex itself. Adjacent vertices themselves are excluded. -/
def star (v : SubV V E n) : Set K :=
  {x | ∃ c : Cells E, P.q c = x ∧ near src tgt n c v}

theorem mem_star (c : Cells E) (v : SubV V E n) :
    P.q c ∈ star src tgt P n v ↔ near src tgt n c v := by
  constructor
  · rintro ⟨d,hd,hv⟩
    exact (near_fibre src tgt P n d c hd v).mp hv
  · intro h; exact ⟨c,rfl,h⟩

theorem star_open (v : SubV V E n) : IsOpen (star src tgt P n v) := by
  apply P.quotient.isOpen_preimage.mp
  rw [isOpen_sigma_iff]
  intro e
  have he : Sigma.mk e ⁻¹' (P.q ⁻¹' star src tgt P n v) =
      ⋃ k : {k : ℕ // k ≤ n+1 ∧ vertexAt src tgt n e k = v},
        {r : I | |((n+1:ℕ):ℝ)*(r:ℝ)-(k:ℝ)|<1} := by
    ext r
    simp only [mem_preimage,mem_star,near,mem_iUnion,mem_setOf_eq,Subtype.exists]
    constructor
    · rintro ⟨k,hk,hv,hr⟩; exact ⟨k,⟨hk,hv⟩,hr⟩
    · rintro ⟨k,⟨hk,hv⟩,hr⟩; exact ⟨k,hk,hv,hr⟩
  rw [he]
  apply isOpen_iUnion
  intro k
  exact isOpen_lt (by fun_prop) continuous_const

theorem star_covers (x : K) : ∃ v : SubV V E n, x ∈ star src tgt P n v := by
  obtain ⟨⟨e,r⟩,rfl⟩ := P.quotient.surjective x
  let z := ((n+1:ℕ):ℝ)*(r:ℝ)
  have h0 : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) r.2.1
  have h1 : z ≤ ((n+1:ℕ):ℝ) := by
    dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left r.2.2 (Nat.cast_nonneg (α:=ℝ) (n+1))]
  let k := ⌊z⌋₊
  have hk : k ≤ n+1 := Nat.floor_le_of_le h1
  refine ⟨vertexAt src tgt n e k, (mem_star src tgt P n _ _).mpr ⟨k,hk,rfl,?_⟩⟩
  change |z-(k:ℝ)|<1
  have hf : (k:ℝ) ≤ z := Nat.floor_le h0
  have hu : z < (k:ℝ)+1 := Nat.lt_floor_add_one z
  rw [abs_of_nonneg (sub_nonneg.mpr hf)]
  linarith

noncomputable def starCover : Cover K where
  n := Fintype.card (SubV V E n)
  sets i := star src tgt P n ((Fintype.equivFin (SubV V E n)).symm i)
  isOpen i := star_open src tgt P n _
  covers x := by
    obtain ⟨v,hv⟩ := star_covers src tgt P n x
    exact ⟨Fintype.equivFin _ v,by simpa using hv⟩

theorem close_indices {r : ℝ} {k l : ℕ} (hk : |r-(k:ℝ)| < 1) (hl : |r-(l:ℝ)| < 1) :
    k ≤ l+1 ∧ l ≤ k+1 := by
  have hk' := abs_lt.mp hk
  have hl' := abs_lt.mp hl
  have h₁ : (k:ℝ) < (l:ℝ)+2 := by linarith
  have h₂ : (l:ℝ) < (k:ℝ)+2 := by linarith
  have h₁' : k < l+2 := by exact_mod_cast h₁
  have h₂' : l < k+2 := by exact_mod_cast h₂
  omega

theorem stars_pair (v w : SubV V E n) (hne : v ≠ w) :
    (∃ x, x ∈ star src tgt P n v ∧ x ∈ star src tgt P n w) ↔
      ∃ p : SubE E n, (subSrc src tgt n p = v ∧ subTgt src tgt n p = w) ∨
        (subSrc src tgt n p = w ∧ subTgt src tgt n p = v) := by
  constructor
  · rintro ⟨x,hv,hw⟩
    obtain ⟨⟨e,r⟩,rfl⟩ := P.quotient.surjective x
    obtain ⟨k,hk,hkv,hkr⟩ := (mem_star src tgt P n _ _).mp hv
    obtain ⟨l,hl,hlw,hlr⟩ := (mem_star src tgt P n _ _).mp hw
    have hkl := close_indices hkr hlr
    have hneq : k ≠ l := by rintro rfl; exact hne (hkv.symm.trans hlw)
    rcases (show k+1=l ∨ l+1=k by omega) with h|h
    · subst l
      exact ⟨(e,⟨k,by omega⟩),Or.inl ⟨hkv,hlw⟩⟩
    · subst k
      exact ⟨(e,⟨l,by omega⟩),Or.inr ⟨hlw,hkv⟩⟩
  · rintro ⟨⟨e,k⟩,h⟩
    let r := ((k:ℕ):ℝ)/((n+1:ℕ):ℝ) + 1/(2*((n+1:ℕ):ℝ))
    have hd : 0 < ((n+1:ℕ):ℝ) := by positivity
    have hk : ((k:ℕ):ℝ)+1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast k.isLt
    have he : ((n+1:ℕ):ℝ)*r = ((k:ℕ):ℝ)+1/2 := by
      dsimp [r]; field_simp
    have hr : r ∈ I := by
      constructor
      · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) hd.le) (by positivity)
      · nlinarith [mul_le_mul_of_nonneg_left (show ((k:ℕ):ℝ)+1/2 ≤ ((n+1:ℕ):ℝ) by linarith) (show 0 ≤ 1/((n+1:ℕ):ℝ) by positivity)]
    let c : Cells E := ⟨e,⟨r,hr⟩⟩
    have hvs : P.q c ∈ star src tgt P n (subSrc src tgt n (e,k)) := by
      apply (mem_star src tgt P n _ _).mpr
      refine ⟨k,by omega,rfl,?_⟩
      change |((n+1:ℕ):ℝ)*r-((k:ℕ):ℝ)|<1
      rw [he]; rw [abs_lt]; constructor <;> linarith
    have hvt : P.q c ∈ star src tgt P n (subTgt src tgt n (e,k)) := by
      apply (mem_star src tgt P n _ _).mpr
      refine ⟨(k:ℕ)+1,by omega,rfl,?_⟩
      change |((n+1:ℕ):ℝ)*r-(((k:ℕ)+1:ℕ):ℝ)|<1
      rw [he,abs_lt]; push_cast; constructor <;> linarith
    rcases h with h|h
    · exact ⟨_,h.1 ▸ hvs,h.2 ▸ hvt⟩
    · exact ⟨_,h.2 ▸ hvt,h.1 ▸ hvs⟩

theorem stars_triple (v w z : SubV V E n) (x : K)
    (hv : x ∈ star src tgt P n v) (hw : x ∈ star src tgt P n w)
    (hz : x ∈ star src tgt P n z) : v=w ∨ w=z ∨ v=z := by
  obtain ⟨⟨e,r⟩,rfl⟩ := P.quotient.surjective x
  obtain ⟨k,_,hkv,hkr⟩ := (mem_star src tgt P n _ _).mp hv
  obtain ⟨l,_,hlw,hlr⟩ := (mem_star src tgt P n _ _).mp hw
  obtain ⟨j,_,hjz,hjr⟩ := (mem_star src tgt P n _ _).mp hz
  have hkl := close_indices hkr hlr
  have hlj := close_indices hlr hjr
  have hkj := close_indices hkr hjr
  rcases (show k=l ∨ l=j ∨ k=j by omega) with h|h|h <;> subst_vars
  all_goals tauto

theorem inner_vertex_unique (e f : E) (k l : ℕ) (hk : 0 < k) (hk' : k ≤ n)
    (h : vertexAt src tgt n e k = vertexAt src tgt n f l) : e=f ∧ k=l := by
  have hk0 : k ≠ 0 := by omega
  unfold vertexAt at h
  simp only [dif_neg hk0,dif_pos hk'] at h
  split_ifs at h <;> simp_all only [Sum.inr.injEq,Prod.mk.injEq,Fin.mk.injEq]
  obtain ⟨he,hi⟩ := h
  exact ⟨trivial,by omega⟩

include P in
theorem subedges_simple (p : SubE E n) : subSrc src tgt n p ≠ subTgt src tgt n p := by
  intro he
  have h := vertexAt_injective_on src tgt P n p.1 p.2 ((p.2:ℕ)+1) (by omega) (by omega) he
  omega

include P in
theorem subedges_unique (hn : 2 ≤ n) (p q : SubE E n) (h :
    (subSrc src tgt n p = subSrc src tgt n q ∧ subTgt src tgt n p = subTgt src tgt n q) ∨
    (subSrc src tgt n p = subTgt src tgt n q ∧ subTgt src tgt n p = subSrc src tgt n q)) : p=q := by
  rcases p with ⟨e,k⟩
  rcases q with ⟨f,l⟩
  simp only [subSrc,subTgt] at h
  have hki := k.isLt
  have hli := l.isLt
  have hef : e=f := by
    rcases h with h|h
    · by_cases hk : (k:ℕ)=0
      · exact (inner_vertex_unique src tgt n e f ((k:ℕ)+1) ((l:ℕ)+1) (by omega) (by omega) h.2).1
      · exact (inner_vertex_unique src tgt n e f k l (by omega) (by omega) h.1).1
    · by_cases hk : (k:ℕ)=0
      · exact (inner_vertex_unique src tgt n e f ((k:ℕ)+1) l (by omega) (by omega) h.2).1
      · exact (inner_vertex_unique src tgt n e f k ((l:ℕ)+1) (by omega) (by omega) h.1).1
  subst f
  rcases h with h|h
  · have heq := vertexAt_injective_on src tgt P n e k l (by omega) (by omega) h.1
    rw [Fin.ext heq]
  · have h1 := vertexAt_injective_on src tgt P n e k ((l:ℕ)+1) (by omega) (by omega) h.1
    have h2 := vertexAt_injective_on src tgt P n e ((k:ℕ)+1) l (by omega) (by omega) h.2
    omega

noncomputable def starSrc (p : SubE E n) : Fin (starCover src tgt P n).n :=
  Fintype.equivFin _ (subSrc src tgt n p)
noncomputable def starTgt (p : SubE E n) : Fin (starCover src tgt P n).n :=
  Fintype.equivFin _ (subTgt src tgt n p)

noncomputable def starCellEquiv (hn : 2 ≤ n) : (starCover src tgt P n).H1 ≃ₗ[ℚ]
    Psc.GraphCohomology.H1 (subSrc src tgt n) (subTgt src tgt n) := by
  let U := starCover src tgt P n
  let i : SubV V E n ≃ Fin U.n := Fintype.equivFin (SubV V E n)
  let s := starSrc src tgt P n
  let t := starTgt src tgt P n
  have hl : ∀ p, s p ≠ t p := fun p h => subedges_simple src tgt P n p (i.injective h)
  have hu : ∀ p q, ((s p = s q ∧ t p = t q) ∨ (s p = t q ∧ t p = s q)) → p=q := by
    intro p q h
    apply subedges_unique src tgt P n hn p q
    rcases h with h|h
    · exact Or.inl ⟨i.injective h.1,i.injective h.2⟩
    · exact Or.inr ⟨i.injective h.1,i.injective h.2⟩
  have hp : ∀ v w, v ≠ w → (U.overlap v w ↔ ∃ p, (s p=v ∧ t p=w) ∨ (s p=w ∧ t p=v)) := by
    intro v w hvw
    have h := stars_pair src tgt P n (i.symm v) (i.symm w) (fun h => hvw (i.symm.injective h))
    change (∃ x, x ∈ star src tgt P n (i.symm v) ∧ x ∈ star src tgt P n (i.symm w)) ↔ _
    rw [h]
    change (∃ p, (subSrc src tgt n p = i.symm v ∧ subTgt src tgt n p = i.symm w) ∨
      (subSrc src tgt n p = i.symm w ∧ subTgt src tgt n p = i.symm v)) ↔
      ∃ p, (i (subSrc src tgt n p)=v ∧ i (subTgt src tgt n p)=w) ∨
      (i (subSrc src tgt n p)=w ∧ i (subTgt src tgt n p)=v)
    constructor
    · rintro ⟨p,h|h⟩
      · exact ⟨p,Or.inl ⟨(i.eq_symm_apply).mp h.1,(i.eq_symm_apply).mp h.2⟩⟩
      · exact ⟨p,Or.inr ⟨(i.eq_symm_apply).mp h.1,(i.eq_symm_apply).mp h.2⟩⟩
    · rintro ⟨p,h|h⟩
      · exact ⟨p,Or.inl ⟨(i.eq_symm_apply).mpr h.1,(i.eq_symm_apply).mpr h.2⟩⟩
      · exact ⟨p,Or.inr ⟨(i.eq_symm_apply).mpr h.1,(i.eq_symm_apply).mpr h.2⟩⟩
  have ht : ∀ v w z x, x ∈ U.sets v → x ∈ U.sets w → x ∈ U.sets z → v=w ∨ w=z ∨ v=z := by
    intro v w z x hv hw hz
    rcases stars_triple src tgt P n (i.symm v) (i.symm w) (i.symm z) x hv hw hz with h|h|h
    · exact Or.inl (i.symm.injective h)
    · exact Or.inr (Or.inl (i.symm.injective h))
    · exact Or.inr (Or.inr (i.symm.injective h))
  let eq := Psc.H4NerveGraph.nerveCellEquiv U s t hl hu hp ht
  -- Relabel the coboundary's vertex functions by the vertex enumeration.
  have he : LinearMap.range (Psc.GraphCohomology.coboundary s t) =
      LinearMap.range (Psc.GraphCohomology.coboundary (subSrc src tgt n) (subTgt src tgt n)) := by
    ext φ
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨b ∘ i,rfl⟩
    · rintro ⟨b,rfl⟩
      refine ⟨b ∘ i.symm,?_⟩
      funext p
      change b (i.symm (i (subTgt src tgt n p))) - b (i.symm (i (subSrc src tgt n p))) = _
      rw [i.symm_apply_apply,i.symm_apply_apply]
      rfl
  exact eq.trans (Submodule.quotEquivOfEq _ _ he)

/-- A vertex has one geometric point, independent of the incident edge used
to represent it. -/
noncomputable def vertexPoint (v : V) : K := by
  classical
  let e := (P.vertex_incident v).choose
  exact if src e = v then P.q ⟨e,zeroI⟩ else P.q ⟨e,oneI⟩

theorem vertexPoint_key (v : V) : ∃ c : Cells E, P.q c = vertexPoint src tgt P v ∧ cellKey src tgt c = .inl v := by
  classical
  let e := (P.vertex_incident v).choose
  have he := (P.vertex_incident v).choose_spec
  by_cases h : src e = v
  · refine ⟨⟨e,zeroI⟩,?_,?_⟩
    · simp [vertexPoint,e,h]
    · simp [cellKey,zeroI,h]
  · have ht : tgt e = v := he.resolve_left h
    refine ⟨⟨e,oneI⟩,?_,?_⟩
    · simp [vertexPoint,e,h]
    · simp [cellKey,oneI,ht]

theorem source_point (e : E) : P.q ⟨e,zeroI⟩ = vertexPoint src tgt P (src e) := by
  obtain ⟨c,hc,hk⟩ := vertexPoint_key src tgt P (src e)
  rw [← hc]
  exact (P.exact_key _ _).mpr (by rw [hk]; simp [cellKey,zeroI])

theorem target_point (e : E) : P.q ⟨e,oneI⟩ = vertexPoint src tgt P (tgt e) := by
  obtain ⟨c,hc,hk⟩ := vertexPoint_key src tgt P (tgt e)
  rw [← hc]
  exact (P.exact_key _ _).mpr (by rw [hk]; simp [cellKey,oneI])

theorem onEdge_continuous (e : E) : Continuous (fun r : I => P.q ⟨e,r⟩) :=
  P.quotient.continuous.comp continuous_sigmaMk

variable [Nonempty E]

/-- A uniform positive radius works for the individual intervals and for
all half-stars incident with the same original vertex. -/
theorem common_cover_radius (U : Cover K) : ∃ d > (0:ℝ), ∃ k : V → Fin U.n,
    (∀ e r, ∃ i, ∀ s : I, dist s r < d → P.q ⟨e,s⟩ ∈ U.sets i) ∧
    (∀ (e : E) (s : I), dist s zeroI < d → P.q ⟨e,s⟩ ∈ U.sets (k (src e))) ∧
    (∀ (e : E) (s : I), dist s oneI < d → P.q ⟨e,s⟩ ∈ U.sets (k (tgt e))) := by
  classical
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  choose k hk using (fun v => U.covers (vertexPoint src tgt P v))
  have he : ∀ e : E, ∃ d > (0:ℝ), ∀ r : I, ∃ i, ∀ s : I, dist s r < d → P.q ⟨e,s⟩ ∈ U.sets i := by
    intro e
    let W (i : Fin U.n) := (fun r : I => P.q ⟨e,r⟩) ⁻¹' U.sets i
    obtain ⟨d,hd,h⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set I))
      isCompact_univ (c := W) (fun i => (U.isOpen i).preimage (onEdge_continuous src tgt P e))
      (by intro r _; obtain ⟨i,hi⟩ := U.covers (P.q ⟨e,r⟩); exact mem_iUnion.mpr ⟨i,hi⟩)
    refine ⟨d,hd,fun r => ?_⟩
    obtain ⟨i,hi⟩ := h r (mem_univ _)
    exact ⟨i,fun s hs => hi hs⟩
  choose d hd h using he
  have he0 : ∀ e : E, ∃ d0 > (0:ℝ), ∀ s : I, dist s zeroI < d0 → P.q ⟨e,s⟩ ∈ U.sets (k (src e)) := by
    intro e
    let W := (fun r : I => P.q ⟨e,r⟩) ⁻¹' U.sets (k (src e))
    have hopen : IsOpen W := (U.isOpen _).preimage (onEdge_continuous src tgt P e)
    have hzero : zeroI ∈ W := by
      change P.q ⟨e,zeroI⟩ ∈ U.sets (k (src e))
      rw [source_point src tgt P e]; exact hk _
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen zeroI hzero
    exact ⟨r,hr,fun s hs => hball hs⟩
  have he1 : ∀ e : E, ∃ d1 > (0:ℝ), ∀ s : I, dist s oneI < d1 → P.q ⟨e,s⟩ ∈ U.sets (k (tgt e)) := by
    intro e
    let W := (fun r : I => P.q ⟨e,r⟩) ⁻¹' U.sets (k (tgt e))
    have hopen : IsOpen W := (U.isOpen _).preimage (onEdge_continuous src tgt P e)
    have hone : oneI ∈ W := by
      change P.q ⟨e,oneI⟩ ∈ U.sets (k (tgt e))
      rw [target_point src tgt P e]; exact hk _
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen oneI hone
    exact ⟨r,hr,fun s hs => hball hs⟩
  choose d0 hd0 h0 using he0
  choose d1 hd1 h1 using he1
  let D e := min (d e) (min (d0 e) (d1 e))
  obtain ⟨a,ha⟩ := Finite.exists_min D
  have hp : 0 < D a := lt_min (hd a) (lt_min (hd0 a) (hd1 a))
  refine ⟨D a,hp,k,?_,?_,?_⟩
  · intro e r
    obtain ⟨i,hi⟩ := h e r
    exact ⟨i,fun s hs => hi s (lt_of_lt_of_le hs ((ha e).trans (min_le_left _ _)))⟩
  · intro e s hs
    exact h0 e s (lt_of_lt_of_le hs ((ha e).trans ((min_le_right _ _).trans (min_le_left _ _))))
  · intro e s hs
    exact h1 e s (lt_of_lt_of_le hs ((ha e).trans ((min_le_right _ _).trans (min_le_right _ _))))

theorem inner_node (e : E) (k : Fin n) : ∃ r : I, (r:ℝ) = (((k:ℕ)+1:ℕ):ℝ)/((n+1:ℕ):ℝ) := by
  have h : 0 < ((n+1:ℕ):ℝ) := by positivity
  refine ⟨⟨_,div_nonneg (Nat.cast_nonneg _) h.le,(div_le_iff₀ h).mpr ?_⟩,rfl⟩
  have hk : (k:ℕ)+1 ≤ n+1 := by omega
  simpa only [one_mul] using (show (((k:ℕ)+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) by exact_mod_cast hk)

/-- Every finite open cover is refined by every sufficiently fine uniform
open-star subdivision. Endpoint stars use the same containing set on all
incident edges. -/
theorem star_cofinal (U : Cover K) : ∃ d > (0:ℝ), ∀ m : ℕ, 1/((m+1:ℕ):ℝ)<d → U ≤ starCover src tgt P m := by
  classical
  obtain ⟨d,hd,k,hi,h0,h1⟩ := common_cover_radius src tgt P U
  refine ⟨d,hd,fun m hm => ?_⟩
  have hp : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hex : ∀ v : SubV V E m, ∃ i, star src tgt P m v ⊆ U.sets i := by
    intro v
    rcases v with v|⟨e,j⟩
    · refine ⟨k v,?_⟩
      rintro x ⟨⟨f,s⟩,rfl,l,hl,hlv,hs⟩
      change vertexAt src tgt m f l = .inl v at hlv
      by_cases hl0 : l=0
      · subst l
        simp [vertexAt] at hlv
        rw [← hlv]
        apply h0
        change |(s:ℝ)-0| < d
        change |((m+1:ℕ):ℝ)*(s:ℝ)-((0:ℕ):ℝ)|<1 at hs
        simp only [Nat.cast_zero,sub_zero] at hs
        have hh := abs_lt.mp hs
        have hlt : (s:ℝ) < 1/((m+1:ℕ):ℝ) := (lt_div_iff₀ hp).mpr (by linarith [hh.2])
        simpa [abs_of_nonneg s.2.1] using hlt.trans hm
      · by_cases hln : l ≤ m
        · simp [vertexAt,hl0,hln] at hlv
        · have hle : l=m+1 := by omega
          subst l
          simp [vertexAt] at hlv
          rw [← hlv]
          apply h1
          change |(s:ℝ)-1| < d
          change |((m+1:ℕ):ℝ)*(s:ℝ)-((m+1:ℕ):ℝ)|<1 at hs
          have hh := abs_lt.mp hs
          have hlt : 1-(s:ℝ) < 1/((m+1:ℕ):ℝ) := (lt_div_iff₀ hp).mpr (by linarith [hh.1])
          rw [abs_of_nonpos (sub_nonpos.mpr s.2.2)]
          linarith
    · obtain ⟨r,hr⟩ := inner_node m e j
      obtain ⟨i,hsub⟩ := hi e r
      refine ⟨i,?_⟩
      rintro x ⟨⟨f,s⟩,rfl,l,hl,hlv,hs⟩
      have hEq := inner_vertex_unique src tgt m e f ((j:ℕ)+1) l (by omega) (by omega)
        ((vertexAt_inner src tgt m e j).trans hlv.symm)
      obtain ⟨rfl,hEq⟩ := hEq
      subst l
      apply hsub
      change |(s:ℝ)-(r:ℝ)|<d
      have hmul : ((m+1:ℕ):ℝ)*(r:ℝ) = (((j:ℕ)+1:ℕ):ℝ) := by rw [hr]; field_simp
      have hlt : |(s:ℝ)-(r:ℝ)| < 1/((m+1:ℕ):ℝ) := by
        apply (lt_div_iff₀ hp).mpr
        calc
          |(s:ℝ)-(r:ℝ)| * ((m+1:ℕ):ℝ) = |((s:ℝ)-(r:ℝ))*((m+1:ℕ):ℝ)| := by rw [abs_mul,abs_of_nonneg hp.le]
          _ = |((m+1:ℕ):ℝ)*(s:ℝ)-(((j:ℕ)+1:ℕ):ℝ)| := by congr 1; nlinarith [hmul]
          _ < 1 := hs
      exact hlt.trans hm
  choose i hi using hex
  refine ⟨⟨fun j => i ((Fintype.equivFin (SubV V E m)).symm j),?_⟩⟩
  intro j x hx
  exact hi _ hx

end Psc.H4OpenStars
