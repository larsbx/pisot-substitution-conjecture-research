/- Candidate continuation after #695. Compare two finite partitions of
   the SAME geometric trace, without constructing a new graph quotient.
   The proof concerns cochain representatives, not merely H¹ classes. -/
import H4FiniteStage

set_option autoImplicit false

namespace Psc.H4PartitionNaturality
open Set Psc.H4Cech Psc.H4Cech.Cover

variable {X : Type*} [TopologicalSpace X]

def walkSum {ι : Type*} (c : ι → ι → ℚ) (a : ℕ → ι) (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, c (a k) (a (k+1))

@[simp] theorem walkSum_zero {ι : Type*} (c : ι → ι → ℚ) (a : ℕ → ι) :
    walkSum c a 0 = 0 := by simp [walkSum]

theorem walkSum_succ {ι : Type*} (c : ι → ι → ℚ) (a : ℕ → ι) (m : ℕ) :
    walkSum c a (m+1) = walkSum c a m + c (a m) (a (m+1)) := by
  simp only [walkSum,Finset.sum_range_succ]

/-- The two adjacent intervals have a common interior point of the actual
    trace, hence all four selected stars contain the same image point. -/
def FourOverlap (U : Cover X) (a₀ a₁ b₀ b₁ : Fin U.n) : Prop :=
  ∃ x : X, x ∈ U.sets a₀ ∧ x ∈ U.sets a₁ ∧
    x ∈ U.sets b₀ ∧ x ∈ U.sets b₁

theorem four_difference (U : Cover X) (c : U.Z1) (a₀ a₁ b₀ b₁ : Fin U.n)
    (h : FourOverlap U a₀ a₁ b₀ b₁) :
    c.val a₀ a₁ - c.val b₀ b₁ = c.val b₁ a₁ - c.val b₀ a₀ := by
  obtain ⟨x,ha₀,ha₁,hb₀,hb₁⟩ := h
  linarith [triple c b₀ a₀ a₁ x hb₀ ha₀ ha₁,
    triple c b₀ b₁ a₁ x hb₀ hb₁ ha₁]

/-- Prefix invariant for overlapping partition intervals. The induction
    goes to the predecessor of the later starting interval (both when
    starts coincide). Repeated labels and zero-weight pauses are allowed;
    only geometric times must strictly increase. -/
theorem overlap_prefix (U : Cover X) (c : U.Z1)
    (a b : ℕ → Fin U.n) (t u : ℕ → ℝ) (m n : ℕ)
    (ht : ∀ i j : ℕ, i < j → j ≤ m → t i < t j)
    (hu : ∀ i j : ℕ, i < j → j ≤ n → u i < u j)
    (hstart : t 0 = u 0) (hfirst : a 0 = b 0)
    (hc : ∀ i j : ℕ, i < m → j < n →
      t i < u (j+1) → u j < t (i+1) →
      FourOverlap U (a i) (a (i+1)) (b j) (b (j+1)))
    (i j : ℕ) (hi : i < m) (hj : j < n)
    (hij : t i < u (j+1)) (hji : u j < t (i+1)) :
    walkSum c.val a i - walkSum c.val b j = c.val (b j) (a i) := by
  have haux : ∀ k : ℕ, ∀ i j : ℕ, i+j=k → i<m → j<n →
      t i < u (j+1) → u j < t (i+1) →
      walkSum c.val a i - walkSum c.val b j = c.val (b j) (a i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j hk hi hj hij hji
      have ht₀ : t 0 ≤ t i := by
        by_cases h : i=0
        · simp [h]
        · exact (ht 0 i (by omega) (by omega)).le
      have hu₀ : u 0 ≤ u j := by
        by_cases h : j=0
        · simp [h]
        · exact (hu 0 j (by omega) (by omega)).le
      rcases lt_trichotomy (t i) (u j) with hlt|heq|hgt
      · have hjp : 0 < j := by
          by_contra! h
          have hz : j=0 := by omega
          subst j
          linarith
        have hjpred : j-1+1=j := by omega
        have hp : u (j-1) < u j := hu _ _ (by omega) (by omega)
        have hleft : t i < u (j-1+1) := by simpa only [hjpred] using hlt
        have hright : u (j-1) < t (i+1) := hp.trans hji
        have ih' := ih (i+(j-1)) (by omega) i (j-1) rfl hi (by omega) hleft hright
        obtain ⟨x,ha,_,hb,hb'⟩ := hc i (j-1) hi (by omega) hleft hright
        rw [hjpred] at hb'
        have hs := walkSum_succ c.val b (j-1)
        rw [hjpred] at hs
        linarith [triple c (b (j-1)) (b j) (a i) x hb hb' ha]
      · by_cases hiz : i=0
        · have hjz : j=0 := by
            by_contra! hjz
            have h := hu 0 j (by omega) (by omega)
            rw [hiz] at heq
            linarith
          subst i; subst j
          simp [hfirst,Psc.H4NerveGraph.diagonal U c]
        · have hjz : j≠0 := by
            intro hjz
            have h := ht 0 i (by omega) (by omega)
            rw [hjz] at heq
            linarith
          have hipred : i-1+1=i := by omega
          have hjpred : j-1+1=j := by omega
          have hp : t (i-1) < t i := ht _ _ (by omega) (by omega)
          have hq : u (j-1) < u j := hu _ _ (by omega) (by omega)
          have hleft : t (i-1) < u (j-1+1) := by rw [hjpred,← heq]; exact hp
          have hright : u (j-1) < t (i-1+1) := by rw [hipred,heq]; exact hq
          have ih' := ih ((i-1)+(j-1)) (by omega) (i-1) (j-1) rfl
            (by omega) (by omega) hleft hright
          have hd := four_difference U c _ _ _ _
            (hc (i-1) (j-1) (by omega) (by omega) hleft hright)
          rw [hipred,hjpred] at hd
          have ha := walkSum_succ c.val a (i-1)
          have hb := walkSum_succ c.val b (j-1)
          rw [hipred] at ha
          rw [hjpred] at hb
          linarith
      · have hip : 0 < i := by
          by_contra! h
          have hz : i=0 := by omega
          subst i
          linarith
        have hipred : i-1+1=i := by omega
        have hp : t (i-1) < t i := ht _ _ (by omega) (by omega)
        have hleft : t (i-1) < u (j+1) := hp.trans hij
        have hright : u j < t (i-1+1) := by simpa only [hipred] using hgt
        have ih' := ih ((i-1)+j) (by omega) (i-1) j rfl (by omega) hj hleft hright
        obtain ⟨x,ha,ha',hb,_⟩ := hc (i-1) j (by omega) hj hleft hright
        rw [hipred] at ha'
        have hs := walkSum_succ c.val a (i-1)
        rw [hipred] at hs
        linarith [triple c (b j) (a (i-1)) (a i) x hb ha ha']
  exact haux (i+j) i j rfl hi hj hij hji

/-- Compare two actual interval partitions directly; no common subdivision
    cover, uniform divisibility assumption or dimension argument is needed. -/
theorem partition_walk_sum_eq (U : Cover X) (c : U.Z1)
    (a b : ℕ → Fin U.n) (t u : ℕ → ℝ) (m n : ℕ)
    (hm : 0<m) (hn : 0<n)
    (ht : ∀ i j : ℕ, i < j → j ≤ m → t i < t j)
    (hu : ∀ i j : ℕ, i < j → j ≤ n → u i < u j)
    (hstart : t 0 = u 0) (hend : t m = u n)
    (hfirst : a 0 = b 0) (hlast : a m = b n)
    (hc : ∀ i j : ℕ, i < m → j < n →
      t i < u (j+1) → u j < t (i+1) →
      FourOverlap U (a i) (a (i+1)) (b j) (b (j+1))) :
    walkSum c.val a m = walkSum c.val b n := by
  have hmp : m-1+1=m := by omega
  have hnp : n-1+1=n := by omega
  have hlt : t (m-1) < u (n-1+1) := by
    rw [hnp,← hend]; exact ht _ _ (by omega) le_rfl
  have hgt : u (n-1) < t (m-1+1) := by
    rw [hmp,hend]; exact hu _ _ (by omega) le_rfl
  have hp := overlap_prefix U c a b t u m n ht hu hstart hfirst hc
    (m-1) (n-1) (by omega) (by omega) hlt hgt
  have hd := four_difference U c _ _ _ _
    (hc (m-1) (n-1) (by omega) (by omega) hlt hgt)
  rw [hmp,hnp,← hlast,Psc.H4NerveGraph.diagonal U c] at hd
  have ha := walkSum_succ c.val a (m-1)
  have hb := walkSum_succ c.val b (n-1)
  rw [hmp] at ha
  rw [hnp,← hlast] at hb
  linarith

/-- Open-interval membership on one actual trace supplies the four-way
    overlap. The witness is an interior point, never a boundary contact. -/
theorem fourOverlap_of_trace (U : Cover X) (g : ℝ → X)
    (a b : ℕ → Fin U.n) (t u : ℕ → ℝ) (m n : ℕ)
    (ht : ∀ i j : ℕ, i < j → j ≤ m → t i < t j)
    (hu : ∀ i j : ℕ, i < j → j ≤ n → u i < u j)
    (ha : ∀ i < m, ∀ x : ℝ, t i < x → x < t (i+1) →
      g x ∈ U.sets (a i) ∧ g x ∈ U.sets (a (i+1)))
    (hb : ∀ j < n, ∀ x : ℝ, u j < x → x < u (j+1) →
      g x ∈ U.sets (b j) ∧ g x ∈ U.sets (b (j+1)))
    (i j : ℕ) (hi : i<m) (hj : j<n)
    (hij : t i < u (j+1)) (hji : u j < t (i+1)) :
    FourOverlap U (a i) (a (i+1)) (b j) (b (j+1)) := by
  have h₁ := ht i (i+1) (by omega) (by omega)
  have h₂ := hu j (j+1) (by omega) (by omega)
  have hx : max (t i) (u j) < min (t (i+1)) (u (j+1)) :=
    lt_min (max_lt h₁ hji) (max_lt hij h₂)
  let x := (max (t i) (u j) + min (t (i+1)) (u (j+1))) / 2
  have hl : max (t i) (u j) < x := by dsimp [x]; linarith
  have hr : x < min (t (i+1)) (u (j+1)) := by dsimp [x]; linarith
  obtain ⟨ha₀,ha₁⟩ := ha i hi x ((le_max_left _ _).trans_lt hl) (hr.trans_le (min_le_left _ _))
  obtain ⟨hb₀,hb₁⟩ := hb j hj x ((le_max_right _ _).trans_lt hl) (hr.trans_le (min_le_right _ _))
  exact ⟨g x,ha₀,ha₁,hb₀,hb₁⟩

theorem trace_partition_sums (U : Cover X) (c : U.Z1) (g : ℝ → X)
    (a b : ℕ → Fin U.n) (t u : ℕ → ℝ) (m n : ℕ)
    (hm : 0<m) (hn : 0<n)
    (ht : ∀ i j : ℕ, i < j → j ≤ m → t i < t j)
    (hu : ∀ i j : ℕ, i < j → j ≤ n → u i < u j)
    (hstart : t 0 = u 0) (hend : t m = u n)
    (hfirst : a 0 = b 0) (hlast : a m = b n)
    (ha : ∀ i < m, ∀ x : ℝ, t i < x → x < t (i+1) →
      g x ∈ U.sets (a i) ∧ g x ∈ U.sets (a (i+1)))
    (hb : ∀ j < n, ∀ x : ℝ, u j < x → x < u (j+1) →
      g x ∈ U.sets (b j) ∧ g x ∈ U.sets (b (j+1))) :
    walkSum c.val a m = walkSum c.val b n :=
  partition_walk_sum_eq U c a b t u m n hm hn ht hu hstart hend hfirst hlast
    (fourOverlap_of_trace U g a b t u m n ht hu ha hb)


section Uniform
open Psc.H4OpenStars Psc.H4Subdivision
open Psc.H4CellularGeometry (clamp clamp_mem)

variable {V E K Y : Type*} [Fintype V] [Fintype E]
variable [TopologicalSpace K] [TopologicalSpace Y]
variable (src tgt : E → V) (P : Presentation (K := K) src tgt)

/-- At a geometric original vertex exactly one star can contain the
    point. These endpoint lemmas apply to every target mesh. -/
theorem source_vertex_star_unique (n : ℕ) (e : E)
    (i j : Fin (starCover src tgt P n).n)
    (hi : P.q ⟨e,zeroI⟩ ∈ (starCover src tgt P n).sets i)
    (hj : P.q ⟨e,zeroI⟩ ∈ (starCover src tgt P n).sets j) : i=j := by
  let idx : SubV V E n ≃ Fin (starCover src tgt P n).n := Fintype.equivFin _
  change P.q ⟨e,zeroI⟩ ∈ star src tgt P n (idx.symm i) at hi
  change P.q ⟨e,zeroI⟩ ∈ star src tgt P n (idx.symm j) at hj
  have h₁ := (near_zero src tgt n e _).mp ((mem_star src tgt P n _ _).mp hi)
  have h₂ := (near_zero src tgt n e _).mp ((mem_star src tgt P n _ _).mp hj)
  exact idx.symm.injective (h₁.trans h₂.symm)

theorem target_vertex_star_unique (n : ℕ) (e : E)
    (i j : Fin (starCover src tgt P n).n)
    (hi : P.q ⟨e,oneI⟩ ∈ (starCover src tgt P n).sets i)
    (hj : P.q ⟨e,oneI⟩ ∈ (starCover src tgt P n).sets j) : i=j := by
  let idx : SubV V E n ≃ Fin (starCover src tgt P n).n := Fintype.equivFin _
  change P.q ⟨e,oneI⟩ ∈ star src tgt P n (idx.symm i) at hi
  change P.q ⟨e,oneI⟩ ∈ star src tgt P n (idx.symm j) at hj
  have h₁ := (near_one src tgt n e _).mp ((mem_star src tgt P n _ _).mp hi)
  have h₂ := (near_one src tgt n e _).mp ((mem_star src tgt P n _ _).mp hj)
  exact idx.symm.injective (h₁.trans h₂.symm)

noncomputable def meshTime (n k : ℕ) : ℝ := (k:ℝ)/((n+1:ℕ):ℝ)

theorem meshTime_lt (n i j : ℕ) (h : i<j) : meshTime n i < meshTime n j := by
  unfold meshTime
  apply (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<((n+1:ℕ):ℝ))).mpr
  exact_mod_cast h

/-- Extend the actual edge trace to total real parameters by clipping;
    all comparisons below use only [0,1], so the extension is immaterial. -/
noncomputable def edgeTrace (f : K → Y) (e : E) (x : ℝ) : Y :=
  f (P.q ⟨e,⟨clamp x,clamp_mem x⟩⟩)

variable (U : Cover Y) (f : K → Y) (n : ℕ)
variable (r : Over U (starCover src tgt P n) f)

noncomputable def uniformWalk (e : E) (k : ℕ) : Fin U.n :=
  r.index (Fintype.equivFin _ (vertexAt src tgt n e k))

/-- An open source subinterval lies in both endpoint stars. Therefore its
    image under the actual map belongs to both assigned target stars. -/
theorem uniform_trace_inside (e : E) (k : ℕ) (hk : k<n+1)
    (x : ℝ) (hl : meshTime n k < x) (hr : x < meshTime n (k+1)) :
    edgeTrace src tgt P f e x ∈ U.sets (uniformWalk src tgt P U f n r e k) ∧
    edgeTrace src tgt P f e x ∈ U.sets (uniformWalk src tgt P U f n r e (k+1)) := by
  have hd : 0 < (((n+1):ℕ):ℝ) := by positivity
  have hlo : (k:ℝ) < x*((n+1:ℕ):ℝ) := (div_lt_iff₀ hd).mp hl
  have hhi : x*((n+1:ℕ):ℝ) < ((k+1:ℕ):ℝ) := (lt_div_iff₀ hd).mp hr
  have hk' : ((k+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show k+1≤n+1 by omega)
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg k) hd.le).trans hl.le
  have hx1 : x ≤ 1 := by
    have hh : x*((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := hhi.le.trans hk'
    have hx : x ≤ (((n+1):ℕ):ℝ)/((n+1:ℕ):ℝ) := (le_div_iff₀ hd).mpr hh
    rw [div_self (ne_of_gt hd)] at hx
    exact hx
  have hclamp : clamp x=x := by simp [clamp,min_eq_right hx1,max_eq_right hx0]
  let cell : Cells E := ⟨e,⟨clamp x,clamp_mem x⟩⟩
  let idx : SubV V E n ≃ Fin (starCover src tgt P n).n := Fintype.equivFin _
  have hmem (j : ℕ) (hj : j≤n+1) (hclose : |((n+1:ℕ):ℝ)*x-(j:ℝ)|<1) :
      P.q cell ∈ (starCover src tgt P n).sets (idx (vertexAt src tgt n e j)) := by
    change P.q cell ∈ star src tgt P n (idx.symm (idx (vertexAt src tgt n e j)))
    rw [idx.symm_apply_apply]
    apply (mem_star src tgt P n cell _).mpr
    exact ⟨j,hj,rfl,by simpa [cell,hclamp] using hclose⟩
  have hnear₀ : |((n+1:ℕ):ℝ)*x-(k:ℝ)|<1 := by
    rw [abs_lt]
    simp only [Nat.cast_add,Nat.cast_one] at hlo hhi ⊢
    constructor <;> nlinarith [hlo,hhi]
  have hnear₁ : |((n+1:ℕ):ℝ)*x-((k+1:ℕ):ℝ)|<1 := by
    rw [abs_lt]
    simp only [Nat.cast_add,Nat.cast_one] at hlo hhi ⊢
    constructor <;> nlinarith [hlo,hhi]
  exact ⟨r.maps _ _ (hmem k (by omega) hnear₀),
    r.maps _ _ (hmem (k+1) (by omega) hnear₁)⟩

theorem uniform_walk_sum (c : U.Z1) (e : E) :
    walkSum c.val (uniformWalk src tgt P U f n r e) (n+1) =
      ∑ j : Fin (n+1), c.val (r.index (starSrc src tgt P n (e,j)))
        (r.index (starTgt src tgt P n (e,j))) := by
  rw [walkSum, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- A target path-aligned partition now needs only to prove genuine
    interval membership and its endpoint labels. The uniform assignment
    may be any geometric refinement, not the particular chosen one. -/
theorem uniform_to_aligned (c : U.Z1) (e : E)
    (b : ℕ → Fin U.n) (u : ℕ → ℝ) (m : ℕ) (hm : 0<m)
    (hu : ∀ i j : ℕ, i<j → j≤m → u i<u j)
    (hu₀ : u 0=0) (hu₁ : u m=1)
    (hfirst : uniformWalk src tgt P U f n r e 0=b 0)
    (hlast : uniformWalk src tgt P U f n r e (n+1)=b m)
    (hb : ∀ j < m, ∀ x : ℝ, u j < x → x < u (j+1) →
      edgeTrace src tgt P f e x ∈ U.sets (b j) ∧
      edgeTrace src tgt P f e x ∈ U.sets (b (j+1))) :
    (∑ j : Fin (n+1), c.val (r.index (starSrc src tgt P n (e,j)))
      (r.index (starTgt src tgt P n (e,j)))) = walkSum c.val b m := by
  rw [← uniform_walk_sum src tgt P U f n r c e]
  apply trace_partition_sums U c (edgeTrace src tgt P f e)
    (uniformWalk src tgt P U f n r e) b (meshTime n) u (n+1) m
    (by omega) hm (fun i j hij _ => meshTime_lt n i j hij) hu
  · simp [meshTime,hu₀]
  · rw [meshTime,hu₁,div_self]
    positivity
  · exact hfirst
  · exact hlast
  · exact uniform_trace_inside src tgt P U f n r e
  · exact hb

end Uniform

end Psc.H4PartitionNaturality
