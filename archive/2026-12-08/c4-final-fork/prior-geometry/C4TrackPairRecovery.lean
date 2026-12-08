/- Recovery of actual placed blocks from two legal track expansions.
   This module consumes the local common-cut property, not a global
   injectivity or regional-proximality hypothesis. -/
import C4TrackExpansion

set_option autoImplicit false
namespace Psc.C4TrackPairRecovery
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.C4TrackExpansion

variable {A C : Type*} (S : LengthSubst A) (D : LengthSubst C)

/-- Start vertices of a literal tile set. -/
def Vertex {B : Type*} (T : Set (B × ℝ)) (x : ℝ) : Prop :=
  ∃ b, (b,x) ∈ T

theorem vertex_from_cover {T : Set (C × ℝ)} (hT : D.IsTiling T)
    {p : C × ℝ} (hp : p ∈ T) : Vertex T (p.2 + D.ℓ p.1) := by
  obtain ⟨⟨c,x⟩,⟨hq,hy⟩,_⟩ := hT (p.2 + D.ℓ p.1)
  refine ⟨c,?_⟩
  simp only [LengthSubst.supp,mem_Ico] at hy
  rcases hy.1.lt_or_eq with hlt | heq
  · exfalso
    have hz : max x p.2 < p.2 + D.ℓ p.1 := max_lt hlt (by linarith [D.ℓ_pos p.1])
    have h1 : max x p.2 ∈ D.supp (c,x) := ⟨le_max_left _ _,lt_trans hz hy.2⟩
    have h2 : max x p.2 ∈ D.supp p := ⟨le_max_right _ _,hz⟩
    have hpq := (hT _).unique ⟨hq,h1⟩ ⟨hp,h2⟩
    rw [Prod.ext_iff] at hpq
    obtain ⟨rfl,rfl⟩ := hpq
    linarith [hy.2]
  · rwa [heq] at hq

theorem placed_word_unique {T : Set (A × ℝ)} (hT : S.IsTiling T)
    {u v : List A} {x : ℝ}
    (hu : ∀ q ∈ S.place u x,q ∈ T)
    (hv : ∀ q ∈ S.place v x,q ∈ T)
    (hlen : (u.map S.ℓ).sum = (v.map S.ℓ).sum) : u = v := by
  induction u generalizing v x with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have hs := S.sum_pos (List.cons_ne_nil b v)
      rw [← hlen] at hs
      simp at hs
  | cons a u ih =>
    cases v with
    | nil =>
      have hs := S.sum_pos (List.cons_ne_nil a u)
      rw [hlen] at hs
      simp at hs
    | cons b v =>
      have ha := hu (a,x) (by simp [LengthSubst.place])
      have hb := hv (b,x) (by simp [LengthSubst.place])
      have he : (a,x) = (b,x) := (hT x).unique
        ⟨ha,by simp [LengthSubst.supp,S.ℓ_pos a]⟩
        ⟨hb,by simp [LengthSubst.supp,S.ℓ_pos b]⟩
      obtain rfl : a = b := congrArg Prod.fst he
      congr 1
      exact ih (x := x + S.ℓ a) (fun q hq => hu q (List.mem_cons_of_mem _ hq))
        (fun q hq => hv q (List.mem_cons_of_mem _ hq)) (by simpa using hlen)

/-- Start of a placed word is present whenever its length is positive. -/
theorem vertex_expand_of_vertex (f : C → List A)
    (hf : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    {T : Set (C × ℝ)} {x : ℝ} (hx : Vertex T x) :
    Vertex (expand S f T) x := by
  obtain ⟨c,hc⟩ := hx
  have hn : f c ≠ [] := by
    intro he
    have hh := hf c
    rw [he,List.map_nil,List.sum_nil] at hh
    linarith [D.ℓ_pos c]
  obtain ⟨a,w,hw⟩ := List.exists_cons_of_ne_nil hn
  exact ⟨a,⟨(c,x),hc,by simp [hw,LengthSubst.place]⟩⟩

/-- Local common-start property on a single block. Word labels and exact
positions are retained, not just relative offsets or tile counts. -/
def CommonStart (f g : C → List A) : Prop :=
  ∀ c o z, Vertex {p | p ∈ S.place (f c) o} z →
    Vertex {p | p ∈ S.place (g c) o} z → z = o

/-- The common start vertices of the expanded pair are precisely the actual
carrier vertices. The common-start test is applied only after the two
parents have been identified by half-open coverage. -/
theorem common_vertices (f g : C → List A)
    (hf : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hg : ∀ c, ((g c).map S.ℓ).sum = D.ℓ c)
    (hcut : CommonStart S f g) {T : Set (C × ℝ)} (hT : D.IsTiling T)
    (z : ℝ) :
    Vertex (expand S f T) z ∧ Vertex (expand S g T) z ↔ Vertex T z := by
  constructor
  · rintro ⟨⟨a,p,hp,hpa⟩,⟨b,q,hq,hqb⟩⟩
    have ha : z ∈ S.supp (a,z) := by simp [LengthSubst.supp,S.ℓ_pos a]
    have hb : z ∈ S.supp (b,z) := by simp [LengthSubst.supp,S.ℓ_pos b]
    have he : p = q := (hT z).unique
      ⟨hp,sub_support S D f hf hpa ha⟩ ⟨hq,sub_support S D g hg hqb hb⟩
    subst q
    have hx := hcut p.1 p.2 z ⟨a,hpa⟩ ⟨b,hqb⟩
    exact ⟨p.1,by simpa [hx] using hp⟩
  · intro hz
    exact ⟨vertex_expand_of_vertex S D f hf hz,vertex_expand_of_vertex S D g hg hz⟩

/-- A carrier tile starting at x contains no carrier vertex strictly inside. -/
theorem no_inner_vertex {T : Set (C × ℝ)} (hT : D.IsTiling T)
    {p : C × ℝ} (hp : p ∈ T) {z : ℝ}
    (hleft : p.2 < z) (hright : z < p.2 + D.ℓ p.1) : ¬ Vertex T z := by
  rintro ⟨c,hc⟩
  have he : (c,z) = p := (hT z).unique
    ⟨hc,by simp [LengthSubst.supp,D.ℓ_pos c]⟩ ⟨hp,hleft.le,hright⟩
  have hx := congrArg Prod.snd he
  simp only at hx
  linarith

/-- Equal vertex sets force equal endpoints for tiles with the same start. -/
theorem endpoints_eq_of_vertices {T U : Set (C × ℝ)}
    (hT : D.IsTiling T) (hU : D.IsTiling U)
    (hv : ∀ z, Vertex T z ↔ Vertex U z)
    {p q : C × ℝ} (hp : p ∈ T) (hq : q ∈ U) (hx : p.2 = q.2) :
    p.2 + D.ℓ p.1 = q.2 + D.ℓ q.1 := by
  rcases lt_trichotomy (p.2 + D.ℓ p.1) (q.2 + D.ℓ q.1) with hlt|heq|hgt
  · exact False.elim (no_inner_vertex D hU hq
      (by linarith [D.ℓ_pos p.1]) hlt ((hv _).mp (vertex_from_cover D hT hp)))
  · exact heq
  · exact False.elim (no_inner_vertex D hT hp
      (by linarith [D.ℓ_pos q.1]) hgt ((hv _).mpr (vertex_from_cover D hU hq)))

/-- The two exact track tile sets determine the complete carrier tile set,
provided the block alphabet is literally recovered from its ordered words. -/
theorem pair_set_recovery (f g : C → List A)
    (hf : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hg : ∀ c, ((g c).map S.ℓ).sum = D.ℓ c)
    (hcut : CommonStart S f g) (hlabel : Injective fun c => (f c,g c))
    {T U : Set (C × ℝ)} (hT : D.IsTiling T) (hU : D.IsTiling U)
    (hft : expand S f T = expand S f U)
    (hgt : expand S g T = expand S g U) : T = U := by
  have hv (z : ℝ) : Vertex T z ↔ Vertex U z := by
    rw [← common_vertices S D f g hf hg hcut hT z,
        ← common_vertices S D f g hf hg hcut hU z,hft,hgt]
  have subset_aux {X Y : Set (C × ℝ)} (hX : D.IsTiling X) (hY : D.IsTiling Y)
      (hv' : ∀ z, Vertex X z ↔ Vertex Y z)
      (heF : expand S f X = expand S f Y) (heG : expand S g X = expand S g Y) :
      X ⊆ Y := by
    intro p hp
    obtain ⟨c,hc⟩ := (hv' p.2).mp ⟨p.1,hp⟩
    let q : C × ℝ := (c,p.2)
    have hq : q ∈ Y := hc
    have hx : p.2 = q.2 := rfl
    have hend := endpoints_eq_of_vertices D hX hY hv' hp hq hx
    have hl : D.ℓ p.1 = D.ℓ q.1 := by linarith
    have hF : f p.1 = f q.1 := by
      apply placed_word_unique S (expand_isTiling S D f hf hX) (x := p.2)
      · exact fun r hr => ⟨p,hp,hr⟩
      · intro r hr
        rw [heF]
        exact ⟨q,hq,by simpa only [← hx] using hr⟩
      · rw [hf,hf,hl]
    have hG : g p.1 = g q.1 := by
      apply placed_word_unique S (expand_isTiling S D g hg hX) (x := p.2)
      · exact fun r hr => ⟨p,hp,hr⟩
      · intro r hr
        rw [heG]
        exact ⟨q,hq,by simpa only [← hx] using hr⟩
      · rw [hg,hg,hl]
    have hpeq : p = q := Prod.ext (hlabel (Prod.ext hF hG)) hx
    rwa [hpeq]
  exact le_antisymm (subset_aux hT hU hv hft hgt)
    (subset_aux hU hT (fun z => (hv z).symm) hft.symm hgt.symm)

/-- Local tile disjointness propagates to the whole two-track expansion. -/
theorem no_shared_track_tile (f g : C → List A)
    (hf : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hg : ∀ c, ((g c).map S.ℓ).sum = D.ℓ c)
    (hdisj : ∀ c o r, r ∈ S.place (f c) o → r ∉ S.place (g c) o)
    {T : Set (C × ℝ)} (hT : D.IsTiling T) (r : A × ℝ) :
    r ∈ expand S f T → r ∉ expand S g T := by
  rintro ⟨p,hp,hpr⟩ ⟨q,hq,hqr⟩
  have hz : r.2 ∈ S.supp r := ⟨le_rfl,by linarith [S.ℓ_pos r.1]⟩
  have he : p = q := (hT r.2).unique
    ⟨hp,sub_support S D f hf hpr hz⟩ ⟨hq,sub_support S D g hg hqr hz⟩
  subst q
  exact hdisj p.1 p.2 r hpr hqr

end Psc.C4TrackPairRecovery
