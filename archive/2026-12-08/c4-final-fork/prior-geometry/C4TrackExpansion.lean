/- Literal word expansion on the actual half-open legal hull.
   No compactness, recognizability, spectral, or RP assumption is hidden here. -/
import PscVerif.PeriodicPartnerHull

set_option autoImplicit false
namespace Psc.C4TrackExpansion
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst

variable {A C : Type*} (S : LengthSubst A) (D : LengthSubst C)

/-- General scale-aware placement composition. Ordinary word expansion uses
scale one, raw inflation uses the raw dilation. -/
theorem place_append (u v : List A) (x : ℝ) :
    S.place (u ++ v) x = S.place u x ++ S.place v (x + (u.map S.ℓ).sum) := by
  induction u generalizing x with
  | nil => simp [LengthSubst.place]
  | cons a u ih =>
    simp only [List.cons_append, LengthSubst.place, ih, List.map_cons, List.sum_cons, add_assoc]

theorem place_flatMap (f : C → List A) (k : ℝ)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = k * D.ℓ c)
    (w : List C) (x : ℝ) (q : A × ℝ) :
    q ∈ S.place (w.flatMap f) (k*x) ↔
      ∃ p ∈ D.place w x, q ∈ S.place (f p.1) (k*p.2) := by
  induction w generalizing x with
  | nil => simp [LengthSubst.place]
  | cons a w ih =>
    rw [List.flatMap_cons, place_append, List.mem_append, hwidth, ← mul_add, ih]
    simp [LengthSubst.place]

/-- Labelled word expansion with actual origins preserved. -/
def expand (f : C → List A) (T : Set (C × ℝ)) : Set (A × ℝ) :=
  {q | ∃ p ∈ T, q ∈ S.place (f p.1) p.2}

theorem expand_mono (f : C → List A) {T U : Set (C × ℝ)} (h : T ⊆ U) :
    expand S f T ⊆ expand S f U :=
  fun _ ⟨p,hp,hq⟩ => ⟨p,h hp,hq⟩

theorem expand_single (f : C → List A) (p : C × ℝ) :
    expand S f {p} = {q | q ∈ S.place (f p.1) p.2} := by
  ext q
  simp [expand]

theorem expand_translate (f : C → List A) (t : ℝ) (T : Set (C × ℝ)) :
    expand S f (shift t T) = shift t (expand S f T) := by
  ext q
  constructor
  · rintro ⟨p,hp,hq⟩
    refine ⟨(p.1,p.2+t), hp, ?_⟩
    rw [S.place_add,List.mem_map]
    exact ⟨q,hq,rfl⟩
  · rintro ⟨p,hp,hq⟩
    refine ⟨(p.1,p.2-t), by simpa [shift] using hp, ?_⟩
    have hx : p.2 = (p.2-t)+t := by ring
    -- Use the shifted placement only at the original origin.
    have hq' : (q.1,q.2+t) ∈ S.place (f p.1) ((p.2-t)+t) := by
      rw [← hx]
      exact hq
    rw [S.place_add,List.mem_map] at hq'
    obtain ⟨r,hr,he⟩ := hq'
    have hrq : r = q := Prod.ext (Prod.mk.inj he).1 (by linarith [(Prod.mk.inj he).2])
    simpa [hrq] using hr

/-- Support inclusion comes from length preservation, not a sample or a mesh. -/
theorem sub_support (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    {p : C × ℝ} {q : A × ℝ} (hq : q ∈ S.place (f p.1) p.2) :
    S.supp q ⊆ D.supp p := by
  simpa only [LengthSubst.supp,hwidth] using S.supp_subset_of_mem_place hq

theorem expand_isTiling (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    {T : Set (C × ℝ)} (hT : D.IsTiling T) :
    S.IsTiling (expand S f T) := by
  intro z
  obtain ⟨p,⟨hp,hzp⟩,hu⟩ := hT z
  have hz' : z ∈ Ico p.2 (p.2 + ((f p.1).map S.ℓ).sum) := by
    rw [hwidth]
    exact hzp
  obtain ⟨q,hq,hzq⟩ := S.place_cover hz'
  refine ⟨q,⟨⟨p,hp,hq⟩,hzq⟩,?_⟩
  rintro q' ⟨⟨p',hp',hq'⟩,hzq'⟩
  have he : p' = p := hu p' ⟨hp',sub_support S D f hwidth hq' hzq'⟩
  subst p'
  exact S.place_unique hq' hq hzq' hzq

/-- Exact commutation of inflation and track expansion for every set of tiles.
No injectivity or legality is needed for this identity. -/
theorem expand_inflate (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hword : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (T : Set (C × ℝ)) :
    expand S f (D.inflate T) = S.inflate (expand S f T) := by
  ext q
  constructor
  · rintro ⟨r,⟨p,hp,hr⟩,hq⟩
    have h₀ := (place_flatMap S D f 1 (fun c => by simp [hwidth c])
      (D.σ p.1) (D.β*p.2) q).mpr ⟨r,hr,by simpa using hq⟩
    have hq' : q ∈ S.place ((D.σ p.1).flatMap f) (D.β*p.2) := by
      simpa using h₀
    rw [hword,hβ] at hq'
    obtain ⟨s,hs,hqs⟩ := (place_flatMap S S S.σ S.β S.eigen (f p.1) p.2 q).mp hq'
    exact ⟨s,⟨p,hp,hs⟩,hqs⟩
  · rintro ⟨r,⟨p,hp,hr⟩,hq⟩
    have hq' : q ∈ S.place ((f p.1).flatMap S.σ) (S.β*p.2) :=
      (place_flatMap S S S.σ S.β S.eigen (f p.1) p.2 q).mpr ⟨r,hr,hq⟩
    rw [← hword,← hβ] at hq'
    have hz : q ∈ S.place ((D.σ p.1).flatMap f) (1*(D.β*p.2)) := by simpa using hq'
    obtain ⟨s,hs,hqs⟩ := (place_flatMap S D f 1
      (fun c => by simp [hwidth c]) (D.σ p.1) (D.β*p.2) q).mp hz
    exact ⟨s,⟨p,hp,hs⟩,by simpa using hqs⟩

theorem expand_iterate (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hword : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (T : Set (C × ℝ)) (n : ℕ) :
    expand S f (D.inflate^[n] T) = S.inflate^[n] (expand S f T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',expand_inflate S D f hwidth hβ hword,ih,iterate_succ_apply']

/-- Each seed word must occur in a genuine raw supertile (at some translated
origin). This explicit premise refuses illegal carrier labels. -/
def SeedLegal (f : C → List A) : Prop :=
  ∀ c, ∃ a n t, shift t (expand S f ({(c,0)} : Set (C × ℝ))) ⊆ S.supertile a n

theorem expand_supertile_legal (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hword : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (hseed : SeedLegal S f) (c : C) (n : ℕ) :
    ∃ a m t, shift t (expand S f (D.supertile c n)) ⊆ S.supertile a m := by
  obtain ⟨a,j,t,ht⟩ := hseed c
  refine ⟨a,n+j,S.β^n*t,?_⟩
  unfold LengthSubst.supertile
  rw [expand_iterate S D f hwidth hβ hword,← S.inflate_iterate_shift]
  simpa only [LengthSubst.supertile,iterate_add_apply] using S.inflate_iterate_mono ht n

/-- Every bounded target patch is found in a single genuine raw supertile.
A target tile meeting the window has a parent meeting the same window. -/
theorem expand_legal (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hword : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (hseed : SeedLegal S f) {T : Set (C × ℝ)} (hT : D.Legal T) :
    S.Legal (expand S f T) := by
  intro R
  obtain ⟨c,n,t,ht⟩ := hT R
  obtain ⟨a,m,s,hs⟩ := expand_supertile_legal S D f hwidth hβ hword hseed c n
  refine ⟨a,m,t-s,?_⟩
  rintro q ⟨p,hp,hq⟩ ⟨z,hz,hzW⟩
  have hp' := ht p hp ⟨z,sub_support S D f hwidth hq hz,hzW⟩
  have hq' : (q.1,q.2+t) ∈ expand S f (D.supertile c n) := by
    refine ⟨(p.1,p.2+t),hp',?_⟩
    rw [S.place_add,List.mem_map]
    exact ⟨q,hq,rfl⟩
  apply hs
  change (q.1,q.2+(t-s)+s) ∈ expand S f (D.supertile c n)
  convert hq' using 2
  ring

/-- An actual map between the repository's legal length-substitution hulls. -/
def track (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hword : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (hseed : SeedLegal S f) (T : D.Hull) : S.Hull :=
  ⟨expand S f T.val,expand_isTiling S D f hwidth T.property.1,
    expand_legal S D f hwidth hβ hword hseed T.property.2⟩

theorem track_semiconj [Nonempty A] [Nonempty C] (f : C → List A)
    (hwidth : ∀ c, ((f c).map S.ℓ).sum = D.ℓ c)
    (hβ : D.β = S.β)
    (hword : ∀ c, (D.σ c).flatMap f = (f c).flatMap S.σ)
    (hseed : SeedLegal S f) :
    Semiconj (track S D f hwidth hβ hword hseed)
      (inflateH (S:=D)) (inflateH (S:=S)) := by
  intro T
  apply Subtype.ext
  exact expand_inflate S D f hwidth hβ hword T.val

end Psc.C4TrackExpansion
