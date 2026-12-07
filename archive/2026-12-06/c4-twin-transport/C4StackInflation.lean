import C4LiteralStackPaths

namespace Psc.C4StackInflation
open Function Set Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4StackCells Psc.C4LiteralStackPaths
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

abbrev Label := Set (Fin 3 × ℝ)

/-- The descendant label at relative position z uses only the parent
stack label and the literal placed substitution words. -/
def childLabel (S : LengthSubst (Fin 3)) (L : Label) (z : ℝ) : Label :=
  {r | ∃ p ∈ L, ∃ q ∈ S.place (S.σ p.1) (S.β*p.2),
    z ∈ S.supp q ∧ r=(q.1,q.2-z)}

theorem stackCut_of_label_zero {A : LocalHull S} {x : ℝ}
    (h : ∃ c, (c,0)∈StackLabel P hR A x) : StackCut P hR A x := by
  obtain ⟨c,B,hB,he⟩ := h
  have hc := congrArg Prod.fst he
  have hx := congrArg Prod.snd he
  change c=(tileAt B.toHull x).1 at hc
  change 0=(tileAt B.toHull x).2-x at hx
  refine ⟨B,hB,c,?_⟩
  have he' : (c,x)=tileAt B.toHull x := Prod.ext hc (by linarith)
  rw [he']
  exact (tileAt_spec B.toHull x).1

theorem member_inflate {A B : LocalHull S} (h : B∈StackMembers P hR A) :
    PeriodicPartnerLocalTopology.inflate S B ∈ StackMembers P hR (PeriodicPartnerLocalTopology.inflate S A) :=
  (stack_inflate_iff P hR A B).mpr h

theorem member_preimage {A C : LocalHull S}
    (h : C∈StackMembers P hR (PeriodicPartnerLocalTopology.inflate S A)) :
    ∃ B ∈ StackMembers P hR A, PeriodicPartnerLocalTopology.inflate S B=C := by
  obtain ⟨B,he⟩ := hR.2 C.toHull
  have he' : PeriodicPartnerLocalTopology.inflate S ⟨B⟩=C := LocalHull.ext he
  refine ⟨⟨B⟩,(stack_inflate_iff P hR A ⟨B⟩).mp ?_,he'⟩
  rw [he']
  exact h

theorem inflateCut {A : LocalHull S} {x : ℝ} (hx : StackCut P hR A x) :
    StackCut P hR (PeriodicPartnerLocalTopology.inflate S A) (S.β*x) := by
  obtain ⟨B,hB,a,ha⟩ := hx
  obtain ⟨c,w,hw⟩ := List.exists_cons_of_ne_nil (S.ne_nil a)
  refine ⟨PeriodicPartnerLocalTopology.inflate S B,member_inflate P hR hB,c,?_⟩
  change (c,S.β*x) ∈ S.inflate B.toHull.1
  exact ⟨(a,x),ha,by rw [hw]; simp [LengthSubst.place]⟩

/-- The actual descendant stack label within an inflated parent cell is
determined by the literal parent label alone. The computation includes
every stack-member tile and uses no representative selection. -/
theorem inflated_cell_label (hβ : 1 < S.β) {A : LocalHull S} {a b : ℝ}
    {L : Label} (h : StackStep P hR A a b L)
    {z : ℝ} (hz : 0≤z) (hz' : z<S.β*(b-a)) :
    StackLabel P hR (PeriodicPartnerLocalTopology.inflate S A) (S.β*a+z) =
      childLabel S L z := by
  have hlen := (step_length P hR hβ h).2
  have hlocal (B : LocalHull S) (hB : B∈StackMembers P hR A) :
      ∃ q ∈ S.place (S.σ (tileAt B.toHull a).1) (S.β*((tileAt B.toHull a).2-a)),
        z ∈ S.supp q ∧
        tileAt (inflateH B.toHull) (S.β*a+z)=(q.1,q.2+S.β*a) := by
    let p := tileAt B.toHull a
    have hp := tileAt_spec B.toHull a
    have hl : b-a≤p.2-a+S.ℓ p.1 := hlen _ (by rw [h.2.2.2.2]; exact ⟨B,hB,rfl⟩)
    have hzL : S.β*(p.2-a)≤z := (mul_nonpos_of_nonneg_of_nonpos S.β_pos.le (by linarith [hp.2.1])).trans hz
    have hzU : z<S.β*(p.2-a)+((S.σ p.1).map S.ℓ).sum := by
      rw [S.eigen,← mul_add]
      exact hz'.trans_le (mul_le_mul_of_nonneg_left hl S.β_pos.le)
    obtain ⟨q,hq,hqz⟩ := S.place_cover (show z∈Ico _ _ from ⟨hzL,hzU⟩)
    refine ⟨q,hq,hqz,?_⟩
    apply tileAt_eq
    · change (q.1,q.2+S.β*a) ∈ S.inflate B.toHull.1
      refine ⟨p,hp.1,?_⟩
      change (q.1,q.2+S.β*a)∈S.place (S.σ p.1) (S.β*p.2)
      rw [show S.β*p.2=S.β*(p.2-a)+S.β*a by ring,S.place_add]
      exact List.mem_map.mpr ⟨q,hq,rfl⟩
    · change q.2+S.β*a ≤ S.β*a+z ∧ S.β*a+z < q.2+S.β*a+S.ℓ q.1
      exact ⟨by linarith [hqz.1],by linarith [hqz.2]⟩
  ext r
  constructor
  · rintro ⟨C,hC,hr⟩
    obtain ⟨B,hB,he⟩ := member_preimage P hR hC
    obtain ⟨q,hq,hqz,hq'⟩ := hlocal B hB
    refine ⟨((tileAt B.toHull a).1,(tileAt B.toHull a).2-a),
      (by rw [h.2.2.2.2]; exact ⟨B,hB,rfl⟩),q,hq,hqz,?_⟩
    rw [← he] at hr
    change r=((tileAt (inflateH B.toHull) (S.β*a+z)).1,
      (tileAt (inflateH B.toHull) (S.β*a+z)).2-(S.β*a+z)) at hr
    rw [hq'] at hr
    convert hr using 2
    ring
  · rintro ⟨p,hp,q,hq,hqz,hr⟩
    rw [h.2.2.2.2] at hp
    obtain ⟨B,hB,hp⟩ := hp
    subst p
    obtain ⟨q',hq',hq'z,he⟩ := hlocal B hB
    have hsame := S.place_unique hq hq' hqz hq'z
    subst q'
    refine ⟨PeriodicPartnerLocalTopology.inflate S B,member_inflate P hR hB,?_⟩
    change r=((tileAt (inflateH B.toHull) (S.β*a+z)).1,
      (tileAt (inflateH B.toHull) (S.β*a+z)).2-(S.β*a+z))
    rw [he]
    convert hr using 2
    ring

theorem inflated_cell_cut (hβ : 1 < S.β) {A : LocalHull S} {a b : ℝ}
    {L : Label} (h : StackStep P hR A a b L)
    {z : ℝ} (hz : 0≤z) (hz' : z<S.β*(b-a)) :
    StackCut P hR (PeriodicPartnerLocalTopology.inflate S A) (S.β*a+z) ↔
      ∃ c, (c,0)∈childLabel S L z := by
  rw [← inflated_cell_label P hR hβ h hz hz']
  exact ⟨zero_start_in_label P hR,stackCut_of_label_zero P hR⟩

theorem path_shift_match {A B : LocalHull S} {a b t : ℝ} {w : List Label}
    (hp : StackPath P hR A a b w)
    (hcut : ∀ x∈Icc a b, StackCut P hR A x ↔ StackCut P hR B (x+t))
    (hlab : ∀ x∈Ico a b, StackLabel P hR A x = StackLabel P hR B (x+t)) :
    StackPath P hR B (a+t) (b+t) w := by
  induction hp with
  | nil a => exact .nil _
  | @cons a c b L w hs hp ih =>
    have hc := path_order P hR hp
    have hstep : StackStep P hR B (a+t) (c+t) L := by
      refine ⟨(hcut a ⟨le_rfl,hs.2.2.1.le.trans hc⟩).mp hs.1,
        (hcut c ⟨hs.2.2.1.le,hc⟩).mp hs.2.1,by linarith [hs.2.2.1],?_,?_⟩
      · intro z hz hz' hzc
        have hza : a<z-t := by linarith
        have hzb : z-t<c := by linarith
        apply hs.2.2.2.1 (z-t) hza hzb
        apply (hcut (z-t) ⟨hza.le,hzb.le.trans hc⟩).mpr
        simpa using hzc
      · rw [← hlab a ⟨le_rfl,hs.2.2.1.trans_le hc⟩]
        exact hs.2.2.2.2
    exact .cons hstep (ih
      (fun x hx => hcut x ⟨hs.2.2.1.le.trans hx.1,hx.2⟩)
      (fun x hx => hlab x ⟨hs.2.2.1.le.trans hx.1,hx.2⟩))

theorem same_label_length (hβ : 1<S.β) {A B : LocalHull S}
    {a b c d : ℝ} {L : Label}
    (h : StackStep P hR A a b L) (h' : StackStep P hR B c d L) :
    b-a=d-c := by
  obtain ⟨⟨p,hp,he⟩,hm⟩ := step_length P hR hβ h
  obtain ⟨⟨q,hq,he'⟩,hm'⟩ := step_length P hR hβ h'
  exact le_antisymm (he' ▸ hm q hq) (he ▸ hm' p hp)

/-- The literal inflation word of a stack cell is independent of the
actual occurrence. This is a source-level determinism theorem, not a
claim that an arbitrary finite graph presentation has the right spectrum. -/
theorem inflated_path_deterministic (hβ : 1<S.β) {A B : LocalHull S}
    {a b c d : ℝ} {L : Label}
    (h : StackStep P hR A a b L) (h' : StackStep P hR B c d L)
    {u v : List Label}
    (hu : StackPath P hR (PeriodicPartnerLocalTopology.inflate S A) (S.β*a) (S.β*b) u)
    (hv : StackPath P hR (PeriodicPartnerLocalTopology.inflate S B) (S.β*c) (S.β*d) v) :
    u=v := by
  have hlen := same_label_length P hR hβ h h'
  let t := S.β*c-S.β*a
  have ht1 : S.β*a+t=S.β*c := by dsimp [t]; ring
  have ht2 : S.β*b+t=S.β*d := by dsimp [t]; nlinarith
  have hco (x : ℝ) (hx : x∈Ico (S.β*a) (S.β*b)) :
      StackLabel P hR (PeriodicPartnerLocalTopology.inflate S A) x =
        StackLabel P hR (PeriodicPartnerLocalTopology.inflate S B) (x+t) := by
    let z := x-S.β*a
    have hz : 0≤z := by dsimp [z]; linarith [hx.1]
    have hz' : z<S.β*(b-a) := by dsimp [z]; linarith [hx.2]
    have hzz : z<S.β*(d-c) := by rwa [← hlen]
    have hxa : S.β*a+z=x := by dsimp [z]; ring
    have hxb : S.β*c+z=x+t := by dsimp [z,t]; ring
    calc
      _ = childLabel S L z := by rw [← hxa]; exact inflated_cell_label P hR hβ h hz hz'
      _ = _ := by rw [← hxb]; exact (inflated_cell_label P hR hβ h' hz hzz).symm
  have hcut (x : ℝ) (hx : x∈Icc (S.β*a) (S.β*b)) :
      StackCut P hR (PeriodicPartnerLocalTopology.inflate S A) x ↔
        StackCut P hR (PeriodicPartnerLocalTopology.inflate S B) (x+t) := by
    rcases hx.2.lt_or_eq with hlt | he
    · have hl := hco x ⟨hx.1,hlt⟩
      exact ⟨fun hx => stackCut_of_label_zero P hR (by rw [← hl]; exact zero_start_in_label P hR hx),
        fun hx => stackCut_of_label_zero P hR (by rw [hl]; exact zero_start_in_label P hR hx)⟩
    · rw [he,ht2]
      exact ⟨fun _ => inflateCut P hR h'.2.1,fun _ => inflateCut P hR h.2.1⟩
  have hp := path_shift_match P hR (t:=t) hu hcut hco
  rw [ht1,ht2] at hp
  exact path_unique P hR hp hv

end Psc.C4StackInflation
