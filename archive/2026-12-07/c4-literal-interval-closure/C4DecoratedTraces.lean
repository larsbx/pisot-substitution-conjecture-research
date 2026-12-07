/- Actual legal child occurrences and literal traces assemble the
raw-to-stack path morphism under actual single-edge bond traces. -/
import C4ActualLegalCollars
import C4LiteralTrace

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4DecoratedTraces
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.C4ActualLegalCollars Psc.C4CollaredSpectrum
open Psc.H4OpenStars Psc.C4OrientedTrace Psc.C4LiteralTrace

variable {α V E K : Type*} (S : LengthSubst α)
variable {s t : E→V} {vp : V→K} {cell : E→I→K}
variable (h0 : ∀ e,cell e zeroI=vp (s e))
variable (h1 : ∀ e,cell e oneI=vp (t e))
variable (hvp : Injective vp)

include h0 h1 hvp in
/-- The ordered decorated physical placements concatenate their whole
tile paths. Each local trace starts at the actual occurrence coordinate. -/
theorem located_trace (g : ℝ→K) (q : Triple α→List E)
    (l r : α) (w : List α) (x : ℝ) (hw : w≠[])
    (ht : ∀ p∈located S l w r x,∃ v w : V,
      Trace s t vp cell g p.2 (p.2+S.ℓ (middle p.1)) v w (q p.1)) :
    ∃ v w' : V,Trace s t vp cell g x (x+(w.map S.ℓ).sum) v w'
      ((decorate l w r).flatMap q) := by
  induction w generalizing l x with
  | nil => exact False.elim (hw rfl)
  | cons a w ih =>
    cases w with
    | nil =>
      obtain ⟨v,z,h⟩ := ht ((l,a,r),x) (by simp [located])
      exact ⟨v,z,by simpa [decorate,middle] using h⟩
    | cons b w =>
      obtain ⟨v,z,hfirst⟩ := ht ((l,a,b),x) (by simp [located])
      have htail : ∀ p∈located S a (b::w) r (x+S.ℓ a),∃ v w : V,
          Trace s t vp cell g p.2 (p.2+S.ℓ (middle p.1)) v w (q p.1) :=
        fun p hp=>ht p (List.mem_cons_of_mem _ hp)
      obtain ⟨z',u,ht'⟩ := ih a (x+S.ℓ a) (List.cons_ne_nil _ _) htail
      change Trace s t vp cell g x (x+S.ℓ a) v z (q (l,a,b)) at hfirst
      have hz : z=z' := hvp
        ((hfirst.ends h0 h1).2.symm.trans (ht'.ends h0 h1).1)
      subst z'
      have he := append hfirst ht'
      refine ⟨v,u,?_⟩
      convert he using 1 <;> simp [decorate,List.flatMap_cons,add_assoc]

/-- Total extension is used only to run a list induction; no
unwitnessed triple receives a geometric path. -/
noncomputable def extend {A : Set (Triple α)} (q : A→List E) (c : Triple α) : List E := by
  classical
  exact if h:c∈A then q ⟨c,h⟩ else []

theorem extend_legal {A : Set (Triple α)} (q : A→List E) (c : A) :
    extend q c.val=q c := by
  classical
  simp [extend,c.property]

theorem extend_restricted (f : Triple α→List (Triple α)) (A : Set (Triple α))
    (hc : ∀ e∈A,∀ d∈f e,d∈A) (q : A→List E) (c : A) :
    (f c.val).flatMap (extend q)=(restrictedWord f A hc c).flatMap q := by
  rw [← restricted_literal f A hc c,List.flatMap_map]
  have he : (fun a : A=>extend q a.val)=q := funext (extend_legal q)
  rw [he]

variable [Nonempty α]
variable (g : LocalHull S→ℝ→K) (q : ↥(LegalTriple S)→List E)
variable (htr : ∀ (c : ↥(LegalTriple S)) (T : LocalHull S) (x : ℝ),
    Occurs S c.val T.toHull.1 x →
      ∃ v w : V, Trace s t vp cell (g T) x (x+S.ℓ (middle c.val)) v w (q c))

include h0 h1 hvp htr in
/-- The left and right collars of every child are the actual physical
ones in the inflated hull. The resulting trace reads exactly the
restricted legal occurrence list, not an abelianized replacement. -/
theorem inflated_collar_trace (c : ↥(LegalTriple S)) (T : LocalHull S) (x : ℝ)
    (hc : Occurs S c.val T.toHull.1 x) :
    ∃ v w : V,Trace s t vp cell (g (PeriodicPartnerLocalTopology.inflate S T))
      (S.β*x) (S.β*(x+S.ℓ (middle c.val))) v w ((legalWord S c).flatMap q) := by
  classical
  let l := (S.σ c.val.1).getLast (S.ne_nil c.val.1)
  let r := (S.σ c.val.2.2).head (S.ne_nil c.val.2.2)
  let w := S.σ (middle c.val)
  let T' := PeriodicPartnerLocalTopology.inflate S T
  have hlocal : ∀ p∈located S l w r (S.β*x),∃ u v : V,
      Trace s t vp cell (g T') p.2 (p.2+S.ℓ (middle p.1)) u v (extend q p.1) := by
    intro p hp
    have ho : Occurs S p.1 T'.toHull.1 p.2 :=
      inflated_located S hc p hp
    let d : ↥(LegalTriple S) := ⟨p.1,⟨T',p.2,ho⟩⟩
    obtain ⟨a,b,hab⟩ := htr d T' p.2 ho
    refine ⟨a,b,?_⟩
    rw [show extend q p.1=q d from extend_legal q d]
    exact hab
  obtain ⟨a,b,ht⟩ := located_trace S h0 h1 hvp (g T') (extend q) l r w
    (S.β*x) (S.ne_nil _) hlocal
  have hlen : S.β*x+(w.map S.ℓ).sum=S.β*(x+S.ℓ (middle c.val)) := by
    dsimp [w]
    rw [S.eigen]
    ring
  have hword : (decorate l w r).flatMap (extend q)=(legalWord S c).flatMap q :=
    extend_restricted (collaredWord S.σ S.ne_nil) (LegalTriple S)
      (fun _ hc _ hd=>legal_closed S hc hd) q c
  rw [hlen,hword] at ht
  exact ⟨a,b,ht⟩


include h0 h1 hvp htr in
/-- A literal read with actual bounding neighbors produces a legal
collar list and the physical stack trace of that same read. The
bounding tiles must be actual occurrences, not arbitrary legal seams. -/
theorem read_trace_of_boundaries (T : LocalHull S) (l r : α)
    (w : List α) (x : ℝ) (hw : w≠[])
    (hl : (l,x-S.ℓ l)∈T.toHull.1)
    (hr : (r,x+(w.map S.ℓ).sum)∈T.toHull.1)
    (hp : ∀ z∈S.place w x,z∈T.toHull.1) :
    ∃ L : List ↥(LegalTriple S),L.flatMap (fun c=>[middle c.val])=w ∧
      ∃ a b : V,Trace s t vp cell (g T) x (x+(w.map S.ℓ).sum) a b (L.flatMap q) := by
  classical
  have hlegal (c : Triple α) (hc : c∈decorate l w r) : c∈LegalTriple S := by
    have hm : c∈(located S l w r x).map Prod.fst := by rw [located_fst];exact hc
    obtain ⟨p',hm,hc'⟩ := List.mem_map.mp hm
    refine ⟨T,p'.2,?_⟩
    rw [← hc']
    exact located_occurs S l r w x hl hr hp p' hm
  let L : List ↥(LegalTriple S) := (decorate l w r).attach.map
    (fun c=>⟨c.val,hlegal c.val c.property⟩)
  have hL : L.map Subtype.val=decorate l w r := by
    simp only [L,List.map_map]
    change (decorate l w r).attach.map Subtype.val=decorate l w r
    exact List.attach_map_subtype_val _
  have hraw : L.flatMap (fun c=>[middle c.val])=w := by
    rw [← List.map_eq_flatMap]
    change (L.map (middle ∘ Subtype.val))=w
    rw [← List.map_map,hL,decorate_middle]
  have hloc : ∀ p'∈located S l w r x,∃ a b : V,
      Trace s t vp cell (g T) p'.2 (p'.2+S.ℓ (middle p'.1)) a b (extend q p'.1) := by
    intro p' hm
    have ho := located_occurs S l r w x hl hr hp p' hm
    let c : ↥(LegalTriple S) := ⟨p'.1,⟨T,p'.2,ho⟩⟩
    obtain ⟨a,b,ht⟩ := htr c T p'.2 ho
    refine ⟨a,b,?_⟩
    rw [show extend q p'.1=q c from extend_legal q c]
    exact ht
  obtain ⟨a,b,ht⟩ := located_trace S h0 h1 hvp (g T) (extend q) l r w x hw hloc
  have he : (decorate l w r).flatMap (extend q)=L.flatMap q := by
    rw [← hL,List.flatMap_map]
    have hfun : (fun c : ↥(LegalTriple S)=>extend q c.val)=q := funext (extend_legal q)
    rw [hfun]
  rw [he] at ht
  exact ⟨L,hraw,a,b,ht⟩

include h0 h1 hvp htr in
/-- **Actual legal collar inflation is a literal path morphism.**
All remaining graph premises are actual geometric bond/flow traces,
and do not mention raw-word rigidity or a chosen occurrence matrix. -/
theorem actual_collared_commutes
    (hinterior : ∀ e (u:I),0<(u:ℝ) → (u:ℝ)<1 → cell e u∉range vp)
    (hmid : Injective (fun e=>cell e ⟨(1/2:ℝ),by norm_num⟩))
    (B : K→K) (vmap : V→V) (f : E→List E) (bond : E→ℝ→K)
    (hv : ∀ v,B (vp v)=vp (vmap v))
    (hb : ∀ e (u:I),bond e (u:ℝ)=B (cell e u))
    (ht : ∀ e,Trace s t vp cell (bond e) 0 1 (vmap (s e)) (vmap (t e)) (f e))
    (hβ : 0<S.β)
    (hflow : ∀ T x,g (PeriodicPartnerLocalTopology.inflate S T) (S.β*x)=B (g T x))
    (c : ↥(LegalTriple S)) :
    (legalWord S c).flatMap q=(q c).flatMap f := by
  obtain ⟨T,x,hc⟩ := c.property
  obtain ⟨v,w,hq⟩ := htr c T x hc
  have hinf := bind_inflation B vmap f bond hv hb ht S.β hβ (hflow T) hq
  obtain ⟨v',w',hchild⟩ := inflated_collar_trace S h0 h1 hvp g q htr c T x hc
  have hV : v'=vmap v := hvp
    ((hchild.ends h0 h1).1.symm.trans (hinf.ends h0 h1).1)
  have hW : w'=vmap w := hvp
    ((hchild.ends h0 h1).2.symm.trans (hinf.ends h0 h1).2)
  subst v'
  subst w'
  exact unique h0 h1 hinterior hmid hchild hinf

end Psc.C4DecoratedTraces
