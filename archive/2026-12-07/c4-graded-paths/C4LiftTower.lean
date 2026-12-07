/- Convert the existing graded correction theorem into a coherent
   lifting and pullback-uniqueness theorem. -/
import PscVerif.PeriodicPartnerGradedLift

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Psc.C4LiftTower

open Function Polynomial Module
open Psc.PeriodicPartnerStackWordRigidity Psc.PeriodicPartnerGradedLift

section OneStep
variable {E W R R₀ : Type*} [Fintype E] [DecidableEq E]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  [Ring R] [Ring R₀]

/-- Lift actual equivariant labels across a square-zero top degree.
No residual is an extra premise: it is constructed from the previous
label equations and the exact kernel of the truncation. -/
theorem lift_exists_unique
    (f : E→List E) (lower : E→R₀) (F₀ : R₀→+*R₀)
    (hlower : ∀ e,pathProduct lower (f e)=F₀ (lower e))
    (π : R→+*R₀) (hπ : Surjective π)
    (F : R→+*R) (hcomm : ∀ r,π (F r)=F₀ (π r))
    (j : W→+R) (hj : Injective j) (hπj : ∀ w,π (j w)=0)
    (hker : ∀ r,π r=0 → ∃ w,j w=r)
    (hleft : ∀ e r,π r=lower e → ∀ w,r*j w=j w)
    (hright : ∀ e r,π r=lower e → ∀ w,j w*r=j w)
    (hzero : ∀ u v,j u*j v=0)
    (D : Module.End ℚ W) (hF : ∀ w,F (j w)=j (D w))
    (p : ℚ[X]) (hB : aeval (edgeOp ℚ f) p=0)
    (hD : Injective (aeval D p)) :
    ∃! upper : E→R,
      (∀ e,π (upper e)=lower e) ∧
      ∀ e,pathProduct upper (f e)=F (upper e) := by
  classical
  choose base hb using fun e=>hπ (lower e)
  have hprod (path : List E) : π (pathProduct base path)=pathProduct lower path := by
    induction path with
    | nil => simp [pathProduct]
    | cons a tail ih =>
      simp only [pathProduct,List.map_cons,List.prod_cons,map_mul] at ih ⊢
      rw [hb,ih]
  have hres0 (e : E) : π (F (base e)-pathProduct base (f e))=0 := by
    rw [map_sub,hcomm,hb,hprod,hlower,sub_self]
  choose res hres using fun e=>hker _ (hres0 e)
  have hres' (e : E) : pathProduct base (f e)+j (res e)=F (base e) := by
    rw [hres]
    abel
  obtain ⟨d,hd,hu⟩ := graded_step_exists_unique f base F j D hj
    (fun e=>hleft e (base e) (hb e)) (fun e=>hright e (base e) (hb e))
    hzero hF res hres' p hB hD
  refine ⟨fun e=>base e+j (d e),⟨?_,hd⟩,?_⟩
  · intro e
    simp [hb,hπj]
  · intro upper hup
    have hdiff (e : E) : π (upper e-base e)=0 := by
      rw [map_sub,hup.1 e,hb,sub_self]
    choose d' hd' using fun e=>hker _ (hdiff e)
    have he : upper=fun e=>base e+j (d' e) := by
      funext e
      rw [hd']
      abel
    have hgood : ∀ e,pathProduct (fun a=>base a+j (d' a)) (f e)=F (base e+j (d' e)) := by
      intro a
      simpa only [he] using hup.2 a
    rw [he,hu d' hgood]

end OneStep

section Pullback
variable {E G R R₀ : Type*} [Ring R] [Ring R₀]

/-- Uniqueness compares the *actual occurrence pullback*, not another
solution chosen by matching degree-one coordinates alone. -/
theorem pullback_unique
    (f : E→List E) (g : G→List G) (q : E→List G)
    (hcomm : ∀ e,(f e).flatMap q=(q e).flatMap g)
    (π : R→+*R₀) (F : R→+*R)
    (loE : E→R₀) (loG : G→R₀) (hiE : E→R) (hiG : G→R)
    (hlo : ∀ e,pathProduct loG (q e)=loE e)
    (hπ : ∀ a,π (hiG a)=loG a)
    (hhi : ∀ a,pathProduct hiG (g a)=F (hiG a))
    (hunique : ∀ x : E→R,
      ((∀ e,π (x e)=loE e) ∧ (∀ e,pathProduct x (f e)=F (x e))) → x=hiE) :
    ∀ e,pathProduct hiG (q e)=hiE e := by
  let x := fun e=>pathProduct hiG (q e)
  have hprod (path : List G) : π (pathProduct hiG path)=pathProduct loG path := by
    induction path with
    | nil => simp [pathProduct]
    | cons a tail ih =>
      simp only [pathProduct,List.map_cons,List.prod_cons,map_mul] at ih ⊢
      rw [hπ,ih]
  have hproj (e : E) : π (x e)=loE e := by
    change π (pathProduct hiG (q e))=_
    rw [hprod,hlo]
  have hpath (e : E) : pathProduct x (f e)=F (x e) :=
    pullback_equivariant f g q F.toMonoidHom hiG hcomm hhi e
  exact fun e=>congrFun (hunique x ⟨hproj,hpath⟩) e

end Pullback

section Tower
variable {Labels : ℕ→Type*} (good : ∀ n,Labels n→Prop)
variable (drop : ∀ n,Labels (n+1)→Labels n)
variable (base : Labels 0) (hbase : good 0 base)
variable (step : ∀ n (x : Labels n),good n x →
  ∃! y : Labels (n+1),good (n+1) y ∧ drop n y=x)

/-- Coherent finite labels are obtained recursively. At each step the
lower labels are retained, so this is not a family of unrelated lifts. -/
noncomputable def tower : ∀ n,{x : Labels n // good n x}
  | 0 => ⟨base,hbase⟩
  | n+1 =>
    let x := tower n
    ⟨(step n x.val x.property).choose,(step n x.val x.property).choose_spec.1.1⟩

theorem tower_drop (n : ℕ) :
    drop n (tower good drop base hbase step (n+1)).val =
      (tower good drop base hbase step n).val :=
  (step n _ (tower good drop base hbase step n).property).choose_spec.1.2

/-- Only one coherent tower extends the prescribed degree-one base. -/
theorem tower_unique (x : ∀ n,Labels n) (hx : ∀ n,good n (x n))
    (hzero : x 0=base) (hdrop : ∀ n,drop n (x (n+1))=x n) :
    ∀ n,x n=(tower good drop base hbase step n).val := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
    apply (step n _ (tower good drop base hbase step n).property).choose_spec.2
    exact ⟨hx _,(hdrop n).trans ih⟩

end Tower
end Psc.C4LiftTower
