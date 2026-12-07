/- Exact real parametrized traces over the predecessor's actual
oriented edge type. Inflation scales time and substitutes full paths. -/
import C4StackBondingClosure

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4LiteralTrace
open Function Set
open Psc.H4OpenStars Psc.C4OrientedTrace

variable {V E K : Type*} {s t : E→V} {vp : V→K}
  {cell : E→I→K} {g g' : ℝ→K}

theorem append {a b c : ℝ} {v w z : V} {p q : List E}
    (hp : Trace s t vp cell g a b v w p)
    (hq : Trace s t vp cell g b c w z q) :
    Trace s t vp cell g a c v z (p++q) := by
  induction hp with
  | nil => exact hq
  | cons e hab hpar ht ih => exact .cons e hab hpar (ih hq)

theorem replace {a b : ℝ} {v w : V} {p : List E}
    (hp : Trace s t vp cell g a b v w p)
    (he : ∀ x∈Icc a b,g' x=g x) :
    Trace s t vp cell g' a b v w p := by
  induction hp with
  | nil x v h => exact .nil x v ((he x ⟨le_rfl,le_rfl⟩).trans h)
  | @cons a b c v p e hab hpar htail ih =>
    have hbc := htail.order
    refine .cons e hab (fun u=>?_) (ih (fun x hx=>he x ⟨hab.le.trans hx.1,hx.2⟩))
    have hx : a+(b-a)*(u:ℝ)∈Icc a c := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) u.property.1]
      · have hh : a+(b-a)*(u:ℝ)≤b := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr u.property.2)]
        exact hh.trans hbc
    rw [he _ hx,hpar]

/-- The physical stopping time is determined by the first vertex hit;
its midpoint determines the edge. Parallel edges with equal endpoints
are not identified. No distinctness of successive edge names is used. -/
theorem unique
    (h0 : ∀ e,cell e zeroI=vp (s e))
    (h1 : ∀ e,cell e oneI=vp (t e))
    (hinterior : ∀ e (u:I), 0<(u:ℝ) → (u:ℝ)<1 → cell e u∉range vp)
    (hmid : Injective (fun e=>cell e ⟨(1/2:ℝ),by norm_num⟩))
    {a b : ℝ} {v w v' w' : V} {p q : List E}
    (hp : Trace s t vp cell g a b v w p)
    (hq : Trace s t vp cell g a b v' w' q) : p=q := by
  induction hp generalizing q v' w' with
  | nil a v h =>
    cases hq with
    | nil => rfl
    | cons e hlt hpar ht => exact False.elim (not_lt_of_ge ht.order hlt)
  | @cons a b c v p e hab hpar ht ih =>
    cases hq with
    | nil => exact False.elim (not_lt_of_ge ht.order hab)
    | @cons _ d _ _ q f had hpar' ht' =>
      have hbd : b=d := by
        rcases lt_trichotomy b d with hlt|he|hgt
        · let u : ℝ := (b-a)/(d-a)
          have hu : u∈Ioo (0:ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr hab) (sub_pos.mpr had),
              (div_lt_iff₀ (sub_pos.mpr had)).mpr (by linarith)⟩
          have he : a+(d-a)*u=b := by
            dsimp [u]
            field_simp [sub_ne_zero.mpr had.ne']
            <;> ring
          have hcell := hpar' ⟨u,hu.1.le,hu.2.le⟩
          rw [he,(ht.ends h0 h1).1] at hcell
          exact False.elim (hinterior f _ hu.1 hu.2 ⟨t e,hcell⟩)
        · exact he
        · let u : ℝ := (d-a)/(b-a)
          have hu : u∈Ioo (0:ℝ) 1 :=
            ⟨div_pos (sub_pos.mpr had) (sub_pos.mpr hab),
              (div_lt_iff₀ (sub_pos.mpr hab)).mpr (by linarith)⟩
          have he : a+(b-a)*u=d := by
            dsimp [u]
            field_simp [sub_ne_zero.mpr hab.ne']
            <;> ring
          have hcell := hpar ⟨u,hu.1.le,hu.2.le⟩
          rw [he,(ht'.ends h0 h1).1] at hcell
          exact False.elim (hinterior e _ hu.1 hu.2 ⟨t f,hcell⟩)
      subst d
      have hef : e=f := hmid ((hpar ⟨(1/2:ℝ),by norm_num⟩).symm.trans
        (hpar' ⟨(1/2:ℝ),by norm_num⟩))
      subst f
      exact congrArg (List.cons e) (ih ht')

/-- Positive affine transport in the forward direction, retaining
the full occurrence list and the two endpoint vertex identities. -/
theorem affine_forward {a b : ℝ} {v w : V} {p : List E}
    (hp : Trace s t vp cell g a b v w p)
    (A D : ℝ) (hD : 0<D) :
    Trace s t vp cell (fun x=>g ((x-A)/D))
      (A+D*a) (A+D*b) v w p := by
  induction hp with
  | nil x v h =>
    refine .nil _ v ?_
    change g ((A+D*x-A)/D)=_
    rw [show (A+D*x-A)/D=x by field_simp [hD.ne']; ring]
    exact h
  | @cons a b c v p e hab hpar htail ih =>
    refine .cons e (by linarith [mul_lt_mul_of_pos_left hab hD]) ?_ ih
    intro u
    change g ((A+D*a+(A+D*b-(A+D*a))*(u:ℝ)-A)/D)=_
    rw [show (A+D*a+(A+D*b-(A+D*a))*(u:ℝ)-A)/D=
      a+(b-a)*(u:ℝ) by field_simp [hD.ne']; ring]
    exact hpar u

/-- Source inflation acts by literal flatMap of the geometric bond
paths. The premise for a single edge is a physical bond trace, not a
chosen matrix column. Both endpoint compatibility and positive scaling
are retained. -/
theorem bind_inflation
    (B : K→K) (vmap : V→V) (f : E→List E) (bond : E→ℝ→K)
    (hv : ∀ v,B (vp v)=vp (vmap v))
    (hb : ∀ e (u:I),bond e (u:ℝ)=B (cell e u))
    (ht : ∀ e,Trace s t vp cell (bond e) 0 1 (vmap (s e)) (vmap (t e)) (f e))
    (β : ℝ) (hβ : 0<β) (hflow : ∀ x,g' (β*x)=B (g x))
    {a b : ℝ} {v w : V} {p : List E}
    (hp : Trace s t vp cell g a b v w p) :
    Trace s t vp cell g' (β*a) (β*b) (vmap v) (vmap w) (p.flatMap f) := by
  induction hp with
  | nil x v hh =>
    exact .nil (β*x) (vmap v) ((hflow x).trans ((congrArg B hh).trans (hv v)))
  | @cons a b c v p e hab hpar htail ih =>
    let D := β*(b-a)
    have hD : 0<D := mul_pos hβ (sub_pos.mpr hab)
    have he := affine_forward (ht e) (β*a) D hD
    simp only [mul_zero,add_zero,mul_one] at he
    rw [show β*a+D=β*b by dsimp [D];ring] at he
    have hfirst : Trace s t vp cell g' (β*a) (β*b)
        (vmap (s e)) (vmap (t e)) (f e) := by
      apply replace he
      intro x hx
      let u : ℝ := (x-β*a)/D
      have hu : u∈Icc (0:ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hD.le,?_⟩
        apply (div_le_iff₀ hD).mpr
        dsimp [D]
        linarith [hx.2]
      have hx' : β*(a+(b-a)*u)=x := by
        dsimp [u,D]
        field_simp [hβ.ne',sub_ne_zero.mpr hab.ne']
        <;> ring
      change g' x=bond e u
      calc
        g' x=B (g (a+(b-a)*u)) := by rw [← hx',hflow]
        _=B (cell e ⟨u,hu⟩) := congrArg B (hpar ⟨u,hu⟩)
        _=bond e u := (hb e ⟨u,hu⟩).symm
    simpa only [List.flatMap_cons] using append hfirst ih

end Psc.C4LiteralTrace
