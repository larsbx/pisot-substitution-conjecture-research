/- Rational degree-one Čech cohomology from finite indexed open covers.
   Refinement choices are identified modulo the actual coboundary submodule. -/
import H4StationaryTopology
import PscVerif.BargeDiamondModel

set_option autoImplicit false

namespace Psc.H4Cech
open Function Set Topology Module

universe u v w

structure Cover (X : Type u) [TopologicalSpace X] where
  n : ℕ
  sets : Fin n → Set X
  isOpen : ∀ i, IsOpen (sets i)
  covers : ∀ x, ∃ i, x ∈ sets i

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Cover

def overlap (U : Cover X) (i j : Fin U.n) : Prop := ∃ x, x ∈ U.sets i ∧ x ∈ U.sets j

/-- Extended-by-zero nerve 1-cocycles. Repeated indices force diagonal zero
and antisymmetry on nonempty intersections; triple equations are imposed
only when all three sets share a point. -/
def Z1 (U : Cover X) : Submodule ℚ (Fin U.n → Fin U.n → ℚ) where
  carrier := {c | (∀ i j, ¬ U.overlap i j → c i j = 0) ∧
    ∀ i j k x, x ∈ U.sets i → x ∈ U.sets j → x ∈ U.sets k → c i j + c j k = c i k}
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro c d ⟨hc,hct⟩ ⟨hd,hdt⟩
    constructor
    · intro i j h; simp [hc i j h,hd i j h]
    · intro i j k x hi hj hk
      simp only [Pi.add_apply]
      linarith [hct i j k x hi hj hk,hdt i j k x hi hj hk]
  smul_mem' := by
    rintro a c ⟨hc,hct⟩
    constructor
    · intro i j h; simp [hc i j h]
    · intro i j k x hi hj hk
      simp only [Pi.smul_apply,smul_eq_mul]
      rw [← mul_add,hct i j k x hi hj hk]

theorem off_overlap {U : Cover X} (c : U.Z1) (i j : Fin U.n) (h : ¬ U.overlap i j) :
    c.val i j = 0 := c.property.1 i j h

theorem triple {U : Cover X} (c : U.Z1) (i j k : Fin U.n) (x : X)
    (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
    c.val i j + c.val j k = c.val i k := c.property.2 i j k x hi hj hk

noncomputable def mask (U : Cover X) (c : Fin U.n → Fin U.n → ℚ) (i j : Fin U.n) : ℚ := by
  classical
  exact if U.overlap i j then c i j else 0

/-- The coboundary on a nerve has no values on absent edges. -/
noncomputable def delta (U : Cover X) : (Fin U.n → ℚ) →ₗ[ℚ] U.Z1 where
  toFun f := ⟨U.mask (fun i j => f j - f i),by
    constructor
    · intro i j h; simp [mask,h]
    · intro i j k x hi hj hk
      simp only [mask,if_pos (show U.overlap i j from ⟨x,hi,hj⟩),
        if_pos (show U.overlap j k from ⟨x,hj,hk⟩),if_pos (show U.overlap i k from ⟨x,hi,hk⟩)]
      ring⟩
  map_add' f g := by
    apply Subtype.ext; funext i j
    by_cases h : U.overlap i j <;> simp [mask,h] <;> ring
  map_smul' a f := by
    apply Subtype.ext; funext i j
    by_cases h : U.overlap i j <;> simp [mask,h] <;> ring

abbrev H1 (U : Cover X) := U.Z1 ⧸ LinearMap.range U.delta

/-- A map between nerves induced by a continuous-space map with an explicit
index assignment. Continuity itself is used when pulling back open covers. -/
structure Over (U : Cover Y) (V : Cover X) (f : X → Y) where
  index : Fin V.n → Fin U.n
  maps : ∀ i x, x ∈ V.sets i → f x ∈ U.sets (index i)

def Over.comp {U : Cover Z} {V : Cover Y} {W : Cover X} {f : Y → Z} {g : X → Y}
    (r : Over U V f) (s : Over V W g) : Over U W (f ∘ g) where
  index := r.index ∘ s.index
  maps i x hx := r.maps _ _ (s.maps i x hx)

theorem Over.overlap {U : Cover Y} {V : Cover X} {f : X → Y} (r : Over U V f)
    {i j : Fin V.n} (h : V.overlap i j) : U.overlap (r.index i) (r.index j) := by
  obtain ⟨x,hi,hj⟩ := h
  exact ⟨f x,r.maps i x hi,r.maps j x hj⟩

noncomputable def pullZ1 {U : Cover Y} {V : Cover X} {f : X → Y} (r : Over U V f) :
    U.Z1 →ₗ[ℚ] V.Z1 where
  toFun c := ⟨V.mask (fun i j => c.val (r.index i) (r.index j)),by
    constructor
    · intro i j h; simp [mask,h]
    · intro i j k x hi hj hk
      simp only [mask,if_pos (show V.overlap i j from ⟨x,hi,hj⟩),
        if_pos (show V.overlap j k from ⟨x,hj,hk⟩),if_pos (show V.overlap i k from ⟨x,hi,hk⟩)]
      exact triple c _ _ _ (f x) (r.maps _ _ hi) (r.maps _ _ hj) (r.maps _ _ hk)⟩
  map_add' c d := by
    apply Subtype.ext; funext i j
    by_cases h : V.overlap i j <;> simp [mask,h]
  map_smul' a c := by
    apply Subtype.ext; funext i j
    by_cases h : V.overlap i j <;> simp [mask,h]

theorem pullZ1_delta {U : Cover Y} {V : Cover X} {f : X → Y} (r : Over U V f)
    (b : Fin U.n → ℚ) : pullZ1 r (U.delta b) = V.delta (b ∘ r.index) := by
  apply Subtype.ext; funext i j
  by_cases h : V.overlap i j
  · simp [pullZ1,delta,mask,h,r.overlap h]
  · simp [pullZ1,delta,mask,h]

noncomputable def pullH1 {U : Cover Y} {V : Cover X} {f : X → Y} (r : Over U V f) :
    U.H1 →ₗ[ℚ] V.H1 := (LinearMap.range U.delta).mapQ (LinearMap.range V.delta) (pullZ1 r) (by
      rintro _ ⟨b,rfl⟩
      exact ⟨b ∘ r.index,(pullZ1_delta r b).symm⟩)

@[simp] theorem pullH1_mk {U : Cover Y} {V : Cover X} {f : X → Y} (r : Over U V f)
    (c : U.Z1) : pullH1 r (Submodule.Quotient.mk c : U.H1) =
      (Submodule.Quotient.mk (pullZ1 r c) : V.H1) := rfl

theorem pullZ1_comp {U : Cover Z} {V : Cover Y} {W : Cover X} {f : Y → Z} {g : X → Y}
    (r : Over U V f) (s : Over V W g) (c : U.Z1) :
    pullZ1 s (pullZ1 r c) = pullZ1 (r.comp s) c := by
  apply Subtype.ext; funext i j
  by_cases h : W.overlap i j
  · simp [pullZ1,mask,h,s.overlap h,Over.comp]
  · simp [pullZ1,mask,h]

theorem pullH1_comp {U : Cover Z} {V : Cover Y} {W : Cover X} {f : Y → Z} {g : X → Y}
    (r : Over U V f) (s : Over V W g) :
    (pullH1 s).comp (pullH1 r) = pullH1 (r.comp s) := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (LinearMap.range U.delta).mkQ_surjective q
  simp only [LinearMap.comp_apply,Submodule.mkQ_apply,pullH1_mk,pullZ1_comp]

/-- Contiguity in degree one. Two assignments for the *same* space map
are not usually equal on cocycles, but their difference is δb with
`b i = c(s i, r i)`. Thus the induced quotient map is choice independent. -/
theorem pullH1_choice {U : Cover Y} {V : Cover X} {f : X → Y}
    (r s : Over U V f) : pullH1 r = pullH1 s := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (LinearMap.range U.delta).mkQ_surjective q
  rw [Submodule.mkQ_apply,pullH1_mk,pullH1_mk,Submodule.Quotient.eq]
  refine ⟨fun i => c.val (s.index i) (r.index i),?_⟩
  apply Subtype.ext; funext i j
  by_cases h : V.overlap i j
  · obtain ⟨x,hi,hj⟩ := h
    have hri := r.maps i x hi
    have hrj := r.maps j x hj
    have hsi := s.maps i x hi
    have hsj := s.maps j x hj
    change V.mask (fun i j => c.val (s.index j) (r.index j) - c.val (s.index i) (r.index i)) i j =
      V.mask (fun i j => c.val (r.index i) (r.index j)) i j -
      V.mask (fun i j => c.val (s.index i) (s.index j)) i j
    simp only [mask,if_pos (show V.overlap i j from ⟨x,hi,hj⟩)]
    linarith [triple c _ _ _ (f x) hsi hri hrj,triple c _ _ _ (f x) hsi hsj hrj]
  · change V.mask (fun i j => c.val (s.index j) (r.index j) - c.val (s.index i) (r.index i)) i j =
      V.mask (fun i j => c.val (r.index i) (r.index j)) i j -
      V.mask (fun i j => c.val (s.index i) (s.index j)) i j
    simp [mask,h]

/-- The cochain calculation depends only on indices, not on the proof or
space map witnessing their admissibility. -/
theorem pullH1_sameIndex {U : Cover Y} {V : Cover X} {f g : X → Y}
    (r : Over U V f) (s : Over U V g) (hi : r.index = s.index) : pullH1 r = pullH1 s := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (LinearMap.range U.delta).mkQ_surjective q
  simp only [Submodule.mkQ_apply,pullH1_mk]
  congr 1
  apply Subtype.ext; funext i j
  simp [pullZ1,hi]

def identity (U : Cover X) : Over U U id where
  index := id
  maps _ _ h := h

theorem pullH1_identity (U : Cover X) : pullH1 U.identity = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (LinearMap.range U.delta).mkQ_surjective q
  simp only [Submodule.mkQ_apply,pullH1_mk,LinearMap.id_apply]
  congr 1
  apply Subtype.ext; funext i j
  by_cases h : U.overlap i j
  · simp [pullZ1,mask,h,identity]
  · simp [pullZ1,mask,h,off_overlap c i j h]

/-! ## The directed system of finite open covers -/

instance : Preorder (Cover X) where
  le U V := Nonempty (Over U V id)
  le_refl U := ⟨U.identity⟩
  le_trans U V W h₁ h₂ := ⟨h₁.some.comp h₂.some⟩

def trivial (X : Type u) [TopologicalSpace X] : Cover X where
  n := 1
  sets _ := univ
  isOpen _ := isOpen_univ
  covers _ := ⟨0,mem_univ _⟩

instance : Nonempty (Cover X) := ⟨trivial X⟩

noncomputable instance : DecidableEq (Cover X) := Classical.decEq _

def common (U V : Cover X) : Cover X where
  n := U.n * V.n
  sets i := U.sets (finProdFinEquiv.symm i).1 ∩ V.sets (finProdFinEquiv.symm i).2
  isOpen i := (U.isOpen _).inter (V.isOpen _)
  covers x := by
    obtain ⟨i,hi⟩ := U.covers x
    obtain ⟨j,hj⟩ := V.covers x
    exact ⟨finProdFinEquiv (i,j),by simpa only [Equiv.symm_apply_apply,mem_inter_iff] using And.intro hi hj⟩

def commonLeft (U V : Cover X) : Over U (common U V) id where
  index i := (finProdFinEquiv.symm i).1
  maps _ _ h := h.1

def commonRight (U V : Cover X) : Over V (common U V) id where
  index i := (finProdFinEquiv.symm i).2
  maps _ _ h := h.2

instance : IsDirectedOrder (Cover X) where
  directed U V := ⟨common U V,⟨commonLeft U V⟩,⟨commonRight U V⟩⟩

noncomputable def step (U V : Cover X) (h : U ≤ V) : U.H1 →ₗ[ℚ] V.H1 :=
  pullH1 h.some

theorem step_eq {U V : Cover X} (r : Over U V id) : step U V ⟨r⟩ = pullH1 r :=
  pullH1_choice _ _

instance : DirectedSystem (fun U : Cover X => U.H1) (fun U V h => step U V h) where
  map_self U x := by
    rw [show step U U le_rfl = pullH1 U.identity from pullH1_choice _ _,pullH1_identity]
    rfl
  map_map {W V U} hUV hVW x := by
    change ((pullH1 hVW.some).comp (pullH1 hUV.some)) x = pullH1 (le_trans hUV hVW).some x
    rw [pullH1_comp,pullH1_choice (hUV.some.comp hVW.some) (le_trans hUV hVW).some]

/-- Actual finite-open-cover Čech H¹, not a synonym for BDH1. On compact
spaces finite covers are cofinal among open covers. -/
abbrev CechH1 (X : Type u) [TopologicalSpace X] :=
  Module.DirectLimit (fun U : Cover X => U.H1) step

noncomputable def includeCover (U : Cover X) : U.H1 →ₗ[ℚ] CechH1 X :=
  Module.DirectLimit.of ℚ (Cover X) (fun U => U.H1) step U

theorem include_refine {U V : Cover X} (r : Over U V id) (x : U.H1) :
    includeCover V (pullH1 r x) = includeCover U x := by
  rw [← step_eq r]
  exact Module.DirectLimit.of_f

/-! ## Contravariant pullback and surjective nerve reflection -/

def preimage (U : Cover Y) (f : X → Y) (hf : Continuous f) : Cover X where
  n := U.n
  sets i := f ⁻¹' U.sets i
  isOpen i := (U.isOpen i).preimage hf
  covers x := U.covers (f x)

def preimageOver (U : Cover Y) (f : X → Y) (hf : Continuous f) : Over U (U.preimage f hf) f where
  index := id
  maps _ _ h := h

def preimageRefine {U V : Cover Y} (r : Over U V id) (f : X → Y) (hf : Continuous f) :
    Over (U.preimage f hf) (V.preimage f hf) id where
  index := r.index
  maps i x hx := r.maps i (f x) hx

noncomputable def pullCech (f : X → Y) (hf : Continuous f) : CechH1 Y →ₗ[ℚ] CechH1 X :=
  Module.DirectLimit.lift ℚ (Cover Y) (fun U => U.H1) step
    (fun U => (includeCover (U.preimage f hf)).comp (pullH1 (U.preimageOver f hf))) (by
      intro U V h x
      let r : Over U V id := h.some
      change includeCover (V.preimage f hf) (pullH1 (V.preimageOver f hf) (pullH1 r x)) = _
      have he : (pullH1 (V.preimageOver f hf)).comp (pullH1 r) =
          (pullH1 (preimageRefine r f hf)).comp (pullH1 (U.preimageOver f hf)) := by
        rw [pullH1_comp,pullH1_comp]
        rfl
      change includeCover (V.preimage f hf) (((pullH1 (V.preimageOver f hf)).comp (pullH1 r)) x) = _
      rw [he,LinearMap.comp_apply,include_refine]
      rfl)

@[simp] theorem pullCech_include (f : X → Y) (hf : Continuous f) (U : Cover Y) (x : U.H1) :
    pullCech f hf (includeCover U x) = includeCover (U.preimage f hf) (pullH1 (U.preimageOver f hf) x) :=
  Module.DirectLimit.lift_of _ _ _

theorem pullCech_refined {U : Cover Y} {V : Cover X} {f : X → Y} (hf : Continuous f)
    (r : Over U V f) (x : U.H1) :
    pullCech f hf (includeCover U x) = includeCover V (pullH1 r x) := by
  let s : Over (U.preimage f hf) V id := ⟨r.index,r.maps⟩
  rw [pullCech_include,← include_refine s]
  change includeCover V (((pullH1 s).comp (pullH1 (U.preimageOver f hf))) x) = _
  rw [pullH1_comp,pullH1_sameIndex ((U.preimageOver f hf).comp s) r rfl]

theorem pullCech_identity : pullCech (id : X → X) continuous_id = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨U,x,rfl⟩ := Module.DirectLimit.exists_of z
  change pullCech id continuous_id (includeCover U x) = includeCover U x
  rw [pullCech_refined continuous_id U.identity,pullH1_identity]
  rfl

theorem pullCech_comp (f : Y → Z) (g : X → Y) (hf : Continuous f) (hg : Continuous g) :
    (pullCech g hg).comp (pullCech f hf) = pullCech (f ∘ g) (hf.comp hg) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U,x,rfl⟩ := Module.DirectLimit.exists_of z
  change pullCech g hg (pullCech f hf (includeCover U x)) = pullCech (f ∘ g) (hf.comp hg) (includeCover U x)
  rw [pullCech_include,pullCech_include,pullCech_include]
  change includeCover ((U.preimage f hf).preimage g hg)
    (((pullH1 ((U.preimage f hf).preimageOver g hg)).comp (pullH1 (U.preimageOver f hf))) x) = _
  rw [pullH1_comp]
  rfl

theorem pullCech_iter (F : X → X) (hF : Continuous F) (n : ℕ) :
    pullCech (F^[n]) (hF.iterate n) = (pullCech F hF)^n := by
  induction n with
  | zero => exact pullCech_identity
  | succ n ih =>
    rw [pow_succ',Module.End.mul_eq_comp,← ih,pullCech_comp]
    rfl

theorem pullCech_congr {f g : X → Y} (hf : Continuous f) (hg : Continuous g) (he : f = g) :
    pullCech f hf = pullCech g hg := by subst g; rfl

/-- The nerve of a cover pulled back along an onto map is identical, including
empty members and triple intersections. This permits descent of a class. -/
theorem preimage_overlap_iff (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f)
    (i j : Fin U.n) : (U.preimage f hf).overlap i j ↔ U.overlap i j := by
  constructor
  · rintro ⟨x,hi,hj⟩; exact ⟨f x,hi,hj⟩
  · rintro ⟨y,hi,hj⟩
    obtain ⟨x,rfl⟩ := honto y
    exact ⟨x,hi,hj⟩

noncomputable def descendZ1 (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f) :
    (U.preimage f hf).Z1 →ₗ[ℚ] U.Z1 where
  toFun c := ⟨c.val,by
    constructor
    · intro i j h; exact off_overlap c i j (fun h' => h ((preimage_overlap_iff U f hf honto i j).mp h'))
    · intro i j k y hi hj hk
      obtain ⟨x,rfl⟩ := honto y
      exact triple c i j k x hi hj hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem descend_delta (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f)
    (b : Fin U.n → ℚ) : descendZ1 U f hf honto ((U.preimage f hf).delta b) = U.delta b := by
  apply Subtype.ext; funext i j
  change (U.preimage f hf).mask (fun i j => b j - b i) i j = U.mask (fun i j => b j - b i) i j
  by_cases h : U.overlap i j
  · simp [mask,h,(preimage_overlap_iff U f hf honto i j).mpr h]
  · simp [mask,h,(preimage_overlap_iff U f hf honto i j).not.mpr h]

noncomputable def descendH1 (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f) :
    (U.preimage f hf).H1 →ₗ[ℚ] U.H1 :=
  (LinearMap.range (U.preimage f hf).delta).mapQ (LinearMap.range U.delta) (descendZ1 U f hf honto) (by
    rintro _ ⟨b,rfl⟩; exact ⟨b,(descend_delta U f hf honto b).symm⟩)

theorem descend_pull (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f) (x : U.H1) :
    descendH1 U f hf honto (pullH1 (U.preimageOver f hf) x) = x := by
  obtain ⟨c,rfl⟩ := (LinearMap.range U.delta).mkQ_surjective x
  simp only [Submodule.mkQ_apply,pullH1_mk,descendH1,Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext; funext i j
  change (U.preimage f hf).mask c.val i j = c.val i j
  by_cases h : U.overlap i j
  · simp [mask,(preimage_overlap_iff U f hf honto i j).mpr h]
  · simp [mask,(preimage_overlap_iff U f hf honto i j).not.mpr h,off_overlap c i j h]

theorem pull_descend (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f)
    (x : (U.preimage f hf).H1) : pullH1 (U.preimageOver f hf) (descendH1 U f hf honto x) = x := by
  obtain ⟨c,rfl⟩ := (LinearMap.range (U.preimage f hf).delta).mkQ_surjective x
  simp only [Submodule.mkQ_apply,descendH1,Submodule.mapQ_apply,pullH1_mk]
  congr 1
  apply Subtype.ext; funext i j
  change (U.preimage f hf).mask c.val i j = c.val i j
  by_cases h : (U.preimage f hf).overlap i j
  · simp [mask,h]
  · simp [mask,h,off_overlap c i j h]

noncomputable def preimageEquiv (U : Cover Y) (f : X → Y) (hf : Continuous f) (honto : Surjective f) :
    U.H1 ≃ₗ[ℚ] (U.preimage f hf).H1 where
  toLinearMap := pullH1 (U.preimageOver f hf)
  invFun := descendH1 U f hf honto
  left_inv := descend_pull U f hf honto
  right_inv := pull_descend U f hf honto

end Cover
end Psc.H4Cech
