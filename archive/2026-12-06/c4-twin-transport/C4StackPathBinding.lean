import C4IntervalWords
import PscVerif.PeriodicPartnerGradedLift

namespace Psc.C4StackPathBinding
open Function Set MonoidAlgebra
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.PeriodicPartnerStackWordRigidity Psc.PeriodicPartnerGradedLift
open Psc.C4IntervalWords Psc.C4StackSeparation Psc.C4RankTwoAnchor Psc.CoincidenceRank

abbrev PolyWord := MonoidAlgebra ℚ (FreeMonoid (Fin 3))

/-- Literal path products preserve coefficient equality through degree N,
also when the path alphabet differs from the original polynomial alphabet. -/
theorem path_congr_degree {E : Type*} {N : ℕ} (g g' : E → PolyWord)
    (h : ∀ a, Above (N+1) (g a-g' a)) (w : List E) :
    Above (N+1) (pathProduct g w-pathProduct g' w) := by
  induction w with
  | nil => simpa [pathProduct] using (above_zero (α := Fin 3) (N+1))
  | cons a w ih =>
    have he : pathProduct g (a::w)-pathProduct g' (a::w) =
        (g a-g' a)*pathProduct g w + g' a*(pathProduct g w-pathProduct g' w) := by
      simp only [pathProduct,List.map_cons,List.prod_cons]
      noncomm_ring
    rw [he]
    exact ((h a).mul (above_deg_zero _)).add (((above_deg_zero (g' a)).mul ih).mono (by omega))

theorem coeff_eq_of_above {N : ℕ} {x y : PolyWord}
    (h : Above (N+1) (x-y)) (w : List (Fin 3)) (hw : w.length ≤ N) :
    x.coeff (FreeMonoid.ofList w) = y.coeff (FreeMonoid.ofList w) := by
  have he := h (FreeMonoid.ofList w) (by simpa using Nat.lt_succ_of_le hw)
  simpa only [coeff_sub,Finsupp.sub_apply,sub_eq_zero] using he

/-- Finite-degree binding of raw and stack labels on an actual shared stack
path. Edge comparisons are required only through the finite word cutoff. -/
theorem word_eq_of_shared_stack_path {E B : Type*} (raw : E → List (Fin 3))
    (stack : E → List B) (u v : List E) (N : ℕ)
    (hu : (u.flatMap raw).length ≤ N) (hv : (v.flatMap raw).length ≤ N)
    (k : Fin 3 → PolyWord)
    (hk : ∀ a, Above 2 (k a-single (FreeMonoid.of a) 1))
    (g : B → PolyWord)
    (hlabel : ∀ e, Above (N+1)
      (pathProduct (fun a => 1+k a) (raw e)-pathProduct g (stack e)))
    (hpath : u.flatMap stack = v.flatMap stack) :
    u.flatMap raw = v.flatMap raw := by
  apply word_separation k hk _ _ N hu hv
  intro x hx
  have hU := path_congr_degree
    (fun e => pathProduct (fun a => 1+k a) (raw e))
    (fun e => pathProduct g (stack e)) hlabel u
  have hV := path_congr_degree
    (fun e => pathProduct (fun a => 1+k a) (raw e))
    (fun e => pathProduct g (stack e)) hlabel v
  rw [← pathProduct_flatMap,← pathProduct_flatMap] at hU hV
  exact (coeff_eq_of_above hU x hx).trans
    ((congrArg (fun w => (pathProduct g w).coeff (FreeMonoid.ofList x)) hpath).trans
      (coeff_eq_of_above hV x hx).symm)

/-- A source-bound interval certificate must supply occurrence-level return
paths whose literal raw expansions are the two extracted words. The
common stack path and degree-bounded label equations are separate fields. -/
structure IntervalCertificate (u v : List (Fin 3)) where
  Edge : Type
  Stack : Type
  raw : Edge → List (Fin 3)
  stack : Edge → List Stack
  left : List Edge
  right : List Edge
  left_raw : left.flatMap raw = u
  right_raw : right.flatMap raw = v
  shared : left.flatMap stack = right.flatMap stack
  labels : Fin 3 → PolyWord
  linear : ∀ a, Above 2 (labels a-single (FreeMonoid.of a) 1)
  stackLabels : Stack → PolyWord
  edgeBinding : ∀ e, Above (max u.length v.length+1)
    (pathProduct (fun a => 1+labels a) (raw e)-pathProduct stackLabels (stack e))

theorem IntervalCertificate.word_eq {u v : List (Fin 3)} (c : IntervalCertificate u v) :
    u = v := by
  have hu : (c.left.flatMap c.raw).length ≤ max u.length v.length :=
    (congrArg List.length c.left_raw).le.trans (le_max_left _ _)
  have hv : (c.right.flatMap c.raw).length ≤ max u.length v.length :=
    (congrArg List.length c.right_raw).le.trans (le_max_right _ _)
  exact c.left_raw.symm.trans
    ((word_eq_of_shared_stack_path c.raw c.stack c.left c.right (max u.length v.length)
      hu hv c.labels c.linear c.stackLabels c.edgeBinding c.shared).trans c.right_raw)

variable {S : LengthSubst (Fin 3)} (hR : Bijective (inflateH (S := S)))

/-- The geometric word rigidity premise is reduced to the actual common
stack path certificate on each same-fibre dense-eventual interval. -/
theorem stable_unique_of_stack_paths (P : PisotData S) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (hcert : ∀ T U : S.Hull, realize P hR T = realize P hR U →
      Dense (eventual S T.1 U.1) → ∀ a b : ℝ, a < b →
      ∀ u v, Reads T a b u → Reads U a b v →
      Nonempty (IntervalCertificate u v)) :
    UniquePartner (StableRel P hR) := by
  apply stable_unique_of_interval_rigidity hR P hβ hprim hrank
  intro T U hf hd
  apply interval_rigid_of_word_rigid
  intro a b hab u v hu hv
  obtain ⟨c⟩ := hcert T U hf hd a b hab u v hu hv
  exact c.word_eq

end Psc.C4StackPathBinding
