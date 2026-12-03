/- Archived H4 candidate: generic stationary inverse-limit coordinates.
   Kernel-replayed in CI. Deliberately does not define Cech cohomology or assume H4. -/
import PscVerif.PeriodicPartnerLocalAction

namespace Psc.BDInverseLimit
open Function

variable {X K : Type*}

/-- A compatible sequence of coordinates, indexed by desubstitution level. -/
def InverseLimit (F : K → K) := {x : ℕ → K // ∀ n, F (x (n+1)) = x n}

variable (F : K → K) (e : X ≃ X) (p : X → K)

/-- Actual inverse-level iterates, not forward inflation iterates. -/
def coordinates (h : ∀ x, F (p x) = p (e x)) (x : X) : InverseLimit F :=
  ⟨fun n => p ((e.symm : X → X)^[n] x), fun n => by
    show F (p ((e.symm : X → X)^[n+1] x)) = p ((e.symm : X → X)^[n] x)
    rw [Function.iterate_succ_apply', h, e.apply_symm_apply]⟩

/-- Separating coordinates suffice for injectivity. -/
theorem coordinates_injective (h : ∀ x, F (p x) = p (e x))
    (hsep : ∀ x y, (∀ n, p ((e.symm : X → X)^[n] x) =
      p ((e.symm : X → X)^[n] y)) → x = y) :
    Injective (coordinates F e p h) := by
  intro x y hxy
  apply hsep x y
  intro n
  exact congrArg (fun z : InverseLimit F => z.val n) hxy

/-- Forward shift of an inverse-limit history. -/
def forward (x : InverseLimit F) : InverseLimit F :=
  ⟨fun n => match n with | 0 => F (x.val 0) | n+1 => x.val n,
   fun n => by cases n with | zero => rfl | succ n => exact x.property n⟩

/-- Removing level zero is the inverse operation. -/
def backward (x : InverseLimit F) : InverseLimit F :=
  ⟨fun n => x.val (n+1), fun n => x.property (n+1)⟩

def shift : InverseLimit F ≃ InverseLimit F where
  toFun := forward F
  invFun := backward F
  left_inv x := by apply Subtype.ext; funext n; rfl
  right_inv x := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact x.property 0
    | succ n => rfl

theorem coordinates_equivariant (h : ∀ x, F (p x) = p (e x)) (x : X) :
    coordinates F e p h (e x) = shift F (coordinates F e p h x) := by
  apply Subtype.ext
  funext n
  cases n with
  | zero => exact (h x).symm
  | succ n =>
    change p ((e.symm : X → X)^[n+1] (e x)) = p ((e.symm : X → X)^[n] x)
    rw [Function.iterate_succ_apply, e.symm_apply_apply]

end Psc.BDInverseLimit

#print axioms Psc.BDInverseLimit.InverseLimit
#print axioms Psc.BDInverseLimit.coordinates
#print axioms Psc.BDInverseLimit.coordinates_injective
#print axioms Psc.BDInverseLimit.forward
#print axioms Psc.BDInverseLimit.backward
#print axioms Psc.BDInverseLimit.shift
#print axioms Psc.BDInverseLimit.coordinates_equivariant
