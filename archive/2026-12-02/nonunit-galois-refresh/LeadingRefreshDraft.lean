/-!
Uncompiled finite coefficient candidate. The recursion is the literal
coefficient of a product of substituted generators, in the ordered word
basis. It does not require analytic power series or arbitrary free groups.
The binding of the signed generator evaluations to this recursion remains
an explicit next step.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Omega

namespace Psc.LeadingRefreshDraft
open scoped BigOperators
variable {α β R : Type*} [CommRing R]

/-- The coefficient of output word `v` in the ordered product of images
of the letters in input word `u`. All possible prefix/suffix splits are
summed, preserving order. -/
def coeffProduct (H : α → List β → R) : List α → List β → R
  | [], v => if v.isEmpty then 1 else 0
  | a :: u, v => ∑ i ∈ Finset.range (v.length + 1),
      H a (v.take i) * coeffProduct H u (v.drop i)

/-- Images without constant term cannot decrease the degree of a monomial. -/
theorem coeffProduct_zero_of_short (H : α → List β → R)
    (hH : ∀ a, H a [] = 0) (u : List α) (v : List β)
    (hv : v.length < u.length) : coeffProduct H u v = 0 := by
  induction u generalizing v with
  | nil => simp at hv
  | cons a u ih =>
    rw [coeffProduct]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h0 : i = 0
    · subst i
      simp [hH]
    · have hlt : (v.drop i).length < u.length := by
        rw [List.length_drop]
        have hi' := Finset.mem_range.mp hi
        simp only [List.length_cons] at hv
        omega
      rw [ih (v.drop i) hlt, mul_zero]

/-- At equal degree, every factor must contribute exactly one letter.
This is the ordered tensor coefficient, expressed without a Kronecker API. -/
theorem coeffProduct_cons_equal (H : α → List β → R)
    (hH : ∀ a, H a [] = 0) (a : α) (u : List α) (b : β) (v : List β)
    (hv : v.length = u.length) :
    coeffProduct H (a::u) (b::v) = H a [b] * coeffProduct H u v := by
  rw [coeffProduct, Finset.sum_eq_single 1]
  · simp
  · intro i hi hne
    by_cases h0 : i = 0
    · subst i; simp [hH]
    · have hlt : ((b::v).drop i).length < u.length := by
        rw [List.length_drop, List.length_cons]
        have hi' := Finset.mem_range.mp hi
        simp only [List.length_cons] at hi'
        omega
      rw [coeffProduct_zero_of_short H hH u _ hlt, mul_zero]
  · intro hnot
    exfalso
    apply hnot
    simp

/-- Entry of the ordered tensor matrix, using a literal list of input and
output letters. Unequal lengths give zero. -/
def tensorEntry (H : α → List β → R) : List α → List β → R
  | [], [] => 1
  | a::u, b::v => H a [b] * tensorEntry H u v
  | _, _ => 0

theorem coeffProduct_equal_tensor (H : α → List β → R)
    (hH : ∀ a, H a [] = 0) (u : List α) (v : List β)
    (hv : v.length = u.length) : coeffProduct H u v = tensorEntry H u v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [coeffProduct, tensorEntry]
  | cons a u ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      have hlen : v.length = u.length := by simpa using hv
      rw [coeffProduct_cons_equal H hH a u b v hlen, ih v hlen, tensorEntry]

/-- Refresh a finite polynomial supported on the supplied monomials.
Use the positive-degree part `E(W)-1`; the constant term is not included. -/
def refreshCoeff [DecidableEq α] (H : α → List β → R)
    (S : Finset (List α)) (f : List α → R) (v : List β) : R :=
  ∑ u ∈ S, f u * coeffProduct H u v

/-- Higher-degree terms do not affect the first possible nonzero degree.
The support premise is intentional: finite truncation and omission of
lower terms must be established, not silently assumed. -/
theorem refresh_leading [DecidableEq α] (H : α → List β → R)
    (hH : ∀ a, H a [] = 0) (S : Finset (List α)) (f : List α → R)
    (d : ℕ) (hlo : ∀ u ∈ S, u.length < d → f u = 0)
    (v : List β) (hv : v.length = d) :
    refreshCoeff H S f v =
      ∑ u ∈ S, if u.length = d then f u * tensorEntry H u v else 0 := by
  unfold refreshCoeff
  apply Finset.sum_congr rfl
  intro u hu
  rcases lt_trichotomy u.length d with hlt | heq | hgt
  · simp [hlo u hu hlt, hlt.ne]
  · simp only [heq, if_true]
    rw [coeffProduct_equal_tensor H hH u v (hv.trans heq.symm)]
  · have hvu : v.length < u.length := hv.trans_lt hgt
    rw [coeffProduct_zero_of_short H hH u v hvu, mul_zero, if_neg (ne_of_gt hgt)]

end Psc.LeadingRefreshDraft
