import ClassifierBinding

namespace Psc.RenewalPacketReflection
open Psc.Incidence Psc.Binomial Psc.Reduction Psc.OccurrenceTransport Psc.OccurrenceNewborn

/-- Same ascending coefficient arithmetic as BestPeresFieldBinding.mulBeta. -/
def mulBetaCoeffs (c f : Fin 3 → Int) : Fin 3 → Int :=
  ![-c 0 * f 2, f 0 - c 1 * f 2, f 1 - c 2 * f 2]

theorem eval_mulBetaCoeffs (c f : Fin 3 → Int) (x : ℝ)
    (hr : x^3 + c 2*x^2 + c 1*x + c 0 = 0) :
    evalCoeffs x (mulBetaCoeffs c f) = x * evalCoeffs x f := by
  simp [evalCoeffs, mulBetaCoeffs, Int.cast_mul, Int.cast_sub, Int.cast_neg]
  linear_combination -(f 2 : ℝ) * hr

theorem eval_word (ell : Fin 3 → Fin 3 → Int) (x : ℝ) (w : Word) :
    evalCoeffs x (fun i => (w.map fun a => ell a i).sum) =
      physicalLength (fun a => evalCoeffs x (ell a)) w := by
  induction w with
  | nil => simp [evalCoeffs,physicalLength]
  | cons a w ih =>
    rw [physicalLength_cons, ← ih]
    simp [evalCoeffs, Int.cast_add]
    ring

theorem exact_scaling (s : Fin 3 → Word) (ell : Fin 3 → Fin 3 → Int)
    (c : Fin 3 → Int) (x : ℝ)
    (hr : x^3 + c 2*x^2 + c 1*x + c 0 = 0)
    (h : ∀ a i, ((s a).map fun b => ell b i).sum = mulBetaCoeffs c (ell a) i) :
    ∀ a, physicalLength (fun b => evalCoeffs x (ell b)) (s a) =
      x * evalCoeffs x (ell a) := by
  intro a
  rw [← eval_word, show (fun i => ((s a).map fun b => ell b i).sum) =
    mulBetaCoeffs c (ell a) from funext (h a)]
  exact eval_mulBetaCoeffs c (ell a) x hr

#print axioms exact_scaling
end Psc.RenewalPacketReflection
