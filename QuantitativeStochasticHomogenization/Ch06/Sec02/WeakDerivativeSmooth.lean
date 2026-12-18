import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# The classical derivative of a smooth function is its weak derivative

`hasWeakPartialDerivative_of_contDiff`: on `ℝ^d`, the classical partial derivative of a smooth
function is its weak partial derivative (the product rule `hasWeakPartialDerivative_mul_smooth`
with the constant `1`). Shared by Lemma 9.14 (`Ch09/Sec02/Lemma914TwoDimKernel.lean`) and
Proposition 5.14 (`Ch05/Sec02/WhiteNoiseSobolevOneBridges.lean`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The classical partial derivative of a smooth function on `ℝ^d` is its weak partial derivative
(the product rule `hasWeakPartialDerivative_mul_smooth` with the constant `1`). -/
theorem hasWeakPartialDerivative_of_contDiff {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (i : Fin d) : HasWeakPartialDerivative univ i h (coordinateDerivative i h) := by
  have h1 : HasWeakPartialDerivative univ i (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
    refine ⟨(locallyIntegrable_const _).locallyIntegrableOn _,
      (locallyIntegrable_const _).locallyIntegrableOn _, fun ψ hψ => ?_⟩
    simp only [Measure.restrict_univ, one_mul, zero_mul, integral_zero, neg_zero]
    exact integral_coordinateDerivative_eq_zero hψ i
  have h2 := hasWeakPartialDerivative_mul_smooth h1 hh
  simpa only [one_mul, mul_zero, zero_add] using h2

end QSH
