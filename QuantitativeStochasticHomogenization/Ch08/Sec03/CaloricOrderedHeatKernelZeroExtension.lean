import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricHeatKernelZeroExtension
import QuantitativeStochasticHomogenization.AppD.HeatGradientKernel

/-!
# Zero extension of ordered heat kernel derivatives

Ordered spatial derivatives of the heat kernel extend continuously to zero time
away from the spatial origin, with zero Fréchet derivative there.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- An ordered spatial derivative of the heat kernel, extended by zero at nonpositive times. -/
def heatKernelDerivZeroExtension (l : List (Fin d)) (p : ℝ × Vec d) : ℝ :=
  if 0 < p.1 then heatKernelDeriv p.1 l p.2 else 0

/-- At positive times the zero extension is the ordered heat kernel derivative. -/
theorem heatKernelDerivZeroExtension_of_pos (l : List (Fin d)) (p : ℝ × Vec d)
    (hp : 0 < p.1) :
    heatKernelDerivZeroExtension l p = heatKernelDeriv p.1 l p.2 := by
  simp only [heatKernelDerivZeroExtension, hp, ite_true]

/-- At nonpositive times the zero extension vanishes. -/
theorem heatKernelDerivZeroExtension_of_nonpos (l : List (Fin d)) (p : ℝ × Vec d)
    (hp : p.1 ≤ 0) : heatKernelDerivZeroExtension l p = 0 := by
  simp only [heatKernelDerivZeroExtension, not_lt.mpr hp, ite_false]

/-- The ordered zero extension agrees with the corresponding multi-index extension. -/
theorem heatKernelDerivZeroExtension_eq (l : List (Fin d)) :
    heatKernelDerivZeroExtension l = heatKernelDerivativeZeroExtension (countIndex l.get) := by
  funext p
  have h : heatKernelDeriv p.1 l =
      multiIndexDerivative (countIndex l.get) (euclideanHeatKernel p.1) := by
    simpa only [List.ofFn_get] using (heatKernelDeriv_ofFn_eq p.1 l.get)
  simp only [heatKernelDerivZeroExtension, heatKernelDerivativeZeroExtension, h]

/-- The ordered zero extension is jointly continuous at zero time away from the origin. -/
theorem continuousAt_heatKernelDerivZeroExtension_zero (l : List (Fin d))
    {z₀ : Vec d} (hz₀ : 0 < euclideanNorm z₀) :
    ContinuousAt (heatKernelDerivZeroExtension l) (0, z₀) := by
  rw [heatKernelDerivZeroExtension_eq]
  exact continuousAt_heatKernelDerivativeZeroExtension_zero (countIndex l.get) hz₀

/-- The ordered zero extension has zero Fréchet derivative at zero time away from the origin. -/
theorem hasFDerivAt_heatKernelDerivZeroExtension_zero (l : List (Fin d))
    {z₀ : Vec d} (hz₀ : 0 < euclideanNorm z₀) :
    HasFDerivAt (heatKernelDerivZeroExtension l)
      (0 : (ℝ × Vec d) →L[ℝ] ℝ) (0, z₀) := by
  rw [heatKernelDerivZeroExtension_eq]
  exact hasFDerivAt_heatKernelDerivativeZeroExtension_zero (countIndex l.get) hz₀

end QSH
