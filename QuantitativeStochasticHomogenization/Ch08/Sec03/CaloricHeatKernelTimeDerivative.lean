import QuantitativeStochasticHomogenization.AppD.HeatEquation
import QuantitativeStochasticHomogenization.AppD.HeatGradientKernel

/-!
# Time derivative of the Euclidean heat kernel

At positive time the time derivative of the heat kernel is the sum of its ordered
second coordinate derivatives.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The heat equation expressed using ordered coordinate derivatives. -/
theorem hasDerivAt_euclideanHeatKernel_time_eq_sum_heatKernelDeriv {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    HasDerivAt (fun s => euclideanHeatKernel s x)
      (∑ i : Fin d, heatKernelDeriv t [i, i] x) t := by
  have h := hasDerivAt_euclideanHeatKernel_time ht x
  rw [← coordLaplacian_euclideanHeatKernel ht x, coordLaplacian] at h
  simpa only [heatKernelDeriv, List.foldr_cons, List.foldr_nil] using h

end QSH
