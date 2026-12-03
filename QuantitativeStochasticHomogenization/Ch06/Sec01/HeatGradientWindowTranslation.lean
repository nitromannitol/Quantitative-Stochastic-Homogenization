import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianHeatGradientDensity
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds

/-!
# Translation of the truncated heat-gradient formula

The spatial heat-gradient integral and its time truncations commute with translations.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem centeredGaussianHeatKernelSecondDerivative_add (t : ℝ) (ht : 0 < t)
    (x y z : Vec d) (i k : Fin d) :
    centeredGaussianHeatKernelSecondDerivative t ht (y + z) (x + z) i k =
      centeredGaussianHeatKernelSecondDerivative t ht y x i k := by
  have hkernel : (fun w => centeredGaussianHeatKernel t ht (y + z) (w + z)) =
      centeredGaussianHeatKernel t ht y := by
    funext w
    simp only [centeredGaussianHeatKernel, add_sub_add_right_eq_sub]
  have hfirst : (fun w => coordinateDerivative i
      (centeredGaussianHeatKernel t ht (y + z)) (w + z)) =
      coordinateDerivative i (centeredGaussianHeatKernel t ht y) := by
    funext w
    rw [← coordinateDerivative_comp_add, hkernel]
  unfold centeredGaussianHeatKernelSecondDerivative
  rw [← coordinateDerivative_comp_add, hfirst]

/-- The density is invariant under translating both the field and the kernel arguments. -/
theorem heatGradientDensity_translate (g : Vec d → Vec d) (t : ℝ)
    (j k l : Fin d) (x y z : Vec d) :
    heatGradientDensity (fun w => g (w + z)) t j k l x y =
      heatGradientDensity g t j k l (x + z) (y + z) := by
  unfold heatGradientDensity
  split_ifs with ht
  · rw [centeredGaussianHeatKernelSecondDerivative_add,
      centeredGaussianHeatKernelSecondDerivative_add]
  · rfl

/-- The spatial integral of the heat-gradient density commutes with translations. -/
theorem heatGradientSpaceIntegral_translate (g : Vec d → Vec d) (t : ℝ)
    (j k l : Fin d) (x z : Vec d) :
    heatGradientSpaceIntegral (fun y => g (y + z)) t j k l x =
      heatGradientSpaceIntegral g t j k l (x + z) := by
  unfold heatGradientSpaceIntegral
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun y => heatGradientDensity g t j k l (x + z) y) z]
  congr 1
  funext y
  exact heatGradientDensity_translate g t j k l x y z

/-- Finite time truncations of the heat-gradient formula commute with translations. -/
theorem iteratedHeatGradientTruncation_translate (g : Vec d → Vec d) (m n : ℕ)
    (j k l : Fin d) (x z : Vec d) :
    iteratedHeatGradientTruncation (fun y => g (y + z)) m n j k l x =
      iteratedHeatGradientTruncation g m n j k l (x + z) := by
  unfold iteratedHeatGradientTruncation
  simp only [heatGradientSpaceIntegral_translate]

end QSH
