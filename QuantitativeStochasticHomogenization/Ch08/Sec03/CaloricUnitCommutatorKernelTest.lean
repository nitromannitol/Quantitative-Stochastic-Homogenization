import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernel
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernelGradientTest

/-!
# Testing the unit caloric commutator kernel

A compact spatial test transfers the backward kernel gradient to the test function.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Testing the unit commutator kernel in its spatial pole variable. -/
theorem integral_caloricUnitCommutatorKernel_test (z : Vec d × ℝ) (τ : ℝ)
    (hz : z.2 < τ) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z) =
      caloricOp (1 : PDE.Mat d) caloricUnitCutoff z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1 := by
  have hzero (x : Vec d) :
      heatKernelDerivZeroExtension [] (τ - z.2, z.1 - x) =
        euclideanHeatKernel (τ - z.2) (z.1 - x) := by
    exact heatKernelDerivZeroExtension_of_pos [] _ (sub_pos.mpr hz)
  have hone (x : Vec d) (i : Fin d) :
      heatKernelDerivZeroExtension [i] (τ - z.2, z.1 - x) =
        PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i := by
    rw [parSpaceGrad_backwardHeatKernel _ _ _ _ hz]
    exact heatKernelDerivZeroExtension_of_pos [i] _ (sub_pos.mpr hz)
  have hbase : Integrable (fun x : Vec d =>
      euclideanHeatKernel (τ - z.2) (z.1 - x) * ψ x) :=
    integrable_mul_of_hasCompactSupport_right
      ((contDiff_euclideanHeatKernel_top (τ - z.2)).continuous.comp
        (continuous_const.sub continuous_id)) hψ.1.continuous hψ.2
  have hgrad (i : Fin d) : Integrable (fun x : Vec d =>
      PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i * ψ x) :=
    integrable_parSpaceGrad_backwardHeatKernel_mul z.1 τ z.2 hz i hψ
  have hterm (i : Fin d) : Integrable (fun x : Vec d =>
      PDE.parSpaceGrad caloricUnitCutoff z i *
        (PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i * ψ x)) :=
    (hgrad i).const_mul _
  calc
    _ = ∫ x, (caloricOp (1 : PDE.Mat d) caloricUnitCutoff z *
          (euclideanHeatKernel (τ - z.2) (z.1 - x) * ψ x) +
        2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
          (PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i * ψ x)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [caloricUnitCommutatorKernel_eq, hzero]
      simp only [hone]
      have hsum : ψ x * (∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
          PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i) =
          ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
            (PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i * ψ x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [mul_add]
      calc
        _ = caloricOp (1 : PDE.Mat d) caloricUnitCutoff z *
            (euclideanHeatKernel (τ - z.2) (z.1 - x) * ψ x) +
            2 * (ψ x * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
              PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i) := by ring
        _ = _ := by rw [hsum]
    _ = caloricOp (1 : PDE.Mat d) caloricUnitCutoff z *
          (∫ x, euclideanHeatKernel (τ - z.2) (z.1 - x) * ψ x) +
        2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
          (∫ x, PDE.parSpaceGrad (backwardHeatKernel x τ) (z.1, z.2) i * ψ x) := by
      rw [integral_add (hbase.const_mul _) ((integrable_finsetSum _ (fun i _ => hterm i)).const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum]
      · simp only [integral_const_mul]
      · exact fun i _ => hterm i
    _ = _ := by
      simp only [heatConv, integral_parSpaceGrad_backwardHeatKernel_mul z.1 τ z.2 hz _ hψ]

end QSH
