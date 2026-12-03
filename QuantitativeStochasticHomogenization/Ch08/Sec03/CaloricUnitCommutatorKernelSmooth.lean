import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernel
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoffNeighborhood
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelZeroExtensionSmooth

/-!
# Smoothness of the unit commutator kernel

For each fixed integration point, the time and spatial parts of the unit
commutator kernel are smooth in the parameter on the common neighborhood.
-/

open Set
open scoped ContDiff BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem contDiffOn_kernel_sub (z : Vec d × ℝ) (l : List (Fin d))
    (h : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d) :
    ContDiffOn ℝ ∞ (fun p : Vec d × ℝ =>
      heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1))
      (caloricUnitCutoffNeighborhood d) := by
  apply (contDiffOn_heatKernelDerivZeroExtension l).comp _ h
  fun_prop

/-- The time contribution is smooth in the parameter. -/
theorem contDiffOn_caloricUnitCommutatorTimeKernel (z : Vec d × ℝ) :
    ContDiffOn ℝ ∞ (fun p => caloricUnitCommutatorTimeKernel p z)
      (caloricUnitCutoffNeighborhood d) := by
  by_cases hz : deriv caloricUnitTimeCutoff z.2 = 0
  · simpa only [caloricUnitCommutatorTimeKernel, hz, mul_zero, zero_mul] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Vec d × ℝ => (0 : ℝ))
        (caloricUnitCutoffNeighborhood d))
  · have h := contDiffOn_kernel_sub z [] (by
      intro p hp
      change 0 < p.2 - z.2 ∨ p.2 - z.2 < 0 ∨ 0 < euclideanNorm (z.1 - p.1)
      by_cases hs : z.2 ≤ p.2
      · left
        have hg := caloricUnitCutoffNeighborhood_time_derivative_gap hp hs hz
        linarith
      · exact Or.inr (Or.inl (sub_neg.mpr (lt_of_not_ge hs))))
    exact contDiffOn_const.mul h

/-- The spatial contribution is smooth in the parameter. -/
theorem contDiffOn_caloricUnitCommutatorSpaceKernel (z : Vec d × ℝ) :
    ContDiffOn ℝ ∞ (fun p => caloricUnitCommutatorSpaceKernel p z)
      (caloricUnitCutoffNeighborhood d) := by
  by_cases hz : z.1 ∈ TwoScale.ball 0 (5 / 8)
  · have hd (i : Fin d) : PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 = 0 := by
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i hz
    have hl : PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1 = 0 := by
      unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
      apply Finset.sum_eq_zero
      intro i _
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i i hz
    simpa only [caloricUnitCommutatorSpaceKernel, hl, hd, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Vec d × ℝ => (0 : ℝ))
        (caloricUnitCutoffNeighborhood d))
  · have h (l : List (Fin d)) := contDiffOn_kernel_sub z l (by
      intro p hp
      change 0 < p.2 - z.2 ∨ p.2 - z.2 < 0 ∨ 0 < euclideanNorm (z.1 - p.1)
      right; right
      have hg := caloricUnitCutoffNeighborhood_spatial_gap hp hz
      linarith)
    exact (contDiffOn_const.mul (h [])).add
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ => contDiffOn_const.mul (h [i])))

/-- The unit commutator kernel is smooth in its parameter. -/
theorem contDiffOn_caloricUnitCommutatorKernel (z : Vec d × ℝ) :
    ContDiffOn ℝ ∞ (fun p => caloricUnitCommutatorKernel p z)
      (caloricUnitCutoffNeighborhood d) :=
  (contDiffOn_caloricUnitCommutatorTimeKernel z).add
    (contDiffOn_caloricUnitCommutatorSpaceKernel z)

end QSH
