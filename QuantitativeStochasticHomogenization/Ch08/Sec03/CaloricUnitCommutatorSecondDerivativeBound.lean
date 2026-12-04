import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSpatialDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSpatialFormula
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorDirectionalSmooth

/-!
# Second parameter derivatives of the unit commutator kernel

The first spatial parameter derivative has a uniformly bounded Fréchet
derivative on the cutoff neighborhood and unit data cylinder.
-/

open Set Filter
open scoped BigOperators Topology

noncomputable section

namespace QSH

/-- The derivative of every spatial parameter derivative is bounded uniformly in
both the coordinate and the data point. -/
theorem exists_norm_fderiv_fderiv_caloricUnitCommutatorKernel_space_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin d, ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ (ball 0 1 ×ˢ Ioc (-1 : ℝ) 0),
        ‖fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p‖ ≤ C := by
  classical
  choose C hC hbound using exists_norm_fderiv_caloricUnitShiftedCommutatorKernel_le d
  refine ⟨∑ i : Fin d, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i p hp z hz
  have he : (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
      (PDE.basisVec i, 0)) =ᶠ[𝓝 p]
      -(fun q => caloricUnitCommutatorSpatialKernel i q z) := by
    filter_upwards [(isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp] with q hq
    exact fderiv_caloricUnitCommutatorKernel_space i q z hq
  rw [he.fderiv_eq, fderiv_neg, norm_neg]
  have hb := hbound i p hp z hz
  change ‖fderiv ℝ (fun q => caloricUnitCommutatorSpatialKernel i q z) p‖ ≤ C i at hb
  exact hb.trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

end QSH
