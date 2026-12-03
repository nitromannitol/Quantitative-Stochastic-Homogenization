import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelSmooth

/-!
# Smooth directional derivatives of the caloric commutator kernel

The parameter derivatives of the unit commutator kernel remain smooth on the
cutoff neighborhood for every fixed integration point and direction.
-/

open scoped ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A fixed parameter direction of the actual commutator kernel is smooth. -/
theorem contDiffOn_fderiv_caloricUnitCommutatorKernel_apply
    (z v : Vec d × ℝ) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p v)
      (caloricUnitCutoffNeighborhood d) := by
  exact ((contDiffOn_caloricUnitCommutatorKernel z).fderiv_of_isOpen
    (isOpen_caloricUnitCutoffNeighborhood d) (by simp)).clm_apply contDiffOn_const

end QSH
