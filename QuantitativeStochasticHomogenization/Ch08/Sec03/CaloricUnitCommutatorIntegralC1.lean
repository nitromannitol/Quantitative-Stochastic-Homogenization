import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorIntegralDerivative

/-!
# Continuous differentiability of the unit caloric commutator integral

The parameter derivative of the fixed-cylinder commutator integral is
continuous on the common cutoff neighborhood.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-- The actual derivative of the unit commutator integral is continuous on the
cutoff neighborhood. -/
theorem continuousOn_fderiv_caloricUnitCommutatorIntegral
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :
    ContinuousOn (fderiv ℝ (caloricUnitCommutatorIntegral w))
      (caloricUnitCutoffNeighborhood d) := by
  obtain ⟨C, _, hK⟩ := exists_norm_fderiv_caloricUnitCommutatorKernel_le d
  have hcont : ContinuousOn (fun p =>
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z • fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p)
      (caloricUnitCutoffNeighborhood d) := by
    apply continuousOn_of_dominated (bound := fun z => C * |w z|)
    · intro p hp
      exact hw.aestronglyMeasurable.smul
        (measurable_fderiv_caloricUnitCommutatorKernel p hp).aestronglyMeasurable
    · intro p hp
      filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
        measurableSet_Ioc)] with z hz
      rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
      exact mul_le_mul_of_nonneg_right (hK p hp z hz) (abs_nonneg _)
    · exact hw.abs.const_mul C
    · filter_upwards [] with z
      exact ((contDiffOn_caloricUnitCommutatorKernel z).continuousOn_fderiv_of_isOpen
        (isOpen_caloricUnitCutoffNeighborhood d) (by simp)).const_smul (w z)
  refine hcont.congr ?_
  intro p hp
  exact (hasFDerivAt_caloricUnitCommutatorIntegral hw hp).fderiv

/-- The unit commutator integral is continuously differentiable on the cutoff
neighborhood. -/
theorem contDiffOn_caloricUnitCommutatorIntegral
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :
    ContDiffOn ℝ 1 (caloricUnitCommutatorIntegral w) (caloricUnitCutoffNeighborhood d) := by
  change ContDiffOn ℝ (0 + 1) (caloricUnitCommutatorIntegral w)
    (caloricUnitCutoffNeighborhood d)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_caloricUnitCutoffNeighborhood d)).2
  refine ⟨?_, by simp, contDiffOn_zero.mpr (continuousOn_fderiv_caloricUnitCommutatorIntegral hw)⟩
  intro p hp
  exact (hasFDerivAt_caloricUnitCommutatorIntegral hw hp).differentiableAt.differentiableWithinAt

end QSH
