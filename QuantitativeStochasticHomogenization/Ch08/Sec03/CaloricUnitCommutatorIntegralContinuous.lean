import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorFubini
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelSmooth

/-!
# Continuity of the unit caloric commutator integral

An integrable datum gives a continuous commutator integral on the common
cutoff neighborhood, and hence on each inner spatial slice.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-- The unit commutator integral is continuous on the cutoff neighborhood. -/
theorem continuousOn_caloricUnitCommutatorIntegral
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :
    ContinuousOn (caloricUnitCommutatorIntegral w) (caloricUnitCutoffNeighborhood d) := by
  obtain ⟨C, _, hK⟩ := exists_abs_caloricUnitCommutatorKernel_le d
  unfold caloricUnitCommutatorIntegral
  apply continuousOn_of_dominated (bound := fun z => C * |w z|)
  · intro p _
    have hm : Measurable (fun z => caloricUnitCommutatorKernel p z) :=
      measurable_caloricUnitCommutatorKernel.comp (measurable_const.prodMk measurable_id)
    exact hw.aestronglyMeasurable.mul hm.aestronglyMeasurable
  · intro p hp
    filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
      measurableSet_Ioc)] with z hz
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hK p hp z hz) (abs_nonneg _)
  · exact hw.abs.const_mul C
  · filter_upwards [] with z
    exact (contDiffOn_caloricUnitCommutatorKernel z).continuousOn.const_mul (w z)

/-- At an inner time, the unit commutator integral is continuous on the inner ball. -/
theorem continuousOn_caloricUnitCommutatorIntegral_spatial
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0) :
    ContinuousOn (fun x => caloricUnitCommutatorIntegral w (x, τ))
      (ball (0 : Vec d) (1 / 2)) := by
  apply (continuousOn_caloricUnitCommutatorIntegral hw).comp'
    (continuous_id.prodMk continuous_const).continuousOn
  intro x hx
  exact mem_caloricUnitCutoffNeighborhood hx hτ

end QSH
