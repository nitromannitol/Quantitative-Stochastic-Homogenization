import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorFubini
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorDerivativeBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorDerivativeMeasurable
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivative of the unit caloric commutator integral

The parameter derivative passes through the unit-cylinder integral, and its
norm is controlled by the integral of the absolute datum.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-- A uniform derivative bound makes the derivative integrand integrable. -/
theorem integrable_fderiv_caloricUnitCommutatorKernel
    {C : ℝ} (hK : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p‖ ≤ C)
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    IntegrableOn (fun z => w z • fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p)
      (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
  refine (hw.abs.const_mul C).mono'
    (hw.aestronglyMeasurable.smul
      (measurable_fderiv_caloricUnitCommutatorKernel p hp).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
    measurableSet_Ioc)] with z hz
  rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
  exact mul_le_mul_of_nonneg_right (hK p hp z hz) (abs_nonneg _)

/-- The Fréchet derivative of the commutator integral is the integral of the actual
parameter derivative of the kernel. -/
theorem hasFDerivAt_caloricUnitCommutatorIntegral
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    HasFDerivAt (caloricUnitCommutatorIntegral w)
      (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z • fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p) p := by
  obtain ⟨C₀, _, hK₀⟩ := exists_abs_caloricUnitCommutatorKernel_le d
  obtain ⟨C, _, hK⟩ := exists_norm_fderiv_caloricUnitCommutatorKernel_le d
  have hm (q : Vec d × ℝ) :
      AEStronglyMeasurable (fun z => w z * caloricUnitCommutatorKernel q z)
        (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
    have hk : Measurable (fun z => caloricUnitCommutatorKernel q z) :=
      measurable_caloricUnitCommutatorKernel.comp (measurable_const.prodMk measurable_id)
    exact hw.aestronglyMeasurable.mul hk.aestronglyMeasurable
  unfold caloricUnitCommutatorIntegral
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q z => w z • fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q)
    (bound := fun z => C * |w z|)
    ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp)
    (Eventually.of_forall hm) (integrable_caloricUnitCommutatorKernel hK₀ hw hp)
    (hw.aestronglyMeasurable.smul
      (measurable_fderiv_caloricUnitCommutatorKernel p hp).aestronglyMeasurable) ?_
    (hw.abs.const_mul C) ?_
  · filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
      measurableSet_Ioc)] with z hz q hq
    rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
    exact mul_le_mul_of_nonneg_right (hK q hq z hz) (abs_nonneg _)
  · filter_upwards [] with z q hq
    have hd : DifferentiableAt ℝ (fun r => caloricUnitCommutatorKernel r z) q :=
      ((contDiffOn_caloricUnitCommutatorKernel z).differentiableOn (by simp) q hq)
        .differentiableAt ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hq)
    exact hd.hasFDerivAt.const_mul (w z)

/-- A positive constant controls the norm of the derivative by the absolute datum. -/
theorem exists_norm_fderiv_caloricUnitCommutatorIntegral_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ),
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ p ∈ caloricUnitCutoffNeighborhood d,
        IntegrableOn (fun z => w z • fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p)
          (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) ∧
        ‖fderiv ℝ (caloricUnitCommutatorIntegral w) p‖ ≤
          C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| := by
  obtain ⟨B, hB, hK⟩ := exists_norm_fderiv_caloricUnitCommutatorKernel_le d
  have hK' : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p‖ ≤ B + 1 := by
    intro p hp z hz
    exact (hK p hp z hz).trans (by linarith)
  refine ⟨B + 1, by linarith, ?_⟩
  intro w hw p hp
  have hi := integrable_fderiv_caloricUnitCommutatorKernel hK' hw hp
  refine ⟨hi, ?_⟩
  rw [(hasFDerivAt_caloricUnitCommutatorIntegral hw hp).fderiv]
  calc
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖w z • fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, (B + 1) * |w z| := by
      apply integral_mono_ae hi.norm (hw.abs.const_mul (B + 1))
      filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
        measurableSet_Ioc)] with z hz
      rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
      exact mul_le_mul_of_nonneg_right (hK' p hp z hz) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

end QSH
