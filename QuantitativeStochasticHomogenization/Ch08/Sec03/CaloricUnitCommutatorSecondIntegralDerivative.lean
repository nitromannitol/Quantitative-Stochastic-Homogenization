import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorIntegralDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSecondDerivativeBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSecondDerivativeMeasurable

/-!
# Second parameter derivatives of the unit commutator integral

Spatial derivatives of the fixed-cylinder commutator integral are differentiable
on the cutoff neighborhood, with bounds in terms of the integral of the datum.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-- The differentiated spatial kernel is integrable against the datum. -/
theorem integrable_fderiv_fderiv_caloricUnitCommutatorKernel_space
    {C : ℝ} (hK : ∀ i : Fin d, ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p‖ ≤ C)
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (i : Fin d) {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    IntegrableOn (fun z => w z • fderiv ℝ
      (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
        (PDE.basisVec i, 0)) p) (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
  refine (hw.abs.const_mul C).mono'
    (hw.aestronglyMeasurable.smul
      (measurable_fderiv_fderiv_caloricUnitCommutatorKernel_space i p hp).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
    measurableSet_Ioc)] with z hz
  rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
  exact mul_le_mul_of_nonneg_right (hK i p hp z hz) (abs_nonneg _)

/-- Evaluation of the first derivative commutes with the fixed-cylinder integral. -/
theorem fderiv_caloricUnitCommutatorIntegral_space
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (i : Fin d) {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    fderiv ℝ (caloricUnitCommutatorIntegral w) p (PDE.basisVec i, 0) =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z * fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p (PDE.basisVec i, 0) := by
  obtain ⟨C, _, hK⟩ := exists_norm_fderiv_caloricUnitCommutatorKernel_le d
  have hi := integrable_fderiv_caloricUnitCommutatorKernel hK hw hp
  rw [(hasFDerivAt_caloricUnitCommutatorIntegral hw hp).fderiv,
    ContinuousLinearMap.integral_apply hi]
  simp only [smul_apply, smul_eq_mul]

/-- A spatial derivative of the commutator integral has the differentiated
fixed-cylinder integral as its Fréchet derivative. -/
theorem hasFDerivAt_fderiv_caloricUnitCommutatorIntegral_space
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (i : Fin d) {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    HasFDerivAt (fun q => fderiv ℝ (caloricUnitCommutatorIntegral w) q (PDE.basisVec i, 0))
      (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z • fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p) p := by
  obtain ⟨C₀, _, hK₀⟩ := exists_norm_fderiv_caloricUnitCommutatorKernel_le d
  obtain ⟨C, _, hK⟩ := exists_norm_fderiv_fderiv_caloricUnitCommutatorKernel_space_le d
  have hm (q : Vec d × ℝ) (hq : q ∈ caloricUnitCutoffNeighborhood d) :
      AEStronglyMeasurable (fun z => w z *
        fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q (PDE.basisVec i, 0))
        (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
    exact hw.aestronglyMeasurable.mul
      (((ContinuousLinearMap.measurable_apply (PDE.basisVec i, 0)).comp
        (measurable_fderiv_caloricUnitCommutatorKernel q hq)).aestronglyMeasurable)
  have hi : IntegrableOn (fun z => w z *
      fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) p (PDE.basisVec i, 0))
      (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (PDE.basisVec i, 0)).integrable_comp
      (integrable_fderiv_caloricUnitCommutatorKernel hK₀ hw hp)
    change Integrable _ (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, smul_eq_mul] using h
  have hd : HasFDerivAt (fun q => ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
      w z * fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q (PDE.basisVec i, 0))
      (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z • fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun q z => w z • fderiv ℝ
        (fun r => fderiv ℝ (fun s => caloricUnitCommutatorKernel s z) r
          (PDE.basisVec i, 0)) q)
      (bound := fun z => C * |w z|)
      ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp)
      (Filter.eventually_of_mem ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp) hm)
      hi (hw.aestronglyMeasurable.smul
        (measurable_fderiv_fderiv_caloricUnitCommutatorKernel_space i p hp).aestronglyMeasurable) ?_
      (hw.abs.const_mul C) ?_
    · filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
        measurableSet_Ioc)] with z hz q hq
      rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
      exact mul_le_mul_of_nonneg_right (hK i q hq z hz) (abs_nonneg _)
    · filter_upwards [] with z q hq
      have hdiff : DifferentiableAt ℝ
          (fun r => fderiv ℝ (fun s => caloricUnitCommutatorKernel s z) r (PDE.basisVec i, 0)) q :=
        (((contDiffOn_fderiv_caloricUnitCommutatorKernel_apply z (PDE.basisVec i, 0)).differentiableOn
          (by simp) q hq).differentiableAt ((isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hq))
      exact hdiff.hasFDerivAt.const_mul (w z)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_caloricUnitCutoffNeighborhood d).mem_nhds hp] with q hq
  exact fderiv_caloricUnitCommutatorIntegral_space hw i hq

/-- A dimension-only constant bounds the second parameter derivative by the
integral of the absolute datum. -/
theorem exists_norm_fderiv_fderiv_caloricUnitCommutatorIntegral_space_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ),
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ i : Fin d, ∀ p ∈ caloricUnitCutoffNeighborhood d,
        IntegrableOn (fun z => w z • fderiv ℝ
          (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
            (PDE.basisVec i, 0)) p) (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) ∧
        ‖fderiv ℝ (fun q => fderiv ℝ (caloricUnitCommutatorIntegral w) q
          (PDE.basisVec i, 0)) p‖ ≤
          C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| := by
  obtain ⟨B, hB, hK⟩ := exists_norm_fderiv_fderiv_caloricUnitCommutatorKernel_space_le d
  have hK' : ∀ i : Fin d, ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p‖ ≤ B + 1 := by
    intro i p hp z hz
    exact (hK i p hp z hz).trans (by linarith)
  refine ⟨B + 1, by linarith, ?_⟩
  intro w hw i p hp
  have hi := integrable_fderiv_fderiv_caloricUnitCommutatorKernel_space hK' hw i hp
  refine ⟨hi, ?_⟩
  rw [(hasFDerivAt_fderiv_caloricUnitCommutatorIntegral_space hw i hp).fderiv]
  calc
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖w z • fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, (B + 1) * |w z| := by
      apply integral_mono_ae hi.norm (hw.abs.const_mul (B + 1))
      filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
        measurableSet_Ioc)] with z hz
      rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
      exact mul_le_mul_of_nonneg_right (hK' i p hp z hz) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- The second parameter derivative of the commutator integral is continuous. -/
theorem continuousOn_fderiv_fderiv_caloricUnitCommutatorIntegral_space
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) (i : Fin d) :
    ContinuousOn (fderiv ℝ (fun q => fderiv ℝ (caloricUnitCommutatorIntegral w) q
      (PDE.basisVec i, 0))) (caloricUnitCutoffNeighborhood d) := by
  obtain ⟨C, _, hK⟩ := exists_norm_fderiv_fderiv_caloricUnitCommutatorKernel_space_le d
  have hcont : ContinuousOn (fun p =>
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z • fderiv ℝ (fun q => fderiv ℝ (fun r => caloricUnitCommutatorKernel r z) q
          (PDE.basisVec i, 0)) p) (caloricUnitCutoffNeighborhood d) := by
    apply continuousOn_of_dominated (bound := fun z => C * |w z|)
    · intro p hp
      exact hw.aestronglyMeasurable.smul
        (measurable_fderiv_fderiv_caloricUnitCommutatorKernel_space i p hp).aestronglyMeasurable
    · intro p hp
      filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
        measurableSet_Ioc)] with z hz
      rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
      exact mul_le_mul_of_nonneg_right (hK i p hp z hz) (abs_nonneg _)
    · exact hw.abs.const_mul C
    · filter_upwards [] with z
      exact ((contDiffOn_fderiv_caloricUnitCommutatorKernel_apply z (PDE.basisVec i, 0)).continuousOn_fderiv_of_isOpen (isOpen_caloricUnitCutoffNeighborhood d) (by simp)).const_smul (w z)
  refine hcont.congr ?_
  intro p hp
  exact (hasFDerivAt_fderiv_caloricUnitCommutatorIntegral_space hw i hp).fderiv

/-- Each spatial derivative of the commutator integral is continuously differentiable. -/
theorem contDiffOn_fderiv_caloricUnitCommutatorIntegral_space
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) (i : Fin d) :
    ContDiffOn ℝ 1 (fun q => fderiv ℝ (caloricUnitCommutatorIntegral w) q
      (PDE.basisVec i, 0)) (caloricUnitCutoffNeighborhood d) := by
  change ContDiffOn ℝ (0 + 1) (fun q => fderiv ℝ (caloricUnitCommutatorIntegral w) q
    (PDE.basisVec i, 0)) (caloricUnitCutoffNeighborhood d)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_caloricUnitCutoffNeighborhood d)).2
  refine ⟨?_, by simp, contDiffOn_zero.mpr
    (continuousOn_fderiv_fderiv_caloricUnitCommutatorIntegral_space hw i)⟩
  intro p hp
  exact (hasFDerivAt_fderiv_caloricUnitCommutatorIntegral_space hw i hp).differentiableAt.differentiableWithinAt

end QSH
