import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTruncatedBackwardKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for the backward time cutoff

An integrable function supported almost everywhere before the pole is recovered
in the limit as the temporal cutoff is removed.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace QSH

/-- The backward time cutoff takes values in the unit interval. -/
theorem backwardKernelTimeCutoff_mem_Icc (τ ε s : ℝ) :
    backwardKernelTimeCutoff τ ε s ∈ Icc 0 1 := by
  have h₀ := Real.smoothTransition.nonneg ((s - (τ - ε)) / (ε / 2))
  have h₁ := Real.smoothTransition.le_one ((s - (τ - ε)) / (ε / 2))
  unfold backwardKernelTimeCutoff
  exact ⟨by linarith, by linarith⟩

/-- Multiplication by the time cutoff does not increase the norm. -/
theorem norm_backwardKernelTimeCutoff_mul_le (τ ε s a : ℝ) :
    ‖backwardKernelTimeCutoff τ ε s * a‖ ≤ ‖a‖ := by
  have h := backwardKernelTimeCutoff_mem_Icc τ ε s
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h.1]
  calc
    backwardKernelTimeCutoff τ ε s * ‖a‖ ≤ 1 * ‖a‖ :=
      mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
    _ = ‖a‖ := one_mul _

/-- The cutoff preserves integrability. -/
theorem integrable_backwardKernelTimeCutoff_mul {E : Type*} [MeasurableSpace E]
    (μ : Measure (E × ℝ)) (F : E × ℝ → ℝ) (hF : Integrable F μ) (τ ε : ℝ) :
    Integrable (fun z => backwardKernelTimeCutoff τ ε z.2 * F z) μ := by
  have hm : Measurable (fun z : E × ℝ => backwardKernelTimeCutoff τ ε z.2) :=
    (contDiff_backwardKernelTimeCutoff τ ε).continuous.measurable.comp measurable_snd
  exact hF.norm.mono' (hm.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (Eventually.of_forall fun z => norm_backwardKernelTimeCutoff_mul_le τ ε z.2 (F z))

/-- Removing the backward time cutoff recovers the integral before the pole. -/
theorem tendsto_integral_backwardKernelTimeCutoff_mul {E : Type*} [MeasurableSpace E]
    (μ : Measure (E × ℝ)) (F : E × ℝ → ℝ) (hF : Integrable F μ) (τ : ℝ)
    (hτ : ∀ᵐ z ∂μ, z.2 < τ) :
    Tendsto (fun ε : ℝ => ∫ z, backwardKernelTimeCutoff τ ε z.2 * F z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, F z ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
  · exact Eventually.of_forall fun ε =>
      (integrable_backwardKernelTimeCutoff_mul μ F hF τ ε).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun z =>
      norm_backwardKernelTimeCutoff_mul_le τ ε z.2 (F z)
  · exact hF.norm
  · filter_upwards [hτ] with z hz
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, backwardKernelTimeCutoff τ ε z.2 * F z = F z := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz)] with ε hε
      rw [backwardKernelTimeCutoff_eq_one τ ε z.2 hε.1 (by linarith [hε.2]), one_mul]
    exact (tendsto_congr' heq).2 tendsto_const_nhds

end QSH
