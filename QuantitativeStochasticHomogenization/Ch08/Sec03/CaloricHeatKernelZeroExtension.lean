import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOffDiagonalHeatKernel
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Zero extension of spatial heat kernel derivatives

Away from the spatial origin, every spatial derivative of the heat kernel extends
continuously to zero time by setting it equal to zero at nonpositive times.
-/

noncomputable section

open Filter
open scoped Topology

namespace QSH

variable {d : ℕ}

/-- The spatial derivative of the heat kernel, extended by zero at nonpositive times. -/
def heatKernelDerivativeZeroExtension {k : ℕ} (β : Fin d → Fin (k + 1))
    (p : ℝ × Vec d) : ℝ :=
  if 0 < p.1 then multiIndexDerivative β (euclideanHeatKernel p.1) p.2 else 0

private theorem exists_eventually_norm_heatKernelDerivativeZeroExtension_le_pow
    {k : ℕ} (β : Fin d → Fin (k + 1)) (m : ℕ) {z₀ : Vec d} (hz₀ : 0 < euclideanNorm z₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℝ × Vec d in 𝓝 (0, z₀),
      ‖heatKernelDerivativeZeroExtension β p‖ ≤ C * |p.1| ^ m := by
  have hnorm : Continuous (fun p : ℝ × Vec d => euclideanNorm p.2) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hsep : ∀ᶠ p : ℝ × Vec d in 𝓝 (0, z₀),
      euclideanNorm z₀ / 2 ≤ euclideanNorm p.2 := by
    have h : {p : ℝ × Vec d | euclideanNorm z₀ / 2 < euclideanNorm p.2} ∈
        𝓝 (0, z₀) := (isOpen_lt continuous_const hnorm).mem_nhds
      (show euclideanNorm z₀ / 2 < euclideanNorm z₀ by linarith)
    filter_upwards [h] with p hp
    exact le_of_lt hp
  have ht : ∀ᶠ p : ℝ × Vec d in 𝓝 (0, z₀), p.1 ≤ 1 := by
    have h : {p : ℝ × Vec d | p.1 < 1} ∈ 𝓝 (0, z₀) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h] with p hp
    exact le_of_lt hp
  obtain ⟨C, hC, hbound⟩ :=
    abs_multiIndexDerivative_euclideanHeatKernel_le_pow_of_norm_ge β m
      (show 0 < euclideanNorm z₀ / 2 by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsep, ht] with p hp htime
  by_cases hpos : 0 < p.1
  · simpa only [heatKernelDerivativeZeroExtension, hpos, ite_true, Real.norm_eq_abs,
      abs_of_pos hpos] using hbound p.1 hpos htime p.2 hp
  · simp only [heatKernelDerivativeZeroExtension, hpos, ite_false, norm_zero]
    exact mul_nonneg hC (pow_nonneg (abs_nonneg _) _)

/-- The zero extension is jointly continuous at zero time away from the spatial origin. -/
theorem continuousAt_heatKernelDerivativeZeroExtension_zero {k : ℕ}
    (β : Fin d → Fin (k + 1)) {z₀ : Vec d} (hz₀ : 0 < euclideanNorm z₀) :
    ContinuousAt (heatKernelDerivativeZeroExtension β) (0, z₀) := by
  obtain ⟨C, _, hmajor⟩ := exists_eventually_norm_heatKernelDerivativeZeroExtension_le_pow β 1 hz₀
  have hlim : Tendsto (fun p : ℝ × Vec d => C * |p.1|) (𝓝 (0, z₀)) (𝓝 0) := by
    have h : Continuous (fun p : ℝ × Vec d => C * |p.1|) := by fun_prop
    simpa only [ContinuousAt, Prod.fst, abs_zero, mul_zero] using h.continuousAt (x := (0, z₀))
  have hzero : Tendsto (heatKernelDerivativeZeroExtension β) (𝓝 (0, z₀)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa only [pow_one] using hmajor) hlim
  simpa only [ContinuousAt, heatKernelDerivativeZeroExtension, Prod.fst, lt_self_iff_false,
    ite_false] using hzero

/-- Away from the spatial origin, the zero extension has zero derivative at zero time. -/
theorem hasFDerivAt_heatKernelDerivativeZeroExtension_zero {k : ℕ}
    (β : Fin d → Fin (k + 1)) {z₀ : Vec d} (hz₀ : 0 < euclideanNorm z₀) :
    HasFDerivAt (heatKernelDerivativeZeroExtension β)
      (0 : (ℝ × Vec d) →L[ℝ] ℝ) (0, z₀) := by
  obtain ⟨C, hC, hmajor⟩ := exists_eventually_norm_heatKernelDerivativeZeroExtension_le_pow β 2 hz₀
  have hbig : (heatKernelDerivativeZeroExtension β) =O[𝓝 (0, z₀)]
      (fun p : ℝ × Vec d => ‖p - (0, z₀)‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hmajor] with p hp
    have htime : |p.1| ≤ ‖p - (0, z₀)‖ := by
      have h := norm_fst_le (p - (0, z₀))
      change ‖p.1 - (0 : ℝ)‖ ≤ ‖p - (0, z₀)‖ at h
      simpa only [sub_zero, Real.norm_eq_abs] using h
    have hsq := pow_le_pow_left₀ (abs_nonneg p.1) htime 2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p - (0, z₀)‖)] using
      hp.trans (mul_le_mul_of_nonneg_left hsq hC)
  exact hbig.hasFDerivAt (n := 2) (by norm_num)

end QSH
