import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOffDiagonalHeatKernel

/-!
# Zero extension of spatial heat kernel derivatives

Away from the spatial origin, every spatial derivative of the heat kernel extends
continuously to zero time by setting it equal to zero at nonpositive times.
-/

noncomputable section

open Filter

namespace QSH

variable {d : ℕ}

/-- The spatial derivative of the heat kernel, extended by zero at nonpositive times. -/
def heatKernelDerivativeZeroExtension {k : ℕ} (β : Fin d → Fin (k + 1))
    (p : ℝ × Vec d) : ℝ :=
  if 0 < p.1 then multiIndexDerivative β (euclideanHeatKernel p.1) p.2 else 0

/-- The zero extension is jointly continuous at zero time away from the spatial origin. -/
theorem continuousAt_heatKernelDerivativeZeroExtension_zero {k : ℕ}
    (β : Fin d → Fin (k + 1)) {z₀ : Vec d} (hz₀ : 0 < euclideanNorm z₀) :
    ContinuousAt (heatKernelDerivativeZeroExtension β) (0, z₀) := by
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
    abs_multiIndexDerivative_euclideanHeatKernel_le_pow_of_norm_ge β 1
      (show 0 < euclideanNorm z₀ / 2 by positivity)
  have hmajor : ∀ᶠ p : ℝ × Vec d in 𝓝 (0, z₀),
      ‖heatKernelDerivativeZeroExtension β p‖ ≤ C * |p.1| := by
    filter_upwards [hsep, ht] with p hp ht
    by_cases hpos : 0 < p.1
    · simpa only [heatKernelDerivativeZeroExtension, hpos, if_true, Real.norm_eq_abs,
        pow_one, abs_of_pos hpos] using hbound p.1 hpos ht p.2 hp
    · simp only [heatKernelDerivativeZeroExtension, hpos, if_false, norm_zero]
      exact mul_nonneg hC (abs_nonneg _)
  have hlim : Tendsto (fun p : ℝ × Vec d => C * |p.1|) (𝓝 (0, z₀)) (𝓝 0) := by
    have h : Continuous (fun p : ℝ × Vec d => C * |p.1|) := by fun_prop
    simpa only [Prod.fst, abs_zero, mul_zero] using h.continuousAt (x := (0, z₀))
  have hzero : Tendsto (heatKernelDerivativeZeroExtension β) (𝓝 (0, z₀)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hmajor hlim
  simpa only [ContinuousAt, heatKernelDerivativeZeroExtension, Prod.fst, lt_self_iff_false,
    if_false] using hzero

end QSH
