import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarTimeSumBound

/-!
# Stochastic bound for the finite heat-time sum

The quadratic stochastic errors add at the heat scale, and the finite scale
sum yields a positive decay exponent.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace QSH.WhiteNoise

/-- The deterministic center of the finite majorant sum. -/
def unitCubeHeatHaarTimeCenter (d n : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * n), heatHaarTimeWeight α k *
    (heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
      (heatHaarTime k) ^ (-((d : ℝ) + 2) / 4) *
        (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1)))

/-- The weight and heat scale combine into the summand of the finite scale estimate. -/
theorem heatHaarTime_weighted_scale (d n k : ℕ) (α : ℝ) :
    heatHaarTimeWeight α k * ((2 : ℝ) ^ (-(n : ℝ)) *
      (heatHaarTime k) ^ (-((d : ℝ) + 2) / 4)) =
    (2 : ℝ) ^ (-(n : ℝ)) *
      (2 : ℝ) ^ ((1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2) := by
  unfold heatHaarTimeWeight heatHaarTime
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (2 : ℝ) ^ (-(α * ((k : ℝ) + 1) / 2)) *
      ((2 : ℝ) ^ (-(n : ℝ)) *
        (2 : ℝ) ^ (-((k : ℝ) + 1) * (-((d : ℝ) + 2) / 4))) =
      (2 : ℝ) ^ (-(n : ℝ)) * ((2 : ℝ) ^ (-(α * ((k : ℝ) + 1) / 2)) *
        (2 : ℝ) ^ (-((k : ℝ) + 1) * (-((d : ℝ) + 2) / 4))) by ring]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

/-- The centered finite sum has a quadratic stochastic bound at the decay scale. -/
theorem osBound_unitCubeHeatHaarTimeMajorantSum (d : ℕ) (hd : 0 < d)
    (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (fun ω => unitCubeHeatHaarTimeMajorantSum d n α ω -
          unitCubeHeatHaarTimeCenter d n α) 2
        (C * (2 : ℝ) ^ (-(min (α - (d : ℝ) / 2) 1 / 2) * (n : ℝ))) := by
  obtain ⟨C, hC, hCbound⟩ := osBound_unitCubeHeatHaarMeshMajorant d hd
  let β : ℝ := min (α - (d : ℝ) / 2) 1
  have hβ : 0 < β := lt_min (sub_pos.mpr hα) one_pos
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (4 / (β * Real.log 2)), by positivity, ?_⟩
  intro n hn
  have hne : (Finset.range (2 * n)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum := osBound_finset_sum (Finset.range (2 * n)) hne (by norm_num : (1 : ℝ) ≤ 2)
    (fun k hk => ((hCbound n (heatHaarTime k) (heatHaarTime_mem n k hk).1
      (heatHaarTime_mem n k hk).2).const_mul
        (show 0 < heatHaarTimeWeight α k by unfold heatHaarTimeWeight; positivity)))
  have hscale :
      (∑ k ∈ Finset.range (2 * n), heatHaarTimeWeight α k *
        (C * (2 : ℝ) ^ (-(n : ℝ)) * (heatHaarTime k) ^ (-((d : ℝ) + 2) / 4))) ≤
      C * (4 / (β * Real.log 2)) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ)) := by
    calc
      _ = C * ((2 : ℝ) ^ (-(n : ℝ)) *
          ∑ k ∈ Finset.range (2 * n),
            (2 : ℝ) ^ ((1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← heatHaarTime_weighted_scale]
        ring
      _ ≤ C * (4 / (β * Real.log 2) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (heatScaleSum_le d α hα n) hC.le
      _ = _ := by ring
  have h := hsum.mono_scale hscale
  convert h using 1
  funext ω
  simp only [unitCubeHeatHaarTimeMajorantSum, unitCubeHeatHaarTimeCenter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring


/-- The deterministic center has the same decay with a square-root level factor. -/
theorem unitCubeHeatHaarTimeCenter_le (d : ℕ) (α : ℝ)
    (hα : (d : ℝ) / 2 < α) (n : ℕ) :
    unitCubeHeatHaarTimeCenter d n α ≤
      (heatHaarDimensionScale d * heatHaarMeshShift d *
        (4 / (min (α - (d : ℝ) / 2) 1 * Real.log 2))) *
        Real.sqrt ((n : ℝ) + 1) *
          (2 : ℝ) ^ (-(min (α - (d : ℝ) / 2) 1 / 2) * (n : ℝ)) := by
  let β : ℝ := min (α - (d : ℝ) / 2) 1
  have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]
    norm_cast
  have hfactor : 0 ≤ heatHaarDimensionScale d *
      (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1)) := by
    exact mul_nonneg (heatHaarDimensionScale_pos d).le
      (mul_nonneg (heatHaarMeshShift_pos d).le (Real.sqrt_nonneg _))
  calc
    _ = (heatHaarDimensionScale d * (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1))) *
        ((2 : ℝ) ^ (-(n : ℝ)) * ∑ k ∈ Finset.range (2 * n),
          (2 : ℝ) ^ ((1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2)) := by
      unfold unitCubeHeatHaarTimeCenter
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← heatHaarTime_weighted_scale, hpow]
      ring
    _ ≤ (heatHaarDimensionScale d * (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1))) *
        (4 / (β * Real.log 2) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (heatScaleSum_le d α hα n) hfactor
    _ = _ := by dsimp [β]; ring

end QSH.WhiteNoise
