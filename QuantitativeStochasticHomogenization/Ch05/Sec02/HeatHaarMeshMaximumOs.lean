import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarMeshMaximum

/-!
# Stochastic bounds for the heat-Haar lattice maximum

The centered lattice maximum has a quadratic exponential bound at the heat scale.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The centered real lattice maximum has a quadratic stochastic bound. -/
theorem osBound_unitCubeHeatHaarMeshMaximumReal {d n : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) :
    OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ω => unitCubeHeatHaarMeshMaximumReal d n t ω -
        heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
          t ^ (-((d : ℝ) + 2) / 4) *
            (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1))) 2
      ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (4 * (heatHaarDimensionScale d *
        (2 : ℝ) ^ (-(n : ℤ)) * t ^ (-((d : ℝ) + 2) / 4)))) := by
  let A : ℝ := heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
    t ^ (-((d : ℝ) + 2) / 4)
  let B : ℝ := heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1)
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos (heatHaarDimensionScale_pos d) (by positivity)) (by positivity)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (heatHaarMeshShift_pos d).le (Real.sqrt_nonneg _)
  change OsBound _ (fun ω => unitCubeHeatHaarMeshMaximumReal d n t ω - A * B)
    2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (4 * A))
  refine osBound_of_tail ((measurable_unitCubeHeatHaarMeshMaximumReal d n t).sub measurable_const)
    (by norm_num) le_rfl (by positivity) ?_
  intro u hu
  have hu0 : 0 ≤ u := by linarith
  have hthreshold : 0 ≤ A * (B + 2 * u) := by positivity
  have hnum : 2 * Real.exp (-((2 * u) ^ 2)) ≤ Real.exp (-u ^ 2) := by
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have he : 2 ≤ Real.exp (u ^ 2) := by
      have := Real.add_one_le_exp (u ^ 2)
      linarith
    have heq : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
      rw [← Real.exp_add]
      simp only [neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
    have hsmall : 2 * Real.exp (-u ^ 2) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right he hpos.le
      nlinarith
    have hexp : Real.exp (-(2 * u ^ 2)) = Real.exp (-u ^ 2) * Real.exp (-u ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have htwo : 2 * Real.exp (-(2 * u ^ 2)) ≤ Real.exp (-u ^ 2) := by
      rw [hexp]
      have h := mul_nonneg (sub_nonneg.mpr hsmall) hpos.le
      nlinarith
    calc
      2 * Real.exp (-((2 * u) ^ 2)) ≤ 2 * Real.exp (-(2 * u ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg u]
      _ ≤ _ := htwo
  calc
    _ ≤ gaussSeq (DyadicHaarGlobalIndex d)
        {ω | ENNReal.ofReal (A * (B + 2 * u)) < unitCubeHeatHaarMeshMaximum d n t ω} := by
      apply measure_mono
      intro ω hω
      change u * (4 * A) ≤ unitCubeHeatHaarMeshMaximumReal d n t ω - A * B at hω
      change ENNReal.ofReal (A * (B + 2 * u)) < unitCubeHeatHaarMeshMaximum d n t ω
      by_cases htop : unitCubeHeatHaarMeshMaximum d n t ω = ∞
      · rw [htop]
        exact ENNReal.ofReal_lt_top
      · apply (ENNReal.ofReal_lt_iff_lt_toReal hthreshold htop).2
        change A * (B + 2 * u) < unitCubeHeatHaarMeshMaximumReal d n t ω
        nlinarith [mul_pos hA (show 0 < u by linarith)]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-((2 * u) ^ 2))) := by
      exact measure_unitCubeHeatHaarMeshMaximum_gt hd ht ht₁ (by positivity)
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ (2 : ℝ)))) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.rpow_two] using hnum

/-- A measurable continuum majorant built from the same Gaussian sample. -/
def unitCubeHeatHaarMeshMajorant (d n : ℕ) (t : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  unitCubeHeatHaarMeshMaximumReal d n t ω +
    unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω

/-- The continuum majorant is measurable. -/
theorem measurable_unitCubeHeatHaarMeshMajorant (d n : ℕ) (t : ℝ) :
    Measurable (unitCubeHeatHaarMeshMajorant d n t) :=
  (measurable_unitCubeHeatHaarMeshMaximumReal d n t).add
    (measurable_unitCubeHeatHaarMeshError d n t _)

/-- The majorant bounds all spatial points simultaneously almost surely. -/
theorem abs_unitCubeHeatHaarIncrement_le_meshMajorant_ae {d n : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d), ∀ x : Vec d,
      |unitCubeHeatHaarIncrement d n t x ω| ≤ unitCubeHeatHaarMeshMajorant d n t ω :=
  abs_unitCubeHeatHaarIncrement_le_meshMaximum_ae hd ht ht₁

/-- The centered continuum majorant has a dimension-only quadratic stochastic bound. -/
theorem osBound_unitCubeHeatHaarMeshMajorant (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : ℝ),
      (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t → t ≤ 1 →
      OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (fun ω => unitCubeHeatHaarMeshMajorant d n t ω -
          heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
            t ^ (-((d : ℝ) + 2) / 4) *
              (heatHaarMeshShift d * Real.sqrt ((n : ℝ) + 1))) 2
        (C * (2 : ℝ) ^ (-(n : ℝ)) * t ^ (-((d : ℝ) + 2) / 4)) := by
  obtain ⟨C, hC, hmesh⟩ := osBound_unitCubeHeatHaarMeshError d
  have hD := heatHaarDimensionScale_pos d
  refine ⟨(8 : ℝ) ^ (2 : ℝ)⁻¹ * (4 * heatHaarDimensionScale d) + C, by positivity, ?_⟩
  intro n t ht ht₁
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h := osBound_add (osBound_unitCubeHeatHaarMeshMaximumReal hd ht ht₁)
    (hmesh n t htpos ht₁) (by norm_num)
  have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]
    norm_cast
  convert h using 1
  · funext ω
    dsimp [unitCubeHeatHaarMeshMajorant]
    ring
  · rw [hpow]
    ring

end QSH.WhiteNoise
