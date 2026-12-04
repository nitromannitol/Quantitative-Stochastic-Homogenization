import QuantitativeStochasticHomogenization.Ch05.Sec02.CanonicalHeatHaar
import QuantitativeStochasticHomogenization.Ch05.Sec02.SpatialGaussianSum

/-!
# Lattice tails for heat-Haar increments

The spatial Gaussian envelope controls the tails at lattice points.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The spatially compensated stochastic scale at a point. -/
def heatHaarCompensatedScale (d n : ℕ) (t : ℝ) (y : Vec d) : ℝ :=
  ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * Real.sqrt (heatHaarVarianceEnvelope d (n : ℤ) t y))) *
    Real.exp ((max (‖y‖ - 1) 0) ^ 2 / (128 * t))

/-- At a fixed point the spatially compensated scale has a Gaussian tail with an
additional Gaussian factor in the distance from the unit cube. -/
theorem measure_unitCubeHeatHaarIncrement_le_compensated {d n : ℕ} {t u : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1)
    (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t) (hu : 1 ≤ u) (y : Vec d) :
    gaussSeq (DyadicHaarGlobalIndex d)
      {ω | heatHaarCompensatedScale d n t y * u ≤ |unitCubeHeatHaarIncrement d n t y ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2) *
        Real.exp (-((max (‖y‖ - 1) 0) ^ 2) / 64)) := by
  let v : ℝ := (max (‖y‖ - 1) 0) ^ 2 / (64 * t)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu0 : 0 ≤ u := by linarith
  have hvhalf : (max (‖y‖ - 1) 0) ^ 2 / (128 * t) = v / 2 := by
    dsimp [v]; ring
  have hexp : Real.exp (v / 2) ^ 2 = Real.exp v := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hvbound : (max (‖y‖ - 1) 0) ^ 2 / 64 ≤ v := by
    dsimp [v]
    have hsq : 0 ≤ (max (‖y‖ - 1) 0) ^ 2 := sq_nonneg _
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) (by positivity : 0 < 64 * t)).2
    nlinarith
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hexpbound : 1 + v ≤ Real.exp v := by simpa [add_comm] using Real.add_one_le_exp v
  have hprod : u ^ 2 + (max (‖y‖ - 1) 0) ^ 2 / 64 ≤
      (u * Real.exp (v / 2)) ^ 2 := by
    rw [mul_pow, hexp]
    nlinarith [mul_nonneg (show 0 ≤ u ^ 2 - 1 by linarith) hv,
      mul_nonneg (sq_nonneg u) (show 0 ≤ Real.exp v - (1 + v) by linarith)]
  have hos := (integrable_and_osBound_abs_unitCubeHeatHaarIncrement ht hs y).2
  have htail := hos.measureReal_ge_le (x := u * Real.exp (v / 2)) (by positivity)
  have hevent : {ω | heatHaarCompensatedScale d n t y * u ≤
      |unitCubeHeatHaarIncrement d n t y ω|} =
      {ω | ((8 : ℝ) ^ (2 : ℝ)⁻¹ *
        (2 * Real.sqrt (heatHaarVarianceEnvelope d (n : ℤ) t y))) *
        (u * Real.exp (v / 2)) ≤ |unitCubeHeatHaarIncrement d n t y ω|} := by
    rw [heatHaarCompensatedScale, hvhalf]
    congr 1
    funext ω
    congr 1
    ring
  rw [hevent]
  calc
    _ = ENNReal.ofReal ((gaussSeq (DyadicHaarGlobalIndex d)).real _) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-((u * Real.exp (v / 2)) ^ 2))) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.rpow_two] using htail
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u ^ 2) *
        Real.exp (-((max (‖y‖ - 1) 0) ^ 2) / 64)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      linarith

/-- The dimension-only coefficient of the heat-Haar variance envelope. -/
def heatHaarDimensionVariance (d : ℕ) : ℝ :=
  (((Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0)).card : ℝ) + 1) *
    (heatKernelOscillationConst d + 1) ^ 2 *
    (heatKernelCellSumConst d * ((4 * Real.pi * 8) ^ (-(d : ℝ) / 2) *
      (2 : ℝ) ^ ((d : ℝ) / 2)))

/-- The deterministic prefactor in the quadratic heat-Haar tail. -/
def heatHaarDimensionScale (d : ℕ) : ℝ :=
  (8 : ℝ) ^ (2 : ℝ)⁻¹ * 2 * Real.sqrt (heatHaarDimensionVariance d)

/-- The compensated scale separates into dimension, dyadic level and heat time. -/
theorem heatHaarCompensatedScale_eq {d n : ℕ} {t : ℝ} (ht : 0 < t) (y : Vec d) :
    heatHaarCompensatedScale d n t y = heatHaarDimensionScale d *
      (2 : ℝ) ^ (-(n : ℤ)) * t ^ (-((d : ℝ) + 2) / 4) := by
  have ho := heatKernelOscillationConst_nonneg d
  have hc : 0 < heatKernelCellSumConst d := by
    unfold heatKernelCellSumConst
    positivity
  have hA : 0 ≤ heatHaarDimensionVariance d := by
    unfold heatHaarDimensionVariance
    positivity
  have htime : (Real.sqrt t)⁻¹ ^ 2 * t ^ (-(d : ℝ) / 2) =
      (t ^ (-((d : ℝ) + 2) / 4)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 1
    ring
  have henv : heatHaarVarianceEnvelope d (n : ℤ) t y =
      heatHaarDimensionVariance d *
        ((2 : ℝ) ^ (-(n : ℤ)) * t ^ (-((d : ℝ) + 2) / 4)) ^ 2 *
        Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t)) := by
    unfold heatHaarVarianceEnvelope heatHaarDimensionVariance
    rw [show 4 * Real.pi * (8 * t) = (4 * Real.pi * 8) * t by ring,
      Real.mul_rpow (by positivity) ht.le, div_eq_mul_inv, mul_pow]
    calc
      _ = (((Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0)).card : ℝ) + 1) *
          (heatKernelOscillationConst d + 1) ^ 2 *
          (heatKernelCellSumConst d * ((4 * Real.pi * 8) ^ (-(d : ℝ) / 2) *
            (2 : ℝ) ^ ((d : ℝ) / 2))) * ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 *
          ((Real.sqrt t)⁻¹ ^ 2 * t ^ (-(d : ℝ) / 2)) *
          Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t)) := by ring
      _ = _ := by rw [htime, mul_pow]; ring
  unfold heatHaarCompensatedScale heatHaarDimensionScale
  rw [henv, Real.sqrt_mul (mul_nonneg hA (sq_nonneg _)),
    Real.sqrt_mul hA, Real.sqrt_sq (by positivity), ← Real.exp_half]
  have he : Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t) / 2) *
      Real.exp ((max (‖y‖ - 1) 0) ^ 2 / (128 * t)) = 1 := by
    rw [← Real.exp_add]
    have : -(max (‖y‖ - 1) 0) ^ 2 / (64 * t) / 2 +
        (max (‖y‖ - 1) 0) ^ 2 / (128 * t) = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    _ = ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2 * Real.sqrt (heatHaarDimensionVariance d) *
        (2 : ℝ) ^ (-(n : ℤ)) * t ^ (-((d : ℝ) + 2) / 4)) *
        (Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t) / 2) *
          Real.exp ((max (‖y‖ - 1) 0) ^ 2 / (128 * t))) := by ring
    _ = _ := by rw [he, mul_one]

/-- The spatial weights are summable, giving a countable union bound. -/
theorem measure_iUnion_unitCubeHeatHaarIncrement_le_compensated
    {d n : ℕ} (hd : 0 < d) {t δ u : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hu : 1 ≤ u) :
    gaussSeq (DyadicHaarGlobalIndex d)
      (⋃ k : LatticeIndex d,
        {ω | heatHaarCompensatedScale d n t (δ • latticeShift k) * u ≤
          |unitCubeHeatHaarIncrement d n t (δ • latticeShift k) ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2) *
        (2 * Real.exp (3 * ((1 / 64 : ℝ) / d)) /
          (2 * ((1 / 64 : ℝ) / d) * Real.exp (-(2 * ((1 / 64 : ℝ) / d))))) ^ d *
        δ⁻¹ ^ d) := by
  let f : LatticeIndex d → ℝ := fun k =>
    Real.exp (-(1 / 64 : ℝ) * (max (‖δ • latticeShift k‖ - 1) 0) ^ 2)
  obtain ⟨hfs, hfb⟩ := summable_spatialGaussian_and_tsum_le hd
    (show (0 : ℝ) < 1 / 64 by norm_num) hδ hδ₁
  have hsf : Summable (fun k => 2 * Real.exp (-u ^ 2) * f k) :=
    hfs.mul_left _
  calc
    _ ≤ ∑' k : LatticeIndex d, ENNReal.ofReal (2 * Real.exp (-u ^ 2) * f k) := by
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => ?_)
      have h := measure_unitCubeHeatHaarIncrement_le_compensated ht ht₁ hs hu
        (δ • latticeShift k)
      have heq (r : ℝ) : -(1 / 64 : ℝ) * r ^ 2 = -(r ^ 2) / 64 := by ring
      simpa only [f, heq] using h
    _ = ENNReal.ofReal (2 * Real.exp (-u ^ 2) * ∑' k, f k) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [f]; positivity) hsf,
        tsum_mul_left]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left hfb (show 0 ≤ 2 * Real.exp (-u ^ 2) by positivity)
      dsimp [f] at *
      nlinarith

/-- The lattice maximum of the actual unit-cube increment obeys a Gaussian
union bound with the dyadic level and heat time separated. -/
theorem measure_iUnion_unitCubeHeatHaarIncrement_le
    {d n : ℕ} (hd : 0 < d) {t δ u : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hu : 1 ≤ u) :
    gaussSeq (DyadicHaarGlobalIndex d)
      (⋃ k : LatticeIndex d,
        {ω | heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
            t ^ (-((d : ℝ) + 2) / 4) * u ≤
          |unitCubeHeatHaarIncrement d n t (δ • latticeShift k) ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2) *
        (2 * Real.exp (3 * ((1 / 64 : ℝ) / d)) /
          (2 * ((1 / 64 : ℝ) / d) * Real.exp (-(2 * ((1 / 64 : ℝ) / d))))) ^ d *
        δ⁻¹ ^ d) := by
  simpa only [heatHaarCompensatedScale_eq ht] using
    measure_iUnion_unitCubeHeatHaarIncrement_le_compensated hd ht ht₁ hs hδ hδ₁ hu

/-- The dimension-dependent scale is strictly positive. -/
theorem heatHaarDimensionScale_pos (d : ℕ) : 0 < heatHaarDimensionScale d := by
  have ho := heatKernelOscillationConst_nonneg d
  have hc : 0 < heatKernelCellSumConst d := by
    unfold heatKernelCellSumConst
    positivity
  unfold heatHaarDimensionScale heatHaarDimensionVariance
  positivity

/-- The lattice union bound holds for all times above the dyadic heat scale. -/
theorem measure_iUnion_unitCubeHeatHaarIncrement_le_of_time_lower_bound
    {d n : ℕ} (hd : 0 < d) {t δ u : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hu : 1 ≤ u) :
    gaussSeq (DyadicHaarGlobalIndex d)
      (⋃ k : LatticeIndex d,
        {ω | heatHaarDimensionScale d * (2 : ℝ) ^ (-(n : ℤ)) *
            t ^ (-((d : ℝ) + 2) / 4) * u ≤
          |unitCubeHeatHaarIncrement d n t (δ • latticeShift k) ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2) *
        (2 * Real.exp (3 * ((1 / 64 : ℝ) / d)) /
          (2 * ((1 / 64 : ℝ) / d) * Real.exp (-(2 * ((1 / 64 : ℝ) / d))))) ^ d *
        δ⁻¹ ^ d) := by
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hp : ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 ≤ t := by
    convert ht using 1
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (by positivity)] at hs
  exact measure_iUnion_unitCubeHeatHaarIncrement_le hd htpos ht₁ hs hδ hδ₁ hu

end QSH.WhiteNoise
