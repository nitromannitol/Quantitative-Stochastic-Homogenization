import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep

/-!
# Gaussian averages of locally square-integrable fields

A uniform bound on the quadratic mean over large balls gives a linear bound on
Gaussian absolute averages at times at least one.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-- An RMS bound on a ball controls its absolute mass. -/
theorem lintegral_enorm_ball_le_of_eLpNorm_le {f : Vec d → ℝ} (hf : Measurable f)
    {U : ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hbound : eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
      (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) :
    ∫⁻ y in ball 0 R, ‖f y‖ₑ ≤
      ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) * U) * R ^ d) := by
  have hR0 : 0 < R := by linarith
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := f) (μ := volume.restrict (ball 0 R)) (p := 1) (q := 2)
    (by norm_num) (hf.aestronglyMeasurable.restrict)
  have hcomp : (∫⁻ y in ball 0 R, ‖f y‖ₑ) ≤
      eLpNorm f 2 (volume.restrict (ball 0 R)) *
        (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) := by
    have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by
      norm_num
    rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable.restrict,
      Measure.restrict_apply_univ, he] at hcompare
    exact hcompare
  have hsquare : (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) *
      (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) = volume (ball (0 : Vec d) R) := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  have hvol : volume (ball (0 : Vec d) R) =
      ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1) := by
    simpa using (volume_ball_zero_mul (d := d) hR0 1)
  calc ∫⁻ y in ball 0 R, ‖f y‖ₑ
      ≤ eLpNorm f 2 (volume.restrict (ball 0 R)) *
          (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) := hcomp
    _ ≤ ((volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) *
          (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) := mul_le_mul_left hbound _
    _ = volume (ball (0 : Vec d) R) * ENNReal.ofReal U := by
      calc _ = ((volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) *
          (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ)) * ENNReal.ofReal U := by ac_rfl
        _ = _ := by rw [hsquare]
    _ = ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) * U) * R ^ d) := by
      rw [hvol, ← ENNReal.ofReal_toReal (volume_ball_zero_lt_top (d := d) 1).ne,
        ← ENNReal.ofReal_mul (pow_nonneg hR0.le d), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [measureReal_def]
      ring

/-- A dimension-dependent Gaussian envelope for fields with bounded quadratic ball averages. -/
theorem gaussian_absolute_average_le_of_le_sqrt (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Vec d → ℝ), Measurable f → ∀ (U : ℝ), 0 ≤ U →
      (∀ R : ℝ, 1 ≤ R → eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
        (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) →
      ∀ (t : ℝ), 1 ≤ t → ∀ x : Vec d, euclideanNorm x ≤ Real.sqrt t →
      Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) volume ∧
      ∫ y, euclideanHeatKernel t (x - y) * |f y| ≤ K * U := by
  let K : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 ^ d + gaussianShellSum d) *
    volume.real (ball (0 : Vec d) 1)
  have hK : 0 ≤ K := by
    dsimp [K]
    have := gaussianShellSum_nonneg d
    positivity
  refine ⟨K, hK, ?_⟩
  intro f hf U hU hball t ht x hx
  have ht0 : 0 < t := by linarith
  have hmom := lintegral_mul_heatKernel_le (f := fun y => ‖f y‖ₑ) hf.enorm
    (mul_nonneg (measureReal_nonneg) hU) (by norm_num : (0 : ℝ) < 1)
    (fun R hR => lintegral_enorm_ball_le_of_eLpNorm_le hf hR (hball R hR))
    (by simpa using ht) hx
  have hmeas : Measurable (fun y => euclideanHeatKernel t (x - y) * |f y|) :=
    ((measurable_euclideanHeatKernel t).comp (measurable_const.sub measurable_id)).mul hf.abs
  have heq : (∫⁻ y, ‖euclideanHeatKernel t (x - y) * |f y|‖ₑ) =
      ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (euclideanHeatKernel t (y - x)) := by
    refine lintegral_congr fun y => ?_
    rw [enorm_mul, Real.enorm_eq_ofReal (euclideanHeatKernel_nonneg ht0.le _),
      show y - x = -(x - y) by abel, euclideanHeatKernel_neg]
    simp only [Real.enorm_eq_ofReal_abs, abs_abs, mul_comm]
  have hint : Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ‖euclideanHeatKernel t (x - y) * |f y|‖ₑ) < ⊤
    rw [heq]
    exact lt_of_le_of_lt hmom ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y =>
    mul_nonneg (euclideanHeatKernel_nonneg ht0.le _) (abs_nonneg _)) hmeas.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK hU)
  have hmom' := hmom
  have : (4 * Real.pi) ^ (-(d : ℝ) / 2) * (2 ^ d + gaussianShellSum d) *
      (volume.real (ball (0 : Vec d) 1) * U) = K * U := by dsimp [K]; ring
  rw [this] at hmom'
  refine le_trans (le_of_eq ?_) hmom'
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ht0.le _), mul_comm,
    show y - x = -(x - y) by abel, euclideanHeatKernel_neg, Real.enorm_eq_ofReal_abs]

/-- A dimension-dependent Gaussian envelope for fields with bounded quadratic ball averages. -/
theorem gaussian_absolute_average_le (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Vec d → ℝ), Measurable f → ∀ (U : ℝ), 0 ≤ U →
      (∀ R : ℝ, 1 ≤ R → eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
        (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) →
      ∀ (t : ℝ), 1 ≤ t → ∀ x : Vec d, euclideanNorm x ≤ 1 →
      Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) volume ∧
      ∫ y, euclideanHeatKernel t (x - y) * |f y| ≤ K * U := by
  obtain ⟨K, hK, h⟩ := gaussian_absolute_average_le_of_le_sqrt d
  refine ⟨K, hK, ?_⟩
  intro f hf U hU hball t ht x hx
  exact h f hf U hU hball t ht x (hx.trans (Real.one_le_sqrt.mpr ht))

/-- The absolute Gaussian average at a center in `B_ρ` grows at most like `ρ^d`. -/
theorem gaussian_absolute_average_le_of_le_radius (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Vec d → ℝ), Measurable f → ∀ (U : ℝ), 0 ≤ U →
      (∀ R : ℝ, 1 ≤ R → eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
        (volume (ball (0 : Vec d) R)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) →
      ∀ (t ρ : ℝ), 1 ≤ t → 1 ≤ ρ → ∀ x : Vec d, euclideanNorm x ≤ ρ →
      Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) volume ∧
      ∫ y, euclideanHeatKernel t (x - y) * |f y| ≤ K * ρ ^ d * U := by
  obtain ⟨K, hK, hgauss⟩ := gaussian_absolute_average_le_of_le_sqrt d
  refine ⟨K, hK, ?_⟩
  intro f hf U hU hball t ρ ht hρ x hx
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  let S : ℝ := t * ρ ^ 2
  have hρS : ρ ^ 2 ≤ S := by
    dsimp [S]
    exact le_mul_of_one_le_left (sq_nonneg ρ) ht
  have htS : t ≤ S := le_mul_of_one_le_right ht₀.le (one_le_pow₀ hρ)
  obtain ⟨hi, hle⟩ := hgauss f hf U hU hball S (ht.trans htS) x
    (hx.trans (Real.le_sqrt_of_sq_le hρS))
  have hcomp (y : Vec d) : euclideanHeatKernel t (x - y) ≤
      ρ ^ d * euclideanHeatKernel S (x - y) := by
    have he : (S / t) ^ ((d : ℝ) / 2) = ρ ^ d := by
      rw [show S / t = ρ ^ 2 from by dsimp [S]; field_simp]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ₀,
        show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring, Real.rpow_natCast]
    simpa only [he] using euclideanHeatKernel_le_mul ht₀ htS (x - y)
  have hm : Measurable (fun y => euclideanHeatKernel t (x - y) * |f y|) :=
    ((measurable_euclideanHeatKernel t).comp (measurable_const.sub measurable_id)).mul hf.abs
  have hbd (y : Vec d) : euclideanHeatKernel t (x - y) * |f y| ≤
      ρ ^ d * (euclideanHeatKernel S (x - y) * |f y|) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcomp y) (abs_nonneg _)
  have hi' : Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) :=
    (hi.const_mul (ρ ^ d)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (euclideanHeatKernel_nonneg ht₀.le _) (abs_nonneg _))]
        exact hbd y)
  refine ⟨hi', ?_⟩
  calc
    _ ≤ ∫ y, ρ ^ d * (euclideanHeatKernel S (x - y) * |f y|) :=
      integral_mono hi' (hi.const_mul _) hbd
    _ = ρ ^ d * ∫ y, euclideanHeatKernel S (x - y) * |f y| := integral_const_mul _ _
    _ ≤ ρ ^ d * (K * U) := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ₀ _)
    _ = _ := by ring

end QSH
