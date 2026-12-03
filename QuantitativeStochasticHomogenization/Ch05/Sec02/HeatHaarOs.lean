import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarGaussian
import QuantitativeStochasticHomogenization.Ch05.Sec02.GaussianMaximum

/-!
# Spatial stochastic bound for finite heat-Haar increments

A centered Gaussian with a positive variance envelope has a quadratic
stochastic bound, including when its actual variance vanishes.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- A centered Gaussian obeys a quadratic stochastic bound under a positive
variance envelope. -/
theorem osBound_abs_gaussian_of_variance_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {v : ℝ≥0} (hlaw : HasLaw X (gaussianReal 0 v) P) {B : ℝ} (hB : 0 < B)
    (hv : (v : ℝ) ≤ B ^ 2) :
    OsBound P (fun ω => |X ω|) 2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * B)) := by
  have hsub : HasSubgaussianMGF X ⟨B ^ 2, sq_nonneg B⟩ P := by
    constructor
    · intro t
      simpa only [Function.comp_def] using
        hlaw.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
    · intro t
      rw [mgf_gaussianReal hlaw]
      simp only [zero_mul, zero_add]
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg t)) (by norm_num)
  refine osBound_of_tail hX.abs (by norm_num) le_rfl (by positivity) ?_
  intro u hu
  let a : ℝ := u * (2 * B)
  have hu0 : 0 ≤ u := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp : P {ω | a ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * B ^ 2))) := by
    have h := hsub.measure_ge_le ha
    calc P {ω | a ≤ X ω} = ENNReal.ofReal (P.real {ω | a ≤ X ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h
  have hn : P {ω | a ≤ -X ω} ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * B ^ 2))) := by
    have h := hsub.neg.measure_ge_le ha
    simp only [Pi.neg_apply] at h
    calc P {ω | a ≤ -X ω} = ENNReal.ofReal (P.real {ω | a ≤ -X ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h
  have haeq : -a ^ 2 / (2 * B ^ 2) = -(2 * u ^ 2) := by
    dsimp [a]
    field_simp [ne_of_gt hB]
  have hnum : 2 * Real.exp (-(2 * u ^ 2)) ≤ Real.exp (-u ^ 2) := by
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
    rw [hexp]
    have h := mul_nonneg (sub_nonneg.mpr hsmall) hpos.le
    nlinarith
  calc P {ω | u * (2 * B) ≤ |X ω|}
      ≤ P ({ω | a ≤ X ω} ∪ {ω | a ≤ -X ω}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        rcases le_total 0 (X ω) with h | h
        · left; simpa [a, abs_of_nonneg h] using hω
        · right; simpa [a, abs_of_nonpos h] using hω
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hp hn
    _ = ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 2))) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, haeq]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) := ENNReal.ofReal_le_ofReal hnum
    _ = ENNReal.ofReal (Real.exp (-(u ^ (2 : ℝ)))) := by rw [Real.rpow_two]

end QSH

namespace QSH.WhiteNoise

/-- A strictly positive spatial envelope for the variance, including empty sums. -/
def heatHaarVarianceEnvelope (d : ℕ) (n : ℤ) (t : ℝ) (y : Vec d) : ℝ :=
  (((Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0)).card : ℝ) + 1) *
    ((heatKernelOscillationConst d + 1) * (2 : ℝ) ^ (-n) / Real.sqrt t) ^ 2 *
    (heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
      ((2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t))))

/-- The finite heat-Haar increment obeys the spatial quadratic stochastic bound. -/
theorem osBound_abs_heatHaarIncrement {d : ℕ} {ι : Type*} (n : ℤ)
    (S : Finset (Fin d → ℤ))
    (e : ((Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) ↪ ι)
    {t : ℝ} (ht : 0 < t) (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d)
    (hS : ∀ z ∈ S, ∀ x ∈ dyadicCell n z, ‖x‖ ≤ 1) :
    OsBound (gaussSeq ι) (fun ω => |heatHaarIncrement n S e t y ω|) 2
      ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * Real.sqrt (heatHaarVarianceEnvelope d n t y))) := by
  classical
  have ho := heatKernelOscillationConst_nonneg d
  have hc : 0 < heatKernelCellSumConst d := by
    unfold heatKernelCellSumConst
    positivity
  have henv : 0 < heatHaarVarianceEnvelope d n t y := by
    unfold heatHaarVarianceEnvelope
    positivity
  have hv := (heatHaarVariance_le n S ht hs y hS).2
  have hcmp : (heatHaarVariance n S t y : ℝ) ≤ heatHaarVarianceEnvelope d n t y := by
    apply hv.trans
    unfold heatHaarVarianceEnvelope
    gcongr <;> first | positivity | linarith
  have hm : Measurable (heatHaarIncrement n S e t y) := by
    unfold heatHaarIncrement
    fun_prop
  apply osBound_abs_gaussian_of_variance_le hm
    ⟨hm.aemeasurable, map_heatHaarIncrement n S e t y⟩ (Real.sqrt_pos.2 henv)
  rwa [Real.sq_sqrt henv.le]

end QSH.WhiteNoise
