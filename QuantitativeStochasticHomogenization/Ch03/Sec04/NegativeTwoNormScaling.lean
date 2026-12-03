import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling

/-!
# Dilation of the normalized negative Sobolev norm

A dilation by `c > 0` scales the normalized `W⁻²,¹` norm by at most `c²`.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Dilation preserves the normalized second-order test norm after rescaling the test. -/
theorem sobolevTwoTestNorm_rescale (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (W : Set (Vec d)) (p : ℝ≥0∞) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    sobolevTwoTestNorm p W (fun y => (c⁻¹ ^ 2) * ψ (c • y)) =
      sobolevTwoTestNorm p (c • W) ψ := by
  have hder : ∀ i, coordinateDerivative i (fun y => c⁻¹ ^ 2 * ψ (c • y)) =
      fun y => c⁻¹ * coordinateDerivative i ψ (c • y) := by
    intro i
    funext y
    rw [TwoScale.coordinateDerivative_const_mul_comp_smul (hψ.differentiable (by simp))]
    field_simp
  have hder2 : ∀ i j, coordinateDerivative j
      (coordinateDerivative i (fun y => c⁻¹ ^ 2 * ψ (c • y))) =
      fun y => coordinateDerivative j (coordinateDerivative i ψ) (c • y) := by
    intro i j
    rw [hder i]
    funext y
    rw [TwoScale.coordinateDerivative_const_mul_comp_smul
      ((contDiff_coordinateDerivative_top hψ i).differentiable (by simp)),
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hn : ∀ (g : Vec d → ℝ), Continuous g →
      (PDE.eLpMeanNormOn W p (fun y => g (c • y))).toReal =
      (PDE.eLpMeanNormOn (c • W) p g).toReal := by
    intro g hg
    rw [eLpMeanNormOn_comp_smul hc W p hg.aestronglyMeasurable]
  have hv : (volume (c • W)).toReal = c ^ d * (volume W).toReal :=
    TwoScale.measureReal_smul_eq hc W
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hv1 : (volume (c • W)).toReal ^ (-(1 : ℝ) / d) =
      c⁻¹ * (volume W).toReal ^ (-(1 : ℝ) / d) := by
    rw [hv, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]
    have he : (d : ℝ) * (-(1 : ℝ) / d) = -1 := by field_simp
    rw [he, Real.rpow_neg_one]
  have hv2 : (volume (c • W)).toReal ^ (-(2 : ℝ) / d) =
      c⁻¹ ^ 2 * (volume W).toReal ^ (-(2 : ℝ) / d) := by
    rw [hv, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]
    have he : (d : ℝ) * (-(2 : ℝ) / d) = -2 := by field_simp
    rw [he, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hc.le,
      inv_pow]
    rw [Real.rpow_two]
  unfold sobolevTwoTestNorm
  rw [eLpMeanNormOn_const_mul W p _ (by positivity), hn ψ hψ.continuous, hv1, hv2]
  simp_rw [hder2,
    hn _ (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top hψ _) _).continuous]
  simp_rw [hder, eLpMeanNormOn_const_mul W p _ (by positivity : 0 ≤ c⁻¹),
    hn _ (contDiff_coordinateDerivative_top hψ _).continuous]
  rw [← Finset.mul_sum]
  ring

/-- Scaling of the normalized `W⁻²,¹` norm under a positive dilation. -/
theorem negativeSobolevTwoNorm_comp_inv_smul_le (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (W : Set (Vec d)) (f : Vec d → ℝ) :
    negativeSobolevTwoNorm 1 (c • W) (fun x => f (c⁻¹ • x)) ≤
      ENNReal.ofReal (c ^ 2) * negativeSobolevTwoNorm 1 W f := by
  refine negativeSobolevTwoNorm_le fun ψ hψ hψ1 => ?_
  let χ : Vec d → ℝ := fun y => c⁻¹ ^ 2 * ψ (c • y)
  have hχ : IsSpatialTest W χ := by
    refine ⟨contDiff_const.mul (hψ.1.comp (contDiff_const_smul c)),
      (hψ.2.1.comp_smul hc.ne').mul_left, ?_⟩
    intro y hy
    have hy' : y ∈ tsupport (fun y => ψ (c • y)) := tsupport_mul_subset_right hy
    have h1 : c • y ∈ tsupport ψ :=
      tsupport_comp_subset_preimage ψ (continuous_const_smul c) hy'
    exact (Set.smul_mem_smul_set_iff₀ hc.ne' W y).1 (hψ.2.2 h1)
  have hχ1 : sobolevTwoTestNorm (1 : ℝ≥0∞).conjExponent W χ ≤ 1 := by
    rw [show χ = (fun y => c⁻¹ ^ 2 * ψ (c • y)) from rfl,
      sobolevTwoTestNorm_rescale hd hc W _ hψ.1]
    exact hψ1
  have hle := ofReal_abs_setAverage_le_negativeSobolevTwoNorm (q := 1) (f := f) hχ hχ1
  have heq : (⨍ x in c • W, f (c⁻¹ • x) * ψ x ∂volume) =
      c ^ 2 * ⨍ y in W, f y * χ y ∂volume := by
    rw [TwoScale.setAverage_smul_eq hc, ← TwoScale.setAverage_const_mul']
    congr 1
    funext y
    simp only [χ, inv_smul_smul₀ hc.ne']
    field_simp
  rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos hc), ENNReal.ofReal_mul (sq_nonneg c)]
  exact mul_le_mul_right hle _

end QSH
