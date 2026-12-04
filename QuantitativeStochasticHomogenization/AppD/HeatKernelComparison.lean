import QuantitativeStochasticHomogenization.Ch04.Sec06.GaussianMoments
import QuantitativeStochasticHomogenization.AppD.HeatKernelMajorant

/-!
# Comparison of translated heat kernels

At distance at most the square root of time, a heat kernel at twice the time is bounded by a
constant depending only on the dimension times the kernel at four times the time.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem sq_le_dimension_mul_time {t : ℝ} (ht : 0 < t) {w : Vec d}
    (hw : ‖w‖ ≤ Real.sqrt t) : euclideanSq w ≤ (d : ℝ) * t := by
  have hsq : ‖w‖ ^ 2 ≤ t := by
    calc ‖w‖ ^ 2 ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      _ = t := Real.sq_sqrt ht.le
  exact (euclideanSq_le_card_mul_norm_sq w).trans
    (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg d))

private theorem sq_le_twice_add (u v : Vec d) :
    euclideanSq v ≤ 2 * euclideanSq u + 2 * euclideanSq (u - v) := by
  have h := euclideanSq_sub_ge v u
  have heq : euclideanSq (v - u) = euclideanSq (u - v) := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq] at h
  linarith

/-- Gaussian comparison at distances bounded by the square root of the time. -/
theorem euclideanHeatKernel_two_mul_le_four_mul {t : ℝ} (ht : 0 < t) {u v : Vec d}
    (huv : ‖u - v‖ ≤ Real.sqrt t) :
    euclideanHeatKernel (2 * t) u ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 8) *
        euclideanHeatKernel (4 * t) v := by
  have hdist := sq_le_dimension_mul_time ht huv
  have htri := sq_le_twice_add u v
  have hexp : -(euclideanSq u) / (4 * (2 * t)) ≤
      (d : ℝ) / 8 + -(euclideanSq v) / (4 * (4 * t)) := by
    have hden : 0 < 16 * t := by positivity
    have hval : -(2 * euclideanSq u) ≤ 2 * (d : ℝ) * t - euclideanSq v := by
      linarith
    have h := div_le_div_of_nonneg_right hval hden.le
    convert h using 1 <;> field_simp [ne_of_gt ht] <;> ring
  unfold euclideanHeatKernel
  have hscale : 4 * Real.pi * (4 * t) = 2 * (4 * Real.pi * (2 * t)) := by ring
  rw [hscale, Real.mul_rpow (x := 2) (y := 4 * Real.pi * (2 * t))
    (by norm_num) (by positivity)]
  have hcancel : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp [neg_div]
  have he := Real.exp_le_exp.mpr hexp
  rw [Real.exp_add] at he
  calc
    (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(euclideanSq u) / (4 * (2 * t))) ≤
      (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        (Real.exp ((d : ℝ) / 8) * Real.exp (-(euclideanSq v) / (4 * (4 * t)))) := by
          exact mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos (by positivity) _).le
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
        ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
          (Real.exp ((d : ℝ) / 8) * Real.exp (-(euclideanSq v) / (4 * (4 * t))))) := by
            rw [hcancel]
            ring
    _ = _ := by ring

end QSH
