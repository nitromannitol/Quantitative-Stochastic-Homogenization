import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorDirichletQuantitative

/-!
# Vector rates for the corrector

The squared affine estimates yield unsquared rates for the gradient and flux.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- A squared nonnegative hatted quantity inherits half the decay exponent. -/
theorem hat_rate_of_sq_le {r C a : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (X : ℝ≥0∞)
    (h : X ^ 2 ≤ ENNReal.ofReal ((2 * r) ^ 2) *
      ENNReal.ofReal (C * (2 * r) ^ (-a))) :
    X ≤ ENNReal.ofReal (2 * Real.sqrt C * r ^ (1 - a / 2)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpow : (2 * r) ^ (-a) ≤ r ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have hs : X ^ 2 ≤ ENNReal.ofReal ((2 * r) ^ 2 * (C * r ^ (-a))) := by
    calc
      _ ≤ ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal (C * r ^ (-a)) :=
        h.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hpow hC)) _)
      _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg _)]
  have heq : (2 * Real.sqrt C * r ^ (1 - a / 2)) ^ 2 =
      (2 * r) ^ 2 * (C * r ^ (-a)) := by
    have hp : r ^ (1 - a / 2) = r * r ^ (-a / 2) := by
      rw [show 1 - a / 2 = 1 + -a / 2 by ring, Real.rpow_add hr0, Real.rpow_one]
    have hroot := Real.sq_sqrt hC
    have hrpow : (r ^ (-a / 2)) ^ 2 = r ^ (-a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      ring
    calc
      _ = (2 * r) ^ 2 * ((Real.sqrt C) ^ 2 * (r ^ (-a / 2)) ^ 2) := by rw [hp]; ring
      _ = _ := by rw [hroot, hrpow]
  apply (ENNReal.pow_le_pow_left_iff two_ne_zero).mp
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * Real.sqrt C * r ^ (1 - a / 2)), heq]
  exact hs

end QSH
