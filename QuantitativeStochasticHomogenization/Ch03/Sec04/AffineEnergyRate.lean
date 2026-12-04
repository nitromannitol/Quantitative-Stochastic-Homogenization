import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorDirichletQuantitative

/-!
# Physical affine energy rate

The physical affine estimate has the same decay exponent when written using
the radius of its ball.
-/

open scoped ENNReal

noncomputable section

namespace QSH

/-- Express the physical affine energy rate as a single power of the radius. -/
theorem affine_energy_physical_rate {r C a : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (ha : 0 ≤ a) :
    ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal (C * (2 * r) ^ (-a)) ≤
      ENNReal.ofReal ((4 * C) * r ^ (2 - a)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpow : (2 * r) ^ (-a) ≤ r ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have hsub : r ^ (2 - a) = r ^ 2 * r ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_two]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2 * r) ^ 2 * (C * r ^ (-a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) (sq_nonneg _)
    _ = _ := by rw [hsub]; ring

end QSH
