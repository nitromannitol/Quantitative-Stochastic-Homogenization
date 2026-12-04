import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyRate

/-!
# A common exponent for energy estimates

Two nonnegative energy contributions with distinct decay exponents are
bounded by a single power with any smaller exponent.
-/

open scoped ENNReal

noncomputable section

namespace QSH

/-- Combine two extended-nonnegative energy bounds using a common exponent. -/
theorem corrector_energy_collapse {d : ℕ} {r A B a b c : ℝ} (hr : 1 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hca : c ≤ a) (hcb : c ≤ b) :
    (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (A * r ^ (2 - a)) +
      ENNReal.ofReal (B * r ^ (2 - b)) ≤
    ENNReal.ofReal (((2 : ℝ) ^ d * A + B) * r ^ (2 - c)) := by
  have hr0 : 0 ≤ r := (zero_le_one.trans hr)
  have hp₁ : r ^ (2 - a) ≤ r ^ (2 - c) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hp₂ : r ^ (2 - b) ≤ r ^ (2 - c) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hp : 0 ≤ r ^ (2 - c) := Real.rpow_nonneg hr0 _
  calc
    _ ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (A * r ^ (2 - c)) +
        ENNReal.ofReal (B * r ^ (2 - c)) :=
      add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp₁ hA)) _)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp₂ hB))
    _ = _ := by
      have htwo : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
        rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [htwo, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end QSH
