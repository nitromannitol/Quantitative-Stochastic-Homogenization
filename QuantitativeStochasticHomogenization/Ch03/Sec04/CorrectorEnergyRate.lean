import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorDirichletQuantitative

/-!
# Combining energy decay rates

The affine energy and gradient comparison contributions retain the slower
of their two decay exponents.
-/

noncomputable section

namespace QSH

/-- Two energy contributions are controlled by the smaller decay exponent. -/
theorem corrector_energy_rate_substitution {r A B a b x y : ℝ}
    (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x ≤ A * r ^ (2 - a)) (hy : y ≤ B * r ^ (2 - b)) :
    x + y ≤ (A + B) * r ^ (2 - min a b) := by
  have h₁ : r ^ (2 - a) ≤ r ^ (2 - min a b) := by
    apply Real.rpow_le_rpow_of_exponent_le hr
    linarith [min_le_left a b]
  have h₂ : r ^ (2 - b) ≤ r ^ (2 - min a b) := by
    apply Real.rpow_le_rpow_of_exponent_le hr
    linarith [min_le_right a b]
  calc
    x + y ≤ A * r ^ (2 - a) + B * r ^ (2 - b) := add_le_add hx hy
    _ ≤ A * r ^ (2 - min a b) + B * r ^ (2 - min a b) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hA) (mul_le_mul_of_nonneg_left h₂ hB)
    _ = _ := by ring

/-- A decaying gradient difference controls the quadratic energy-transfer error. -/
theorem corrector_energy_error_rate {r a B M K x y z : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hx0 : 0 ≤ x) (hx : x ≤ B * r ^ (-a))
    (hy : y ≤ M) (hz : z ≤ x + M) :
    (r / 2) ^ 2 * K * (x * (y + z)) ≤
      (K / 4 * B * (2 * M + B)) * r ^ (2 - a) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : 0 ≤ r ^ (-a) := Real.rpow_nonneg hr0.le _
  have hp : r ^ (-a) ≤ 1 := by
    calc
      _ ≤ r ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      _ = 1 := Real.rpow_zero _
  have hxB : x ≤ B := hx.trans (by nlinarith)
  have hyz : y + z ≤ 2 * M + B := by linarith
  have hM' : 0 ≤ 2 * M + B := by positivity
  have hxy : x * (y + z) ≤ B * r ^ (-a) * (2 * M + B) := by
    calc
      _ ≤ x * (2 * M + B) := mul_le_mul_of_nonneg_left hyz hx0
      _ ≤ _ := mul_le_mul_of_nonneg_right hx hM'
  have hpow : r ^ (2 - a) = r ^ 2 * r ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_two]
  calc
    _ ≤ (r / 2) ^ 2 * K * (B * r ^ (-a) * (2 * M + B)) :=
      mul_le_mul_of_nonneg_left hxy (mul_nonneg (sq_nonneg _) hK)
    _ = _ := by rw [hpow]; ring

end QSH
