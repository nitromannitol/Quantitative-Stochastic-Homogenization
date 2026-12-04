import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletHatRestriction

/-!
# Balancing the hatted restriction estimate

The cutoff thickness balances the full-ball and shell contributions at large radii.
-/

noncomputable section

namespace QSH

/-- The cutoff thickness lies strictly between zero and one. -/
theorem hat_restriction_cutoff_bounds {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) :
    0 < (1 / 2 : ℝ) * r ^ (-δ / 2) ∧ (1 / 2 : ℝ) * r ^ (-δ / 2) < 1 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp : 0 < r ^ (-δ / 2) := Real.rpow_pos_of_pos hr0 _
  have hp1 : r ^ (-δ / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  constructor <;> nlinarith

/-- Balancing the two terms in the physical hatted restriction estimate. -/
theorem hat_restriction_rate_balance {r δ θ C K M D : ℝ}
    (hr : 1 ≤ r) (hδ : 0 < δ) (hθ1 : θ ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    let t := (1 / 2 : ℝ) * r ^ (-δ / 2)
    (M * r ^ (1 - δ)) * (C / t) + C * r * (D * t) ^ θ * K ≤
      (2 * C + C * K * (D / 2) ^ θ) * (1 + M) * r ^ (1 - θ * δ / 2) := by
  dsimp only
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp : 0 < r ^ (-δ / 2) := Real.rpow_pos_of_pos hr0 _
  have hfirst : r ^ (1 - δ) = r ^ (1 - δ / 2) * r ^ (-δ / 2) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hfirst' : (M * r ^ (1 - δ)) * (C / ((1 / 2 : ℝ) * r ^ (-δ / 2))) =
      (2 * C * M) * r ^ (1 - δ / 2) := by
    rw [hfirst]
    field_simp [hp.ne']
  have hsecond : C * r * (D * ((1 / 2 : ℝ) * r ^ (-δ / 2))) ^ θ * K =
      (C * K * (D / 2) ^ θ) * r ^ (1 - θ * δ / 2) := by
    rw [show D * ((1 / 2 : ℝ) * r ^ (-δ / 2)) = (D / 2) * r ^ (-δ / 2) by ring,
      Real.mul_rpow (by positivity) hp.le, ← Real.rpow_mul hr0.le,
      show (-δ / 2) * θ = -(θ * δ / 2) by ring,
      show 1 - θ * δ / 2 = 1 + -(θ * δ / 2) by ring,
      Real.rpow_add hr0, Real.rpow_one]
    ring
  rw [hfirst', hsecond]
  have hpow : r ^ (1 - δ / 2) ≤ r ^ (1 - θ * δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hr (by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hθ1)])
  have hx : 0 ≤ r ^ (1 - θ * δ / 2) := (Real.rpow_pos_of_pos hr0 _).le
  have hz : 0 ≤ C * K * (D / 2) ^ θ := by positivity
  calc
    _ ≤ (2 * C * M) * r ^ (1 - θ * δ / 2) +
        (C * K * (D / 2) ^ θ) * r ^ (1 - θ * δ / 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity)) le_rfl
    _ ≤ (2 * C + C * K * (D / 2) ^ θ) * (1 + M) * r ^ (1 - θ * δ / 2) := by
      have h := mul_nonneg hz hM
      nlinarith [mul_nonneg h hx, mul_nonneg hC hx]

end QSH
