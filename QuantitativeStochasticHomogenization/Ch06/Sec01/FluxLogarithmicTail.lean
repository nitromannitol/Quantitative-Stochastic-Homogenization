import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Logarithmic factors in stretched exponential bounds

A logarithm of a random scale can be absorbed at the cost of decreasing the
stretched exponential exponent.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A logarithmic factor lowers the exponent from `p` to any positive `q < p`. -/
theorem OsBound.mul_log_sq {Y R : Ω → ℝ} {p q s θ Θ : ℝ}
    (hY : OsBound P Y p θ) (hR : OsBound P R s Θ)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hR1 : ∀ ω, 1 ≤ R ω)
    (hq : 0 < q) (hqp : q < p) :
    OsBound P (fun ω => Y ω * Real.log (R ω ^ 2)) q
      (θ * ((2 / (s * (1 / q - 1 / p))) * Θ ^ (s * (1 / q - 1 / p)))) := by
  let η := s * (1 / q - 1 / p)
  have hp : 0 < p := hq.trans hqp
  have hs : 0 < s := hR.exponent_pos
  have hη : 0 < η := by
    dsimp [η]
    exact mul_pos hs (sub_pos.mpr (one_div_lt_one_div_of_lt hq hqp))
  have heq : p * (s / η) / (p + s / η) = q := by
    have hden : 0 < p + s / η := add_pos hp (div_pos hs hη)
    apply (div_eq_iff hden.ne').2
    dsimp [η]
    field_simp [hp.ne', hq.ne', hs.ne', hη.ne', (sub_pos.mpr hqp).ne']
    ring
  have hpow := hR.rpow (fun ω => (zero_le_one.trans (hR1 ω))) hη
  have hscaled := hpow.const_mul (div_pos (by norm_num : (0 : ℝ) < 2) hη)
  have hproduct := hY.mul hscaled hY0
    (fun ω => mul_nonneg (div_nonneg (by norm_num) hη.le)
      (Real.rpow_nonneg (zero_le_one.trans (hR1 ω)) η))
  rw [heq] at hproduct
  refine hproduct.of_le_ae (hY.1.mul ((hR.1.pow_const 2).log)) ?_
  filter_upwards with ω
  have hr : 0 < R ω := lt_of_lt_of_le zero_lt_one (hR1 ω)
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr η)
  rw [Real.log_rpow hr] at hl
  have hlog : Real.log (R ω ^ 2) ≤ (2 / η) * R ω ^ η := by
    rw [Real.log_pow]
    push_cast
    have hηinv : 0 < 2 / η := div_pos (by norm_num) hη
    have h := mul_le_mul_of_nonneg_left hl hηinv.le
    have he : (2 / η) * (η * Real.log (R ω)) = 2 * Real.log (R ω) := by
      field_simp
    rw [he] at h
    nlinarith
  exact mul_le_mul_of_nonneg_left hlog (hY0 ω)

/-- The logarithmic bound also applies to a nonnegative affine amplitude on a
probability space, when the original exponent is at least one. -/
theorem OsBound.affine_mul_log_sq [IsProbabilityMeasure P] {Y R : Ω → ℝ}
    {p q s θ Θ a b : ℝ} (hY : OsBound P Y p θ) (hR : OsBound P R s Θ)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hR1 : ∀ ω, 1 ≤ R ω)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) (hq : 0 < q) (hqp : q < p) :
    OsBound P (fun ω => (a * Y ω + b) * Real.log (R ω ^ 2)) q
      (((a + 1) * θ + (b + 1) / Real.log 2 ^ p⁻¹) *
        ((2 / (s * (1 / q - 1 / p))) * Θ ^ (s * (1 / q - 1 / p)))) := by
  have hscaled := hY.const_mul (show 0 < a + 1 by linarith)
  have hconst : OsBound P (fun _ : Ω => b) p ((b + 1) / Real.log 2 ^ p⁻¹) :=
    osBound_of_le_const measurable_const hY.exponent_pos (by linarith)
      (Filter.Eventually.of_forall fun _ => by linarith)
  have hsum := osBound_add hscaled hconst hp
  have haff : OsBound P (fun ω => a * Y ω + b) p
      ((a + 1) * θ + (b + 1) / Real.log 2 ^ p⁻¹) := by
    refine hsum.of_le ((measurable_const.mul hY.1).add measurable_const) ?_
    intro ω
    nlinarith [hY0 ω]
  exact haff.mul_log_sq hR (fun ω => add_nonneg (mul_nonneg ha (hY0 ω)) hb)
    hR1 hq hqp

end QSH
