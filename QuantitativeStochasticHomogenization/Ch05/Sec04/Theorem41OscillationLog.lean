import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLogSteps

/-!
# Theorem 4.1, (4.7) with `log` in place of `log^{1/2}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.7: (4.148) and the reduction of (4.144) to it by (4.146). In `d = 2`, for
`s ∈ (0, 2)`, `e ∈ B₁`, `2 ≤ r ≤ R` and `x, y ∈ ℝ²`,
`|(φ_e ∗ Φ_r)(x) − (φ_e ∗ Φ_R)(y)| ≤ O_s(C log(2 + (R + |x − y|)/r))`
(`theorem_4_1_oscillation_log`). The printed `log^{1/2}` rests on Proposition 4.27 and stays open.

The reduction: with `R' = R + |x − y|`, compare `(φ ∗ Φ_r)(x)` and `(φ ∗ Φ_R)(y)` with
`(φ ∗ Φ_{R'})(x)` and `(φ ∗ Φ_{R'})(y)` by (4.148) (`aeOsBound_abs_heatAverage_sub_log`); and
(4.146), from (4.133) and (4.2): `|(φ ∗ Φ_{R'})(x) − (φ ∗ Φ_{R'})(y)| ≤ |x − y| O_s(C R'^{-1})
≤ O_s(C)`. The estimates are proved for the exponent `max s 1 ∈ [1, 2)`, where `O_s` bounds add,
and passed to `s` by `AEOsBound.mono_exponent`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-! ## Theorem 4.1, (4.7) with `log` -/

variable {Λ : ℝ}

private theorem rpow_neg_two_div_two_eq_inv (ρ : ℝ) : ρ ^ (-((2 : ℕ) : ℝ) / 2) = ρ⁻¹ := by
  rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- `|a − b| ≤ |c − a| + |c − d| + |d − b|`. -/
private theorem abs_sub_le_three (a b c d : ℝ) : |a - b| ≤ |c - a| + |c - d| + |d - b| := by
  have t1 := abs_sub_le a c b
  have t2 := abs_sub_le c d b
  rw [abs_sub_comm a c] at t1
  linarith

/-- **Theorem 4.1, (4.7) with `log` in place of `log^{1/2}`** (`d = 2`), from (4.148) and the
reduction of (4.144) by (4.146): for `s ∈ (0, 2)`, `e ∈ B₁`, `2 ≤ r ≤ R` and `x, y ∈ ℝ²`,
`|(φ_e ∗ Φ_r)(x) − (φ_e ∗ Φ_R)(y)| ≤ O_s(C log(2 + (R + |x − y|)/r))`. -/
theorem theorem_4_1_oscillation_log (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
      ∀ (r R : ℝ), 2 ≤ r → r ≤ R → ∀ x y : Vec 2,
        (∀ᵐ a ∂P, Integrable (fun z => heatKernel x r z * (S.corrector e).potential a z) volume ∧
          Integrable (fun z => heatKernel y R z * (S.corrector e).potential a z) volume) ∧
        AEOsBound P (fun a => |(∫ z, heatKernel x r z * (S.corrector e).potential a z) -
            ∫ z, heatKernel y R z * (S.corrector e).potential a z|)
          s (C * Real.log (2 + (R + euclideanNorm (x - y)) / r)) := by
  have hs₁1 : 1 ≤ max s 1 := le_max_right _ _
  have hs₁2 : max s 1 < 2 := max_lt hs2 (by norm_num)
  obtain ⟨C₀, hC₀, hgrad⟩ := theorem_4_1_gradient (d := 2) le_rfl hΛ (by linarith) hs₁2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set K : ℝ := 2 ^ (((2 : ℕ) : ℝ) / 2) * Real.exp 2 * C₀ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * ((8 * K + C₀) / Real.log 2),
    mul_pos (Real.rpow_pos_of_pos he1 _) (div_pos (by linarith) hl),
    fun P hP S e he r R hr hrR x y => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  set φ := S.corrector e with hφ
  have hb : ∀ (p : Vec 2) (ρ : ℝ), 1 ≤ ρ → AEOsBound P
      (fun a => euclideanNorm (∫ z, heatKernel p ρ z • φ.grad a z)) (max s 1) (C₀ * ρ⁻¹) :=
    fun p ρ hρ => by
      have h := (hgrad P hP S e he p ρ hρ).2
      rwa [rpow_neg_two_div_two_eq_inv] at h
  refine ⟨?_, ?_⟩
  · filter_upwards [φ.ae_heatCalculus hΛ.le] with a ha
    exact ⟨ha.2.1 x r hr0, ha.2.1 y R hR0⟩
  set R' := R + euclideanNorm (x - y) with hR'
  have hxy0 := euclideanNorm_nonneg' (x - y)
  have hRR' : R ≤ R' := by linarith
  have hR'0 : 0 < R' := by linarith
  have B1 := aeOsBound_abs_heatAverage_sub_log hΛ.le φ hs₁1 hb (by linarith) (hrR.trans hRR') x
  have B3 := aeOsBound_abs_heatAverage_sub_log hΛ.le φ hs₁1 hb (by linarith) hRR' y
  have B2 : AEOsBound P (fun a => R' * φ.segmentGrad R' x y a) (max s 1) C₀ := by
    have h := (φ.osBound_segmentGrad hs₁1 (fun p => (hb p R' (by linarith)).osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad φ p R')) x y).const_mul hR'0
    rw [show R' * (C₀ * R'⁻¹) = C₀ by field_simp [hR'0.ne']] at h
    exact ⟨h.1.aemeasurable, h.2⟩
  have hsum := (B1.add B2 hs₁1).add B3 hs₁1
  have hD := continuous_abs.measurable.comp_aemeasurable
    (φ.aemeasurable_heatAverage_sub hΛ.le x y hr0 hR0)
  have hle : ∀ᵐ a ∂P, |(∫ z, heatKernel x r z * φ.potential a z) -
      ∫ z, heatKernel y R z * φ.potential a z| ≤
      |(∫ z, heatKernel x R' z * φ.potential a z) - ∫ z, heatKernel x r z * φ.potential a z| +
        R' * φ.segmentGrad R' x y a +
        |(∫ z, heatKernel y R' z * φ.potential a z) - ∫ z, heatKernel y R z * φ.potential a z| := by
    filter_upwards [φ.ae_abs_heatAverage_sub_le hΛ.le] with a ha
    have h2 : _ ≤ euclideanNorm (y - x) * φ.segmentGrad R' x y a := ha R' hR'0 x y
    have hyx : euclideanNorm (y - x) ≤ R' := by
      rw [← neg_sub, BaseExponent.euclideanNorm_neg]
      linarith
    have h2' := h2.trans (mul_le_mul_of_nonneg_right hyx (φ.segmentGrad_nonneg _ _ _ _))
    rw [abs_sub_comm] at h2'
    have h3 := abs_sub_le_three (∫ z, heatKernel x r z * φ.potential a z)
      (∫ z, heatKernel y R z * φ.potential a z) (∫ z, heatKernel x R' z * φ.potential a z)
      (∫ z, heatKernel y R' z * φ.potential a z)
    linarith
  have hL2 : Real.log 2 ≤ Real.log (2 + R' / r) :=
    Real.log_le_log two_pos (by linarith [div_pos hR'0 hr0])
  have hLa : Real.log (R' / r) ≤ Real.log (2 + R' / r) :=
    Real.log_le_log (div_pos hR'0 hr0) (by linarith)
  have hLb : Real.log (R' / R) ≤ Real.log (R' / r) :=
    Real.log_le_log (div_pos hR'0 hR0) (div_le_div_of_nonneg_left hR'0.le hr0 hrR)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log (2 + R' / r) / Real.log 2 := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact (one_le_div hl).mpr hL2
  have hN : ∀ ρ, 0 < ρ → ρ ≤ R' → Real.log (R' / ρ) ≤ Real.log (2 + R' / r) →
      (logStepCount ρ R' : ℝ) ≤ 4 * u := fun ρ hρ hρR' hlog => by
    have h1 := logStepCount_le hρ hρR'
    have h2 : 2 * Real.log (R' / ρ) / Real.log 2 ≤ 2 * u := by
      rw [hu, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hl.le) zero_le_two
    linarith
  have hN1 := hN r hr0 (hrR.trans hRR') hLa
  have hN2 := hN R hR0 hRR' (hLb.trans hLa)
  have hθ : (logStepCount r R' : ℝ) * K + C₀ + logStepCount R R' * K ≤
      (8 * K + C₀) / Real.log 2 * Real.log (2 + R' / r) := by
    have e1 := mul_le_mul_of_nonneg_right hN1 hK0.le
    have e2 := mul_le_mul_of_nonneg_right hN2 hK0.le
    have e3 := le_mul_of_one_le_right hC₀.le hu1
    have e4 : (8 * K + C₀) / Real.log 2 * Real.log (2 + R' / r) = (8 * K + C₀) * u := by
      rw [hu]
      ring
    rw [e4]
    linarith
  have h := ((hsum.of_le_ae hD hle).mono_scale hθ).mono_exponent hs0 (le_max_left s 1)
  exact h.mono_scale (le_of_eq (by ring))

end QSH

end
