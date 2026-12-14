import QuantitativeStochasticHomogenization.Ch06.Sec04.PlanarRandomInputs
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915Two
import QuantitativeStochasticHomogenization.Ch09.Sec02.MeasurableCorrectorsProof

/-!
# Theorem 4.1, (4.7) with `log^{1/2}`, from (4.147)

Armstrong–Kuusi–Mourrat, Section 4.7 (AKM 11612-11640): (4.144), that is (4.7), from (4.146),
(4.147) of Proposition 4.27 and "a comparison with `φ_e ∗ Φ_{R+|x−y|}` and the triangle
inequality". Proposition 4.27 is the named input `h427`, in the form of team A's statement qa-269
(as in `lemma_9_14_of`); the result is the approved statement
`theorem_4_1_oscillation_sqrtLog_statement` (`theorem_4_1_oscillation_sqrtLog_of_estimate_4_147`).

The route is that of `theorem_4_1_oscillation_log` with (4.147) in place of (4.148): with
`R' = R + |x − y|`, compare `(φ ∗ Φ_r)(x)` with `(φ ∗ Φ_{R'})(x)`, then `(φ ∗ Φ_{R'})(x)` with
`(φ ∗ Φ_{R'})(y)` by (4.146) (`Corrector.ae_abs_heatAverage_sub_le`, (4.133), with (4.2)), then
`(φ ∗ Φ_{R'})(y)` with `(φ ∗ Φ_R)(y)`.

Filled gap (Theorem 4.1 (4.7)): the print's "by stationarity, we will restrict to the case
`x = 0`" with only `ℤ²`-stationarity: (4.147) at the lattice point `⌊x⌋` by the stationarity of
the differences of heat averages (they depend on `∇φ` only), then from `⌊x⌋` to `x` by (4.146) at
the scales `r, R ≥ 2`; this is `Lemma915.scale_two` (ruling lc-coord2, 10 Dec), with the bound
`O_s(C(log^{1/2}(R/r) + 1))`.

Filled gap (Theorem 4.1 (4.7)): the print reduces to `2r ⩽ R`; for `r ⩽ R < 2r` the two averages
are compared by the argument of (4.148) (`aeOsBound_abs_heatAverage_sub_log`, at most four steps).

Filled gap (Theorem 4.1 (4.7)): `Λ = 1`, where Proposition 4.27 is not used: every coefficient
field is the identity, `0` is a corrector (`zeroCorrectorOne`), and the difference of the heat
averages is the same for every corrector (`Lemma915.ae_heatAverage_sub_eq_corrector`), so it
vanishes almost surely.

The estimates are proved for the exponent `max s 1 ∈ [1, 2)`, where `O_s` bounds add, and passed
to `s` by `AEOsBound.mono_exponent`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

private theorem rpow_neg_two_div_two_eq_inv' (ρ : ℝ) : ρ ^ (-((2 : ℕ) : ℝ) / 2) = ρ⁻¹ := by
  rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- `|a − b| ≤ |c − a| + |c − d| + |d − b|`. -/
private theorem abs_sub_le_three' (a b c d : ℝ) : |a - b| ≤ |c - a| + |c - d| + |d - b| := by
  have t1 := abs_sub_le a c b
  have t2 := abs_sub_le c d b
  rw [abs_sub_comm a c] at t1
  linarith

/-- **Theorem 4.1, (4.7)** (`d = 2`), from (4.147) of Proposition 4.27 (`h427`, the form of team
A's statement qa-269): for `Λ ≥ 1`, `s ∈ (0, 2)`, `e ∈ B₁`, `2 ≤ r ≤ R` and `x, y ∈ ℝ²`,
`|(φ_e ∗ Φ_r)(x) − (φ_e ∗ Φ_R)(y)| ≤ O_s(C log^{1/2}(2 + (R + |x − y|)/r))`.
See the module docstring for the filled gaps. -/
theorem theorem_4_1_oscillation_sqrtLog_of_estimate_4_147
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    theorem_4_1_oscillation_sqrtLog_statement := by
  intro Λ s hΛ hs0 hs2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hl
  -- the square root of the logarithm is at least `√(log 2)`
  have hw : ∀ r R' : ℝ, 0 < r → 0 < R' →
      Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 + R' / r)) := fun r R' hr hR' =>
    Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith [div_pos hR' hr]))
  rcases hΛ.eq_or_lt with h1 | hΛ1
  · -- `Λ = 1`: the difference vanishes almost surely
    subst h1
    refine ⟨1 / Real.log 2 ^ s⁻¹ / Real.sqrt (Real.log 2), by positivity,
      fun P hP S e he r R hr hrR x y => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    have hR0 : 0 < R := by linarith
    set φ := S.corrector e with hφ
    refine ⟨?_, ?_⟩
    · filter_upwards [φ.ae_heatCalculus le_rfl] with a ha
      exact ⟨ha.2.1 x r hr0, ha.2.1 y R hR0⟩
    have h0 := osBound_of_le_const (P := P) (X := fun _ => (0 : ℝ)) measurable_const hs0
      one_pos (Eventually.of_forall fun _ => zero_le_one)
    refine ((h0.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).of_le_ae
      (continuous_abs.measurable.comp_aemeasurable
        (φ.aemeasurable_heatAverage_sub le_rfl x y hr0 hR0)) ?_).mono_scale ?_
    · filter_upwards [Lemma915.ae_heatAverage_sub_eq_corrector le_rfl le_rfl hP φ
        (zeroCorrectorOne P e) x y hr0 hR0] with a ha
      simp [ha, zeroCorrectorOne]
    · have hW := hw r (R + euclideanNorm (x - y)) hr0 (by linarith [euclideanNorm_nonneg' (x - y)])
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]
      exact mul_le_mul_of_nonneg_left hW (by positivity)
  -- `Λ > 1`
  set s₁ := max s 1 with hs₁
  have hs₁1 : 1 ≤ s₁ := le_max_right _ _
  have hs₁2 : s₁ < 2 := max_lt hs2 (by norm_num)
  obtain ⟨C₀, hC₀, hgrad⟩ := theorem_4_1_gradient (d := 2) le_rfl hΛ1 (by linarith) hs₁2
  obtain ⟨C₂, hC₂, h2⟩ := Lemma915.scale_two hΛ1 (h427 Λ hΛ1) hs₁1 hs₁2
  set K : ℝ := 2 ^ (((2 : ℕ) : ℝ) / 2) * Real.exp 2 * C₀ with hK
  have hK0 : 0 < K := by positivity
  set B : ℝ := C₂ + 4 * K with hB
  have hB0 : 0 < B := by positivity
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * (2 * B + (2 * B + C₀) / Real.sqrt (Real.log 2)),
    mul_pos (Real.rpow_pos_of_pos he1 _) (by positivity),
    fun P hP S e he r R hr hrR x y => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  set φ := S.corrector e with hφ
  have hb : ∀ (p : Vec 2) (ρ : ℝ), 1 ≤ ρ → AEOsBound P
      (fun a => euclideanNorm (∫ z, heatKernel p ρ z • φ.grad a z)) s₁ (C₀ * ρ⁻¹) :=
    fun p ρ hρ => by
      have h := (hgrad P hP S e he p ρ hρ).2
      rwa [rpow_neg_two_div_two_eq_inv'] at h
  refine ⟨?_, ?_⟩
  · filter_upwards [φ.ae_heatCalculus hΛ] with a ha
    exact ⟨ha.2.1 x r hr0, ha.2.1 y R hR0⟩
  -- one change of scale at one centre: (4.147) at the centre `p` if `2ρ ≤ ρ'`, (4.148) otherwise
  have hscale : ∀ (p : Vec 2) (ρ ρ' : ℝ), 2 ≤ ρ → ρ ≤ ρ' →
      AEOsBound P (fun a => |(∫ z, heatKernel p ρ' z * φ.potential a z) -
        ∫ z, heatKernel p ρ z * φ.potential a z|) s₁
        (B * (Real.sqrt (Real.log (ρ' / ρ)) + 1)) := by
    intro p ρ ρ' hρ hρρ'
    have hρ0 : 0 < ρ := by linarith
    have hsq := Real.sqrt_nonneg (Real.log (ρ' / ρ))
    by_cases h2ρ : 2 * ρ ≤ ρ'
    · have h := h2 P hP e he φ p ρ ρ' hρ h2ρ
      simp_rw [abs_sub_comm (∫ z, heatKernel p ρ z * φ.potential _ z)] at h
      exact h.mono_scale (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · push Not at h2ρ
      have h := aeOsBound_abs_heatAverage_sub_log hΛ φ hs₁1 hb (by linarith) hρρ' p
      have hN := logStepCount_le hρ0 hρρ'
      have hlog : Real.log (ρ' / ρ) ≤ Real.log 2 :=
        Real.log_le_log (div_pos (by linarith) hρ0) ((div_lt_iff₀ hρ0).2 (by linarith)).le
      have hN4 : (logStepCount ρ ρ' : ℝ) ≤ 4 := by
        have : 2 * Real.log (ρ' / ρ) / Real.log 2 ≤ 2 := by
          rw [div_le_iff₀ hl]
          linarith
        linarith
      refine h.mono_scale ?_
      calc (logStepCount ρ ρ' : ℝ) * K ≤ 4 * K := mul_le_mul_of_nonneg_right hN4 hK0.le
        _ ≤ B * (Real.sqrt (Real.log (ρ' / ρ)) + 1) := by nlinarith
  set R' := R + euclideanNorm (x - y) with hR'
  have hxy0 := euclideanNorm_nonneg' (x - y)
  have hRR' : R ≤ R' := by linarith
  have hR'0 : 0 < R' := by linarith
  have B1 := hscale x r R' hr (hrR.trans hRR')
  have B3 := hscale y R R' (hr.trans hrR) hRR'
  have B2 : AEOsBound P (fun a => R' * φ.segmentGrad R' x y a) s₁ C₀ := by
    have h := (φ.osBound_segmentGrad hs₁1 (fun p => (hb p R' (by linarith)).osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad φ p R')) x y).const_mul hR'0
    rw [show R' * (C₀ * R'⁻¹) = C₀ by field_simp [hR'0.ne']] at h
    exact ⟨h.1.aemeasurable, h.2⟩
  have hsum := (B1.add B2 hs₁1).add B3 hs₁1
  have hD := continuous_abs.measurable.comp_aemeasurable
    (φ.aemeasurable_heatAverage_sub hΛ x y hr0 hR0)
  have hle : ∀ᵐ a ∂P, |(∫ z, heatKernel x r z * φ.potential a z) -
      ∫ z, heatKernel y R z * φ.potential a z| ≤
      |(∫ z, heatKernel x R' z * φ.potential a z) - ∫ z, heatKernel x r z * φ.potential a z| +
        R' * φ.segmentGrad R' x y a +
        |(∫ z, heatKernel y R' z * φ.potential a z) - ∫ z, heatKernel y R z * φ.potential a z| := by
    filter_upwards [φ.ae_abs_heatAverage_sub_le hΛ] with a ha
    have h2 : _ ≤ euclideanNorm (y - x) * φ.segmentGrad R' x y a := ha R' hR'0 x y
    have hyx : euclideanNorm (y - x) ≤ R' := by
      rw [← neg_sub, BaseExponent.euclideanNorm_neg]
      linarith
    have h2' := h2.trans (mul_le_mul_of_nonneg_right hyx (φ.segmentGrad_nonneg _ _ _ _))
    rw [abs_sub_comm] at h2'
    have h3 := abs_sub_le_three' (∫ z, heatKernel x r z * φ.potential a z)
      (∫ z, heatKernel y R z * φ.potential a z) (∫ z, heatKernel x R' z * φ.potential a z)
      (∫ z, heatKernel y R' z * φ.potential a z)
    linarith
  -- the constants
  set w := Real.sqrt (Real.log (2 + R' / r)) with hwdef
  have hqw : Real.sqrt (Real.log 2) ≤ w := hw r R' hr0 hR'0
  have hLa : Real.sqrt (Real.log (R' / r)) ≤ w :=
    Real.sqrt_le_sqrt (Real.log_le_log (div_pos hR'0 hr0) (by linarith))
  have hLb : Real.sqrt (Real.log (R' / R)) ≤ w :=
    (Real.sqrt_le_sqrt (Real.log_le_log (div_pos hR'0 hR0)
      (div_le_div_of_nonneg_left hR'0.le hr0 hrR))).trans hLa
  have hwq : 1 ≤ w / Real.sqrt (Real.log 2) := (one_le_div hq).2 hqw
  have hθ : B * (Real.sqrt (Real.log (R' / r)) + 1) + C₀ +
      B * (Real.sqrt (Real.log (R' / R)) + 1) ≤
      (2 * B + (2 * B + C₀) / Real.sqrt (Real.log 2)) * w := by
    have e1 := mul_le_mul_of_nonneg_left hLa hB0.le
    have e2 := mul_le_mul_of_nonneg_left hLb hB0.le
    have e3 : 2 * B + C₀ ≤ (2 * B + C₀) * (w / Real.sqrt (Real.log 2)) :=
      le_mul_of_one_le_right (by positivity) hwq
    have e4 : (2 * B + (2 * B + C₀) / Real.sqrt (Real.log 2)) * w =
        2 * B * w + (2 * B + C₀) * (w / Real.sqrt (Real.log 2)) := by ring
    rw [e4]
    linarith
  have h := ((hsum.of_le_ae hD hle).mono_scale hθ).mono_exponent hs0 (le_max_left s 1)
  exact h.mono_scale (le_of_eq (by ring))

end QSH

end
