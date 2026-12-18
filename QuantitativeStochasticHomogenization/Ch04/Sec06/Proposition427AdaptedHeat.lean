import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma323
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Change
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417

/-!
# Proposition 4.27, Step 7: (3.106) for the heat kernel of `ā`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 3.23, (3.106) (p. 105), as used in the chain for `Σ E S_k` of Step 7 of
Proposition 4.27 (p. 188) under the erratum E-4.27-S6, where the printed `Φ` is the heat
kernel `Φ^ā` of `∂_t = ∇·ā∇`.

* Step 1 (filled gap): (3.106) for the Euclidean heat kernel, for every datum and every `|e| ≤ 1`,
  at every heat time `s ≥ 1/4` (`p427_expectation_heat_grad`). Lemma 3.23 is printed for one datum,
  `e ∈ ∂B₁` and `r ≥ 1`; the datum and `|e| ≤ 1` follow from `Corrector.ae_grad_eq` (through
  `ae_corrector_ae_eq_correctedField_l417`) and the linearity of the corrected field, and the heat
  times in `[1/4, 1)` from the trivial bound `E ∫ Φ(s, w − y)|∇φ_e(y)| dy ≤ M`
  (`p427_lintegral_heat_grad_le`, from the Gaussian energy bound of the corrected field and
  `Φ(s) ≤ 2^d Φ(1)` on `[1/4, 1]`, `p427_euclideanHeatKernel_le_two_pow`).
* Steps 2-3 (erratum E-4.27-S6): in the frame `U` of `ā` the adapted kernel at heat times `λ_k t`
  splits as `Φ^ā(t) = Φ(t/2) ∗ K_t`, `K_t` the frame Gaussian at heat times `(λ_k − 1/2) t`
  (the adapted kernel of frame `U`, `2λ − 1`, at time `t/2`), `K_t > 0`, `∫ K_t = 1`
  (`p427_adaptedHeatKernel_split`); with Fubini,
  `E(Φ^ā(t) ∗ ∇φ_e)(x) = ∫ K_t(z) E(Φ(t/2) ∗ ∇φ_e)(x − z) dz`, which is at most `C e^{-ct}` for
  `t ≥ 1/2` (`p427_expectation_adaptedHeat_grad`).

Heat times follow `euclideanHeatKernel`: `Φ(s, x) = (4πs)^{-d/2} e^{-|x|²/4s}` has variance `2s`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Matrix

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-! ## The Euclidean kernel at small times and the corrected field -/

theorem p427_euclideanHeatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (v : Vec d) :
    0 ≤ euclideanHeatKernel t v :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- Filled gap (Step 1, heat times in `[1/4, 1)`): `Φ(s, v) ≤ 2^d Φ(1, v)` for `1/4 ≤ s ≤ 1`. -/
theorem p427_euclideanHeatKernel_le_two_pow {s : ℝ} (hs : 1 / 4 ≤ s) (hs1 : s ≤ 1) (v : Vec d) :
    euclideanHeatKernel s v ≤ 2 ^ d * euclideanHeatKernel 1 v := by
  have hs0 : 0 < s := by linarith
  have hpi := Real.pi_pos
  have hq := euclideanSq_nonneg v
  unfold euclideanHeatKernel
  have hexp : Real.exp (-euclideanSq v / (4 * s)) ≤ Real.exp (-euclideanSq v / (4 * 1)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hd0 : -(d : ℝ) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h4 : (4 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ d)⁻¹ := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
  have hrp : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) ≤
      2 ^ d * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
    have h1 : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) ≤ Real.pi ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hpi (by nlinarith) hd0
    have h2 : Real.pi ^ (-(d : ℝ) / 2) = 2 ^ d * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
      rw [mul_one, Real.mul_rpow (by norm_num) hpi.le, h4, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    linarith
  calc (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq v / (4 * s))
      ≤ (2 ^ d * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2)) * Real.exp (-euclideanSq v / (4 * 1)) :=
        mul_le_mul hrp hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `Φ(s, v) ≤ 2^d Φ(max s 1, v)` for `s ≥ 1/4`. -/
theorem p427_euclideanHeatKernel_le_max {s : ℝ} (hs : 1 / 4 ≤ s) (v : Vec d) :
    euclideanHeatKernel s v ≤ 2 ^ d * euclideanHeatKernel (max s 1) v := by
  rcases le_total s 1 with hs1 | hs1
  · rw [max_eq_right hs1]
    exact p427_euclideanHeatKernel_le_two_pow hs hs1 v
  · rw [max_eq_left hs1]
    exact le_mul_of_one_le_left (p427_euclideanHeatKernel_nonneg (by linarith) v)
      (one_le_pow₀ (by norm_num))

theorem p427_correctedField_smul {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (a : CoefficientField d Λ) (c : ℝ) (ξ x : Vec d) :
    correctedField S a (c • ξ) x = c • correctedField S a ξ x := by
  simp only [correctedField, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

theorem p427_exists_unit_smul (hd : 1 ≤ d) (e : Vec d) :
    ∃ u : Vec d, euclideanNorm u = 1 ∧ e = euclideanNorm e • u := by
  by_cases h0 : e = 0
  · refine ⟨unitVector ⟨0, hd⟩, ?_, ?_⟩
    · simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
    · simp [h0, euclideanNorm, euclideanSq, dot]
  · have hn : euclideanNorm e ≠ 0 := fun h => h0 (eq_zero_of_euclideanNorm_eq_zero h)
    refine ⟨(euclideanNorm e)⁻¹ • e, ?_, ?_⟩
    · rw [euclideanNorm_smul_abs, abs_inv, abs_of_nonneg (euclideanNorm_nonneg e),
        inv_mul_cancel₀ hn]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-! ## Step 1: (3.106) for every datum, `|e| ≤ 1` and heat times `s ≥ 1/4` -/

/-- Filled gap (Step 1, the trivial bound): there is `M(d, Λ)`, chosen before the law, with
`E ∫ Φ(s, w − y)|∇φ_e(y)| dy ≤ M` for every datum, `|e| ≤ 1`, `w` and heat time `s ≥ 1/4`
(the Gaussian energy bound of the corrected field of Proposition 3.21's datum, the envelope
`∫ Φ_{w,r}|G_e| ≤ |e|(1 + B)/2`, `Corrector.ae_grad_eq`, and `Φ(s) ≤ 2^d Φ(max s 1)`). -/
theorem p427_lintegral_heat_grad_le (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d), euclideanNorm e ≤ 1 → ∀ (w : Vec d) (s : ℝ),
        1 / 4 ≤ s → ∫⁻ a, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) *
          ‖(S.corrector e).grad a y‖ₑ) ∂P ≤ ENNReal.ofReal M := by
  obtain ⟨Cr, μr, hCμ, hrate⟩ := uniformGaussianCorrectorRate d hd Λ hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1d : (1 : ℝ) < d := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨hC1, hμ1⟩ := hCμ 1 one_pos h1d
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = gaussianRateEnergyScale 1 (Cr 1) Λ := ⟨_, rfl⟩
  have hCN0 : 0 < CN := by
    rw [hCN]
    exact lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC1))
  have hm : 0 ≤ momentConstant (1 / d) * CN ^ (d : ℝ) :=
    mul_nonneg (momentConstant_pos _).le (Real.rpow_nonneg hCN0.le _)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ,
      M₀ = 1 / 2 * (1 + CN) + 1 + CN / 2 * (momentConstant (1 / d) * CN ^ (d : ℝ)) := ⟨_, rfl⟩
  have hM₀0 : 0 < M₀ := by
    rw [hM₀]
    nlinarith [mul_nonneg hCN0.le hm]
  refine ⟨2 ^ d * M₀, mul_pos (by positivity) hM₀0, fun P hP S e he w s hs => ?_⟩
  have := hP.1
  obtain ⟨S₁, hS₁⟩ := hrate P hP
  have hA := S₁.homogenizedMatrixBounds hΛ0
  have hN := (gaussianEnergyBound_of_rate_at S₁ (fun ξ => (hA ξ).2) one_pos hμ1.le
    (hS₁ 1 one_pos h1d)).2
  rw [← hCN] at hN
  obtain ⟨X, -, hX1, hXos, hXb⟩ := hN
  have hX0 : ∀ a, 0 ≤ X a w := fun a => zero_le_one.trans (hX1 a w)
  have hdr : (0 : ℝ) < d := by linarith
  obtain ⟨hXi, hXm⟩ := ((hXos w).rpow hX0 hdr).integral_le_factorial_mul fun a =>
    Real.rpow_nonneg (hX0 a) _
  have hEX : ∫ a, X a w ^ d ∂P ≤ momentConstant (1 / d) * CN ^ (d : ℝ) := by
    simpa only [Real.rpow_natCast, momentConstant] using hXm
  have hXi' : Integrable (fun a => X a w ^ d) P := by simpa only [Real.rpow_natCast] using hXi
  -- the radius `r = √(max s 1) ≥ 1`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (max s 1) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Real.one_le_sqrt.mpr (le_max_right _ _)
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = max s 1 := by
    rw [hr]
    exact Real.sq_sqrt (by positivity)
  have hdom : ∀ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) ≤
      ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (heatKernel w r y) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity), heatKernel, hr2, ← euclideanHeatKernel_neg,
      neg_sub]
    exact ENNReal.ofReal_le_ofReal (p427_euclideanHeatKernel_le_max hs _)
  -- the bound for each coefficient field
  set f : CoefficientField d Λ → ℝ := fun a => 1 / 2 * (1 + CN) + 1 + CN / 2 * X a w ^ d
    with hfdef
  have hper : ∀ᵐ a ∂P, ∫⁻ y, ENNReal.ofReal (heatKernel w r y) * ‖(S.corrector e).grad a y‖ₑ ≤
      ENNReal.ofReal (f a) := by
    filter_upwards [hXb w, ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S₁ e] with a ha hcf
    obtain ⟨h1, h2⟩ := ha r hr1 e
    obtain ⟨⟨hI, hIb⟩, -⟩ := gradient_flux_envelope hΛ0 S₁ e a w hr0 h1 h2
    have hpt : ∀ᵐ y, ENNReal.ofReal (heatKernel w r y) * ‖(S.corrector e).grad a y‖ₑ ≤
        ENNReal.ofReal (heatKernel w r y * ‖correctedField S₁ a e y‖) +
          ENNReal.ofReal (heatKernel w r y) := by
      filter_upwards [hcf] with y hy
      have hy' : e + (S.corrector e).grad a y = correctedField S₁ a e y := hy
      have hΦ0 := heatKernel_nonneg w r y
      have hn : ‖(S.corrector e).grad a y‖ ≤ ‖correctedField S₁ a e y‖ + 1 := by
        have hg' : (S.corrector e).grad a y = correctedField S₁ a e y - e := by
          rw [← hy', add_sub_cancel_left]
        rw [hg']
        have := (norm_le_euclideanNorm e).trans he
        linarith [norm_sub_le (correctedField S₁ a e y) e]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hΦ0,
        ← ENNReal.ofReal_add (mul_nonneg hΦ0 (norm_nonneg _)) hΦ0]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hn hΦ0])
    have hGm : Measurable fun y => correctedField S₁ a e y :=
      (measurable_correctedField S₁ e).comp (measurable_const.prodMk measurable_id)
    have hΦi := integrable_heatKernel w hr0
    calc ∫⁻ y, ENNReal.ofReal (heatKernel w r y) * ‖(S.corrector e).grad a y‖ₑ
        ≤ ∫⁻ y, (ENNReal.ofReal (heatKernel w r y * ‖correctedField S₁ a e y‖) +
          ENNReal.ofReal (heatKernel w r y)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (∫ y, heatKernel w r y * ‖correctedField S₁ a e y‖) +
          ENNReal.ofReal (∫ y, heatKernel w r y) := by
        rw [lintegral_add_left' (f := fun y =>
            ENNReal.ofReal (heatKernel w r y * ‖correctedField S₁ a e y‖))
            (ENNReal.measurable_ofReal.comp
              ((measurable_heatKernel w r).mul hGm.norm)).aemeasurable,
          ← ofReal_integral_eq_lintegral_ofReal hI
            (Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg w r y) (norm_nonneg _)),
          ← ofReal_integral_eq_lintegral_ofReal hΦi
            (Eventually.of_forall fun y => heatKernel_nonneg w r y)]
      _ ≤ ENNReal.ofReal (f a) := by
        rw [integral_heatKernel w hr0, ← ENNReal.ofReal_add
          (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg w r y) (norm_nonneg _))
          zero_le_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hXr : (X a w / r) ^ d ≤ X a w ^ d :=
          pow_le_pow_left₀ (div_nonneg (hX0 a) hr0.le) (div_le_self (hX0 a) hr1) d
        have hB : 0 ≤ 1 + CN * (1 + (X a w / r) ^ d) := add_nonneg zero_le_one
          (mul_nonneg hCN0.le (add_nonneg zero_le_one (pow_nonneg (div_nonneg (hX0 a) hr0.le) d)))
        have hen := euclideanNorm_nonneg e
        have h3 : euclideanNorm e / 2 * (1 + CN * (1 + (X a w / r) ^ d)) ≤
            1 / 2 * (1 + CN * (1 + X a w ^ d)) :=
          mul_le_mul (by linarith) (by nlinarith) hB (by norm_num)
        simp only [hfdef]
        nlinarith
  have hfi : Integrable f P := ((integrable_const _).add (hXi'.const_mul _))
  have hfE : ∫ a, f a ∂P ≤ M₀ := by
    simp only [hfdef]
    rw [integral_add (integrable_const _) (hXi'.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul, hM₀]
    nlinarith [mul_le_mul_of_nonneg_left hEX (by linarith : (0 : ℝ) ≤ CN / 2)]
  calc ∫⁻ a, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) *
        ‖(S.corrector e).grad a y‖ₑ) ∂P
      ≤ ∫⁻ a, ENNReal.ofReal (2 ^ d) *
          (∫⁻ y, ENNReal.ofReal (heatKernel w r y) * ‖(S.corrector e).grad a y‖ₑ) ∂P := by
        refine lintegral_mono fun a => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun y => by
          rw [← mul_assoc]
          exact mul_le_mul' (hdom y) le_rfl
    _ ≤ ∫⁻ a, ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (f a) ∂P :=
        lintegral_mono_ae (hper.mono fun a ha => mul_le_mul' le_rfl ha)
    _ = ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (∫ a, f a ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun a => by
            simp only [hfdef]
            have := pow_nonneg (hX0 a) d
            positivity)]
    _ ≤ ENNReal.ofReal (2 ^ d * M₀) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfE (by positivity))

/-- Filled gap (Step 1): (3.106) for the Euclidean heat kernel, for every datum, every `|e| ≤ 1`
and every heat time `s ≥ 1/4`: `|E (Φ(s) ∗ ∇φ_e)(w)| ≤ C e^{-cs}`, with `c, C` chosen before the
law. From Lemma 3.23 (`lemma_3_23`, one datum, `e ∈ ∂B₁`, `r = √s ≥ 1`) by
`ae_corrector_ae_eq_correctedField_l417` and the linearity of the corrected field; heat times in
`[1/4, 1)` by the trivial bound (`p427_lintegral_heat_grad_le`). -/
theorem p427_expectation_heat_grad (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d), euclideanNorm e ≤ 1 → ∀ (w : Vec d) (s : ℝ),
        1 / 4 ≤ s →
        ‖∫ a, (∫ y, euclideanHeatKernel s (w - y) • (S.corrector e).grad a y) ∂P‖ ≤
          C * Real.exp (-(c * s)) := by
  obtain ⟨c, C, hc, hC, h323⟩ := lemma_3_23 hd hΛ
  obtain ⟨M, hM, hMb⟩ := p427_lintegral_heat_grad_le hd hΛ
  refine ⟨c, C + M * Real.exp c, hc, add_pos hC (mul_pos hM (Real.exp_pos c)),
    fun P hP S e he w s hs => ?_⟩
  have hexp := (Real.exp_pos (-(c * s))).le
  have hMexp := mul_nonneg (mul_nonneg hM.le (Real.exp_pos c).le) hexp
  rcases lt_or_ge s 1 with hs1 | hs1
  · have hle : ‖∫ a, (∫ y, euclideanHeatKernel s (w - y) • (S.corrector e).grad a y) ∂P‖ ≤ M := by
      have h1 : ∀ a, ‖∫ y, euclideanHeatKernel s (w - y) • (S.corrector e).grad a y‖ₑ ≤
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) * ‖(S.corrector e).grad a y‖ₑ :=
        fun a => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => by
          rw [enorm_smul, Real.enorm_of_nonneg (p427_euclideanHeatKernel_nonneg (by linarith) _)]))
      have h := (enorm_integral_le_lintegral_enorm (μ := P)
        (fun a => ∫ y, euclideanHeatKernel s (w - y) • (S.corrector e).grad a y)).trans
        ((lintegral_mono h1).trans (hMb P hP S e he w s hs))
      rw [← ofReal_norm] at h
      exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp h
    have hMe : M ≤ M * Real.exp c * Real.exp (-(c * s)) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hM.le (Real.one_le_exp (by nlinarith))
    nlinarith [mul_nonneg hC.le hexp]
  · obtain ⟨S₀, h0⟩ := h323 P hP
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt s := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := by
      rw [hr]
      exact Real.one_le_sqrt.mpr hs1
    have hr2 : r ^ 2 = s := by
      rw [hr]
      exact Real.sq_sqrt (by linarith)
    obtain ⟨u, hu, heu⟩ := p427_exists_unit_smul (by omega) e
    obtain ⟨-, -, -, -, hb, -, -⟩ := h0 w r hr1 u hu
    rw [hr2] at hb
    have hae : ∀ᵐ a ∂P, ∫ y, euclideanHeatKernel s (w - y) • (S.corrector e).grad a y =
        euclideanNorm e • ∫ y, heatKernel w r y • (correctedField S₀ a u y - u) := by
      filter_upwards [ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S₀ e] with a ha
      rw [← integral_smul]
      refine integral_congr_ae (ha.mono fun y hy => ?_)
      have hy' : e + (S.corrector e).grad a y = correctedField S₀ a e y := hy
      have hg : (S.corrector e).grad a y = euclideanNorm e • (correctedField S₀ a u y - u) := by
        rw [smul_sub, ← p427_correctedField_smul, ← heu, ← hy', add_sub_cancel_left]
      have hk : heatKernel w r y = euclideanHeatKernel s (w - y) := by
        rw [heatKernel, hr2, ← euclideanHeatKernel_neg, neg_sub]
      simp only
      rw [hg, hk, smul_comm]
    rw [integral_congr_ae hae, integral_smul, norm_smul,
      Real.norm_of_nonneg (euclideanNorm_nonneg e)]
    calc euclideanNorm e * ‖∫ a, (∫ y, heatKernel w r y • (correctedField S₀ a u y - u)) ∂P‖
        ≤ 1 * euclideanNorm (∫ a, (∫ y, heatKernel w r y • (correctedField S₀ a u y - u)) ∂P) :=
          mul_le_mul he (norm_le_euclideanNorm _) (norm_nonneg _) zero_le_one
      _ ≤ C * Real.exp (-(c * s)) := by rw [one_mul]; exact hb
      _ ≤ (C + M * Real.exp c) * Real.exp (-(c * s)) := by nlinarith

/-! ## Steps 2-3: the splitting `Φ^ā(t) = Φ(t/2) ∗ K_t` -/

/-- Departure from the printed proof (erratum E-4.27-S6): the splitting `Φ^ā(t) = Φ(t/2) ∗ K_t` in the frame `U`
of `ā = Uᵀ diag(λ) U`: `Φ^ā(t)` is the frame Gaussian at heat times `λ_k t`, and
`λ_k t = t/2 + (λ_k − 1/2) t`, so `K_t(z) = ∏_k Φ₁((λ_k − 1/2) t, (Uz)_k)` (the adapted kernel of
frame `U`, `2λ − 1`, at time `t/2`), nondegenerate for `λ_k ≥ 1`. -/
theorem p427_adaptedHeatKernel_split {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ k, 1 ≤ lam k) {t : ℝ} (ht : 0 < t) (v : Vec d) :
    p427AdaptedHeatKernel (p427FrameRoot U lam) t v =
      ∫ z, anisoKernel (fun k => (lam k - 1 / 2) * t) 0 (U *ᵥ z) *
        euclideanHeatKernel (t / 2) (v - z) := by
  have he : ∀ k, 0 < (lam k - 1 / 2) * t := fun k => mul_pos (by linarith [hlam k]) ht
  have hsplit : ∀ w, ∫ y, anisoKernel (fun k => (lam k - 1 / 2) * t) 0 (w - y) *
      euclideanHeatKernel (t / 2) y = anisoKernel (fun k => lam k * t) 0 w := fun w => by
    rw [integral_anisoKernel_sub_mul_heatKernel he (half_pos ht) w]
    exact congrArg (fun b => anisoKernel b 0 w) (funext fun k => by ring)
  rw [integral_rotKernel_mul_heatKernel hU hsplit v]
  have h := p427AdaptedHeatKernel_frameRoot (lam := lam) hU (fun k => by linarith [hlam k]) ht v 0
  rw [sub_zero] at h
  rw [h, rotKernel, sub_zero]

/-- Departure from the printed proof (erratum E-4.27-S6): the splitting of the adapted Gaussian transfers
the Euclidean Gaussian first-moment and expectation bounds of a jointly measurable field
to the adapted frame. The first moment justifies both applications of Fubini. -/
theorem p427_expectation_adaptedHeat_of_field {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P]
    (g : CoefficientField d Λ → Vec d → Vec d)
    (hg : Measurable fun p : CoefficientField d Λ × Vec d => g p.1 p.2)
    {M c C : ℝ}
    (hMb : ∀ (w : Vec d) (s : ℝ), 1 / 4 ≤ s →
      ∫⁻ a, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) * ‖g a y‖ₑ) ∂P ≤
        ENNReal.ofReal M)
    (hE : ∀ (w : Vec d) (s : ℝ), 1 / 4 ≤ s →
      ‖∫ a, (∫ y, euclideanHeatKernel s (w - y) • g a y) ∂P‖ ≤ C * Real.exp (-(c * s)))
    (U : Mat d) (hU : U.transpose * U = 1) (lam : Fin d → ℝ) (hlam : ∀ k, 1 ≤ lam k)
    (x : Vec d) (t : ℝ) (ht : 1 / 2 ≤ t) :
    Integrable (fun a => ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) • g a y) P ∧
      euclideanNorm (∫ a, (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) •
        g a y) ∂P) ≤ ((d : ℝ) + 1) * C * Real.exp (-(c / 2 * t)) := by
  have ht0 : 0 < t := by linarith
  have hs : 1 / 4 ≤ t / 2 := by linarith
  -- the kernel `K_t`
  have heK : ∀ k, 0 < (lam k - 1 / 2) * t := fun k => mul_pos (by linarith [hlam k]) ht0
  set K : Vec d → ℝ := fun z => anisoKernel (fun k => (lam k - 1 / 2) * t) 0 (U *ᵥ z)
    with hKdef
  have hK0 : ∀ z, 0 ≤ K z := fun z => (anisoKernel_zero_pos heK _).le
  have hKe : ∀ z, ‖K z‖ₑ = ENNReal.ofReal (K z) := fun z => Real.enorm_of_nonneg (hK0 z)
  have hKc : Continuous K := (contDiff_anisoKernel _ 0).continuous.comp (continuous_mulVec U)
  have hKi : Integrable K :=
    (measurePreserving_mulVec_of_orthogonal hU).integrable_comp_of_integrable
      (integrable_anisoKernel_zero heK)
  have hK1 : ∫ z, K z = 1 :=
    (integral_comp_mulVec_of_orthogonal hU _).trans (integral_anisoKernel_zero heK)
  have hKl : ∫⁻ z, ENNReal.ofReal (K z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hK0), hK1,
      ENNReal.ofReal_one]
  -- the Euclidean averages at time `t/2` and their majorants
  have hΦc : Continuous (euclideanHeatKernel (d := d) (t / 2)) := continuous_euclideanHeatKernel _
  have hΦ0 : ∀ v : Vec d, 0 ≤ euclideanHeatKernel (t / 2) v :=
    fun v => p427_euclideanHeatKernel_nonneg (by linarith) v
  have hΦe : ∀ v : Vec d, ‖euclideanHeatKernel (t / 2) v‖ₑ =
      ENNReal.ofReal (euclideanHeatKernel (t / 2) v) := fun v => Real.enorm_of_nonneg (hΦ0 v)
  set F : CoefficientField d Λ × Vec d → Vec d :=
    fun p => ∫ y, euclideanHeatKernel (t / 2) (p.2 - y) • g p.1 y with hFdef
  set L : CoefficientField d Λ × Vec d → ℝ≥0∞ :=
    fun p => ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (t / 2) (p.2 - y)) * ‖g p.1 y‖ₑ
    with hLdef
  have hFm : StronglyMeasurable F :=
    StronglyMeasurable.integral_prod_right' (f := fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      euclideanHeatKernel (t / 2) (q.1.2 - q.2) • g q.1.1 q.2)
      ((hΦc.measurable.comp (measurable_fst.snd.sub measurable_snd)).smul
        (hg.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  have hLm : Measurable L :=
    Measurable.lintegral_prod_right' (f := fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      ENNReal.ofReal (euclideanHeatKernel (t / 2) (q.1.2 - q.2)) * ‖g q.1.1 q.2‖ₑ)
      ((ENNReal.measurable_ofReal.comp
        (hΦc.measurable.comp (measurable_fst.snd.sub measurable_snd))).mul
        (hg.comp (measurable_fst.fst.prodMk measurable_snd)).enorm)
  have hFL : ∀ p, ‖F p‖ₑ ≤ L p := fun p => (enorm_integral_le_lintegral_enorm _).trans
    (le_of_eq (lintegral_congr fun y => by rw [enorm_smul, hΦe]))
  -- the majorant of the splitting
  have hJm : Measurable (fun p : CoefficientField d Λ × Vec d =>
      ENNReal.ofReal (K p.2) * L (p.1, x - p.2)) :=
    (ENNReal.measurable_ofReal.comp (hKc.measurable.comp measurable_snd)).mul
      (hLm.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
  have hJ : ∫⁻ a, (∫⁻ z, ENNReal.ofReal (K z) * L (a, x - z)) ∂P ≤ ENNReal.ofReal M := by
    rw [lintegral_lintegral_swap hJm.aemeasurable]
    calc ∫⁻ z, ∫⁻ a, ENNReal.ofReal (K z) * L (a, x - z) ∂P
        = ∫⁻ z, ENNReal.ofReal (K z) * ∫⁻ a, L (a, x - z) ∂P :=
          lintegral_congr fun z => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ z, ENNReal.ofReal (K z) * ENNReal.ofReal M :=
          lintegral_mono fun z => mul_le_mul' le_rfl (hMb (x - z) (t / 2) hs)
      _ = ENNReal.ofReal M := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hKl, one_mul]
  -- the integrable field `(a, z) ↦ K_t(z) (Φ(t/2) ∗ ∇φ_e)(x − z)`
  have hFzm : StronglyMeasurable (fun p : CoefficientField d Λ × Vec d =>
      K p.2 • F (p.1, x - p.2)) :=
    (hKc.measurable.comp measurable_snd).stronglyMeasurable.smul
      (hFm.comp_measurable (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
  have hFz : Integrable (fun p : CoefficientField d Λ × Vec d => K p.2 • F (p.1, x - p.2))
      (P.prod volume) := by
    refine ⟨hFzm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖K p.2 • F (p.1, x - p.2)‖ₑ ∂(P.prod volume) < ⊤
    rw [lintegral_prod _ hFzm.measurable.enorm.aemeasurable]
    refine lt_of_le_of_lt (le_trans (lintegral_mono fun a => lintegral_mono fun z => ?_) hJ)
      ENNReal.ofReal_lt_top
    rw [enorm_smul, hKe]
    exact mul_le_mul' le_rfl (hFL _)
  -- pathwise: `Φ^ā(t) ∗ ∇φ_e = K_t ∗ (Φ(t/2) ∗ ∇φ_e)`
  have hfin : ∀ᵐ a ∂P, ∫⁻ z, ENNReal.ofReal (K z) * L (a, x - z) < ⊤ :=
    ae_lt_top hJm.lintegral_prod_right' (lt_of_le_of_lt hJ ENNReal.ofReal_lt_top).ne
  have hpath : ∀ᵐ a ∂P, ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) • g a y =
      ∫ z, K z • F (a, x - z) := by
    filter_upwards [hfin] with a ha
    have hga : Measurable (g a) := hg.comp measurable_prodMk_left
    have hm : StronglyMeasurable (fun q : Vec d × Vec d =>
        K q.1 • (euclideanHeatKernel (t / 2) (x - q.1 - q.2) • g a q.2)) :=
      ((hKc.comp continuous_fst).measurable.smul
        ((hΦc.measurable.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).smul
          (hga.comp measurable_snd))).stronglyMeasurable
    have hint : Integrable (fun q : Vec d × Vec d =>
        K q.1 • (euclideanHeatKernel (t / 2) (x - q.1 - q.2) • g a q.2)) (volume.prod volume) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      show ∫⁻ q, ‖K q.1 • (euclideanHeatKernel (t / 2) (x - q.1 - q.2) • g a q.2)‖ₑ
        ∂(volume.prod volume) < ⊤
      rw [lintegral_prod _ hm.measurable.enorm.aemeasurable]
      refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) ha
      simp only [enorm_smul, hKe, hΦe]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) • g a y
        = ∫ y, (∫ z, K z * euclideanHeatKernel (t / 2) (x - y - z)) • g a y := by
          congr 1
          funext y
          rw [p427_adaptedHeatKernel_split hU (hlam) ht0]
      _ = ∫ y, ∫ z, K z • (euclideanHeatKernel (t / 2) (x - z - y) • g a y) := by
          congr 1
          funext y
          rw [← integral_smul_const]
          congr 1
          funext z
          rw [smul_smul, sub_right_comm]
      _ = ∫ z, ∫ y, K z • (euclideanHeatKernel (t / 2) (x - z - y) • g a y) :=
          (integral_integral_swap hint).symm
      _ = ∫ z, K z • F (a, x - z) := by
          congr 1
          funext z
          rw [integral_smul]
  refine ⟨hFz.integral_prod_left.congr (hpath.mono fun a ha => ha.symm), ?_⟩
  have hmain : ∫ a, (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) • g a y) ∂P =
      ∫ z, K z • ∫ a, F (a, x - z) ∂P := by
    rw [integral_congr_ae hpath, integral_integral_swap hFz]
    congr 1
    funext z
    rw [integral_smul]
  rw [hmain]
  have hB : ‖∫ z, K z • ∫ a, F (a, x - z) ∂P‖ ≤ C * Real.exp (-(c * (t / 2))) := by
    refine (norm_integral_le_of_norm_le (hKi.mul_const (C * Real.exp (-(c * (t / 2)))))
      (Eventually.of_forall fun z => ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (hK0 z)]
      exact mul_le_mul_of_nonneg_left (hE (x - z) (t / 2) hs) (hK0 z)
    · rw [integral_mul_const, hK1, one_mul]
  calc euclideanNorm (∫ z, K z • ∫ a, F (a, x - z) ∂P)
      ≤ ((d : ℝ) + 1) * ‖∫ z, K z • ∫ a, F (a, x - z) ∂P‖ :=
        euclideanNorm_le_dimension_mul_norm _
    _ ≤ ((d : ℝ) + 1) * (C * Real.exp (-(c * (t / 2)))) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = ((d : ℝ) + 1) * C * Real.exp (-(c / 2 * t)) := by
        rw [show -(c * (t / 2)) = -(c / 2 * t) by ring]
        ring

/-- Departure from the printed proof (erratum E-4.27-S6): (3.106) for the `ā`-adapted kernel,
`|E(Φ^ā(t) ∗ ∇φ_e)(x)| ⩽ C e^{−ct}`, `t ⩾ 1/2`, from Lemma 3.23 (Filled gap: every datum and
`|e| ⩽ 1` by linearity; heat times in `[1/4, 1)` by the trivial bound) and the splitting
`Φ^ā(t) = Φ(t/2) ∗ K_t`, where `K_t` is the adapted kernel of frame `U`, `2λ − 1`, at time t/2;
used in the chain p. 188, which closes to `⩽ C`.

Here `ā = Uᵀ diag(λ) U` with `1 ≤ λ_k ≤ Λ`, `Φ^ā = p427AdaptedHeatKernel (p427FrameRoot U λ)` at
heat time `t` (heat times `λ_k t` in the frame), and Fubini gives
`E(Φ^ā(t) ∗ ∇φ_e)(x) = ∫ K_t(z) E(Φ(t/2) ∗ ∇φ_e)(x − z) dz` (`p427_adaptedHeatKernel_split`,
`p427_expectation_heat_grad`, `p427_lintegral_heat_grad_le`). The print uses Lemma 3.23 at
`Φ(t/2)` with `t ≥ r² ≥ 1`, i.e. below its printed range `r ≥ 1` (a print slip); hence `t ≥ 1/2`
here and the trivial bound at heat times in `[1/4, 1)`. -/
theorem p427_expectation_adaptedHeat_grad (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d), euclideanNorm e ≤ 1 →
      ∀ (U : Mat d), U.transpose * U = 1 → ∀ lam : Fin d → ℝ, (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      ∀ (x : Vec d) (t : ℝ), 1 / 2 ≤ t →
        Integrable (fun a => ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) •
          (S.corrector e).grad a y) P ∧
        euclideanNorm (∫ a, (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) •
          (S.corrector e).grad a y) ∂P) ≤ C * Real.exp (-(c * t)) := by
  obtain ⟨c, C, hc, hC, hE⟩ := p427_expectation_heat_grad hd hΛ
  obtain ⟨M, -, hMb⟩ := p427_lintegral_heat_grad_le hd hΛ
  refine ⟨c / 2, ((d : ℝ) + 1) * C, half_pos hc, mul_pos (by positivity) hC,
    fun P hP S e he U hU lam hlam x t ht => ?_⟩
  have := hP.1
  exact p427_expectation_adaptedHeat_of_field (S.corrector e).grad
    (S.corrector e).measurable_grad (hMb P hP S e he) (hE P hP S e he)
    U hU lam (fun k => (hlam k).1) x t ht

end QSH
