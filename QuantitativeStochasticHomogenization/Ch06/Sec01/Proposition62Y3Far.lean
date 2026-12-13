import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62OscillationRate
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps

/-!
# Proposition 6.2, (6.13): the large scales `Y₃` at the far points and below the random scale

Armstrong, Kuusi and Mourrat, Proposition 6.2, (6.13) (AKM 15618-15620): "The bound (6.13) is
proved by the same argument as Lemma 6.1, except that instead of appealing to Theorem 4.24 we
instead use the corrector bounds in Proposition 3.21." The large-scale term of (4.131),

`Y₃ = ∫_1^{R²} ∫ Ψ_R(y) |∇S ∗ Φ_{√t}(y)|² dy dt`,

carries the heat averages at every point `y`, also far from the ball `B_{√t}` of step (b), and at
every `t ∈ [1, R²]`, also below the random scale `X'` of step (b). This file proves:

* step (b) at the points `1 + |x| ≤ 2r⁴` (`exists_fluxCorrector_heatGradient_rate_far`), from the
  generalised fill (2) `heatHessian_correctedFlux_rate_of_gaussianRate_of_growth` at `A = 2`;
* the deterministic bound of `Y₃` (`integrable_and_integral_largeIntegrand_le`):
  `Y₃ ≤ C (C_b² R^{2−2b}/(1 − b) + K (X'² + R))`, if the heat averages decay like `C_b r^{−b}`
  at the points `1 + |y| ≤ 2r⁴` above `X'`, and `∫ Ψ_{2R} |∇S|² ≤ K` (the Y₂-type bound).

Filled gap: route (A) of (6.13) small scales: Lemma 6.1 Step 2 (deterministic) with
Prop 3.21 / (3.103) in place of (3.87), per AKM 15618-15620 (far points and `t ∈ [1, X'²]` of
`Y₃`: Jensen and the deterministic Y₂-type bound above the enlarged scale). The steps:

* `t ∈ [1, X'²]`: Jensen, `|∇S ∗ Φ_{√t}|² ≤ Φ_{√t} ∗ |∇S|²`, and `Ψ_ρ ∗ Φ_t ≤ e² 2^{d/2} Ψ_ρ` for
  `t ≤ ρ²` (`lintegral_expMask_mul_heatKernel_le`), with `Ψ_R ≤ 2^d Ψ_{2R}`;
* `t ≥ X'²` and `1 + |y| ≤ 2t²`: the decay of step (b) at the far points;
* `t ≥ X'²` and `1 + |y| > 2t²`, so `|y| ≥ t²`: `Ψ_R(y) ≤ 2^d (2R/t²) Ψ_{2R}(y)`
  (`expMask_mul_one_add_le`), then Jensen as above; the time integral of `t^{−2}` is at most `1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Step (b) at the far points -/

/-- **Step (b) of (6.13) at the points `1 + |x| ≤ 2r⁴`**, from Proposition 3.21 at the exponent
`σ` (constant `Cr σ`, rate `c(d − σ)`): for `0 < s < σ < d`, above a scale `X' = O_s(C)`, the
heat averages at scale `r` of the gradient of every flux corrector decay like `r^{−μ}`,
`μ = min(c(d − σ), 1)`, at every point `x` with `1 + |x| ≤ 2r⁴`. Filled gap (fill (2), rw09d (2)):
the same lattice union bound at the points `1 + |x| ≤ (√t)^{2A}`, `A = 2`
(`heatHessian_correctedFlux_rate_of_gaussianRate_of_growth`), and the time integral of
`exists_fluxCorrector_heatGradient_rate`. -/
theorem exists_fluxCorrector_heatGradient_rate_far (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K)
    {c : ℝ} (hc : 0 < c) {Cr : ℝ → ℝ} (hCr : ∀ τ : ℝ, 0 < τ → τ < d → 0 < Cr τ) :
    ∃ C Cs : ℝ → ℝ → ℝ, (∀ s σ : ℝ, 0 < s → s < σ → σ < d → 0 < C s σ ∧ 0 < Cs s σ) ∧
      ∀ P : Measure (CoefficientField d K), LawHypotheses P → ∀ H : HomogenizationData P,
        (∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P H τ (Cr τ) (c * ((d : ℝ) - τ))) →
        ∀ s σ : ℝ, 0 < s → s < σ → σ < d → ∃ X : CoefficientField d K → ℝ,
          OsBound P X s (Cs s σ) ∧ (∀ᵐ a ∂P, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ S : FluxCorrector (H.linearize.corrector e),
            ∀ᵐ a ∂P, ∀ (i j l : Fin d) (r : ℝ) (x : Vec d), X a ≤ r →
              1 + euclideanNorm x ≤ 2 * r ^ 4 →
              |heatConv (r ^ 2) (fun y => S.grad a i j y l) x| ≤
                C s σ * r ^ (-min (c * ((d : ℝ) - σ)) 1) := by
  obtain ⟨κ, A, Cab, T, hκ, hA, hCab, -, hpair⟩ := exists_corrector_flux_pairing_radius d hd K hK
  obtain ⟨εw, Cw, Kg, -, -, -, hwindow⟩ := exists_corrector_flux_window_bounds d hd K hK
  have hfix : ∀ s σ : ℝ, 0 < s → s < σ → σ < d → ∃ C' μ Cs' : ℝ, 0 < C' ∧ 0 < μ ∧
      μ = min (c * ((d : ℝ) - σ)) 1 ∧ 0 < Cs' ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P → ∀ S : HomogenizationData P,
        GaussianCorrectorRate P S σ (Cr σ) (c * ((d : ℝ) - σ)) →
        ∃ X : CoefficientField d K → ℝ, OsBound P X s Cs' ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
          ∀ e : Vec d, euclideanNorm e ≤ 1 → ∀ (i j k : Fin d) (t : ℝ) (x : Vec d),
            X a ≤ Real.sqrt t → 1 + euclideanNorm x ≤ 2 * Real.sqrt t ^ (2 * (2 : ℝ)) →
              |heatHessianConv t i j (fun y => ((a y).mulVec (correctedField S a e y)) k) x| ≤
                C' * t ^ (-(1 + μ / 2)) := by
    intro s σ hs hsσ hσd
    exact heatHessian_correctedFlux_rate_of_gaussianRate_of_growth (A := 2) hd hK
      (hCr σ (by linarith) hσd) (mul_pos hc (by linarith)) hs hsσ (by norm_num)
  choose! C' μ Cs' hC' hμ hμeq hCs' hmain using hfix
  refine ⟨fun s σ => 4 * C' s σ / μ s σ, Cs', fun s σ hs hsσ hσd =>
    ⟨by have := hC' s σ hs hsσ hσd; have := hμ s σ hs hsσ hσd; positivity,
      hCs' s σ hs hsσ hσd⟩, ?_⟩
  intro P hP H hH s σ hs hsσ hσd
  obtain ⟨X, hXos, hX⟩ := hmain s σ hs hsσ hσd P hP H (hH σ (by linarith) hσd)
  have hμs := hμ s σ hs hsσ hσd
  rw [← hμeq s σ hs hsσ hσd]
  refine ⟨X, hXos, hX.mono fun a ha => ha.1, ?_⟩
  intro e he S
  obtain ⟨R, -, hR1, -, hpe⟩ := hpair P hP
  obtain ⟨cv, hcv, hpa⟩ := hpe e he (H.linearize.corrector e) S
  obtain ⟨Y, -, hw⟩ := hwindow P hP
  filter_upwards [hpa, hw e he (H.linearize.corrector e), hX] with a ha hwa hXa
  intro i j l r x hr hx
  have hr1 : 1 ≤ r := hXa.1.trans hr
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hU : 0 ≤ K * (1 + Y a) + Cab := by
    have := hwa.1
    positivity
  have hleft := heatConv_fluxGradient_eq_shifted_integral ha.2.2 ha.2.1 hU (hR1 a) hA hκ
    (fun k ρ hρ => (hwa.2 Cab hCab cv hcv k).1 ρ hρ) ha.1 hr2 x i j l
  have he1 : euclideanNorm e ≤ 1 := he.le
  have hterm : ∀ b k : Fin d, |∫ t in Ioi 0, heatHessianConv (t + r ^ 2) b l
      (fun y => ((coefficientRepresentative a y).mulVec
        (e + (H.linearize.corrector e).grad a y) - cv) k) x| ≤
        2 * C' s σ / μ s σ * r ^ (-μ s σ) := by
    intro b k
    refine abs_integral_Ioi_le_of_rate hμs hr0 fun t ht => ?_
    have htr : 0 < t + r ^ 2 := by positivity
    have hsq : r ≤ Real.sqrt (t + r ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hfar : 1 + euclideanNorm x ≤ 2 * Real.sqrt (t + r ^ 2) ^ (2 * (2 : ℝ)) := by
      rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := pow_le_pow_left₀ hr0.le hsq 4
      linarith
    rw [heatHessianConv_centredRepresentativeFlux_eq H e a cv htr b l k x
      ((ha.2.1.moments k).integrable_heatHessian_mul htr b l (ha.2.1.measurable k) x)]
    exact hXa.2 e he1 b l k (t + r ^ 2) x (hr.trans hsq) hfar
  rw [hleft.2]
  calc |(∫ t in Ioi 0, heatHessianConv (t + r ^ 2) i l
          (fun y => ((coefficientRepresentative a y).mulVec
            (e + (H.linearize.corrector e).grad a y) - cv) j) x) -
        ∫ t in Ioi 0, heatHessianConv (t + r ^ 2) j l
          (fun y => ((coefficientRepresentative a y).mulVec
            (e + (H.linearize.corrector e).grad a y) - cv) i) x|
      ≤ 2 * C' s σ / μ s σ * r ^ (-μ s σ) + 2 * C' s σ / μ s σ * r ^ (-μ s σ) :=
        (abs_sub _ _).trans (add_le_add (hterm i j) (hterm j i))
    _ = 4 * C' s σ / μ s σ * r ^ (-μ s σ) := by ring

/-! ## The deterministic estimates -/

/-- `Ψ_R(y) (1 + |y|/(2R)) ≤ 2^d Ψ_{2R}(y)`. -/
theorem expMask_mul_one_add_le {R : ℝ} (hR : 0 < R) (y : Vec d) :
    expMask d R y * (1 + euclideanNorm y / (2 * R)) ≤ (2 : ℝ) ^ (d : ℝ) * expMask d (2 * R) y := by
  set u := euclideanNorm y / (2 * R) with hu
  have hsplit : Real.exp (-euclideanNorm y / R) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add, hu]
    congr 1
    field_simp
    ring
  have hle : Real.exp (-u) * (1 + u) ≤ 1 := by
    have h1 := Real.add_one_le_exp u
    have h2 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-u)]
  have hR' : (2 * R) ^ (-(d : ℝ)) = (2 : ℝ) ^ (-(d : ℝ)) * R ^ (-(d : ℝ)) :=
    Real.mul_rpow (by norm_num) hR.le
  have h22 : (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hexp2 : Real.exp (-euclideanNorm y / (2 * R)) = Real.exp (-u) := by
    rw [hu, neg_div]
  unfold expMask
  rw [hsplit, hR', hexp2]
  have hRd : 0 < R ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hR _
  calc R ^ (-(d : ℝ)) * (Real.exp (-u) * Real.exp (-u)) * (1 + u)
      = R ^ (-(d : ℝ)) * Real.exp (-u) * (Real.exp (-u) * (1 + u)) := by ring
    _ ≤ R ^ (-(d : ℝ)) * Real.exp (-u) * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (-(d : ℝ)) * R ^ (-(d : ℝ)) * Real.exp (-u)) := by
        rw [← mul_assoc, ← mul_assoc, h22]
        ring

/-- `Ψ_R ≤ 2^d Ψ_{2R}`. -/
theorem expMask_le_two_rpow_mul {R : ℝ} (hR : 0 < R) (y : Vec d) :
    expMask d R y ≤ (2 : ℝ) ^ (d : ℝ) * expMask d (2 * R) y := by
  refine le_trans ?_ (expMask_mul_one_add_le hR y)
  have h0 := (expMask_pos hR y).le
  have h1 : 0 ≤ euclideanNorm y / (2 * R) := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  nlinarith

/-- **The Gaussian smoothing of `Ψ_ρ`**: `∫ Ψ_ρ(y) Φ(t, z − y) dy ≤ e² 2^{d/2} Ψ_ρ(z)` for
`0 < t ≤ ρ²`. -/
theorem lintegral_expMask_mul_heatKernel_le {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (htρ : t ≤ ρ ^ 2) (z : Vec d) :
    ∫⁻ y, ENNReal.ofReal (expMask d ρ y * heatKernel y (Real.sqrt t) z) ≤
      ENNReal.ofReal (Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * expMask d ρ z) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hstρ : Real.sqrt t ≤ ρ := by
    rw [← Real.sqrt_sq hρ.le]
    exact Real.sqrt_le_sqrt htρ
  set κ := Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * expMask d ρ z with hκ
  have hpt : ∀ y, expMask d ρ y * heatKernel y (Real.sqrt t) z ≤
      κ * euclideanHeatKernel (2 * t) (z - y) := by
    intro y
    set w := z - y with hw
    have hk : heatKernel y (Real.sqrt t) z = euclideanHeatKernel t w := by
      rw [heatKernel, Real.sq_sqrt ht.le]
    have hn := Real.sqrt_nonneg (euclideanSq w)
    have hsq : euclideanNorm w ^ 2 = euclideanSq w := Real.sq_sqrt (euclideanSq_nonneg w)
    have h1 : expMask d ρ y ≤ expMask d ρ z * Real.exp (euclideanNorm w / ρ) :=
      expMask_le_mul_exp hρ z y
    have h2 : euclideanNorm w / ρ ≤ 2 + euclideanSq w / (8 * t) := by
      have ha : euclideanNorm w / ρ ≤ euclideanNorm w / Real.sqrt t :=
        div_le_div_of_nonneg_left hn hst hstρ
      have hb : euclideanNorm w / Real.sqrt t ≤ 2 + euclideanSq w / (8 * t) := by
        set a := euclideanNorm w / Real.sqrt t with ha'
        have ha2 : a ^ 2 = euclideanSq w / t := by
          rw [ha', div_pow, hsq, Real.sq_sqrt ht.le]
        have : euclideanSq w / (8 * t) = a ^ 2 / 8 := by
          rw [ha2, div_div, mul_comm t 8]
        rw [this]
        nlinarith [sq_nonneg (a - 4)]
      linarith
    have h3 := euclideanHeatKernel_eq_two_mul ht w
    have hΦ0 := euclideanHeatKernel_nonneg (d := d) (by positivity : (0 : ℝ) ≤ 2 * t) w
    have hm0 := (expMask_pos hρ z).le
    rw [hk]
    calc expMask d ρ y * euclideanHeatKernel t w
        ≤ expMask d ρ z * Real.exp (euclideanNorm w / ρ) * euclideanHeatKernel t w :=
          mul_le_mul_of_nonneg_right h1 (euclideanHeatKernel_nonneg ht.le w)
      _ ≤ expMask d ρ z * (Real.exp 2 * Real.exp (euclideanSq w / (8 * t))) *
            euclideanHeatKernel t w := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hm0)
            (euclideanHeatKernel_nonneg ht.le w)
      _ = κ * euclideanHeatKernel (2 * t) w := by
          rw [h3, hκ]
          have he : Real.exp (euclideanSq w / (8 * t)) *
              Real.exp (-euclideanSq w / (8 * t)) = 1 := by
            rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
          calc expMask d ρ z * (Real.exp 2 * Real.exp (euclideanSq w / (8 * t))) *
                ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq w / (8 * t)) *
                  euclideanHeatKernel (2 * t) w)
              = expMask d ρ z * Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2) *
                  (Real.exp (euclideanSq w / (8 * t)) * Real.exp (-euclideanSq w / (8 * t))) *
                  euclideanHeatKernel (2 * t) w := by ring
            _ = _ := by rw [he]; ring
  have hκ0 : 0 ≤ κ := by have := (expMask_pos hρ z).le; positivity
  calc ∫⁻ y, ENNReal.ofReal (expMask d ρ y * heatKernel y (Real.sqrt t) z)
      ≤ ∫⁻ y, ENNReal.ofReal κ * ENNReal.ofReal (euclideanHeatKernel (2 * t) (z - y)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul hκ0]
        exact ENNReal.ofReal_le_ofReal (hpt y)
    _ = ENNReal.ofReal κ * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (z - y)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal κ := by
        have h2t : (0 : ℝ) < 2 * t := by positivity
        have hI : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (z - y)) = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_euclideanHeatKernel h2t).comp_sub_left z)
            (Eventually.of_forall fun y => euclideanHeatKernel_nonneg h2t.le _),
            integral_sub_left_eq_self (fun y => euclideanHeatKernel (d := d) (2 * t) y) volume z,
            integral_euclideanHeatKernel h2t, ENNReal.ofReal_one]
        rw [hI, mul_one]

/-- **Jensen's inequality for a heat average, in `ℝ≥0∞`**: `|∫ Φ_{y,r} g|² ≤ ∫ Φ_{y,r} |g|²`, with
no integrability assumption. -/
theorem ofReal_euclideanSq_integral_heatKernel_le {g : Vec d → Vec d} (hg : Measurable g)
    (y : Vec d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (euclideanSq (∫ z, heatKernel y r z • g z)) ≤
      ∫⁻ z, ENNReal.ofReal (heatKernel y r z * euclideanSq (g z)) := by
  have hsqm : Measurable (fun z => euclideanSq (g z)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hg)
  have hkm : Measurable (fun z => heatKernel y r z) :=
    ((continuous_euclideanHeatKernel _).comp (continuous_id.sub continuous_const)).measurable
  have hfm : Measurable (fun z => heatKernel y r z * euclideanSq (g z)) := hkm.mul hsqm
  have hf0 : ∀ z, 0 ≤ heatKernel y r z * euclideanSq (g z) := fun z =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)
  by_cases hfin : ∫⁻ z, ENNReal.ofReal (heatKernel y r z * euclideanSq (g z)) = ⊤
  · rw [hfin]
    exact le_top
  have hint : Integrable (fun z => heatKernel y r z * euclideanSq (g z)) := by
    refine (integrable_toReal_of_lintegral_ne_top hfm.ennreal_ofReal.aemeasurable hfin).congr
      (Eventually.of_forall fun z => ?_)
    exact ENNReal.toReal_ofReal (hf0 z)
  have hJ := euclideanSq_maskIntegral_le (mask := heatKernel y r) (fun z => heatKernel_nonneg _ _ _)
    (integrable_heatKernel y hr) (by rw [integral_heatKernel y hr]) hg.aemeasurable hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- **Jensen and the smoothing of `Ψ_ρ`**: for `0 < t ≤ ρ²`,
`∫ Ψ_ρ |g ∗ Φ_{√t}|² ≤ e² 2^{d/2} ∫ Ψ_ρ |g|²`. -/
theorem lintegral_expMask_mul_euclideanSq_heatAverage_le {g : Vec d → Vec d} (hg : Measurable g)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (htρ : t ≤ ρ ^ 2) :
    ∫⁻ y, ENNReal.ofReal (expMask d ρ y *
        euclideanSq (∫ z, heatKernel y (Real.sqrt t) z • g z)) ≤
      ENNReal.ofReal (Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) *
        ∫⁻ z, ENNReal.ofReal (expMask d ρ z * euclideanSq (g z)) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqm : Measurable (fun z => euclideanSq (g z)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hg)
  have hK : Measurable (fun q : Vec d × Vec d => heatKernel q.1 (Real.sqrt t) q.2) :=
    measurable_heatKernel_uncurry measurable_id measurable_const
  have hmeas : Measurable (Function.uncurry fun (y z : Vec d) =>
      ENNReal.ofReal (expMask d ρ y * heatKernel y (Real.sqrt t) z) *
        ENNReal.ofReal (euclideanSq (g z))) :=
    (ENNReal.measurable_ofReal.comp
      (((continuous_expMask ρ).measurable.comp measurable_fst).mul hK)).mul
      (ENNReal.measurable_ofReal.comp (hsqm.comp measurable_snd))
  calc ∫⁻ y, ENNReal.ofReal (expMask d ρ y *
        euclideanSq (∫ z, heatKernel y (Real.sqrt t) z • g z))
      ≤ ∫⁻ y, ∫⁻ z, ENNReal.ofReal (expMask d ρ y * heatKernel y (Real.sqrt t) z) *
          ENNReal.ofReal (euclideanSq (g z)) := by
        refine lintegral_mono fun y => ?_
        have hP := (expMask_pos hρ y).le
        rw [ENNReal.ofReal_mul hP]
        calc ENNReal.ofReal (expMask d ρ y) *
              ENNReal.ofReal (euclideanSq (∫ z, heatKernel y (Real.sqrt t) z • g z))
            ≤ ENNReal.ofReal (expMask d ρ y) *
                ∫⁻ z, ENNReal.ofReal (heatKernel y (Real.sqrt t) z * euclideanSq (g z)) := by
              gcongr
              exact ofReal_euclideanSq_integral_heatKernel_le hg y hst
          _ = _ := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun z => ?_
              rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul
                (mul_nonneg hP (heatKernel_nonneg _ _ _))]
              congr 1
              ring
    _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (expMask d ρ y * heatKernel y (Real.sqrt t) z) *
          ENNReal.ofReal (euclideanSq (g z)) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * expMask d ρ z) *
          ENNReal.ofReal (euclideanSq (g z)) := by
        refine lintegral_mono fun z => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_expMask_mul_heatKernel_le hρ ht htρ z
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        have hP := (expMask_pos hρ z).le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- `∫_{(1, T]} t^a dt = (T^{a+1} − 1)/(a + 1)` in `ℝ≥0∞`, for `a ≠ −1`. -/
theorem lintegral_Ioc_one_rpow {a T : ℝ} (ha : a ≠ -1) (hT : 1 ≤ T) :
    ∫⁻ t in Ioc (1 : ℝ) T, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal ((T ^ (a + 1) - 1) / (a + 1)) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ a) (Icc 1 T) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx =>
      Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hx.1))
  have hint : IntegrableOn (fun t : ℝ => t ^ a) (Ioc 1 T) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h0 : (0 : ℝ) ∉ uIcc 1 T := by
    rw [uIcc_of_le hT]
    intro h
    linarith [h.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hT,
    integral_rpow (Or.inr ⟨ha, h0⟩), Real.one_rpow]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg (by linarith [ht.1]) _

/-- `∫ Ψ_R ≤ oscMass d`. -/
theorem lintegral_expMask_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y) ≤ ENNReal.ofReal (oscMass d) := by
  rw [← integral_oscWeight hR, ofReal_integral_eq_lintegral_ofReal (integrable_oscWeight hR)
    (Eventually.of_forall fun y => (oscWeight_pos hR y).le)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (expMask_le_oscWeight hR y)

/-! ## The bound of `Y₃` -/

/-- **The large scales `Y₃` of (4.131)**, deterministic form. Let `R ≥ 1`, `b < 1`,
and let `g` be measurable with
* the decay of step (b) at the far points: `|g_l ∗ Φ(r²)(y)| ≤ C_b r^{−b}` for `r ≥ X'` and
  `1 + |y| ≤ 2r⁴`;
* the Y₂-type bound `∫ Ψ_{2R} |g|² ≤ K`.

Then `Y₃ = ∫_1^{R²} ∫ Ψ_R(y) |g ∗ Φ_{√t}(y)|² dy dt` exists and
`Y₃ ≤ C (C_b² R^{2−2b}/(1 − b) + K (X'² + R))`, with `C = C(d)`. Filled gap: route (A) of (6.13)
small scales: Lemma 6.1 Step 2 (deterministic) with Prop 3.21 / (3.103) in place of (3.87), per
AKM 15618-15620 (far points and `t ∈ [1, X'²]` of `Y₃`: Jensen and the deterministic Y₂-type bound
above the enlarged scale); see the module docstring. -/
theorem integrable_and_integral_largeIntegrand_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (R X' b Cb K : ℝ) (g : Vec d → Vec d), 1 ≤ R → b < 1 →
      0 ≤ Cb → 0 ≤ K → Measurable g →
      (∀ (r : ℝ) (y : Vec d) (l : Fin d), X' ≤ r → 1 + euclideanNorm y ≤ 2 * r ^ 4 →
        |heatConv (r ^ 2) (fun z => g z l) y| ≤ Cb * r ^ (-b)) →
      ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (g y)) ≤ ENNReal.ofReal K →
      Integrable (largeIntegrand R g) (largeMeasure d R) ∧
        ∫ p, largeIntegrand R g p ∂largeMeasure d R ≤
          C * (Cb ^ 2 * R ^ (2 - 2 * b) / (1 - b) + K * (X' ^ 2 + R)) := by
  set κ : ℝ := Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)
  set m : ℝ := oscMass d
  set D : ℝ := (2 : ℝ) ^ (d : ℝ)
  have hκ0 : 0 < κ := by positivity
  have hm0 : 0 < m := oscMass_pos
  have hD0 : 0 < D := by positivity
  refine ⟨m * d + 2 * D * κ, by positivity, ?_⟩
  intro R X' b Cb K g hR hb1 hCb hK hg hnear hY2
  have hR0 : 0 < R := by linarith
  -- measurability of the integrand
  have hsq : ∀ v : Vec d, euclideanNorm v ^ 2 = euclideanSq v := fun v =>
    Real.sq_sqrt (euclideanSq_nonneg v)
  have hLm : Measurable (largeIntegrand R g) := by
    have hv := measurable_integral_heatKernel_smul (α := ℝ × Vec d) (G := fun _ => g)
      (hg.comp measurable_snd) measurable_snd
      (ρ := fun p => Real.sqrt (max p.1 1)) (measurable_fst.max measurable_const).sqrt
    unfold largeIntegrand
    exact ((continuous_expMask R).measurable.comp measurable_snd).mul
      ((continuous_euclideanNorm_weight.measurable.comp hv).pow_const 2)
  have hL0 : ∀ p, 0 ≤ largeIntegrand R g p := fun p => by
    unfold largeIntegrand
    exact mul_nonneg (expMask_pos hR0 _).le (sq_nonneg _)
  -- the pointwise bound in `y`, at a fixed time
  set ind : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) (X' ^ 2)).indicator 1 with hind
  set v : ℝ → Vec d → Vec d := fun t y => ∫ z, heatKernel y (Real.sqrt t) z • g z with hv
  have hpt : ∀ t ∈ Ioc (1 : ℝ) (R ^ 2), ∀ y : Vec d,
      ENNReal.ofReal (largeIntegrand R g (t, y)) ≤
        ENNReal.ofReal (expMask d R y * (d * Cb ^ 2 * t ^ (-b))) +
          (ENNReal.ofReal (D * (2 * R * t ^ (-2 : ℝ))) + ENNReal.ofReal D * ind t) *
            ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y)) := by
    intro t ht y
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have hmax : max t 1 = t := max_eq_left ht1.le
    have hL : largeIntegrand R g (t, y) = expMask d R y * euclideanSq (v t y) := by
      simp only [largeIntegrand, hmax, hv, hsq]
    rw [hL]
    have hE0 := (expMask_pos hR0 y).le
    by_cases hsmall : t ≤ X' ^ 2
    · -- below the scale
      have hi : ind t = 1 := by
        rw [hind]
        exact indicator_of_mem (s := Icc (0 : ℝ) (X' ^ 2)) (f := (1 : ℝ → ℝ≥0∞))
          ⟨ht0.le, hsmall⟩
      rw [hi, mul_one]
      refine le_add_left (le_trans ?_ (mul_le_mul_left le_add_self _))
      rw [← ENNReal.ofReal_mul hD0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := expMask_le_two_rpow_mul hR0 y
      have hs := euclideanSq_nonneg (v t y)
      calc expMask d R y * euclideanSq (v t y)
          ≤ D * expMask d (2 * R) y * euclideanSq (v t y) := by
            exact mul_le_mul_of_nonneg_right this hs
        _ = _ := by ring
    push Not at hsmall
    have hXr : X' ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hsmall.le
    have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hst4 : Real.sqrt t ^ 4 = t ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hst2]
    by_cases hnear' : 1 + euclideanNorm y ≤ 2 * t ^ 2
    · -- the points covered by step (b)
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ hE0
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hcomp : ∀ l, |v t y l| ≤ Cb * Real.sqrt t ^ (-b) := by
        intro l
        by_cases hI : Integrable (fun z => heatKernel y (Real.sqrt t) z • g z)
        · have hcc := (ContinuousLinearMap.proj l : Vec d →L[ℝ] ℝ).integral_comp_comm hI
          simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hcc
          have hconv : v t y l = heatConv (Real.sqrt t ^ 2) (fun z => g z l) y := by
            rw [hv]
            dsimp only
            rw [← hcc]
            unfold heatConv heatKernel
            congr 1
            funext z
            rw [← euclideanHeatKernel_neg _ (z - y), neg_sub]
          rw [hconv]
          exact hnear (Real.sqrt t) y l hXr (by rw [hst4]; exact hnear')
        · have h0 : v t y = 0 := integral_undef hI
          rw [h0, Pi.zero_apply, abs_zero]
          positivity
      have hrb : (Real.sqrt t ^ (-b)) ^ 2 = t ^ (-b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hst.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul ht0.le]
        congr 1
        push_cast
        ring
      calc euclideanSq (v t y) = ∑ l, v t y l ^ 2 := by
            unfold euclideanSq dot
            exact Finset.sum_congr rfl fun l _ => (sq (v t y l)).symm
        _ ≤ ∑ _l : Fin d, (Cb * Real.sqrt t ^ (-b)) ^ 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            have := hcomp l
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = d * Cb ^ 2 * t ^ (-b) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
              hrb]
            ring
    · -- the far points
      push Not at hnear'
      refine le_add_left (le_trans ?_ (mul_le_mul_left le_self_add _))
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht21 : 1 ≤ t ^ 2 := one_le_pow₀ ht1.le
      have hy : t ^ 2 ≤ euclideanNorm y := by linarith
      have hfar := expMask_mul_one_add_le hR0 y
      have ht2 : 0 < t ^ 2 := by positivity
      have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht0.le, Real.rpow_two]
      have hfac : 1 ≤ (1 + euclideanNorm y / (2 * R)) * (2 * R * t ^ (-2 : ℝ)) := by
        rw [hrpow]
        have h1 : t ^ 2 / (2 * R) ≤ euclideanNorm y / (2 * R) :=
          div_le_div_of_nonneg_right hy (by positivity)
        have hR0' := hR0.ne'
        have ht2' := ht2.ne'
        have h2 : 1 = t ^ 2 / (2 * R) * (2 * R * (t ^ 2)⁻¹) := by
          field_simp
        have h3 : 0 ≤ 2 * R * (t ^ 2)⁻¹ := by positivity
        nlinarith
      have hs := euclideanSq_nonneg (v t y)
      calc expMask d R y * euclideanSq (v t y)
          ≤ expMask d R y * ((1 + euclideanNorm y / (2 * R)) * (2 * R * t ^ (-2 : ℝ))) *
              euclideanSq (v t y) := by
            refine mul_le_mul_of_nonneg_right ?_ hs
            calc expMask d R y = expMask d R y * 1 := (mul_one _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hfac hE0
        _ = expMask d R y * (1 + euclideanNorm y / (2 * R)) * (2 * R * t ^ (-2 : ℝ)) *
              euclideanSq (v t y) := by ring
        _ ≤ D * expMask d (2 * R) y * (2 * R * t ^ (-2 : ℝ)) * euclideanSq (v t y) := by
            have h4 : 0 ≤ 2 * R * t ^ (-2 : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfar h4) hs
        _ = _ := by ring
  -- integration in `y`, at a fixed time
  have hJ : ∀ t ∈ Ioc (1 : ℝ) (R ^ 2),
      ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y)) ≤
        ENNReal.ofReal κ * ENNReal.ofReal K := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htR : t ≤ (2 * R) ^ 2 := by nlinarith [ht.2]
    calc ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y))
        ≤ ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (expMask d (2 * R) z * euclideanSq (g z)) :=
          lintegral_expMask_mul_euclideanSq_heatAverage_le hg (by positivity) ht0 htR
      _ ≤ _ := by gcongr
  have hy : ∀ t ∈ Ioc (1 : ℝ) (R ^ 2),
      ∫⁻ y, ENNReal.ofReal (largeIntegrand R g (t, y)) ≤
        ENNReal.ofReal (d * Cb ^ 2 * t ^ (-b)) * ENNReal.ofReal m +
          (ENNReal.ofReal (D * (2 * R * t ^ (-2 : ℝ))) + ENNReal.ofReal D * ind t) *
            (ENNReal.ofReal κ * ENNReal.ofReal K) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    set c₁ : ℝ≥0∞ := ENNReal.ofReal (D * (2 * R * t ^ (-2 : ℝ))) + ENNReal.ofReal D * ind t
    have hind1 : ind t ≠ ⊤ := by
      rw [hind]
      by_cases h : t ∈ Icc (0 : ℝ) (X' ^ 2)
      · rw [indicator_of_mem h]
        simp
      · rw [indicator_of_notMem h]
        simp
    have hc₁t : c₁ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hind1⟩
    have hfm : Measurable (fun y : Vec d =>
        ENNReal.ofReal (expMask d R y * (d * Cb ^ 2 * t ^ (-b)))) :=
      ENNReal.measurable_ofReal.comp ((continuous_expMask R).measurable.mul measurable_const)
    have hk0 : 0 ≤ (d : ℝ) * Cb ^ 2 * t ^ (-b) := by positivity
    calc ∫⁻ y, ENNReal.ofReal (largeIntegrand R g (t, y))
        ≤ ∫⁻ y, (ENNReal.ofReal (expMask d R y * (d * Cb ^ 2 * t ^ (-b))) +
            c₁ * ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y))) :=
          lintegral_mono fun y => hpt t ht y
      _ = ENNReal.ofReal (d * Cb ^ 2 * t ^ (-b)) * (∫⁻ y, ENNReal.ofReal (expMask d R y)) +
            c₁ * ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y)) := by
          rw [lintegral_add_left hfm, lintegral_const_mul' c₁ _ hc₁t]
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul hk0]
          congr 1
          ring
      _ ≤ _ := by
          gcongr
          · exact lintegral_expMask_le hR0
          · exact hJ t ht
  -- integration in time
  set Rb : ℝ := R ^ (2 - 2 * b) / (1 - b) with hRb
  have hRb0 : 0 ≤ Rb := div_nonneg (Real.rpow_nonneg hR0.le _) (by linarith)
  set B : ℝ := d * Cb ^ 2 * m * Rb + D * (2 * R) * (κ * K) + D * (κ * K) * X' ^ 2 with hBdef
  have hprod : ∫⁻ p, ENNReal.ofReal (largeIntegrand R g p) ∂largeMeasure d R ≤
      ENNReal.ofReal B := by
    show ∫⁻ p, ENNReal.ofReal (largeIntegrand R g p)
        ∂((volume.restrict (Ioc (1 : ℝ) (R ^ 2))).prod (volume : Measure (Vec d))) ≤ _
    rw [lintegral_prod _ (hLm.ennreal_ofReal.aemeasurable)]
    have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    have hI1 : ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal (t ^ (-b)) ≤ ENNReal.ofReal Rb := by
      rw [lintegral_Ioc_one_rpow (by intro h; linarith) hR2]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp : (R ^ 2) ^ (-b + 1) = R ^ (2 - 2 * b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1
        push_cast
        ring
      rw [hp, show -b + 1 = 1 - b by ring, hRb]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hI2 : ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal (t ^ (-2 : ℝ)) ≤ 1 := by
      rw [lintegral_Ioc_one_rpow (by norm_num) hR2, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ (R ^ 2) ^ ((-2 : ℝ) + 1) := Real.rpow_nonneg (by positivity) _
      rw [show (-2 : ℝ) + 1 = -1 by norm_num] at this ⊢
      rw [div_neg, div_one]
      linarith
    have hI3 : ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ind t ≤ ENNReal.ofReal (X' ^ 2) := by
      rw [hind, lintegral_indicator_one measurableSet_Icc]
      refine (Measure.restrict_apply_le _ _).trans ?_
      rw [Real.volume_Icc, sub_zero]
    have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (d * Cb ^ 2 * t ^ (-b)) *
        ENNReal.ofReal m) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_id.pow_const _))).mul_const _
    have hm2 : Measurable (fun t : ℝ => ENNReal.ofReal (D * (2 * R * t ^ (-2 : ℝ))) *
        (ENNReal.ofReal κ * ENNReal.ofReal K)) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.mul
        (measurable_id.pow_const _)))).mul_const _
    have hc3 : ENNReal.ofReal D * (ENNReal.ofReal κ * ENNReal.ofReal K) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hc2 : ENNReal.ofReal (D * (2 * R)) * (ENNReal.ofReal κ * ENNReal.ofReal K) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hc1 : ENNReal.ofReal (d * Cb ^ 2) * ENNReal.ofReal m ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ∫⁻ y, ENNReal.ofReal (largeIntegrand R g (t, y))
        ≤ ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), (ENNReal.ofReal (d * Cb ^ 2 * t ^ (-b)) *
            ENNReal.ofReal m + (ENNReal.ofReal (D * (2 * R * t ^ (-2 : ℝ))) *
              (ENNReal.ofReal κ * ENNReal.ofReal K) +
              ENNReal.ofReal D * (ENNReal.ofReal κ * ENNReal.ofReal K) * ind t)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => (hy t ht).trans (le_of_eq ?_)
          ring
      _ = (∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal (d * Cb ^ 2 * t ^ (-b)) *
            ENNReal.ofReal m) +
          ((∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal (D * (2 * R * t ^ (-2 : ℝ))) *
              (ENNReal.ofReal κ * ENNReal.ofReal K)) +
            ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal D *
              (ENNReal.ofReal κ * ENNReal.ofReal K) * ind t) := by
          rw [lintegral_add_left hm1, lintegral_add_left hm2]
      _ = ENNReal.ofReal (d * Cb ^ 2) * ENNReal.ofReal m *
            (∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal (t ^ (-b))) +
          (ENNReal.ofReal (D * (2 * R)) * (ENNReal.ofReal κ * ENNReal.ofReal K) *
              (∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ENNReal.ofReal (t ^ (-2 : ℝ))) +
            ENNReal.ofReal D * (ENNReal.ofReal κ * ENNReal.ofReal K) *
              ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ind t) := by
          rw [← lintegral_const_mul' _ _ hc1, ← lintegral_const_mul' _ _ hc2,
            ← lintegral_const_mul' _ _ hc3]
          congr 1
          · refine lintegral_congr fun t => ?_
            rw [ENNReal.ofReal_mul (p := (d : ℝ) * Cb ^ 2) (by positivity)]
            ring
          · congr 1
            refine lintegral_congr fun t => ?_
            rw [show D * (2 * R * t ^ (-2 : ℝ)) = D * (2 * R) * t ^ (-2 : ℝ) by ring,
              ENNReal.ofReal_mul (p := D * (2 * R)) (by positivity)]
            ring
      _ ≤ ENNReal.ofReal (d * Cb ^ 2) * ENNReal.ofReal m * ENNReal.ofReal Rb +
          (ENNReal.ofReal (D * (2 * R)) * (ENNReal.ofReal κ * ENNReal.ofReal K) * 1 +
            ENNReal.ofReal D * (ENNReal.ofReal κ * ENNReal.ofReal K) *
              ENNReal.ofReal (X' ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal B := by
          rw [hBdef, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := (d : ℝ) * Cb ^ 2 * m) (by positivity),
            ENNReal.ofReal_mul (p := (d : ℝ) * Cb ^ 2) (by positivity),
            ENNReal.ofReal_mul (p := D * (2 * R)) (q := κ * K) (by positivity),
            ENNReal.ofReal_mul (p := κ) (q := K) hκ0.le,
            ENNReal.ofReal_mul (p := D * (κ * K)) (q := X' ^ 2) (by positivity),
            ENNReal.ofReal_mul (p := D) (q := κ * K) hD0.le,
            ENNReal.ofReal_mul (p := κ) (q := K) hκ0.le]
          ring
  have hfin : ∫⁻ p, ENNReal.ofReal (largeIntegrand R g p) ∂largeMeasure d R < ⊤ :=
    hprod.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (largeIntegrand R g) (largeMeasure d R) :=
    ⟨hLm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hL0)).mpr hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hL0) hLm.aestronglyMeasurable]
  have hB0 : 0 ≤ B := by positivity
  refine (ENNReal.toReal_le_of_le_ofReal hB0 hprod).trans ?_
  have e1 : Cb ^ 2 * R ^ (2 - 2 * b) / (1 - b) = Cb ^ 2 * Rb := by
    rw [hRb, mul_div_assoc]
  rw [e1, hBdef]
  have h1 : 0 ≤ m * d := by positivity
  have h2 : 0 ≤ 2 * D * κ := by positivity
  have hA1 : 0 ≤ Cb ^ 2 * Rb := by positivity
  have hA2 : 0 ≤ K * (X' ^ 2 + R) := by positivity
  have h3 : 0 ≤ D * κ * K * X' ^ 2 := by positivity
  nlinarith [mul_nonneg h1 hA2, mul_nonneg h2 hA1]

end QSH

end
