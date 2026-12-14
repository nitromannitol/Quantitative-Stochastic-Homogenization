import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62OscillationRate
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps

/-!
# Proposition 6.2, (6.13): the large scales `Y₃` at the far points and below the random scale

Armstrong, Kuusi and Mourrat, Proposition 6.2, (6.13) (AKM 15618-15620): "The bound (6.13) is
proved by the same argument as Lemma 6.1, except that instead of appealing to Theorem 4.24 we
instead use the corrector bounds in Proposition 3.21." The large-scale term of (4.131),

`Y₃ = ∫_1^{R²} ∫ Ψ_R(y) |∇S ∗ Φ_{√t}(y)|² dy dt`,

carries the heat averages at every point `y`, also far from the ball `B_{√t}` of step (b), and at
every `t ∈ [1, R²]`, also below the random scale `X'` of step (b). Step (b) at the points
`1 + |x| ≤ 2r⁴` (`exists_fluxCorrector_heatGradient_rate_far`, from the generalised fill (2)
`heatHessian_correctedFlux_rate_of_gaussianRate_of_growth` at `A = 2`) is in
`Proposition62OscillationRate`. This file proves the deterministic bound of `Y₃`
(`integrable_and_integral_largeIntegrand_le`):
`Y₃ ≤ C (C_b² R^{2−2b}/(1 − b) + K (X'² + R))`, if the heat averages decay like `C_b r^{−b}`
at the points `1 + |y| ≤ 2r⁴` above `X'`, and `∫ Ψ_{2R} |∇S|² ≤ K` (the Y₂-type bound).

Filled gap: route (A) of (6.13) small scales: Lemma 6.1 Step 2 (deterministic) with
Prop 3.21 / (3.103) in place of (3.87), per AKM 15618-15620 (far points and `t ∈ [1, X'²]` of
`Y₃`: Jensen and the deterministic Y₂-type bound above the enlarged scale). The steps:

* `t ∈ [1, X'²]`: Jensen, `|∇S ∗ Φ_{√t}|² ≤ Φ_{√t} ∗ |∇S|²`, and `Ψ_ρ ∗ Φ_t ≤ e² 2^{d/2} Ψ_ρ` for
  `t ≤ ρ²` (`lintegral_expMask_mul_euclideanSq_heatAverage_le`, componentwise from
  `lintegral_expMask_mul_heatSmooth_sq_le`), with `Ψ_R ≤ 2^d Ψ_{2R}`;
* `t ≥ X'²` and `1 + |y| ≤ 2t²`: the decay of step (b) at the far points;
* `t ≥ X'²` and `1 + |y| > 2t²`, so `|y| ≥ t²`: `Ψ_R(y) ≤ 2^d (2R/t²) Ψ_{2R}(y)`
  (`expMask_mul_one_add_le`), then Jensen as above; the time integral of `t^{−2}` is at most `1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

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

/-- **Jensen and the smoothing of `Ψ_ρ`**: for `0 < t ≤ ρ²`,
`∫ Ψ_ρ |g ∗ Φ_{√t}|² ≤ e² 2^{d/2} ∫ Ψ_ρ |g|²`; componentwise from
`lintegral_expMask_mul_heatSmooth_sq_le`. -/
theorem lintegral_expMask_mul_euclideanSq_heatAverage_le {g : Vec d → Vec d} (hg : Measurable g)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (htρ : t ≤ ρ ^ 2) :
    ∫⁻ y, ENNReal.ofReal (expMask d ρ y *
        euclideanSq (∫ z, heatKernel y (Real.sqrt t) z • g z)) ≤
      ENNReal.ofReal (Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) *
        ∫⁻ z, ENNReal.ofReal (expMask d ρ z * euclideanSq (g z)) := by
  rw [mul_comm (Real.exp 2)]
  set κ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp 2) with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_cases hfin : ∫⁻ z, ENNReal.ofReal (expMask d ρ z * euclideanSq (g z)) = ⊤
  · rw [hfin, ENNReal.mul_top hκ0]
    exact le_top
  have hP : ∀ y, 0 ≤ expMask d ρ y := fun y => (expMask_pos hρ y).le
  have hsq : ∀ w : Vec d, euclideanSq w = ∑ l, w l ^ 2 := fun w => by
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun l _ => (sq (w l)).symm
  have hsplit : ∀ (y w : Vec d), ENNReal.ofReal (expMask d ρ y * euclideanSq w) =
      ∑ l, ENNReal.ofReal (expMask d ρ y * w l ^ 2) := fun y w => by
    rw [hsq, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun l _ =>
      mul_nonneg (hP y) (sq_nonneg _)]
  have hv : Measurable (fun y => ∫ z, heatKernel y (Real.sqrt t) z • g z) :=
    measurable_integral_heatKernel_smul (α := Vec d) (G := fun _ => g) (hg.comp measurable_snd)
      measurable_id measurable_const
  -- each component of the heat average is the heat smoothing of the component
  have hcomp : ∀ y l, (∫ z, heatKernel y (Real.sqrt t) z • g z) l ^ 2 ≤
      heatSmooth t (fun z => g z l) y ^ 2 := by
    intro y l
    by_cases hI : Integrable (fun z => heatKernel y (Real.sqrt t) z • g z)
    · have hcc := (ContinuousLinearMap.proj l : Vec d →L[ℝ] ℝ).integral_comp_comm hI
      simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hcc
      rw [← hcc, heatSmooth_eq_integral_sub]
      refine le_of_eq (congrArg (· ^ 2) (integral_congr_ae (Eventually.of_forall fun z => ?_)))
      simp only [heatKernel, Real.sq_sqrt ht.le]
      rw [← euclideanHeatKernel_neg _ (z - y), neg_sub]
    · rw [integral_undef hI, Pi.zero_apply, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hfinl : ∀ l : Fin d, ∫⁻ z, ENNReal.ofReal (expMask d ρ z * g z l ^ 2) < ⊤ := by
    intro l
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (lt_top_iff_ne_top.mpr hfin)
    rw [hsplit z (g z)]
    exact Finset.single_le_sum (f := fun l => ENNReal.ofReal (expMask d ρ z * g z l ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ l)
  calc ∫⁻ y, ENNReal.ofReal (expMask d ρ y *
        euclideanSq (∫ z, heatKernel y (Real.sqrt t) z • g z))
      = ∑ l, ∫⁻ y, ENNReal.ofReal (expMask d ρ y *
          (∫ z, heatKernel y (Real.sqrt t) z • g z) l ^ 2) := by
        rw [← lintegral_finsetSum (f := fun l y => ENNReal.ofReal (expMask d ρ y *
          (∫ z, heatKernel y (Real.sqrt t) z • g z) l ^ 2)) _ fun l _ =>
          ENNReal.measurable_ofReal.comp ((continuous_expMask ρ).measurable.mul
            (((measurable_pi_apply l).comp hv).pow_const 2))]
        exact lintegral_congr fun y => hsplit y _
    _ ≤ ∑ l, ∫⁻ y, ENNReal.ofReal (expMask d ρ y * heatSmooth t (fun z => g z l) y ^ 2) :=
        Finset.sum_le_sum fun l _ => lintegral_mono fun y =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcomp y l) (hP y))
    _ ≤ ∑ l, κ * ∫⁻ z, ENNReal.ofReal (expMask d ρ z * g z l ^ 2) :=
        Finset.sum_le_sum fun l _ => lintegral_expMask_mul_heatSmooth_sq_le
          (f := fun z => g z l) ht hρ htρ ((measurable_pi_apply l).comp hg).aestronglyMeasurable
          (hfinl l)
    _ = κ * ∫⁻ z, ENNReal.ofReal (expMask d ρ z * euclideanSq (g z)) := by
        rw [← Finset.mul_sum, ← lintegral_finsetSum
          (f := fun l z => ENNReal.ofReal (expMask d ρ z * g z l ^ 2)) _ fun l _ =>
          ENNReal.measurable_ofReal.comp ((continuous_expMask ρ).measurable.mul
            (((measurable_pi_apply l).comp hg).pow_const 2))]
        exact congrArg _ (lintegral_congr fun z => (hsplit z (g z)).symm)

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

/-- At the points `1 + |x| ≤ 2R⁴` the heat average at the scale `R` of `g` is bounded by the
decay of step (b): `|g ∗ Φ_R(x)|² ≤ d (C_b R^{-b})²`. -/
theorem euclideanSq_heatAverage_le_of_near {R b Cb : ℝ} {g : Vec d → Vec d} (hCb : 0 ≤ Cb)
    (hR0 : 0 < R)
    (hnear : ∀ (y : Vec d) (l : Fin d), 1 + euclideanNorm y ≤ 2 * R ^ 4 →
      |heatConv (R ^ 2) (fun z => g z l) y| ≤ Cb * R ^ (-b))
    {x : Vec d} (hx : 1 + euclideanNorm x ≤ 2 * R ^ 4) :
    euclideanSq (∫ z, heatKernel x R z • g z) ≤ d * (Cb * R ^ (-b)) ^ 2 := by
  set v : Vec d := ∫ z, heatKernel x R z • g z with hv
  have hcomp : ∀ l, |v l| ≤ Cb * R ^ (-b) := by
    intro l
    by_cases hI : Integrable (fun z => heatKernel x R z • g z)
    · have hcc := (ContinuousLinearMap.proj l : Vec d →L[ℝ] ℝ).integral_comp_comm hI
      simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hcc
      have hconv : v l = heatConv (R ^ 2) (fun z => g z l) x := by
        rw [hv, ← hcc]
        unfold heatConv heatKernel
        congr 1
        funext z
        rw [← euclideanHeatKernel_neg _ (z - x), neg_sub]
      rw [hconv]
      exact hnear x l hx
    · have h0 : v = 0 := integral_undef hI
      rw [h0, Pi.zero_apply, abs_zero]
      positivity
  calc euclideanSq v = ∑ l, v l ^ 2 := by
        unfold euclideanSq dot
        exact Finset.sum_congr rfl fun l _ => (sq (v l)).symm
    _ ≤ ∑ _l : Fin d, (Cb * R ^ (-b)) ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcomp l) 2
    _ = d * (Cb * R ^ (-b)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The bound of `Y₃` -/

/-- **The integrand of `Y₃` at one time `t > 1`**, pointwise in `y`, in three cases: below the
scale (`t ≤ X'²`: `Ψ_R ≤ 2^d Ψ_{2R}`), at the points `1 + |y| ≤ 2t²` (the decay of step (b)), and
at the far points (`Ψ_R(y) ≤ 2^d (2R/t²) Ψ_{2R}(y)`). -/
theorem ofReal_largeIntegrand_le {R X' b Cb t : ℝ} {g : Vec d → Vec d} (hR0 : 0 < R)
    (hCb : 0 ≤ Cb)
    (hnear : ∀ (r : ℝ) (y : Vec d) (l : Fin d), X' ≤ r → 1 + euclideanNorm y ≤ 2 * r ^ 4 →
      |heatConv (r ^ 2) (fun z => g z l) y| ≤ Cb * r ^ (-b))
    (ht1 : 1 < t) (y : Vec d) :
    ENNReal.ofReal (largeIntegrand R g (t, y)) ≤
      ENNReal.ofReal (expMask d R y * (d * Cb ^ 2 * t ^ (-b))) +
        (ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * (2 * R * t ^ (-2 : ℝ))) +
            ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) * (Icc (0 : ℝ) (X' ^ 2)).indicator 1 t) *
          ENNReal.ofReal (expMask d (2 * R) y *
            euclideanSq (∫ z, heatKernel y (Real.sqrt t) z • g z)) := by
  set D : ℝ := (2 : ℝ) ^ (d : ℝ)
  have hD0 : 0 < D := by positivity
  set ind : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) (X' ^ 2)).indicator 1 with hind
  set v : ℝ → Vec d → Vec d := fun t y => ∫ z, heatKernel y (Real.sqrt t) z • g z with hv
  have hsq : ∀ v : Vec d, euclideanNorm v ^ 2 = euclideanSq v := fun v =>
    Real.sq_sqrt (euclideanSq_nonneg v)
  show _ ≤ _ + _ * ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y))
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
    have hrb : (Real.sqrt t ^ (-b)) ^ 2 = t ^ (-b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hst.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
    calc euclideanSq (v t y) ≤ d * (Cb * Real.sqrt t ^ (-b)) ^ 2 :=
          euclideanSq_heatAverage_le_of_near hCb hst
            (fun z l hz => hnear (Real.sqrt t) z l hXr hz) (by rw [hst4]; exact hnear')
      _ = d * Cb ^ 2 * t ^ (-b) := by
          rw [mul_pow, hrb]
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

/-- **The integrand of `Y₃` at one time `t ∈ (1, R²]`**, integrated in `y`: `∫ Ψ_R ≤ oscMass d`
for the decay term, and Jensen with the Y₂-type bound `∫ Ψ_{2R} |g|² ≤ K` (`t ≤ (2R)²`) for the
other two. -/
theorem lintegral_largeIntegrand_slice_le {R X' b Cb K t : ℝ} {g : Vec d → Vec d} (hR : 1 ≤ R)
    (hCb : 0 ≤ Cb) (hg : Measurable g)
    (hnear : ∀ (r : ℝ) (y : Vec d) (l : Fin d), X' ≤ r → 1 + euclideanNorm y ≤ 2 * r ^ 4 →
      |heatConv (r ^ 2) (fun z => g z l) y| ≤ Cb * r ^ (-b))
    (hY2 : ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (g y)) ≤ ENNReal.ofReal K)
    (ht : t ∈ Ioc (1 : ℝ) (R ^ 2)) :
    ∫⁻ y, ENNReal.ofReal (largeIntegrand R g (t, y)) ≤
      ENNReal.ofReal (d * Cb ^ 2 * t ^ (-b)) * ENNReal.ofReal (oscMass d) +
        (ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * (2 * R * t ^ (-2 : ℝ))) +
            ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) * (Icc (0 : ℝ) (X' ^ 2)).indicator 1 t) *
          (ENNReal.ofReal (Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * ENNReal.ofReal K) := by
  have hR0 : 0 < R := by linarith
  set κ : ℝ := Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)
  set m : ℝ := oscMass d
  set D : ℝ := (2 : ℝ) ^ (d : ℝ)
  set ind : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) (X' ^ 2)).indicator 1 with hind
  set v : ℝ → Vec d → Vec d := fun t y => ∫ z, heatKernel y (Real.sqrt t) z • g z
  have hJ : ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y)) ≤
      ENNReal.ofReal κ * ENNReal.ofReal K := by
    have ht0 : 0 < t := by linarith [ht.1]
    have htR : t ≤ (2 * R) ^ 2 := by nlinarith [ht.2]
    calc ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (v t y))
        ≤ ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (expMask d (2 * R) z * euclideanSq (g z)) :=
          lintegral_expMask_mul_euclideanSq_heatAverage_le hg (by positivity) ht0 htR
      _ ≤ _ := by gcongr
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
        lintegral_mono fun y => ofReal_largeIntegrand_le hR0 hCb hnear ht.1 y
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
        exact lintegral_expMask_le hR0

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
  refine ⟨oscMass d * d + 2 * (2 : ℝ) ^ (d : ℝ) * (Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)),
    by have := oscMass_pos (d := d); positivity, ?_⟩
  intro R X' b Cb K g hR hb1 hCb hK hg hnear hY2
  have hy := fun t (ht : t ∈ Ioc (1 : ℝ) (R ^ 2)) =>
    lintegral_largeIntegrand_slice_le (X' := X') hR hCb hg hnear hY2 ht
  set κ : ℝ := Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)
  set m : ℝ := oscMass d
  set D : ℝ := (2 : ℝ) ^ (d : ℝ)
  set ind : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) (X' ^ 2)).indicator 1 with hind
  have hκ0 : 0 < κ := by positivity
  have hm0 : 0 < m := oscMass_pos
  have hD0 : 0 < D := by positivity
  have hR0 : 0 < R := by linarith
  -- measurability of the integrand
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
