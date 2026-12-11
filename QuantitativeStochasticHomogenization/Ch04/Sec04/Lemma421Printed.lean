import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight
import QuantitativeStochasticHomogenization.AppD.RemarkD6Integer

/-!
# Lemma 4.21 by the printed route: Step 1

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21 (pp. 157-158), Step 1: the localization `1_{B_T}` is removed from
the objective `I[f] = ⨍_{B_{S/θ}} |Φ_{y,σS} ∗ (f 1_{B_T})|² dy` of p. 155 at the cost of the
Gaussian tail of `f` outside `B_T`, (4.93).

As printed: the triangle inequality, then Jensen's inequality and the layer-cake formula (4.90),
then the inclusion `B_{tσS}(y) ⊆ B_{(tσ + θ⁻¹)S}` for `y ∈ B_{S/θ}`, and the vanishing of
`f 1_{ℝ^d \ B_T}` on `B_T`.

* `lintegral_heatKernel_mul_le_layerCake`: the layer-cake formula (4.90) for `F ≥ 0`,
  `∫ Φ(r², x - y) F(x) dx ≤ C ∫_1^∞ t^{d+1} e^{-t²/4} (tr)^{-d} ∫_{B_{tr}(y)} F dt`;
  the average `⨍_{B_{tr}(y)}` of the print is written `(tr)^{-d} ∫_{B_{tr}(y)}`, the factor
  `|B_1|` being part of `C(d)`.
* `estimate_4_93`: (4.93), in both directions (the triangle inequality gives both).

Conventions. `Φ_{y,σS} ∗ h = heatSmooth ((σS)²) h y`; the normalized norm `‖f‖_{L̲²(B_{tS})}²` of
the right side of (4.93) is written `(tS)^{-d} ∫_{B_{tS}} f²` (the factor `|B_1|` is part of `C`),
and the average over `B_{S/θ}` is the normalized integral `|B_{S/θ}|⁻¹ ∫_{B_{S/θ}}`, as in
`localizationObjective`. The book takes `f ∈ L²_loc`; the heat smoothing of `f` must exist, which
is the hypothesis that `x ↦ Φ((σS)², x - y) f(x)` is integrable for every `y`. The book's
constant is `C(d, σ, θ)`; here also.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The layer-cake formula (4.90) for the heat kernel -/

/-- `∫_a^∞ (t/2) e^{-t²/4} dt = e^{-a²/4}` for `a ≥ 0`. -/
private theorem lintegral_Ioi_gaussTail {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t / 2 * Real.exp (-t ^ 2 / 4)) =
      ENNReal.ofReal (Real.exp (-a ^ 2 / 4)) := by
  have hint : IntegrableOn (fun t : ℝ => t / 2 * Real.exp (-t ^ 2 / 4)) (Ioi a) := by
    have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).div_const 2
    refine (h.congr (Eventually.of_forall fun t => ?_)).integrableOn
    simp only
    rw [show -(1 / 4 : ℝ) * t ^ 2 = -t ^ 2 / 4 by ring]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun t : ℝ => t / 2 * Real.exp (-t ^ 2 / 4) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have : 0 < t := lt_of_le_of_lt ha ht
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 4))
      (x / 2 * Real.exp (-x ^ 2 / 4)) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).neg).div_const 4).exp.neg
    convert h using 1
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -t ^ 2 / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const
        (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    ((by fun_prop : Continuous fun t : ℝ => -Real.exp (-t ^ 2 / 4)).continuousWithinAt)
    hderiv hint hlim]
  ring

/-- The normalization `(4πr²)^{-d/2}` of `Φ(r², ·)`. -/
private def heatPeak (d : ℕ) (r : ℝ) : ℝ := (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2)

private theorem heatPeak_nonneg (r : ℝ) : 0 ≤ heatPeak d r :=
  Real.rpow_nonneg (by positivity) _

/-- `(4πr²)^{-d/2} = (4π)^{-d/2} r^{-d}`. -/
private theorem heatPeak_eq {r : ℝ} (hr : 0 < r) :
    heatPeak d r = (4 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) := by
  unfold heatPeak
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.le]
  congr 2
  push_cast
  ring

/-- The heat kernel as a superposition of balls:
`Φ(r², w) = ∫_0^∞ (4πr²)^{-d/2} (t/2) e^{-t²/4} 1_{|w| < tr} dt`. -/
private theorem ofReal_euclideanHeatKernel_eq_lintegral {r : ℝ} (hr : 0 < r) (w : Vec d) :
    ENNReal.ofReal (euclideanHeatKernel (r ^ 2) w) =
      ∫⁻ t in Ioi 0, (Ioi (euclideanNorm w / r)).indicator
        (fun t => ENNReal.ofReal (heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4)))) t := by
  have hw0 : 0 ≤ euclideanNorm w / r := div_nonneg (euclideanNorm_nonneg' w) hr.le
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hw0)]
  simp_rw [ENNReal.ofReal_mul (heatPeak_nonneg r)]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ =>
      ENNReal.ofReal (t / 2 * Real.exp (-t ^ 2 / 4))),
    lintegral_Ioi_gaussTail hw0, ← ENNReal.ofReal_mul (heatPeak_nonneg r)]
  congr 1
  unfold euclideanHeatKernel heatPeak
  congr 2
  have hsq : euclideanNorm w ^ 2 = euclideanSq w := by
    unfold euclideanNorm
    exact Real.sq_sqrt (euclideanSq_nonneg w)
  rw [div_pow, hsq]
  field_simp

/-- **The layer-cake identity** for the heat kernel: for `F ≥ 0`,
`∫ Φ(r², x - y) F(x) dx = ∫_0^∞ (4πr²)^{-d/2} (t/2) e^{-t²/4} ∫_{B_{tr}(y)} F dt`. -/
private theorem lintegral_heatKernel_mul_eq {r : ℝ} (hr : 0 < r) (y : Vec d)
    {F : Vec d → ℝ≥0∞} (hF : AEMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel (r ^ 2) (x - y)) * F x =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4))) *
        ∫⁻ x in ball y (t * r), F x := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4)))
    with hw
  have hwm : Measurable w := by
    rw [hw]
    exact (by fun_prop : Continuous fun t : ℝ =>
      heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4))).measurable.ennreal_ofReal
  have hnorm : Measurable fun x : Vec d => euclideanNorm (x - y) / r :=
    (continuous_euclideanNorm_weight.comp (continuous_id.sub continuous_const)).measurable.div_const
      r
  have hS : MeasurableSet {p : Vec d × ℝ | euclideanNorm (p.1 - y) / r < p.2} :=
    measurableSet_lt (hnorm.comp measurable_fst) measurable_snd
  have hprod : AEMeasurable (Function.uncurry fun (x : Vec d) (t : ℝ) =>
      (Ioi (euclideanNorm (x - y) / r)).indicator w t * F x)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have e : (Function.uncurry fun (x : Vec d) (t : ℝ) =>
        (Ioi (euclideanNorm (x - y) / r)).indicator w t * F x) =
        fun p => {p : Vec d × ℝ | euclideanNorm (p.1 - y) / r < p.2}.indicator
          (fun p => w p.2) p * F p.1 := by
      funext p
      simp only [Function.uncurry, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [e]
    exact ((hwm.comp measurable_snd).indicator hS).aemeasurable.mul hF.comp_fst
  calc ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel (r ^ 2) (x - y)) * F x
      = ∫⁻ x, ∫⁻ t in Ioi 0, (Ioi (euclideanNorm (x - y) / r)).indicator w t * F x := by
        refine lintegral_congr fun x => ?_
        rw [ofReal_euclideanHeatKernel_eq_lintegral hr (x - y),
          lintegral_mul_const _ (hwm.indicator measurableSet_Ioi)]
    _ = ∫⁻ t in Ioi 0, ∫⁻ x, (Ioi (euclideanNorm (x - y) / r)).indicator w t * F x :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ t in Ioi 0, w t * ∫⁻ x in ball y (t * r), F x := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator (measurableSet_ball' y _), ← lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have hiff : euclideanNorm (x - y) / r < t ↔ x ∈ ball y (t * r) := by
          rw [div_lt_iff₀ hr]
          exact Iff.rfl
        by_cases h : euclideanNorm (x - y) / r < t
        · rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (hiff.mp h)]
        · rw [indicator_of_notMem (fun h' => h (mem_Ioi.mp h')),
            indicator_of_notMem (fun h' => h (hiff.mpr h')), zero_mul, mul_zero]

/-- `t^{d+1} (tr)^{-d} = t r^{-d}` for `t, r > 0`. -/
private theorem pow_succ_mul_rpow_neg {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    t ^ (d + 1) * (t * r) ^ (-(d : ℝ)) = t * r ^ (-(d : ℝ)) := by
  rw [Real.mul_rpow ht.le hr.le, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  push_cast
  rw [show (d : ℝ) + 1 + -(d : ℝ) = 1 by ring, Real.rpow_one]

/-- **The layer-cake formula (4.90)** for `F ≥ 0`:
`∫ Φ(r², x - y) F(x) dx ≤ C(d) ∫_1^∞ t^{d+1} e^{-t²/4} (tr)^{-d} ∫_{B_{tr}(y)} F dt`,
with `C(d) = 2 (4π)^{-d/2}` (the average `⨍_{B_{tr}(y)}` of the print is `(tr)^{-d} ∫_{B_{tr}(y)}`
up to the factor `|B_1|`). The print states it for `|Φ_r ∗ f|`, which is at most `Φ_r ∗ |f|`. -/
theorem lintegral_heatKernel_mul_le_layerCake {r : ℝ} (hr : 0 < r) (y : Vec d)
    {F : Vec d → ℝ≥0∞} (hF : AEMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel (r ^ 2) (x - y)) * F x ≤
      ENNReal.ofReal (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ∫⁻ t in Ioi 1, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) *
          (t * r) ^ (-(d : ℝ))) * ∫⁻ x in ball y (t * r), F x := by
  have hP0 : 0 ≤ heatPeak d r := heatPeak_nonneg r
  have hc0 : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4)))
    with hw
  set M : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in ball y (t * r), F x with hM
  have hMmono : ∀ {s t : ℝ}, s ≤ t → M s ≤ M t := by
    intro s t hst
    refine lintegral_mono_set fun x hx => ?_
    have hx' : euclideanNorm (x - y) < s * r := hx
    show euclideanNorm (x - y) < t * r
    exact lt_of_lt_of_le hx' (mul_le_mul_of_nonneg_right hst hr.le)
  rw [lintegral_heatKernel_mul_eq hr y hF]
  change ∫⁻ t in Ioi 0, w t * M t ≤ _
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    exact absurd h1.2 (not_le.mpr h2)
  have hsmall : ∫⁻ t in Ioc 0 1, w t * M t ≤ ENNReal.ofReal (heatPeak d r / 2) * M 1 := by
    calc ∫⁻ t in Ioc 0 1, w t * M t
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (heatPeak d r / 2) * M 1 := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hMmono ht.2)
          have he : Real.exp (-t ^ 2 / 4) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
          have he0 := (Real.exp_pos (-t ^ 2 / 4)).le
          have h1 : t / 2 * Real.exp (-t ^ 2 / 4) ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
          calc heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4)) ≤ heatPeak d r * (1 / 2) :=
                mul_le_mul_of_nonneg_left h1 hP0
            _ = heatPeak d r / 2 := by ring
      _ = ENNReal.ofReal (heatPeak d r / 2) * M 1 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hbig : ENNReal.ofReal (heatPeak d r / 2 * Real.exp (-1)) * M 1 ≤
      ∫⁻ t in Ioi 1, w t * M t := by
    calc ENNReal.ofReal (heatPeak d r / 2 * Real.exp (-1)) * M 1
        = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal (heatPeak d r / 2 * Real.exp (-1)) * M 1 := by
          rw [setLIntegral_const, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num,
            ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ t in Ioc (1 : ℝ) 2, w t * M t := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hMmono ht.1.le)
          have he : Real.exp (-1) ≤ Real.exp (-t ^ 2 / 4) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
          have he0 := (Real.exp_pos (-1)).le
          have h1 : 1 / 2 * Real.exp (-1) ≤ t / 2 * Real.exp (-t ^ 2 / 4) :=
            mul_le_mul (by linarith [ht.1]) he he0 (by linarith [ht.1])
          calc heatPeak d r / 2 * Real.exp (-1) = heatPeak d r * (1 / 2 * Real.exp (-1)) := by
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hP0
      _ ≤ ∫⁻ t in Ioi 1, w t * M t := lintegral_mono_set Ioc_subset_Ioi_self
  have hsmall' : ∫⁻ t in Ioc 0 1, w t * M t ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ t in Ioi 1, w t * M t := by
    refine hsmall.trans ?_
    calc ENNReal.ofReal (heatPeak d r / 2) * M 1
        = ENNReal.ofReal (Real.exp 1) *
            (ENNReal.ofReal (heatPeak d r / 2 * Real.exp (-1)) * M 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
          congr 2
          rw [mul_left_comm, ← Real.exp_add]
          simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbig zero_le
  have he3 : ENNReal.ofReal (Real.exp 1) + 1 ≤ 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos 1).le zero_le_one,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_one_lt_d9])
  have hW : ∫⁻ t in Ioi 1, w t * M t = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) / 2) *
      ∫⁻ t in Ioi 1, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) *
        (t * r) ^ (-(d : ℝ))) * M t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hc0 zero_le_two)]
    congr 1
    show ENNReal.ofReal (heatPeak d r * (t / 2 * Real.exp (-t ^ 2 / 4))) = _
    congr 1
    rw [heatPeak_eq hr, mul_right_comm (t ^ (d + 1)), pow_succ_mul_rpow_neg ht0 hr]
    ring
  calc ∫⁻ t in Ioi 0, w t * M t
      = (∫⁻ t in Ioc 0 1, w t * M t) + ∫⁻ t in Ioi 1, w t * M t := by
        have h := lintegral_union (μ := volume) (f := fun t => w t * M t) measurableSet_Ioi hdisj
        rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at h
        exact h
    _ ≤ (ENNReal.ofReal (Real.exp 1) * ∫⁻ t in Ioi 1, w t * M t) + ∫⁻ t in Ioi 1, w t * M t :=
        add_le_add_left hsmall' _
    _ = (ENNReal.ofReal (Real.exp 1) + 1) * ∫⁻ t in Ioi 1, w t * M t := by
        rw [add_mul, one_mul]
    _ ≤ 4 * ∫⁻ t in Ioi 1, w t * M t := mul_le_mul_of_nonneg_right he3 zero_le
    _ = _ := by
        rw [hW, ← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

/-! ## Step 1 of the proof of Lemma 4.21: (4.93) -/

/-- The heat smoothing depends only on the almost-everywhere class. -/
private theorem heatSmooth_congr_ae_421 {t : ℝ} {h h' : Vec d → ℝ} (hh : h =ᵐ[volume] h') :
    heatSmooth t h = heatSmooth t h' := by
  funext x
  rw [heatSmooth_eq_integral_kernel_sub, heatSmooth_eq_integral_kernel_sub]
  exact integral_congr_ae (hh.mono fun y hy => by simp only [hy])

theorem stronglyMeasurable_heatSmooth_of_ae {t : ℝ} {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) : StronglyMeasurable (heatSmooth t h) := by
  rw [heatSmooth_congr_ae_421 hh.ae_eq_mk]
  exact stronglyMeasurable_heatSmooth hh.stronglyMeasurable_mk.measurable t

theorem eLpNorm_two_eq_lintegral_ofReal_sq (μ : Measure (Vec d)) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h μ) :
    eLpNorm h 2 μ = (∫⁻ y, ENNReal.ofReal (h y ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
    ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

/-- **Step 1 of the proof of Lemma 4.21, (4.93)**: removing the localization `1_{B_T}` from the
objective `I`. There is `C(d, σ, θ) < ∞` such that, for every centre `z`, `S, T > 0` and every
`f` whose heat smoothing `Φ_{σS} ∗ f` exists,
`|I[f]^{1/2} - (⨍_{B_{S/θ}} |Φ_{σS} ∗ f|²)^{1/2}|
  ≤ C (∫_{T/S}^∞ t^{d+1} exp(-t²/C) ‖f‖²_{L̲²(B_{tS})} dt)^{1/2}`,
where `I[f] = ⨍_{B_{S/θ}(z)} |Φ_{σS} ∗ (f 1_{B_T(z)})|²` (p. 155) and
`‖f‖²_{L̲²(B_{tS})}` is written `(tS)^{-d} ∫_{B_{tS}(z)} f²`. The two inequalities are the two
directions of the absolute value.

Proof as printed: the triangle inequality reduces both to the term
`⨍_{B_{S/θ}} |Φ_{σS} ∗ (f 1_{ℝ^d \ B_T})|²`; Jensen's inequality and the layer-cake formula (4.90)
bound its integrand at `y` by
`C ∫_1^∞ t^{d+1} e^{-t²/4} (tσS)^{-d} ‖f 1_{ℝ^d \ B_T}‖²_{L²(B_{tσS}(y))}`;
`B_{tσS}(y) ⊆ B_{(tσ + θ⁻¹)S}` for `y ∈ B_{S/θ}` and `t ≥ 1`, and the ball `B_{(σ + θ⁻¹)tS}` meets
`ℝ^d \ B_T` only if `(σ + θ⁻¹)t ≥ T/S`; the substitution `t ↦ (σ + θ⁻¹)t` gives the right side. -/
theorem estimate_4_93 {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (S T : ℝ), 0 < S → 0 < T → ∀ f : Vec d → ℝ,
      AEStronglyMeasurable f volume →
      (∀ y, Integrable fun x => euclideanHeatKernel ((σ * S) ^ 2) (x - y) * f x) →
      ((volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball z T).indicator f) y ^ 2)) ^ (1 / 2 : ℝ) ≤
        ((volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) f y ^ 2)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal C * (∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) *
          Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ))) *
            ∫⁻ x in ball z (t * S), ENNReal.ofReal (f x ^ 2)) ^ (1 / 2 : ℝ) ∧
      ((volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) f y ^ 2)) ^ (1 / 2 : ℝ) ≤
        ((volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball z T).indicator f) y ^ 2)) ^
            (1 / 2 : ℝ) +
        ENNReal.ofReal C * (∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) *
          Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ))) *
            ∫⁻ x in ball z (t * S), ENNReal.ofReal (f x ^ 2)) ^ (1 / 2 : ℝ) := by
  set κ : ℝ := σ + θ⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set c₀ : ℝ := 2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set c₁ : ℝ := κ⁻¹ * σ ^ (-(d : ℝ)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set K : ℝ := c₀ * (c₁ * κ⁻¹) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (4 * κ ^ 2) (K + 1), by positivity, fun z S T hS hT f hf hconv => ?_⟩
  set C : ℝ := max (4 * κ ^ 2) (K + 1) with hC
  have hC0 : 0 < C := by positivity
  set ρ : ℝ := σ * S with hρ
  have hρ0 : 0 < ρ := mul_pos hσ hS
  set g : Vec d → ℝ := (ball z T)ᶜ.indicator f with hg
  have hTm := measurableSet_ball' z T
  have hfT : AEStronglyMeasurable ((ball z T).indicator f) volume := hf.indicator hTm
  have hgm : AEStronglyMeasurable g volume := hf.indicator hTm.compl
  set A := heatSmooth (ρ ^ 2) ((ball z T).indicator f) with hA
  set B := heatSmooth (ρ ^ 2) f with hB
  set G := heatSmooth (ρ ^ 2) g with hG
  -- the splitting `Φ ∗ f = Φ ∗ (f 1_{B_T}) + Φ ∗ (f 1_{ℝ^d \ B_T})`
  have hsplit : ∀ y, B y = A y + G y := by
    intro y
    simp only [hA, hB, hG, heatSmooth_eq_integral_kernel_sub]
    have hi : ∀ s : Set (Vec d), MeasurableSet s →
        Integrable fun x => euclideanHeatKernel (ρ ^ 2) (x - y) * s.indicator f x := by
      intro s hs
      have e : (fun x => euclideanHeatKernel (ρ ^ 2) (x - y) * s.indicator f x) =
          s.indicator fun x => euclideanHeatKernel (ρ ^ 2) (x - y) * f x :=
        funext fun x => by by_cases hx : x ∈ s <;> simp [hx]
      rw [e]
      exact (hconv y).indicator hs
    rw [← integral_add (hi _ hTm) (hi _ hTm.compl)]
    congr 1
    funext x
    rw [← mul_add, indicator_self_add_compl_apply]
  -- the normalized measure on `B_{S/θ}`
  set μ : Measure (Vec d) := (volume (ball z (S / θ)))⁻¹ • volume.restrict (ball z (S / θ))
    with hμ
  have hN : ∀ h : Vec d → ℝ, StronglyMeasurable h →
      ((volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ), ENNReal.ofReal (h y ^ 2)) ^
        (1 / 2 : ℝ) = eLpNorm h 2 μ := by
    intro h hh
    rw [eLpNorm_two_eq_lintegral_ofReal_sq μ hh.aestronglyMeasurable, hμ, lintegral_smul_measure,
      smul_eq_mul]
  -- the layer-cake bound for the outer part, uniformly in `y ∈ B_{S/θ}`
  set Mf : ℝ → ℝ≥0∞ := fun u => ∫⁻ x in ball z (u * S), ENNReal.ofReal (f x ^ 2) with hMf
  set H : ℝ → ℝ≥0∞ := (Ioi (T / S)).indicator fun u =>
    ENNReal.ofReal (u ^ (d + 1) * Real.exp (-u ^ 2 / C) * (u * S) ^ (-(d : ℝ))) * Mf u with hH
  have hpt : ∀ y ∈ ball z (S / θ), ENNReal.ofReal (G y ^ 2) ≤
      ENNReal.ofReal c₀ * ∫⁻ t in Ioi 1, ENNReal.ofReal c₁ * H (κ * t) := by
    intro y hy
    have hy' : euclideanNorm (y - z) < S / θ := hy
    refine (ofReal_heatSmooth_sq_le_lintegral (pow_pos hρ0 2) hgm y).trans ?_
    refine (lintegral_heatKernel_mul_le_layerCake hρ0 y
      ((hgm.aemeasurable.pow_const 2).ennreal_ofReal)).trans ?_
    refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
      zero_le
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hsub : ball y (t * ρ) ⊆ ball z (κ * t * S) := by
      intro x hx
      have hx' : euclideanNorm (x - y) < t * ρ := hx
      show euclideanNorm (x - z) < κ * t * S
      have htri := euclideanNorm_le_add_euclideanNorm_sub (x - z) (x - y)
      rw [show x - z - (x - y) = y - z by abel] at htri
      have h1 : S / θ ≤ t * (S / θ) := le_mul_of_one_le_left (by positivity) ht1.le
      have h2 : κ * t * S = t * ρ + t * (S / θ) := by
        rw [hκ, hρ]
        field_simp
      linarith
    by_cases hu : κ * t ∈ Ioi (T / S)
    · rw [hH, indicator_of_mem hu, ← mul_assoc (ENNReal.ofReal c₁), ← ENNReal.ofReal_mul hc₁0]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · have hexp : -t ^ 2 / 4 ≤ -(κ * t) ^ 2 / C := by
          have h4 : (κ * t) ^ 2 / C ≤ (κ * t) ^ 2 / (4 * κ ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_max_left _ _)
          have h5 : (κ * t) ^ 2 / (4 * κ ^ 2) = t ^ 2 / 4 := by
            field_simp
          rw [neg_div, neg_div]
          linarith
        have e1 : t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * ρ) ^ (-(d : ℝ)) =
            (t * σ ^ (-(d : ℝ)) * S ^ (-(d : ℝ))) * Real.exp (-t ^ 2 / 4) := by
          rw [mul_right_comm, pow_succ_mul_rpow_neg ht0 hρ0, hρ, Real.mul_rpow hσ.le hS.le]
          ring
        have e2 : c₁ * ((κ * t) ^ (d + 1) * Real.exp (-(κ * t) ^ 2 / C) *
            (κ * t * S) ^ (-(d : ℝ))) =
            (t * σ ^ (-(d : ℝ)) * S ^ (-(d : ℝ))) * Real.exp (-(κ * t) ^ 2 / C) := by
          rw [mul_right_comm ((κ * t) ^ (d + 1)), pow_succ_mul_rpow_neg (by positivity) hS, hc₁]
          field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      · calc ∫⁻ x in ball y (t * ρ), ENNReal.ofReal (g x ^ 2)
            ≤ ∫⁻ x in ball z (κ * t * S), ENNReal.ofReal (g x ^ 2) := lintegral_mono_set hsub
          _ ≤ Mf (κ * t) := by
            refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
            rw [hg]
            by_cases hx : x ∈ (ball z T)ᶜ
            · rw [indicator_of_mem hx]
            · rw [indicator_of_notMem hx]
              simpa using sq_nonneg (f x)
    · rw [hH, indicator_of_notMem hu]
      have hle : κ * t * S ≤ T := by
        have h : κ * t ≤ T / S := not_lt.mp fun h' => hu h'
        rwa [le_div_iff₀ hS] at h
      have hzero : ∫⁻ x in ball y (t * ρ), ENNReal.ofReal (g x ^ 2) = 0 := by
        refine le_antisymm ?_ zero_le
        calc ∫⁻ x in ball y (t * ρ), ENNReal.ofReal (g x ^ 2)
            ≤ ∫⁻ _ in ball y (t * ρ), 0 := by
              refine setLIntegral_mono' (measurableSet_ball' _ _) fun x hx => ?_
              have hxT : x ∈ ball z T := by
                have h := hsub hx
                have h' : euclideanNorm (x - z) < κ * t * S := h
                show euclideanNorm (x - z) < T
                linarith
              rw [hg, indicator_of_notMem (fun h => (Set.mem_compl_iff _ _).mp h hxT)]
              simp
          _ = 0 := lintegral_zero
      rw [hzero, mul_zero, mul_zero]
  -- the substitution `u = κ t`
  have hsubst : ∫⁻ t, H (κ * t) = ENNReal.ofReal κ⁻¹ * ∫⁻ u in Ioi (T / S),
      ENNReal.ofReal (u ^ (d + 1) * Real.exp (-u ^ 2 / C) * (u * S) ^ (-(d : ℝ))) * Mf u := by
    have h := lintegral_map_equiv H (Homeomorph.mulLeft₀ κ hκ0.ne').toMeasurableEquiv
      (μ := volume)
    simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀] at h
    rw [Real.map_volume_mul_left hκ0.ne', lintegral_smul_measure,
      abs_of_pos (inv_pos.2 hκ0)] at h
    rw [← h, hH, lintegral_indicator measurableSet_Ioi]
    rfl
  set R : ℝ≥0∞ := ∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
    (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball z (t * S), ENNReal.ofReal (f x ^ 2) with hR
  have hGint : ∫⁻ y, ENNReal.ofReal (G y ^ 2) ∂μ ≤ ENNReal.ofReal K * R := by
    have hvol0 : volume (ball z (S / θ)) ≠ 0 := volume_ball_ne_zero' z (by positivity)
    have hvoltop : volume (ball z (S / θ)) ≠ ⊤ := volume_ball_ne_top' z _
    set Q : ℝ≥0∞ := ∫⁻ t in Ioi 1, ENNReal.ofReal c₁ * H (κ * t) with hQ
    have hQ' : Q ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal κ⁻¹ * R) := by
      calc Q ≤ ∫⁻ t, ENNReal.ofReal c₁ * H (κ * t) := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal c₁ * ∫⁻ t, H (κ * t) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = _ := by rw [hsubst]
    calc ∫⁻ y, ENNReal.ofReal (G y ^ 2) ∂μ
        = (volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ), ENNReal.ofReal (G y ^ 2) := by
          rw [hμ, lintegral_smul_measure, smul_eq_mul]
      _ ≤ (volume (ball z (S / θ)))⁻¹ * ∫⁻ _ in ball z (S / θ), ENNReal.ofReal c₀ * Q :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' (measurableSet_ball' _ _) hpt) zero_le
      _ = ENNReal.ofReal c₀ * Q := by
          rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hvol0 hvoltop, mul_one]
      _ ≤ ENNReal.ofReal c₀ * (ENNReal.ofReal c₁ * (ENNReal.ofReal κ⁻¹ * R)) :=
          mul_le_mul_of_nonneg_left hQ' zero_le
      _ = ENNReal.ofReal K * R := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc₀0,
            ← ENNReal.ofReal_mul (mul_nonneg hc₀0 hc₁0), hK]
          congr 2
          ring
  have hGnorm : eLpNorm G 2 μ ≤ ENNReal.ofReal C * R ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_eq_lintegral_ofReal_sq μ
      (stronglyMeasurable_heatSmooth_of_ae hgm).aestronglyMeasurable]
    refine (ENNReal.rpow_le_rpow hGint (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_rpow_of_nonneg hK0 (by norm_num)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩).trans (le_max_right _ _)
  have hAm := stronglyMeasurable_heatSmooth_of_ae (t := ρ ^ 2) hfT
  have hBm := stronglyMeasurable_heatSmooth_of_ae (t := ρ ^ 2) hf
  rw [hN A hAm, hN B hBm]
  constructor
  · have e : A = B + -G := funext fun y => by
      rw [Pi.add_apply, Pi.neg_apply, hsplit y]
      ring
    rw [e]
    calc eLpNorm (B + -G) 2 μ ≤ eLpNorm B 2 μ + eLpNorm (-G) 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ ≤ _ := by
          rw [eLpNorm_neg]
          exact add_le_add_right hGnorm _
  · have e : B = A + G := funext fun y => hsplit y
    rw [e]
    calc eLpNorm (A + G) 2 μ ≤ eLpNorm A 2 μ + eLpNorm G 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ ≤ _ := add_le_add_right hGnorm _

end QSH
