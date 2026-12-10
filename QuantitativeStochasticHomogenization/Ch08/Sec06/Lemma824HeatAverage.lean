import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatTransferIdentity
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch07.Sec01.GoodLambda
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# Lemma 8.24: time regularity of the heat averages and of the ball means

Armstrong–Kuusi–Mourrat, Section 8.6, Lemma 8.24 (AKM.txt 20885-20954). The function `H` of
(8.68) contains the heat averages `(φ_{e_k} ∗ Φ(t, ·))(y)` of the correctors, and the field `F`
of Lemma 8.24 the means `(S_{e_k,ij})_{B_{√t}(y)}` of the flux correctors. The identity (8.83)
differentiates `H` in time; this file proves the regularity in `t` that this uses, for a function
`K` whose heat averages at `y` exist at every time (`HasHeatAverage`):

* `t ↦ (K ∗ Φ(t, ·))(y)` is differentiable on `(0, ∞)`, with derivative
  `∫ K(x) ∂ₜΦ(t, x - y) dx` (`hasDerivAt_heatKernelConvolution_of_hasHeatAverage`), and this
  derivative is continuous on `(0, ∞)` (`continuousAt_heatAverageTimeDeriv`);
* `t ↦ (K)_{B_{√t}(y)}` is continuous on `(0, ∞)` for a locally integrable `K`
  (`continuousAt_ballMean_sqrt`).

The domination is `|∂ₜΦ(τ, z)| ≤ B(t) Φ(2t, z)` for `τ ∈ (t/2, 3t/2)`
(`abs_kernelTimeDerivSq_le`), so that the existence of the heat average at the time `2t` controls
the derivatives near `t`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The time derivative of the heat kernel -/

/-- `∂ₜΦ(t, z) = Φ(t, z) (|z|²/(4t²) - d/(2t))`. -/
def heatKernelTimeDeriv (t : ℝ) (z : Vec d) : ℝ :=
  euclideanHeatKernel t z * (euclideanSq z / (4 * t ^ 2) - (d : ℝ) / (2 * t))

theorem euclideanSq_nonneg_ha (z : Vec d) : 0 ≤ euclideanSq z := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

/-- `u e^{-u/c} ≤ c` for `c > 0`. -/
theorem mul_exp_neg_div_le {u c : ℝ} (hc : 0 < c) :
    u * Real.exp (-(u / c)) ≤ c := by
  have h1 : u / c ≤ Real.exp (u / c) := by
    linarith [Real.add_one_le_exp (u / c)]
  have h2 : Real.exp (-(u / c)) * Real.exp (u / c) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : u = c * (u / c) := by field_simp
  calc u * Real.exp (-(u / c)) = c * ((u / c) * Real.exp (-(u / c))) := by rw [h3]; field_simp
    _ ≤ c * (Real.exp (u / c) * Real.exp (-(u / c))) := by
        gcongr
    _ = c := by rw [mul_comm (Real.exp _), h2, mul_one]

/-- **The domination of `∂ₜΦ` near `t`**: for `τ ∈ (t/2, 3t/2)`,
`|∂ₜΦ(τ, z)| ≤ 2^d (24 + d)/t · Φ(2t, z)`. -/
theorem abs_heatKernelTimeDeriv_le {t τ : ℝ} (ht : 0 < t) (hτ1 : t / 2 < τ) (hτ2 : τ < 3 * t / 2)
    (z : Vec d) :
    |heatKernelTimeDeriv τ z| ≤ 2 ^ d * ((24 + d) / t) * euclideanHeatKernel (2 * t) z := by
  have hτ : 0 < τ := lt_trans (by positivity) hτ1
  set u := euclideanSq z with hu
  have hu0 : 0 ≤ u := euclideanSq_nonneg_ha z
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the normalizations: `(4πτ)^{-d/2} ≤ 2^d (4π · 2t)^{-d/2}`
  have hnorm : (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) ≤
      2 ^ d * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
    have h4 : 0 < 4 * Real.pi * τ := by positivity
    have hle : 4 * Real.pi * (2 * t) ≤ 4 * (4 * Real.pi * τ) := by
      nlinarith [Real.pi_pos]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hle
      (show -(d : ℝ) / 2 ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num) h4.le] at h1
    have h44 : (4 : ℝ) ^ (-(d : ℝ) / 2) * 2 ^ d = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      ring_nf
      simp
    calc (4 * Real.pi * τ) ^ (-(d : ℝ) / 2)
        = 2 ^ d * ((4 : ℝ) ^ (-(d : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ d), h44, one_mul]
      _ ≤ 2 ^ d * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by gcongr
  -- the exponentials: `e^{-u/(4τ)} ≤ e^{-u/(8t)} e^{-u/(24t)}`
  have hexp : Real.exp (-u / (4 * τ)) ≤
      Real.exp (-u / (4 * (2 * t))) * Real.exp (-(u / (24 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : u / (4 * τ) ≥ u / (6 * t) :=
      div_le_div_of_nonneg_left hu0 (by positivity) (by linarith)
    have h2 : u / (6 * t) = u / (4 * (2 * t)) + u / (24 * t) := by field_simp; ring
    rw [neg_div, neg_div]
    linarith
  have hE : 0 ≤ Real.exp (-u / (4 * (2 * t))) := (Real.exp_pos _).le
  have hP2 : euclideanHeatKernel (2 * t) z =
      (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-u / (4 * (2 * t))) := rfl
  have hfac : |u / (4 * τ ^ 2) - (d : ℝ) / (2 * τ)| * Real.exp (-(u / (24 * t))) ≤
      (24 + d) / t := by
    have hτ2' : t ^ 2 / 4 ≤ τ ^ 2 := by nlinarith
    have hA : u / (4 * τ ^ 2) ≤ u / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hB : (d : ℝ) / (2 * τ) ≤ d / t := by
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith
    have hab : |u / (4 * τ ^ 2) - (d : ℝ) / (2 * τ)| ≤ u / t ^ 2 + d / t := by
      rw [abs_le]
      constructor
      · have : 0 ≤ u / (4 * τ ^ 2) := by positivity
        have : 0 ≤ u / t ^ 2 := by positivity
        linarith
      · have : 0 ≤ (d : ℝ) / (2 * τ) := by positivity
        have : 0 ≤ (d : ℝ) / t := by positivity
        linarith
    have he1 : Real.exp (-(u / (24 * t))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ u / (24 * t) := by positivity
      linarith
    have hue : u / t ^ 2 * Real.exp (-(u / (24 * t))) ≤ 24 / t := by
      have := mul_exp_neg_div_le (u := u) (show 0 < 24 * t by positivity)
      calc u / t ^ 2 * Real.exp (-(u / (24 * t)))
          = (u * Real.exp (-(u / (24 * t)))) / t ^ 2 := by ring
        _ ≤ (24 * t) / t ^ 2 := by gcongr
        _ = 24 / t := by field_simp
    calc |u / (4 * τ ^ 2) - (d : ℝ) / (2 * τ)| * Real.exp (-(u / (24 * t)))
        ≤ (u / t ^ 2 + d / t) * Real.exp (-(u / (24 * t))) :=
          mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le
      _ = u / t ^ 2 * Real.exp (-(u / (24 * t))) + d / t * Real.exp (-(u / (24 * t))) := by
          ring
      _ ≤ 24 / t + d / t * 1 := by
          gcongr
      _ = (24 + d) / t := by ring
  unfold heatKernelTimeDeriv euclideanHeatKernel
  rw [← hu, abs_mul, abs_of_nonneg (by positivity)]
  calc (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-u / (4 * τ)) *
        |u / (4 * τ ^ 2) - (d : ℝ) / (2 * τ)|
      ≤ (2 ^ d * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2)) *
          (Real.exp (-u / (4 * (2 * t))) * Real.exp (-(u / (24 * t)))) *
          |u / (4 * τ ^ 2) - (d : ℝ) / (2 * τ)| := by
        gcongr
    _ = 2 ^ d * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-u / (4 * (2 * t))) *
          (|u / (4 * τ ^ 2) - (d : ℝ) / (2 * τ)| * Real.exp (-(u / (24 * t)))) := by ring
    _ ≤ 2 ^ d * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-u / (4 * (2 * t))) *
          ((24 + d) / t) := by gcongr
    _ = 2 ^ d * ((24 + d) / t) *
          ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) * Real.exp (-u / (4 * (2 * t)))) := by ring

theorem hasDerivAt_euclideanHeatKernel_time' (z : Vec d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => euclideanHeatKernel s z) (heatKernelTimeDeriv t z) t :=
  hasDerivAt_euclideanHeatKernel_time_of_sq z ht

theorem continuous_euclideanHeatKernel_space (t : ℝ) :
    Continuous fun z : Vec d => euclideanHeatKernel t z := by
  unfold euclideanHeatKernel euclideanSq dot
  fun_prop

theorem continuousAt_heatKernelTimeDeriv_time (z : Vec d) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => heatKernelTimeDeriv s z) t := by
  have h1 : ContinuousAt (fun s => euclideanHeatKernel s z) t :=
    (hasDerivAt_euclideanHeatKernel_time' z ht).continuousAt
  unfold heatKernelTimeDeriv
  refine h1.mul ?_
  refine (continuousAt_const.div (by fun_prop) (by positivity)).sub
    (continuousAt_const.div (by fun_prop) (by positivity))

theorem continuous_heatKernelTimeDeriv_space (t : ℝ) :
    Continuous fun z : Vec d => heatKernelTimeDeriv t z := by
  unfold heatKernelTimeDeriv
  refine (continuous_euclideanHeatKernel_space t).mul ?_
  unfold euclideanSq dot
  fun_prop

/-! ## The heat average of a function with heat averages at every time -/

/-- The derivative `∫ K(x) ∂ₜΦ(t, x - y) dx` of the heat average. -/
def heatAverageTimeDeriv (K : Vec d → ℝ) (t : ℝ) (y : Vec d) : ℝ :=
  ∫ x, K x * heatKernelTimeDeriv t (x - y)

theorem euclideanHeatKernel_pos' {t : ℝ} (ht : 0 < t) (z : Vec d) :
    0 < euclideanHeatKernel t z := by
  unfold euclideanHeatKernel
  positivity

/-- A function with a heat average at some time is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_hasHeatAverage {K : Vec d → ℝ} {t : ℝ} {y : Vec d} (ht : 0 < t)
    (h : HasHeatAverage K t y) : AEStronglyMeasurable K volume := by
  have hc : Continuous fun x : Vec d => (euclideanHeatKernel t (x - y))⁻¹ :=
    ((continuous_euclideanHeatKernel_space t).comp (continuous_id.sub continuous_const)).inv₀
      fun x => (euclideanHeatKernel_pos' ht _).ne'
  have := h.1.mul hc.aestronglyMeasurable
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply]
  rw [mul_assoc, mul_inv_cancel₀ (euclideanHeatKernel_pos' ht _).ne', mul_one]

/-- The domination near `t`: `|K(x) ∂ₜΦ(τ, x - y)| ≤ B |K(x)| Φ(2t, x - y)`. -/
theorem integrable_heatAverage_bound {K : Vec d → ℝ} {t : ℝ} {y : Vec d}
    (h : HasHeatAverage K (2 * t) y) :
    Integrable fun x => 2 ^ d * ((24 + d) / t) * |K x * euclideanHeatKernel (2 * t) (x - y)| :=
  h.abs.const_mul _

theorem abs_mul_heatKernelTimeDeriv_le {K : Vec d → ℝ} {t τ : ℝ} {y : Vec d} (ht : 0 < t)
    (hτ1 : t / 2 < τ) (hτ2 : τ < 3 * t / 2) (x : Vec d) :
    ‖K x * heatKernelTimeDeriv τ (x - y)‖ ≤
      2 ^ d * ((24 + d) / t) * |K x * euclideanHeatKernel (2 * t) (x - y)| := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (euclideanHeatKernel_pos' (by positivity) _)]
  have := abs_heatKernelTimeDeriv_le ht hτ1 hτ2 (x - y)
  calc |K x| * |heatKernelTimeDeriv τ (x - y)|
      ≤ |K x| * (2 ^ d * ((24 + d) / t) * euclideanHeatKernel (2 * t) (x - y)) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := by ring

/-- The ball `B(t, t/2)` lies in `(t/2, 3t/2)`. -/
theorem mem_Ioo_of_mem_ball_half {t : ℝ} {τ : ℝ} (hτ : τ ∈ Metric.ball t (t / 2)) :
    t / 2 < τ ∧ τ < 3 * t / 2 := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
  constructor <;> linarith [hτ.1, hτ.2]

/-- **Differentiation of the heat average in time**: if `K` has heat averages at `y` at every
time, then `t ↦ (K ∗ Φ(t, ·))(y)` has the derivative `∫ K(x) ∂ₜΦ(t, x - y) dx` at `t > 0`. -/
theorem hasDerivAt_heatKernelConvolution_of_hasHeatAverage {K : Vec d → ℝ} {y : Vec d}
    (hK : ∀ s : ℝ, 0 < s → HasHeatAverage K s y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatKernelConvolution s K y) (heatAverageTimeDeriv K t y) t := by
  have hKm := aestronglyMeasurable_of_hasHeatAverage ht (hK t ht)
  have hball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t (t / 2) := Metric.ball_mem_nhds t (by positivity)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => K x * euclideanHeatKernel s (x - y))
    (F' := fun s x => K x * heatKernelTimeDeriv s (x - y)) (x₀ := t)
    (bound := fun x => 2 ^ d * ((24 + d) / t) * |K x * euclideanHeatKernel (2 * t) (x - y)|)
    (s := Metric.ball t (t / 2)) (Metric.ball_mem_nhds t (by positivity))
    (by
      filter_upwards [hball] with s hs
      exact (hK s (by linarith [(mem_Ioo_of_mem_ball_half hs).1, show 0 < t / 2 by positivity])).1)
    (hK t ht)
    (hKm.mul ((continuous_heatKernelTimeDeriv_space t).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun x s hs => by
      obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_ball_half hs
      exact abs_mul_heatKernelTimeDeriv_le ht h1 h2 x)
    (integrable_heatAverage_bound (hK (2 * t) (by positivity)))
    (ae_of_all _ fun x s hs => by
      obtain ⟨h1, -⟩ := mem_Ioo_of_mem_ball_half hs
      have hs0 : 0 < s := lt_trans (by positivity) h1
      exact (hasDerivAt_euclideanHeatKernel_time' (x - y) hs0).const_mul (K x))
  have hev : (fun s => heatKernelConvolution s K y) =ᶠ[𝓝 t]
      fun s => ∫ x, K x * euclideanHeatKernel s (x - y) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [heatKernelConvolution, hs.ne']
  exact key.2.congr_of_eventuallyEq hev

/-- **The derivative of the heat average is continuous** on `(0, ∞)`. -/
theorem continuousAt_heatAverageTimeDeriv {K : Vec d → ℝ} {y : Vec d}
    (hK : ∀ s : ℝ, 0 < s → HasHeatAverage K s y) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => heatAverageTimeDeriv K s y) t := by
  have hKm := aestronglyMeasurable_of_hasHeatAverage ht (hK t ht)
  have hball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t (t / 2) := Metric.ball_mem_nhds t (by positivity)
  refine continuousAt_of_dominated (μ := volume)
    (bound := fun x => 2 ^ d * ((24 + d) / t) * |K x * euclideanHeatKernel (2 * t) (x - y)|) ?_ ?_
    (integrable_heatAverage_bound (hK (2 * t) (by positivity))) ?_
  · exact Eventually.of_forall fun s => hKm.mul ((continuous_heatKernelTimeDeriv_space s).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  · filter_upwards [hball] with s hs
    obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_ball_half hs
    exact ae_of_all _ fun x => abs_mul_heatKernelTimeDeriv_le ht h1 h2 x
  · exact ae_of_all _ fun x =>
      continuousAt_const.mul (continuousAt_heatKernelTimeDeriv_time (x - y) ht)

theorem continuousAt_heatKernelConvolution_of_hasHeatAverage {K : Vec d → ℝ} {y : Vec d}
    (hK : ∀ s : ℝ, 0 < s → HasHeatAverage K s y) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => heatKernelConvolution s K y) t :=
  (hasDerivAt_heatKernelConvolution_of_hasHeatAverage hK ht).continuousAt

/-! ## The means on the balls `B_{√t}(y)` -/

theorem volume_ball_sqrt_eq (y : Vec d) {t : ℝ} (ht : 0 < t) :
    volume.real (ball y (Real.sqrt t)) = Real.sqrt t ^ d * volume.real (ball y 1) := by
  have h := volume_ball_mul y (Real.sqrt_pos.mpr ht) one_pos
  rw [mul_one] at h
  rw [measureReal_def, measureReal_def, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg t) d)]

/-- **The mean `(K)_{B_{√t}(y)}` is continuous in `t ∈ (0, ∞)`** for a locally integrable `K`. -/
theorem continuousAt_ballMean_sqrt {K : Vec d → ℝ} (hK : LocallyIntegrable K volume) (y : Vec d)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => ⨍ w in ball y (Real.sqrt s), K w) t := by
  have hs : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hI : ContinuousAt (fun s => ∫ w in ball y (Real.sqrt s), K w) t := by
    have hint : IntegrableOn K (ball y (Real.sqrt t + 1)) :=
      (hK.integrableOn_isCompact (isBounded_ball y _).isCompact_closure).mono_set subset_closure
    exact (continuousAt_setIntegral_ball_of_integrableOn hint hst (by linarith)).comp hs
  have hV : ContinuousAt (fun s => volume.real (ball y (Real.sqrt s))) t := by
    have e : (fun s => volume.real (ball y (Real.sqrt s))) =ᶠ[𝓝 t]
        fun s => Real.sqrt s ^ d * volume.real (ball y 1) := by
      filter_upwards [lt_mem_nhds ht] with s hs'
      exact volume_ball_sqrt_eq y hs'
    exact ContinuousAt.congr (by fun_prop) e.symm
  have e : (fun s => ⨍ w in ball y (Real.sqrt s), K w) =
      fun s => (volume.real (ball y (Real.sqrt s)))⁻¹ * ∫ w in ball y (Real.sqrt s), K w := by
    funext s
    rw [setAverage_eq, smul_eq_mul]
  rw [e]
  exact (hV.inv₀ (volume_real_ball_pos y hst).ne').mul hI

end QSH
