import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62OscillationRate
import QuantitativeStochasticHomogenization.Ch06.Sec01.BallOscillationGeneral
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedGradientUnitBallBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxTranslation
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatConvolutionMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient

/-!
# Proposition 6.2, (6.13), small scales: Gaussian kernels and the part `t > 1`

Tools for the small-scale term `Y₂` of (6.13) (AKM 15618-15620), used in
`Ch06/Sec01/Proposition62SmallScale.lean`:
- Cauchy–Schwarz in `[0, ∞]` and elementary bounds on squares of sums;
- the semigroup property of the Gaussian kernels in `[0, ∞]` and the passage between Gaussian
  averages and averages of unit-ball integrals (`lintegral_heat_lintegral_ball_add_le`,
  `le_lintegral_heat_lintegral_ball_add`);
- the majorant `largeTimeMajorant` of the part `t > 1` of the time integral in Lemma 6.1, Step 2:
  Cauchy–Schwarz in time with `dt/t` on `(1, s]` (a factor `log s`), the Gaussian tail on
  `s < t < |y|²`, and the rate `C_f t^{−1−μ/2}` of Proposition 3.21 on `t ≥ max(s, |y|²)`; its
  Gaussian energy at the scale `s` is at most `C (E + (C_f/μ)²)(1 + log s)²`
  (`lintegral_heat_mul_largeTimeMajorant_sq_le`).

Part of the filled gap of (6.13), small scales (route (A) of fill (3), approved lc-coord2
2026-12-12); see `Ch06/Sec01/Proposition62SmallScale.lean`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Inequalities in `[0, ∞]` -/

private theorem ennreal_add_sq_le_four_mul (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : max a b ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_self
    · rw [max_eq_left h]
      exact le_self_add
  calc (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := by gcongr
    _ = 4 * max a b ^ 2 := by ring
    _ ≤ 4 * (a ^ 2 + b ^ 2) := by gcongr

private theorem ennreal_add_three_sq_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 16 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  calc (a + b + c) ^ 2 ≤ 4 * ((a + b) ^ 2 + c ^ 2) := ennreal_add_sq_le_four_mul _ _
    _ ≤ 4 * (4 * (a ^ 2 + b ^ 2) + 4 * c ^ 2) := by
        refine mul_le_mul_right (add_le_add (ennreal_add_sq_le_four_mul _ _) ?_) _
        exact le_mul_of_one_le_left' (by norm_num)
    _ = 16 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring

/-- The square of the right-hand side of the unit-ball bound of Lemma 6.1, Steps 1-2. -/
theorem ennreal_sq_bound_six {a a' b c c' A B C : ℝ≥0∞} (ha : a ^ 2 ≤ A) (ha' : a' ^ 2 ≤ A)
    (hb : b ^ 2 ≤ B) (hc : c ^ 2 ≤ C) (hc' : c' ^ 2 ≤ C) :
    ((2 * a + b + c) + (2 * a' + b + c')) ^ 2 ≤ 64 * (8 * A + 2 * B + 2 * C) := by
  have h1 : ∀ x z : ℝ≥0∞, x ^ 2 ≤ A → z ^ 2 ≤ C → (2 * x + b + z) ^ 2 ≤ 16 * (4 * A + B + C) := by
    intro x z hx hz
    calc (2 * x + b + z) ^ 2 ≤ 16 * ((2 * x) ^ 2 + b ^ 2 + z ^ 2) := ennreal_add_three_sq_le _ _ _
      _ = 16 * (4 * x ^ 2 + b ^ 2 + z ^ 2) := by ring
      _ ≤ 16 * (4 * A + B + C) := by gcongr
  calc ((2 * a + b + c) + (2 * a' + b + c')) ^ 2
      ≤ 4 * ((2 * a + b + c) ^ 2 + (2 * a' + b + c') ^ 2) := ennreal_add_sq_le_four_mul _ _
    _ ≤ 4 * (16 * (4 * A + B + C) + 16 * (4 * A + B + C)) :=
        mul_le_mul_right (add_le_add (h1 a c ha hc) (h1 a' c' ha' hc')) _
    _ = 64 * (8 * A + 2 * B + 2 * C) := by ring

theorem ennreal_rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- Cauchy–Schwarz in `[0, ∞]`. -/
theorem lintegral_mul_sq_le_lintegral_sq_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, ennreal_rpow_half_sq, ennreal_rpow_half_sq]

/-- Cauchy–Schwarz with a weight in `[0, ∞]`: `(∫ w m)² ≤ (∫ w)(∫ w m²)`. -/
theorem lintegral_mul_sq_le_weight {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w m : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hm : AEMeasurable m μ) :
    (∫⁻ x, w x * m x ∂μ) ^ 2 ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, w x * m x ^ 2 ∂μ := by
  have hf : AEMeasurable (fun x => w x ^ (1 / 2 : ℝ)) μ := hw.pow_const _
  have h := lintegral_mul_sq_le_lintegral_sq_mul μ hf (hf.mul hm)
  have e1 : ∀ x, w x ^ (1 / 2 : ℝ) * (w x ^ (1 / 2 : ℝ) * m x) = w x * m x := fun x => by
    rw [← mul_assoc, ← pow_two, ennreal_rpow_half_sq]
  have e2 : ∀ x, (w x ^ (1 / 2 : ℝ) * m x) ^ 2 = w x * m x ^ 2 := fun x => by
    rw [mul_pow, ennreal_rpow_half_sq]
  simp only [Pi.mul_apply, e1, e2, ennreal_rpow_half_sq] at h
  exact h

/-! ## Gaussian kernels -/

theorem measurable_ofReal_euclideanHeatKernel (t : ℝ) :
    Measurable (fun v : Vec d => ENNReal.ofReal (euclideanHeatKernel t v)) :=
  ENNReal.measurable_ofReal.comp (continuous_euclideanHeatKernel t).measurable

theorem measurable_euclideanSq_vec : Measurable (fun v : Vec d => euclideanSq v) := by
  unfold euclideanSq dot
  fun_prop

/-- The semigroup property in `[0, ∞]`, centred at the origin. -/
theorem lintegral_ofReal_heat_mul_heat {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (w : Vec d) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t y) *
        ENNReal.ofReal (euclideanHeatKernel s (w - y)) =
      ENNReal.ofReal (euclideanHeatKernel (t + s) w) := by
  have h1 := integral_euclideanHeatKernel_mul ht hs 0 w
  have h2 := integrable_euclideanHeatKernel_mul ht hs 0 w
  have e : ∀ y : Vec d, euclideanHeatKernel t (0 - y) * euclideanHeatKernel s (y - w) =
      euclideanHeatKernel t y * euclideanHeatKernel s (w - y) := by
    intro y
    rw [zero_sub, euclideanHeatKernel_neg, ← neg_sub w y, euclideanHeatKernel_neg]
  simp_rw [e] at h1 h2
  rw [zero_sub, euclideanHeatKernel_neg] at h1
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y =>
    mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (euclideanHeatKernel_nonneg hs.le _))]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ht.le _)).symm

/-- The semigroup property against a function, by Tonelli. -/
theorem lintegral_heat_mul_lintegral_heat {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t y) *
        ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel s (w - y)) * F w =
      ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t + s) w) * F w := by
  have hc := measurable_ofReal_euclideanHeatKernel (d := d)
  calc _ = ∫⁻ y, ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel t y) *
          (ENNReal.ofReal (euclideanHeatKernel s (w - y)) * F w) :=
        lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ w, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t y) *
          (ENNReal.ofReal (euclideanHeatKernel s (w - y)) * F w) :=
        lintegral_lintegral_swap (((hc t).comp measurable_fst).mul
          (((hc s).comp (measurable_snd.sub measurable_fst)).mul
            (hF.comp measurable_snd))).aemeasurable
    _ = _ := by
        refine lintegral_congr fun w => ?_
        simp_rw [← mul_assoc]
        rw [lintegral_mul_const _ ?_, lintegral_ofReal_heat_mul_heat ht hs w]
        exact (hc t).mul ((hc s).comp (measurable_const.sub measurable_id))

/-- `Φ(t, z + a) ≤ 2^{d/2} e Φ(2t, z)` for `|a|² ≤ 4t`. -/
theorem euclideanHeatKernel_add_le_exp_one {t : ℝ} (ht : 0 < t) (z a : Vec d)
    (ha : euclideanSq a ≤ 4 * t) :
    euclideanHeatKernel t (z + a) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp 1 * euclideanHeatKernel (2 * t) z := by
  refine (euclideanHeatKernel_add_le ht z a).trans ?_
  have he : Real.exp (euclideanSq a / (4 * t)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr ha)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (euclideanHeatKernel_nonneg (by positivity) z)

/-- Averaging over unit balls: `∫ Φ(t, z) ∫_{B_r} F(x + z) = ∫_{B_r} ∫ Φ(t, y − x) F(y)`. -/
theorem lintegral_heat_lintegral_ball_add_eq {t r : ℝ} {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel t z) * ∫⁻ x in ball (0 : Vec d) r, F (x + z) =
      ∫⁻ x in ball (0 : Vec d) r, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) * F y := by
  have hc := measurable_ofReal_euclideanHeatKernel (d := d) t
  calc _ = ∫⁻ z, ∫⁻ x in ball (0 : Vec d) r, ENNReal.ofReal (euclideanHeatKernel t z) * F (x + z) :=
        lintegral_congr fun z => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ x in ball (0 : Vec d) r, ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel t z) * F (x + z) :=
        lintegral_lintegral_swap ((hc.comp measurable_fst).mul
          (hF.comp (measurable_snd.add measurable_fst))).aemeasurable
    _ = _ := by
        refine lintegral_congr fun x => ?_
        have h := lintegral_add_left_eq_self (μ := (volume : Measure (Vec d)))
          (fun y => ENNReal.ofReal (euclideanHeatKernel t (y - x)) * F y) x
        simp only [add_sub_cancel_left] at h
        exact h

/-- Moving the ball average up one heat scale: for `s ≥ 1`, `r ≤ 2`. -/
theorem lintegral_heat_lintegral_ball_add_le {s r : ℝ} (hs : 1 ≤ s) (hr : r ≤ 2)
    {F : Vec d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
        ∫⁻ x in ball (0 : Vec d) r, F (x + z) ≤
      volume (ball (0 : Vec d) r) * (ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 1) *
        ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (4 * s) y) * F y) := by
  rw [lintegral_heat_lintegral_ball_add_eq hF, mul_comm (volume (ball (0 : Vec d) r)),
    ← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_ball 0 r) fun x hx => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hx' : euclideanNorm (x - 0) < r := hx
  rw [sub_zero] at hx'
  have hn := euclideanNorm_nonneg x
  have hsq : euclideanSq (-x) ≤ 4 * (2 * s) := by
    have e : euclideanSq (-x) = euclideanSq x := by
      unfold euclideanSq dot
      simp
    rw [e, ← euclideanNorm_sq_eq]
    nlinarith
  have h := euclideanHeatKernel_add_le_exp_one (by positivity : (0 : ℝ) < 2 * s) y (-x) hsq
  rw [← sub_eq_add_neg, show 2 * (2 * s) = 4 * s by ring] at h
  exact h

/-- The ball average from below: for `s ≥ 1`. -/
theorem le_lintegral_heat_lintegral_ball_add {s : ℝ} (hs : 1 ≤ s) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) :
    volume (ball (0 : Vec d) 1) * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * F y ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 1) *
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
          ∫⁻ x in ball (0 : Vec d) 1, F (x + z) := by
  rw [lintegral_heat_lintegral_ball_add_eq hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_comm (volume (ball (0 : Vec d) 1)), ← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_ball 0 1) fun x hx => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hx' : euclideanNorm (x - 0) < 1 := hx
  rw [sub_zero] at hx'
  have hn := euclideanNorm_nonneg x
  have hsq : euclideanSq x ≤ 4 * s := by
    rw [← euclideanNorm_sq_eq]
    nlinarith
  have h := euclideanHeatKernel_add_le_exp_one (by linarith : (0 : ℝ) < s) (y - x) x hsq
  rwa [sub_add_cancel] at h

/-! ## The part `t > 1` of the time integral -/

/-- `m_t(y) = ∫ Φ(2t, w − y) |g(w)| dw`. -/
def heatNormAverage (g : Vec d → Vec d) (t : ℝ) (y : Vec d) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * t) (w - y)) * ENNReal.ofReal (euclideanNorm (g w))

theorem measurable_heatNormAverage {g : Vec d → Vec d} (hg : Measurable g) :
    Measurable (fun p : ℝ × Vec d => heatNormAverage g p.1 p.2) := by
  have h : Measurable (fun q : (ℝ × Vec d) × Vec d =>
      ENNReal.ofReal (euclideanHeatKernel (2 * q.1.1) (q.2 - q.1.2)) *
        ENNReal.ofReal (euclideanNorm (g q.2))) :=
    (ENNReal.measurable_ofReal.comp (measurable_euclideanHeatKernel_joint.comp
      ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.sub (measurable_snd.comp measurable_fst))))).mul
      (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp (hg.comp measurable_snd)))
  exact h.lintegral_prod_right'

/-- Jensen: `m_t(y)² ≤ ∫ Φ(2t, w − y) |g(w)|²`. -/
theorem heatNormAverage_sq_le {g : Vec d → Vec d} (hg : Measurable g) {t : ℝ} (ht : 0 < t)
    (y : Vec d) :
    heatNormAverage g t y ^ 2 ≤ ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * t) (w - y)) *
      ENNReal.ofReal (euclideanSq (g w)) := by
  have h := lintegral_mul_sq_le_weight (volume : Measure (Vec d))
    (w := fun w => ENNReal.ofReal (euclideanHeatKernel (2 * t) (w - y)))
    (m := fun w => ENNReal.ofReal (euclideanNorm (g w)))
    ((measurable_ofReal_euclideanHeatKernel (2 * t)).comp
      (measurable_id.sub_const y)).aemeasurable
    (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp hg)).aemeasurable
  beta_reduce at h
  rw [lintegral_euclideanHeatKernel_sub (by positivity) y, one_mul] at h
  refine h.trans (le_of_eq (lintegral_congr fun w => ?_))
  rw [← ENNReal.ofReal_pow (euclideanNorm_nonneg _), euclideanNorm_sq_eq]

/-- The Gaussian energy of `m_t` at every scale `r ≥ s`, from the Gaussian energy of `g`. -/
theorem lintegral_heat_mul_heatNormAverage_sq_le {g : Vec d → Vec d} (hg : Measurable g)
    {E s r t : ℝ} (hs : 0 < s)
    (hE : ∀ r', s ≤ r' → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r' y) *
      ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal E)
    (hr : s ≤ r) (ht : 0 < t) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) * heatNormAverage g t y ^ 2 ≤
      ENNReal.ofReal E := by
  have hF : Measurable (fun w => ENNReal.ofReal (euclideanSq (g w))) :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanSq_vec.comp hg)
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
        ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * t) (w - y)) *
          ENNReal.ofReal (euclideanSq (g w)) :=
        lintegral_mono fun y => mul_le_mul_right (heatNormAverage_sq_le hg ht y) _
    _ = ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (r + 2 * t) w) *
          ENNReal.ofReal (euclideanSq (g w)) :=
        lintegral_heat_mul_lintegral_heat (by linarith) (by linarith) hF
    _ ≤ _ := hE _ (by linarith)

/-- The heat Hessian through the Gaussian envelope `|∂∂Φ(t)| ≤ 2^{d/2}(2/t) Φ(2t)`. -/
theorem enorm_heatHessianConv_le {t : ℝ} (ht : 0 < t) (i k : Fin d) {f : Vec d → ℝ}
    {g : Vec d → Vec d} (hfg : ∀ w, |f w| ≤ euclideanNorm (g w)) (y : Vec d) :
    ‖heatHessianConv t i k f y‖ₑ ≤
      ENNReal.ofReal (2 * 2 ^ ((d : ℝ) / 2)) * (ENNReal.ofReal t⁻¹ * heatNormAverage g t y) := by
  unfold heatHessianConv heatNormAverage
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  have h0 : 0 ≤ euclideanHeatKernel (2 * t) (w - y) :=
    euclideanHeatKernel_nonneg (by positivity) _
  have h1 := abs_heatHessian_le ht i k (y - w)
  have h2 : euclideanHeatKernel (2 * t) (y - w) = euclideanHeatKernel (2 * t) (w - y) := by
    rw [← euclideanHeatKernel_neg, neg_sub]
  rw [h2] at h1
  have hn := euclideanNorm_nonneg (g w)
  calc ‖coordinateDerivative k (coordinateDerivative i (euclideanHeatKernel t)) (y - w) * f w‖ₑ
      = ENNReal.ofReal (|coordinateDerivative k (coordinateDerivative i
          (euclideanHeatKernel t)) (y - w)| * |f w|) := by
        rw [Real.enorm_eq_ofReal_abs, abs_mul]
    _ ≤ ENNReal.ofReal (2 * 2 ^ ((d : ℝ) / 2) *
          (t⁻¹ * (euclideanHeatKernel (2 * t) (w - y) * euclideanNorm (g w)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ 2 ^ ((d : ℝ) / 2) * (2 / t) * euclideanHeatKernel (2 * t) (w - y) *
              euclideanNorm (g w) :=
              mul_le_mul h1 (hfg w) (abs_nonneg _) (mul_nonneg (by positivity) h0)
          _ = _ := by ring
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ENNReal.ofReal_mul h0]

theorem measurableSet_largeTime :
    MeasurableSet {p : ℝ × Vec d | p.1 < euclideanSq p.2} :=
  measurableSet_lt measurable_fst (measurable_euclideanSq_vec.comp measurable_snd)

/-- The majorant of `∫_1^∞ |∂∂Φ(t) ∗ g_j|(y) dt` at the splitting time `s`: Cauchy–Schwarz in
time on `(1, s]`, the Gaussian envelope on `s < t < |y|²`, and the rate `C_f t^{-1-μ/2}` of
Proposition 3.21 on `t ≥ max(s, |y|²)`. -/
def largeTimeMajorant (g : Vec d → Vec d) (Cf μ s : ℝ) (y : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * 2 ^ ((d : ℝ) / 2)) *
      ((∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y) +
        ∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ * {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
          (fun p => heatNormAverage g p.1 p.2) (t, y)) +
    ENNReal.ofReal (2 * Cf / μ)

theorem measurable_largeTimeMajorant {g : Vec d → Vec d} (hg : Measurable g) (Cf μ s : ℝ) :
    Measurable (largeTimeMajorant g Cf μ s) := by
  have hA := measurable_heatNormAverage hg
  have hinv : Measurable (fun p : ℝ × Vec d => ENNReal.ofReal p.1⁻¹) :=
    ENNReal.measurable_ofReal.comp measurable_fst.inv
  have h1 : Measurable (fun y : Vec d =>
      ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y) :=
    (hinv.mul hA).lintegral_prod_left'
  have h2 : Measurable (fun y : Vec d => ∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ *
      {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
        (fun p => heatNormAverage g p.1 p.2) (t, y)) :=
    (hinv.mul (hA.indicator measurableSet_largeTime)).lintegral_prod_left'
  exact (measurable_const.mul (h1.add h2)).add measurable_const

/-- `∫_s^∞ C_f t^{−1−μ/2} dt ≤ 2C_f/μ` for `s ≥ 1`. -/
theorem lintegral_Ioi_ofReal_rpow_le {Cf μ s : ℝ} (hCf : 0 ≤ Cf) (hμ : 0 < μ) (hs : 1 ≤ s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (Cf * t ^ (-(1 + μ / 2))) ≤ ENNReal.ofReal (2 * Cf / μ) := by
  have hs0 : 0 < s := by linarith
  have hint : IntegrableOn (fun t : ℝ => Cf * t ^ (-(1 + μ / 2))) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hs0).const_mul Cf
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hCf (Real.rpow_nonneg (hs0.trans ht).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : s ^ (-(1 + μ / 2) + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
  have e : -s ^ (-(1 + μ / 2) + 1) / (-(1 + μ / 2) + 1) = 2 / μ * s ^ (-(1 + μ / 2) + 1) := by
    rw [show -(1 + μ / 2) + 1 = -(μ / 2) by ring, neg_div_neg_eq, div_eq_mul_inv, inv_div]
    ring
  rw [e]
  calc Cf * (2 / μ * s ^ (-(1 + μ / 2) + 1)) ≤ Cf * (2 / μ * 1) := by gcongr
    _ = 2 * Cf / μ := by ring

/-- **The pointwise bound of the part `t > 1`** by the majorant at the splitting time `s`. -/
theorem lintegral_enorm_heatHessianConv_le_largeTimeMajorant {g : Vec d → Vec d}
    {f : Vec d → ℝ} (hfg : ∀ w, |f w| ≤ euclideanNorm (g w)) {Cf μ s : ℝ} (hμ : 0 < μ)
    (hCf : 0 ≤ Cf) (hs : 1 ≤ s) (i k : Fin d) (y : Vec d)
    (hF : ∀ t, s ≤ t → euclideanSq y ≤ t → |heatHessianConv t i k f y| ≤ Cf * t ^ (-(1 + μ / 2))) :
    ∫⁻ t in Ioi 1, ‖heatHessianConv t i k f y‖ₑ ≤ largeTimeMajorant g Cf μ s y := by
  set c := ENNReal.ofReal (2 * 2 ^ ((d : ℝ) / 2)) with hc
  rw [← Ioc_union_Ioi_eq_Ioi hs, lintegral_union measurableSet_Ioi
    (Set.disjoint_left.mpr fun t h1 h2 => (not_lt.mpr h1.2) h2)]
  have h1 : ∫⁻ t in Ioc 1 s, ‖heatHessianConv t i k f y‖ₑ ≤
      c * ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun t ht =>
      enorm_heatHessianConv_le (by linarith [ht.1]) i k hfg y
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (Cf * t ^ (-(1 + μ / 2)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have h2 : ∫⁻ t in Ioi s, ‖heatHessianConv t i k f y‖ₑ ≤
      c * (∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ * {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
          (fun p => heatNormAverage g p.1 p.2) (t, y)) + ENNReal.ofReal (2 * Cf / μ) := by
    calc ∫⁻ t in Ioi s, ‖heatHessianConv t i k f y‖ₑ
        ≤ ∫⁻ t in Ioi s, (c * (ENNReal.ofReal t⁻¹ *
            {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
              (fun p => heatNormAverage g p.1 p.2) (t, y)) +
            ENNReal.ofReal (Cf * t ^ (-(1 + μ / 2)))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have hst : s < t := ht
          by_cases hty : t < euclideanSq y
          · rw [Set.indicator_of_mem (show (t, y) ∈ {p : ℝ × Vec d | p.1 < euclideanSq p.2}
              from hty)]
            exact (enorm_heatHessianConv_le (by linarith) i k hfg y).trans le_self_add
          · rw [Real.enorm_eq_ofReal_abs]
            exact (ENNReal.ofReal_le_ofReal (hF t hst.le (not_lt.mp hty))).trans le_add_self
      _ = c * (∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ * {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
            (fun p => heatNormAverage g p.1 p.2) (t, y)) +
          ∫⁻ t in Ioi s, ENNReal.ofReal (Cf * t ^ (-(1 + μ / 2))) := by
          rw [lintegral_add_right _ hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add le_rfl (lintegral_Ioi_ofReal_rpow_le hCf hμ hs)
  calc _ ≤ c * (∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y) +
        (c * (∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ * {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
          (fun p => heatNormAverage g p.1 p.2) (t, y)) + ENNReal.ofReal (2 * Cf / μ)) :=
        add_le_add h1 h2
    _ = _ := by
        unfold largeTimeMajorant
        rw [← hc, mul_add, add_assoc]

/-- `∫_1^s dt/t = log s`. -/
theorem lintegral_Ioc_ofReal_inv {s : ℝ} (hs : 1 ≤ s) :
    ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log s) := by
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 s) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono fun t ht =>
      ne_of_gt (by linarith [ht.1] : (0 : ℝ) < t))).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact inv_nonneg.mpr (by linarith [ht.1])),
    ← intervalIntegral.integral_of_le hs, integral_inv_of_pos one_pos (by linarith), div_one]

/-- `∫_s^∞ dt/t² = 1/s`. -/
theorem lintegral_Ioi_ofReal_inv_sq {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ ^ 2 = ENNReal.ofReal s⁻¹ := by
  have e : ∀ t ∈ Ioi s, ENNReal.ofReal t⁻¹ ^ 2 = ENNReal.ofReal (t ^ (-2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := hs.trans ht
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr ht0.le), Real.rpow_neg ht0.le, Real.rpow_two,
      inv_pow]
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hs) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hs.trans ht).le _),
    integral_Ioi_rpow_of_lt (by norm_num) hs]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- The Gaussian tail: `Φ(s, y) ≤ 2^{d/2}·128 s² t^{−2} Φ(2s, y)` for `0 < s ≤ t < |y|²`. -/
theorem euclideanHeatKernel_le_tail {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {y : Vec d}
    (hty : t < euclideanSq y) :
    euclideanHeatKernel s y ≤
      2 ^ ((d : ℝ) / 2) * 128 * s ^ 2 * t⁻¹ ^ 2 * euclideanHeatKernel (2 * s) y := by
  have ht : 0 < t := by linarith
  set u := euclideanSq y / (8 * s) with hu
  have hu1 : t / (8 * s) ≤ u := div_le_div_of_nonneg_right hty.le (by positivity)
  have hu0 : 0 < t / (8 * s) := by positivity
  have he : u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u (by linarith) 2
    simpa using h
  have h1 : (t / (8 * s)) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hu0.le hu1 2
  have h2 : (t / (8 * s)) ^ 2 / 2 ≤ Real.exp u :=
    (div_le_div_of_nonneg_right h1 (by norm_num)).trans he
  have key : 128 * s ^ 2 * t⁻¹ ^ 2 = ((t / (8 * s)) ^ 2 / 2)⁻¹ := by
    field_simp
    ring
  have hexp : Real.exp (-euclideanSq y / (8 * s)) ≤ 128 * s ^ 2 * t⁻¹ ^ 2 := by
    rw [neg_div, Real.exp_neg, key]
    exact inv_anti₀ (by positivity) h2
  rw [euclideanHeatKernel_eq_two_mul hs y]
  have h0 := euclideanHeatKernel_nonneg (by positivity : (0 : ℝ) ≤ 2 * s) y
  calc 2 ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq y / (8 * s)) * euclideanHeatKernel (2 * s) y
      ≤ 2 ^ ((d : ℝ) / 2) * (128 * s ^ 2 * t⁻¹ ^ 2) * euclideanHeatKernel (2 * s) y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) h0
    _ = _ := by ring

/-- The constant of `lintegral_heat_mul_largeTimeMajorant_sq_le`. -/
def largeTimeConst (d : ℕ) : ℝ≥0∞ :=
  16 * (ENNReal.ofReal (2 * 2 ^ ((d : ℝ) / 2)) ^ 2 *
    (1 + ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * 128)) + 4)

theorem largeTimeConst_ne_top (d : ℕ) : largeTimeConst d ≠ ⊤ := by
  unfold largeTimeConst
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.ofReal_ne_top⟩), by simp⟩)

/-- **The part `(1, s]` of the majorant** (Cauchy–Schwarz with `dt/t`):
`∫ Φ(s, y) (∫_1^s t⁻¹ M_t(y) dt)² ≤ (log s)² E`. -/
theorem lintegral_heat_mul_sq_largeTimeMajorant_Ioc_le {g : Vec d → Vec d} (hg : Measurable g)
    {s E : ℝ} (hs : 1 ≤ s)
    (hE : ∀ r, s ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal E) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
        (∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y) ^ 2 ≤
      ENNReal.ofReal (Real.log s) ^ 2 * ENNReal.ofReal E := by
  have hs0 : 0 < s := by linarith
  have hA := measurable_heatNormAverage hg
  have hΦ := measurable_ofReal_euclideanHeatKernel (d := d) s
  have hinvt : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
    ENNReal.measurable_ofReal.comp measurable_inv
  set I₁ : Vec d → ℝ≥0∞ := fun y => ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y
    with hI₁
  have hpt : ∀ y, I₁ y ^ 2 ≤ ENNReal.ofReal (Real.log s) *
      ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y ^ 2 := by
    intro y
    have h := lintegral_mul_sq_le_weight (volume.restrict (Ioc (1 : ℝ) s))
      (w := fun t => ENNReal.ofReal t⁻¹) (m := fun t => heatNormAverage g t y)
      hinvt.aemeasurable (hA.comp (measurable_id.prodMk measurable_const)).aemeasurable
    beta_reduce at h
    rwa [lintegral_Ioc_ofReal_inv hs] at h
  calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * I₁ y ^ 2
      ≤ ∫⁻ y, ENNReal.ofReal (Real.log s) * (ENNReal.ofReal (euclideanHeatKernel s y) *
          ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y ^ 2) :=
        lintegral_mono fun y => by
          rw [mul_left_comm]
          exact mul_le_mul_right (hpt y) _
    _ = ENNReal.ofReal (Real.log s) * ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * heatNormAverage g t y ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
              ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y ^ 2
            = ∫⁻ y, ∫⁻ t in Ioc 1 s, ENNReal.ofReal (euclideanHeatKernel s y) *
                (ENNReal.ofReal t⁻¹ * heatNormAverage g t y ^ 2) :=
              lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ = ∫⁻ t in Ioc 1 s, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
                (ENNReal.ofReal t⁻¹ * heatNormAverage g t y ^ 2) :=
              lintegral_lintegral_swap (by
                have hm : Measurable (fun p : Vec d × ℝ => ENNReal.ofReal
                    (euclideanHeatKernel s p.1) * (ENNReal.ofReal p.2⁻¹ *
                      heatNormAverage g p.2 p.1 ^ 2)) :=
                  (hΦ.comp measurable_fst).mul ((hinvt.comp measurable_snd).mul
                    ((hA.comp (measurable_snd.prodMk measurable_fst)).pow_const 2))
                exact hm.aemeasurable)
          _ = _ := lintegral_congr fun t => by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun y => by ring
    _ ≤ ENNReal.ofReal (Real.log s) * ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * ENNReal.ofReal E :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht => mul_le_mul_right
          (lintegral_heat_mul_heatNormAverage_sq_le hg hs0 hE le_rfl
            (by linarith [ht.1])) _) _
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_ofReal_inv hs]
        ring

/-- **The part `t > s` of the majorant below `|y|²`** (the Gaussian tail):
`∫ Φ(s, y) (∫_s^∞ t⁻¹ 1_{t < |y|²} M_t(y) dt)² ≤ 2^{d/2}·128 E`. -/
theorem lintegral_heat_mul_sq_largeTimeMajorant_tail_le {g : Vec d → Vec d} (hg : Measurable g)
    {s E : ℝ} (hs : 1 ≤ s)
    (hE : ∀ r, s ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal E) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
        (∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ * {p : ℝ × Vec d | p.1 < euclideanSq p.2}.indicator
          (fun p => heatNormAverage g p.1 p.2) (t, y)) ^ 2 ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * 128) * ENNReal.ofReal E := by
  have hs0 : 0 < s := by linarith
  have hA := measurable_heatNormAverage hg
  have hΦ := measurable_ofReal_euclideanHeatKernel (d := d) s
  have hinvt : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
    ENNReal.measurable_ofReal.comp measurable_inv
  set cT : ℝ := 2 ^ ((d : ℝ) / 2) * 128 with hcT
  set S : Set (ℝ × Vec d) := {p : ℝ × Vec d | p.1 < euclideanSq p.2} with hS
  have hind : Measurable (S.indicator (fun p : ℝ × Vec d => heatNormAverage g p.1 p.2)) :=
    hA.indicator measurableSet_largeTime
  set I₂ : Vec d → ℝ≥0∞ := fun y => ∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ *
    S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) with hI₂
  have hpt : ∀ y, I₂ y ^ 2 ≤ ENNReal.ofReal s⁻¹ *
      ∫⁻ t in Ioi s, S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) ^ 2 := by
    intro y
    have h := lintegral_mul_sq_le_lintegral_sq_mul (volume.restrict (Ioi s))
      (f := fun t => ENNReal.ofReal t⁻¹)
      (g := fun t => S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y))
      hinvt.aemeasurable (hind.comp (measurable_id.prodMk measurable_const)).aemeasurable
    beta_reduce at h
    rwa [lintegral_Ioi_ofReal_inv_sq hs0] at h
  have htail : ∀ t, s ≤ t → ∀ y, ENNReal.ofReal (euclideanHeatKernel s y) *
      S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) ^ 2 ≤
      ENNReal.ofReal (cT * s ^ 2) * ENNReal.ofReal t⁻¹ ^ 2 *
        (ENNReal.ofReal (euclideanHeatKernel (2 * s) y) * heatNormAverage g t y ^ 2) := by
    intro t hst y
    by_cases hty : t < euclideanSq y
    · rw [Set.indicator_of_mem (show (t, y) ∈ S from hty)]
      have h := euclideanHeatKernel_le_tail hs0 hst hty
      have ht0 : 0 < t := by linarith
      calc ENNReal.ofReal (euclideanHeatKernel s y) * heatNormAverage g t y ^ 2
          ≤ ENNReal.ofReal (cT * s ^ 2 * t⁻¹ ^ 2 * euclideanHeatKernel (2 * s) y) *
              heatNormAverage g t y ^ 2 :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (by rw [hcT]; exact h)) _
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (inv_nonneg.mpr ht0.le)]
            ring
    · rw [Set.indicator_of_notMem (show (t, y) ∉ S from hty)]
      simp
  calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * I₂ y ^ 2
      ≤ ∫⁻ y, ENNReal.ofReal s⁻¹ * (ENNReal.ofReal (euclideanHeatKernel s y) *
          ∫⁻ t in Ioi s, S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) ^ 2) :=
        lintegral_mono fun y => by
          rw [mul_left_comm]
          exact mul_le_mul_right (hpt y) _
    _ = ENNReal.ofReal s⁻¹ * ∫⁻ t in Ioi s, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
          S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
              ∫⁻ t in Ioi s, S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) ^ 2
            = ∫⁻ y, ∫⁻ t in Ioi s, ENNReal.ofReal (euclideanHeatKernel s y) *
                S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) ^ 2 :=
              lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ = _ := lintegral_lintegral_swap (by
                have hm : Measurable (fun p : Vec d × ℝ => ENNReal.ofReal
                    (euclideanHeatKernel s p.1) *
                      S.indicator (fun q => heatNormAverage g q.1 q.2) (p.2, p.1) ^ 2) :=
                  (hΦ.comp measurable_fst).mul
                    ((hind.comp (measurable_snd.prodMk measurable_fst)).pow_const 2)
                exact hm.aemeasurable)
    _ ≤ ENNReal.ofReal s⁻¹ * ∫⁻ t in Ioi s, ENNReal.ofReal (cT * s ^ 2) *
          ENNReal.ofReal t⁻¹ ^ 2 * ENNReal.ofReal E := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) _
        have hst : s < t := ht
        calc _ ≤ ∫⁻ y, ENNReal.ofReal (cT * s ^ 2) * ENNReal.ofReal t⁻¹ ^ 2 *
              (ENNReal.ofReal (euclideanHeatKernel (2 * s) y) * heatNormAverage g t y ^ 2) :=
              lintegral_mono fun y => htail t hst.le y
          _ = ENNReal.ofReal (cT * s ^ 2) * ENNReal.ofReal t⁻¹ ^ 2 *
              ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * s) y) * heatNormAverage g t y ^ 2 :=
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
          _ ≤ _ := mul_le_mul_right (lintegral_heat_mul_heatNormAverage_sq_le hg hs0 hE
              (by linarith) (by linarith)) _
    _ = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal (cT * s ^ 2) * ENNReal.ofReal s⁻¹ *
          ENNReal.ofReal E) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_ofReal_inv_sq hs0]
    _ = ENNReal.ofReal cT * ENNReal.ofReal E := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          show s⁻¹ * (cT * s ^ 2) * s⁻¹ = cT * (s * s⁻¹) * (s * s⁻¹) by ring,
          mul_inv_cancel₀ hs0.ne']
        ring_nf

/-- **The Gaussian energy of the part `t > 1`** at the splitting time `s ≥ 1`:
`∫ Φ(s, y) L_s(y)² ≤ C (E + (C_f/μ)²)(1 + log s)²`, where `E` bounds `∫ Φ(r)|g|²` for `r ≥ s`. -/
theorem lintegral_heat_mul_largeTimeMajorant_sq_le {g : Vec d → Vec d} (hg : Measurable g)
    {Cf μ s E : ℝ} (hs : 1 ≤ s)
    (hE : ∀ r, s ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal E) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * largeTimeMajorant g Cf μ s y ^ 2 ≤
      largeTimeConst d * ((ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
        (1 + ENNReal.ofReal (Real.log s)) ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hT1 := lintegral_heat_mul_sq_largeTimeMajorant_Ioc_le hg hs hE
  have hT2 := lintegral_heat_mul_sq_largeTimeMajorant_tail_le hg hs hE
  set cH : ℝ := 2 * 2 ^ ((d : ℝ) / 2) with hcH
  set cT : ℝ := 2 ^ ((d : ℝ) / 2) * 128 with hcT
  set S : Set (ℝ × Vec d) := {p : ℝ × Vec d | p.1 < euclideanSq p.2} with hS
  set I₁ : Vec d → ℝ≥0∞ := fun y => ∫⁻ t in Ioc 1 s, ENNReal.ofReal t⁻¹ * heatNormAverage g t y
    with hI₁
  set I₂ : Vec d → ℝ≥0∞ := fun y => ∫⁻ t in Ioi s, ENNReal.ofReal t⁻¹ *
    S.indicator (fun p => heatNormAverage g p.1 p.2) (t, y) with hI₂
  set Z := (ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
    (1 + ENNReal.ofReal (Real.log s)) ^ 2 with hZ
  have hA := measurable_heatNormAverage hg
  have hinv : Measurable (fun p : ℝ × Vec d => ENNReal.ofReal p.1⁻¹) :=
    ENNReal.measurable_ofReal.comp measurable_fst.inv
  have hind : Measurable (S.indicator (fun p : ℝ × Vec d => heatNormAverage g p.1 p.2)) :=
    hA.indicator measurableSet_largeTime
  have hmI₁ : Measurable I₁ := (hinv.mul hA).lintegral_prod_left'
  have hmI₂ : Measurable I₂ := (hinv.mul hind).lintegral_prod_left'
  have hΦ := measurable_ofReal_euclideanHeatKernel (d := d) s
  -- the assembly
  have hlmaj : ∀ y, largeTimeMajorant g Cf μ s y =
      ENNReal.ofReal cH * I₁ y + ENNReal.ofReal cH * I₂ y + ENNReal.ofReal (2 * Cf / μ) := by
    intro y
    unfold largeTimeMajorant
    rw [mul_add]
  have hZ1 : ENNReal.ofReal (Real.log s) ^ 2 * ENNReal.ofReal E ≤ Z := by
    rw [mul_comm, hZ]
    exact mul_le_mul' le_self_add (pow_le_pow_left' le_add_self 2)
  have hZ2 : ENNReal.ofReal E ≤ Z := by
    calc ENNReal.ofReal E = ENNReal.ofReal E * 1 := (mul_one _).symm
      _ ≤ Z := mul_le_mul' le_self_add (one_le_pow_of_one_le' le_self_add 2)
  have hZ3 : ENNReal.ofReal (Cf / μ) ^ 2 ≤ Z := by
    calc ENNReal.ofReal (Cf / μ) ^ 2 = ENNReal.ofReal (Cf / μ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ Z := mul_le_mul' le_add_self (one_le_pow_of_one_le' le_self_add 2)
  have h4 : ENNReal.ofReal (2 * Cf / μ) ^ 2 = 4 * ENNReal.ofReal (Cf / μ) ^ 2 := by
    rw [show 2 * Cf / μ = 2 * (Cf / μ) by ring, ENNReal.ofReal_mul (by norm_num), mul_pow,
      ENNReal.ofReal_ofNat]
    norm_num
  calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * largeTimeMajorant g Cf μ s y ^ 2
      ≤ ∫⁻ y, (16 * ENNReal.ofReal cH ^ 2) *
            (ENNReal.ofReal (euclideanHeatKernel s y) * I₁ y ^ 2) +
          ((16 * ENNReal.ofReal cH ^ 2) * (ENNReal.ofReal (euclideanHeatKernel s y) * I₂ y ^ 2) +
          (16 * ENNReal.ofReal (2 * Cf / μ) ^ 2) * ENNReal.ofReal (euclideanHeatKernel s y)) :=
        lintegral_mono fun y => by
          rw [hlmaj y]
          calc ENNReal.ofReal (euclideanHeatKernel s y) * (ENNReal.ofReal cH * I₁ y +
                ENNReal.ofReal cH * I₂ y + ENNReal.ofReal (2 * Cf / μ)) ^ 2
              ≤ ENNReal.ofReal (euclideanHeatKernel s y) * (16 * ((ENNReal.ofReal cH * I₁ y) ^ 2 +
                (ENNReal.ofReal cH * I₂ y) ^ 2 + ENNReal.ofReal (2 * Cf / μ) ^ 2)) :=
                mul_le_mul_right (ennreal_add_three_sq_le _ _ _) _
            _ = _ := by ring
    _ = (16 * ENNReal.ofReal cH ^ 2) * (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * I₁ y ^ 2) +
          ((16 * ENNReal.ofReal cH ^ 2) *
            (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * I₂ y ^ 2) +
          (16 * ENNReal.ofReal (2 * Cf / μ) ^ 2) *
            ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y)) := by
        have m1 : Measurable (fun y => ENNReal.ofReal (euclideanHeatKernel s y) * I₁ y ^ 2) :=
          hΦ.mul (hmI₁.pow_const 2)
        have m2 : Measurable (fun y => ENNReal.ofReal (euclideanHeatKernel s y) * I₂ y ^ 2) :=
          hΦ.mul (hmI₂.pow_const 2)
        have m1' : Measurable (fun y => (16 * ENNReal.ofReal cH ^ 2) *
            (ENNReal.ofReal (euclideanHeatKernel s y) * I₁ y ^ 2)) := measurable_const.mul m1
        have m2' : Measurable (fun y => (16 * ENNReal.ofReal cH ^ 2) *
            (ENNReal.ofReal (euclideanHeatKernel s y) * I₂ y ^ 2)) := measurable_const.mul m2
        rw [lintegral_add_left m1', lintegral_add_left m2', lintegral_const_mul _ m1,
          lintegral_const_mul _ m2, lintegral_const_mul _ hΦ]
    _ ≤ (16 * ENNReal.ofReal cH ^ 2) * Z + ((16 * ENNReal.ofReal cH ^ 2) *
          (ENNReal.ofReal cT * Z) + (16 * 4) * Z) := by
        rw [lintegral_ofReal_euclideanHeatKernel (d := d) hs0, mul_one, h4]
        refine add_le_add (mul_le_mul_right (hT1.trans hZ1) _) (add_le_add
          (mul_le_mul_right (hT2.trans (mul_le_mul_right hZ2 _)) _) ?_)
        rw [← mul_assoc]
        exact mul_le_mul_right hZ3 _
    _ = largeTimeConst d * Z := by
        unfold largeTimeConst
        ring

end QSH

end
