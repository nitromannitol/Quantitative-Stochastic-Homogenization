import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal

/-!
# Section 8.5: the layer-cake form of the heat kernel, (8.61)–(8.62)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Lemma 8.19, Step 1 (AKM.txt 20376-20423).

The proof follows the print:

* the layer-cake formula `exp(-β|z - z'|²/(4t)) = ∫_0^∞ 1{exp(-β|z - z'|²/(4t)) > λ} dλ` and the
  change of variables `λ = exp(-βr²/4)`, `dλ = -(β/2) r exp(-βr²/4) dr`, which give
  `exp(-β|z - z'|²/(4t)) = (β/2) ∫_0^∞ r exp(-βr²/4) 1{|z - z'| < r√t} dr`
  (`ofReal_gaussProfile_eq_lintegral_layerCake`);
* Fubini's theorem, which gives (8.62) with `C(β, d) = (β/(4π))^{d/2} (β/2) |B_1|`
  (`lintegral_heatKernel_div_mul_eq_lintegral_ball` before the normalization by `|B_{r√t}|`);
* (8.61): the integral over `r ∈ (0, 1]` is at most `e^β` times the integral over `r ∈ (1, 2]`,
  since `r ↦ ∫_{B_{r√t}(z)} f` is nondecreasing.

`heatKernel_layerCake` proves `heatKernel_layerCake_statement`. The hypothesis `1 ≤ d` of the
statement is not used.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Helpers on the Euclidean norm and balls -/

private theorem euclideanSq_nonneg_lc (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_sq_lc (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_lc x)

private theorem euclideanNorm_sub_comm_lc (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem continuous_euclideanNorm_lc : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem measurableSet_ball_lc (z : Vec d) (R : ℝ) : MeasurableSet (ball z R) :=
  (isOpen_lt (continuous_euclideanNorm_lc.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

private theorem ball_subset_ball_lc (z : Vec d) {R R' : ℝ} (h : R ≤ R') : ball z R ⊆ ball z R' :=
  fun _ hw => lt_of_lt_of_le hw h

private theorem volume_unit_ball_ne_zero_lc : volume (ball (0 : Vec d) 1) ≠ 0 := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact (PDE.volume_euclideanBall_pos 0 one_pos).ne'

private theorem volume_unit_ball_ne_top_lc : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

/-! ## The layer-cake formula for the Gaussian profile -/

/-- The Gaussian profile `r ↦ exp(-βr²/4)` of Step 1. -/
def gaussProfile (β r : ℝ) : ℝ := Real.exp (-(β * r ^ 2) / 4)

private theorem gaussProfile_lt_iff {β : ℝ} (hβ : 0 < β) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) :
    gaussProfile β r < gaussProfile β ρ ↔ ρ < r := by
  unfold gaussProfile
  rw [Real.exp_lt_exp]
  constructor
  · intro h
    by_contra hc'
    have hc : r ≤ ρ := not_lt.1 hc'
    have h1 : r * r ≤ ρ * ρ := mul_le_mul hc hc hr.le hρ
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
  · intro h
    have h1 : ρ * ρ < r * r := mul_lt_mul'' h h hρ hρ
    nlinarith [mul_lt_mul_of_pos_left h1 hβ]

/-- The image of `(0, ∞)` under `r ↦ exp(-βr²/4)` is `(0, 1)`. -/
private theorem gaussProfile_image_Ioi {β : ℝ} (hβ : 0 < β) :
    gaussProfile β '' Ioi 0 = Ioo 0 1 := by
  ext l
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : 0 < r := hr
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 ?_⟩
    have : 0 < β * r ^ 2 := by positivity
    linarith
  · rintro ⟨h0, h1⟩
    have hlog : Real.log l < 0 := Real.log_neg h0 h1
    have hnn : 0 ≤ -(4 * Real.log l) / β := div_nonneg (by linarith) hβ.le
    refine ⟨Real.sqrt (-(4 * Real.log l) / β), Real.sqrt_pos.2 (div_pos (by linarith) hβ), ?_⟩
    show Real.exp (-(β * Real.sqrt (-(4 * Real.log l) / β) ^ 2) / 4) = l
    rw [Real.sq_sqrt hnn]
    have : -(β * (-(4 * Real.log l) / β)) / 4 = Real.log l := by
      field_simp
    rw [this, Real.exp_log h0]

private theorem gaussProfile_injOn {β : ℝ} (hβ : 0 < β) : InjOn (gaussProfile β) (Ioi 0) := by
  intro r hr r' hr' h
  have hr0 : 0 < r := hr
  have hr0' : 0 < r' := hr'
  have h1 : -(β * r ^ 2) / 4 = -(β * r' ^ 2) / 4 := Real.exp_injective h
  have h2 : r ^ 2 = r' ^ 2 := mul_left_cancel₀ hβ.ne' (by linarith)
  exact (pow_left_inj₀ hr0.le hr0'.le two_ne_zero).1 h2

private theorem hasDerivWithinAt_gaussProfile {β : ℝ} (r : ℝ) :
    HasDerivWithinAt (gaussProfile β) (-(β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) (Ioi 0) r := by
  have h1 : HasDerivAt (fun x : ℝ => -(β * x ^ 2) / 4) (-(β * (2 * r)) / 4) r :=
    (((hasDerivAt_pow 2 r).const_mul β).neg.div_const 4).congr_deriv (by norm_num)
  exact (h1.exp.congr_deriv (by ring)).hasDerivWithinAt

/-- **The layer-cake formula with the change of variables** of Step 1 (AKM 20402-20423): for
`β > 0` and `ρ ≥ 0`, `exp(-βρ²/4) = ∫_0^∞ 1{exp(-βρ²/4) > λ} dλ`, and the change of variables
`λ = exp(-βr²/4)` gives `exp(-βρ²/4) = ∫_0^∞ (β/2) r exp(-βr²/4) 1{ρ < r} dr`. -/
theorem ofReal_gaussProfile_eq_lintegral_layerCake {β : ℝ} (hβ : 0 < β) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (gaussProfile β ρ) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (β / 2 * r * Real.exp (-(β * r ^ 2) / 4)) *
        (Ioi ρ).indicator 1 r := by
  have ha1 : gaussProfile β ρ ≤ 1 := by
    unfold gaussProfile
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ β * ρ ^ 2 := by positivity
    linarith
  -- the layer-cake formula on `(0, 1)`
  have hlayer : ENNReal.ofReal (gaussProfile β ρ) =
      ∫⁻ l in Ioo (0 : ℝ) 1, (Iio (gaussProfile β ρ)).indicator 1 l := by
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    have hset : Iio (gaussProfile β ρ) ∩ Ioo (0 : ℝ) 1 = Ioo 0 (gaussProfile β ρ) := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le ha1⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero]
  -- the change of variables `λ = exp(-βr²/4)`
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ => hasDerivWithinAt_gaussProfile (β := β) r) (gaussProfile_injOn hβ)
    ((Iio (gaussProfile β ρ)).indicator 1)
  rw [gaussProfile_image_Ioi hβ] at hcv
  rw [hlayer, hcv]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  rw [abs_neg, abs_of_nonneg (by positivity)]
  congr 1
  simp only [Set.indicator_apply, mem_Iio, mem_Ioi, gaussProfile_lt_iff hβ hρ hr0, Pi.one_apply]

/-! ## Step 1: Fubini -/

private theorem euclideanHeatKernel_div_eq {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (x : Vec d) :
    euclideanHeatKernel (t / β) x =
      (4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) *
        gaussProfile β (euclideanNorm x / Real.sqrt t) := by
  unfold euclideanHeatKernel gaussProfile
  congr 2
  rw [div_pow, Real.sq_sqrt ht.le, euclideanNorm_sq_lc]
  have ht0 := ht.ne'
  have hβ0 := hβ.ne'
  field_simp

/-- **(8.62) before the normalization**: for `β, t > 0`, measurable `f ≥ 0` and every `z`,
`(Φ(t/β, ·) ∗ f)(z) = ∫_0^∞ (4πt/β)^{-d/2} (β/2) r exp(-βr²/4) ∫_{B_{r√t}(z)} f dr`. -/
theorem lintegral_heatKernel_div_mul_eq_lintegral_ball {β t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) (z : Vec d) :
    ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (z - w)) * f w =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) *
          (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
        ∫⁻ w in ball z (r * Real.sqrt t), f w := by
  set c : ℝ := (4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hk : Measurable fun r : ℝ =>
      ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) :=
    ((by fun_prop : Continuous fun r : ℝ =>
      c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))).measurable).ennreal_ofReal
  -- the layer-cake formula at each point `w`
  have hpt : ∀ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (z - w)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
        (Ioi (euclideanNorm (z - w) / Real.sqrt t)).indicator 1 r := by
    intro w
    rw [euclideanHeatKernel_div_eq hβ ht, ← hc, ENNReal.ofReal_mul hc0,
      ofReal_gaussProfile_eq_lintegral_layerCake (ρ := euclideanNorm (z - w) / Real.sqrt t) hβ
        (div_nonneg (Real.sqrt_nonneg _) hsqrt.le),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun r => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc0]
  -- the joint measurability for Fubini
  have hS : MeasurableSet {p : Vec d × ℝ | euclideanNorm (z - p.1) / Real.sqrt t < p.2} :=
    measurableSet_lt ((continuous_euclideanNorm_lc.comp
      (continuous_const.sub continuous_fst)).div_const _).measurable measurable_snd
  have hF : Measurable (Function.uncurry fun (w : Vec d) (r : ℝ) =>
      ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
        (Ioi (euclideanNorm (z - w) / Real.sqrt t)).indicator 1 r * f w) := by
    have h2 : (fun p : Vec d × ℝ =>
        (Ioi (euclideanNorm (z - p.1) / Real.sqrt t)).indicator (1 : ℝ → ℝ≥0∞) p.2) =
        {p : Vec d × ℝ | euclideanNorm (z - p.1) / Real.sqrt t < p.2}.indicator 1 := by
      funext p
      simp only [Set.indicator_apply, mem_Ioi, Set.mem_ofPred_eq, Pi.one_apply]
    have h2m : Measurable (fun p : Vec d × ℝ =>
        (Ioi (euclideanNorm (z - p.1) / Real.sqrt t)).indicator (1 : ℝ → ℝ≥0∞) p.2) := by
      rw [h2]
      exact measurable_one.indicator hS
    exact ((hk.comp measurable_snd).mul h2m).mul (hf.comp measurable_fst)
  calc ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (z - w)) * f w
      = ∫⁻ w, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
            (Ioi (euclideanNorm (z - w) / Real.sqrt t)).indicator 1 r * f w := by
        refine lintegral_congr fun w => ?_
        rw [hpt w]
        exact (lintegral_mul_const _ (hk.mul (measurable_one.indicator measurableSet_Ioi))).symm
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w,
          ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
            (Ioi (euclideanNorm (z - w) / Real.sqrt t)).indicator 1 r * f w :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
          ∫⁻ w in ball z (r * Real.sqrt t), f w := by
        refine lintegral_congr fun r => ?_
        rw [← lintegral_indicator (measurableSet_ball_lc z (r * Real.sqrt t)),
          ← lintegral_const_mul _ (hf.indicator (measurableSet_ball_lc z (r * Real.sqrt t)))]
        refine lintegral_congr fun w => ?_
        have hiff : r ∈ Ioi (euclideanNorm (z - w) / Real.sqrt t) ↔
            w ∈ ball z (r * Real.sqrt t) := by
          rw [mem_Ioi, div_lt_iff₀ hsqrt, euclideanNorm_sub_comm_lc]
          rfl
        by_cases hw : w ∈ ball z (r * Real.sqrt t)
        · have hr' := hiff.2 hw
          simp [hr', hw]
        · have hr' : r ∉ Ioi (euclideanNorm (z - w) / Real.sqrt t) := fun h => hw (hiff.1 h)
          simp [hr', hw]

/-! ## (8.61) and (8.62) -/

/-- `(√t)^d = t^{d/2}`. -/
private theorem sqrt_pow_eq_rpow {t : ℝ} (ht : 0 < t) :
    Real.sqrt t ^ d = t ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  ring_nf

/-- `(4πt/β)^{-d/2} t^{d/2} = (β/(4π))^{d/2}`. -/
private theorem heatKernel_constant_mul_rpow {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    (4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) =
      (β / (4 * Real.pi)) ^ ((d : ℝ) / 2) := by
  have h1 : 4 * Real.pi * (t / β) = t * (β / (4 * Real.pi))⁻¹ := by
    rw [inv_div]
    ring
  have hb : 0 < β / (4 * Real.pi) := by positivity
  rw [h1, Real.mul_rpow ht.le (inv_nonneg.2 hb.le), Real.inv_rpow hb.le, neg_div,
    Real.rpow_neg ht.le, Real.rpow_neg hb.le, inv_inv]
  have ht' : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp

/-- **(8.61)–(8.62)**, Step 1 of the proof of Lemma 8.19 (AKM 20376-20423). -/
theorem heatKernel_layerCake : heatKernel_layerCake_statement := by
  intro d β _ hβ
  set ω : ℝ := (volume (ball (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω := ENNReal.toReal_pos volume_unit_ball_ne_zero_lc volume_unit_ball_ne_top_lc
  set C : ℝ := (β / (4 * Real.pi)) ^ ((d : ℝ) / 2) * (β / 2) * ω with hC
  have hC0 : 0 < C := mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)) hω0
  refine ⟨C, (1 + Real.exp β) * C, hC0, mul_pos (by positivity) hC0, fun t ht f hf z => ?_⟩
  set c : ℝ := (4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  -- the integrand before and after the normalization by `|B_{r√t}(z)|`
  have hpw : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
          ∫⁻ w in ball z (r * Real.sqrt t), f w =
        ENNReal.ofReal C * (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball z (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball z (r * Real.sqrt t), f w)) := by
    intro r hr
    have hr0 : 0 < r := hr
    set X : ℝ := (r * Real.sqrt t) ^ d * ω with hX
    have hX0 : 0 < X := mul_pos (pow_pos (mul_pos hr0 hsqrt) _) hω0
    have hV : volume (ball z (r * Real.sqrt t)) = ENNReal.ofReal X := by
      rw [volume_ball_eq_ofReal_pow_mul z (mul_pos hr0 hsqrt), hX,
        ENNReal.ofReal_mul (pow_nonneg (mul_pos hr0 hsqrt).le d), hω,
        ENNReal.ofReal_toReal volume_unit_ball_ne_top_lc]
    have hreal : c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4)) * X =
        C * (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) := by
      have key := heatKernel_constant_mul_rpow (d := d) hβ ht
      rw [hX, mul_pow, sqrt_pow_eq_rpow ht, hC, ← key, ← hc]
      ring
    have hck0 : 0 ≤ c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4)) := mul_nonneg hc0 (by positivity)
    have e1 : ENNReal.ofReal C * ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) =
        ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) * ENNReal.ofReal X := by
      rw [← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_mul hck0, hreal]
    rw [hV, ← mul_assoc (ENNReal.ofReal C), e1,
      mul_assoc (ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4)))) (ENNReal.ofReal X),
      ← mul_assoc (ENNReal.ofReal X), ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hX0).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hbase := lintegral_heatKernel_div_mul_eq_lintegral_ball hβ ht hf z
  rw [← hc] at hbase
  -- the normalized integral over a set `s ⊆ (0, ∞)`
  have hnorm : ∀ s ⊆ Ioi (0 : ℝ), MeasurableSet s →
      ∫⁻ r in s, ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
          ∫⁻ w in ball z (r * Real.sqrt t), f w =
        ENNReal.ofReal C * ∫⁻ r in s, ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball z (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball z (r * Real.sqrt t), f w) := by
    intro s hs hsm
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun hsm fun r hr => hpw r (hs hr)
  refine ⟨?_, ?_⟩
  · -- (8.62)
    rw [hbase]
    exact hnorm _ subset_rfl measurableSet_Ioi
  · -- (8.61): the integral over `(0, 1]` by the one over `(1, 2]`
    rw [hbase]
    set u : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4))) *
      ∫⁻ w in ball z (r * Real.sqrt t), f w
    set I₁ : ℝ≥0∞ := ∫⁻ w in ball z (1 * Real.sqrt t), f w
    have hlow : ∫⁻ r in Ioc (0 : ℝ) 1, u r ≤ ENNReal.ofReal (c * (β / 2)) * I₁ := by
      calc ∫⁻ r in Ioc (0 : ℝ) 1, u r
          ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c * (β / 2)) * I₁ := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
            have hr0 : 0 < r := hr.1
            have he1 : Real.exp (-(β * r ^ 2) / 4) ≤ 1 := by
              refine Real.exp_le_one_iff.2 ?_
              have : 0 ≤ β * r ^ 2 := by positivity
              linarith
            have h1 : r * Real.exp (-(β * r ^ 2) / 4) ≤ 1 * 1 :=
              mul_le_mul hr.2 he1 (Real.exp_pos _).le zero_le_one
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
              (lintegral_mono_set (ball_subset_ball_lc z
                (mul_le_mul_of_nonneg_right hr.2 hsqrt.le)))
            refine mul_le_mul_of_nonneg_left ?_ hc0
            nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le]
        _ = ENNReal.ofReal (c * (β / 2)) * I₁ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hmid : ENNReal.ofReal (c * (β / 2) * Real.exp (-β)) * I₁ ≤ ∫⁻ r in Ioc (1 : ℝ) 2, u r := by
      calc ENNReal.ofReal (c * (β / 2) * Real.exp (-β)) * I₁
          = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal (c * (β / 2) * Real.exp (-β)) * I₁ := by
            rw [setLIntegral_const, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num,
              ENNReal.ofReal_one, mul_one]
        _ ≤ ∫⁻ r in Ioc (1 : ℝ) 2, u r := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
            have hr1 : 1 < r := hr.1
            have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.2]
            have he : Real.exp (-β) ≤ Real.exp (-(β * r ^ 2) / 4) :=
              Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hr2 hβ.le])
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
              (lintegral_mono_set (ball_subset_ball_lc z
                (mul_le_mul_of_nonneg_right hr1.le hsqrt.le)))
            calc c * (β / 2) * Real.exp (-β) = c * (β / 2) * (1 * Real.exp (-β)) := by ring
              _ ≤ c * (β / 2) * (r * Real.exp (-(β * r ^ 2) / 4)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hr1.le he (Real.exp_pos _).le (by linarith)) (by positivity)
              _ = c * (β / 2 * r * Real.exp (-(β * r ^ 2) / 4)) := by ring
    have hsplit : ∫⁻ r in Ioi (0 : ℝ), u r =
        (∫⁻ r in Ioc (0 : ℝ) 1, u r) + ∫⁻ r in Ioi (1 : ℝ), u r := by
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
        lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have hlow' :
        ∫⁻ r in Ioc (0 : ℝ) 1, u r ≤ ENNReal.ofReal (Real.exp β) * ∫⁻ r in Ioi (1 : ℝ), u r := by
      calc ∫⁻ r in Ioc (0 : ℝ) 1, u r ≤ ENNReal.ofReal (c * (β / 2)) * I₁ := hlow
        _ = ENNReal.ofReal (Real.exp β) * (ENNReal.ofReal (c * (β / 2) * Real.exp (-β)) * I₁) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 2
            rw [Real.exp_neg]
            field_simp
        _ ≤ ENNReal.ofReal (Real.exp β) * ∫⁻ r in Ioc (1 : ℝ) 2, u r := mul_le_mul_right hmid _
        _ ≤ ENNReal.ofReal (Real.exp β) * ∫⁻ r in Ioi (1 : ℝ), u r :=
            mul_le_mul_right (lintegral_mono_set Ioc_subset_Ioi_self) _
    have hIoi1 : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
    rw [hsplit]
    calc (∫⁻ r in Ioc (0 : ℝ) 1, u r) + ∫⁻ r in Ioi (1 : ℝ), u r
        ≤ (ENNReal.ofReal (Real.exp β) * ∫⁻ r in Ioi (1 : ℝ), u r) + ∫⁻ r in Ioi (1 : ℝ), u r :=
          add_le_add hlow' le_rfl
      _ = ENNReal.ofReal (1 + Real.exp β) * ∫⁻ r in Ioi (1 : ℝ), u r := by
          rw [ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one, add_mul,
            one_mul, add_comm]
      _ = ENNReal.ofReal ((1 + Real.exp β) * C) * ∫⁻ r in Ioi (1 : ℝ),
            ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
              ((volume (ball z (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball z (r * Real.sqrt t), f w) := by
          rw [ENNReal.ofReal_mul (p := 1 + Real.exp β) (by positivity), mul_assoc]
          exact congrArg (fun x => ENNReal.ofReal (1 + Real.exp β) * x)
            (hnorm _ hIoi1 measurableSet_Ioi)

end QSH
