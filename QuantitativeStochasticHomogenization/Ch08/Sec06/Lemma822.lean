import QuantitativeStochasticHomogenization.Ch08.Sec06.GreenInputs
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch08.Sec06.BallPoincareL1
import QuantitativeStochasticHomogenization.Ch08.Sec05.HeatKernelLayerCake
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces

/-!
# Section 8.6: Lemma 8.22, the first steps of the proof

Armstrong–Kuusi–Mourrat, Section 8.6, plan task G4, the proof of Lemma 8.22 (AKM 20744-20815).
This module contains the steps of the printed proof that come before Poincaré's inequality.

* **Duhamel and zero mass** (AKM 20748-20760): for every constant `m`,
  `|Q(t, x, s, y) - P(t, x, y)| ≤ C ∫ t^{-d/2}-envelope(s, z - y) |P(t - s, x, z) - m| dz`
  (`abs_greenInitialValueApprox_sub_green_le`), with `m = (P(t - s, x, ·))_{B_{√s}(y)}` in the print.
  The bound of `P̄ - P` enters through the hypothesis `hDbound`, with G1's constant, chosen before
  the Green function and the matrix: this is the order of the statement (`∃ C` before `P`, `aBar`).
* **The triangle inequality between the two means** (AKM 20771-20777, first inequality):
  `⨍_{B_{rρ}(y)} |f - (f)_{B_ρ(y)}| ≤ 2 r^d ⨍_{B_{rρ}(y)} |f - (f)_{B_{rρ}(y)}|` for `r ≥ 1`
  (`setAverage_abs_sub_setAverage_ball_le`), so that
  `r^d ⨍ |f - (f)_{B_{√s}(y)}| ≤ 2 r^{2d} ⨍ |f - (f)_{B_{r√s}(y)}|`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Duhamel's formula and the zero mass -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **Duhamel's formula with the zero mass** (AKM 20748-20760). Let `0 < s < t` and
`|P̄(s, z - y) - P(s, z, y)| ≤ CD gaussianDecay α' s (z - y)` (G1's
`exists_abs_homogenizedHeatKernel_sub_green_le`, from the Aronson bound (E.7) with `α'`). Then for
every constant `m`,
`|Q(t, x, s, y) - P(t, x, y)| ≤ CD ∫ gaussianDecay α' s (z - y) |P(t - s, x, z) - m| dz`,
and the integrand on the right is integrable. -/
theorem abs_greenInitialValueApprox_sub_green_le (hd : 0 < d) {A : Mat d}
    (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {α' : ℝ} (hα' : 0 < α') {CD : ℝ}
    (hDbound : ∀ s : ℝ, 0 < s → ∀ z y : Vec d,
      |homogenizedHeatKernel A s (z - y) - P s z y| ≤ CD * gaussianDecay α' s (z - y))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : Vec d) (m : ℝ) :
    Integrable (fun z => gaussianDecay α' s (z - y) * |P (t - s) x z - m|) ∧
      |greenInitialValueApprox A P t x s y - P t x y| ≤
        CD * ∫ z, gaussianDecay α' s (z - y) * |P (t - s) x z - m| := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  -- the difference `D = P̄(s, · - y) - P(s, ·, y)`
  set D : Vec d → ℝ := fun z => homogenizedHeatKernel A s (z - y) - P s z y with hDdef
  have hD : Integrable D :=
    ((integrable_homogenizedHeatKernel hsymm hA hs).comp_sub_right y).sub
      (integrable_green_slice hP hs y)
  have hD0 : ∫ z, D z = 0 := integral_homogenizedHeatKernel_sub_green_eq_zero hsymm hA hP hs y
  -- `P(t - s, x, ·)` is bounded and measurable
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hτ
  have hfb : ∀ z, ‖P (t - s) x z‖ ≤ M := fun z => by
    rw [Real.norm_of_nonneg (hP.nonneg _ hτ x z)]
    exact hM _ le_rfl x z
  have hfm : AEStronglyMeasurable (fun z => P (t - s) x z) volume :=
    (integrable_green_slice_snd hP hτ x).aestronglyMeasurable
  have hfmm : AEStronglyMeasurable (fun z => |P (t - s) x z - m|) volume :=
    continuous_abs.comp_aestronglyMeasurable (hfm.sub aestronglyMeasurable_const)
  have hfmb : ∀ z, ‖|P (t - s) x z - m|‖ ≤ M + |m| := fun z => by
    rw [Real.norm_eq_abs, abs_abs]
    calc |P (t - s) x z - m| ≤ |P (t - s) x z| + |m| := abs_sub _ _
      _ ≤ M + |m| := by
          have := hfb z
          rw [Real.norm_eq_abs] at this
          linarith
  -- integrability of the right side
  have hg : Integrable (fun z => gaussianDecay α' s (z - y)) :=
    (integrable_gaussianDecay hα' hs).comp_sub_right y
  have hR : Integrable (fun z => gaussianDecay α' s (z - y) * |P (t - s) x z - m|) := by
    have h := hg.bdd_mul hfmm (Eventually.of_forall hfmb)
    refine h.congr (Eventually.of_forall fun z => ?_)
    show |P (t - s) x z - m| * gaussianDecay α' s (z - y) =
      gaussianDecay α' s (z - y) * |P (t - s) x z - m|
    exact mul_comm _ _
  refine ⟨hR, ?_⟩
  -- the integral of `D (f - m)` is the integral of `D f`
  have hDf : Integrable (fun z => D z * P (t - s) x z) := by
    have h := hD.bdd_mul hfm (Eventually.of_forall hfb)
    refine h.congr (Eventually.of_forall fun z => ?_)
    show P (t - s) x z * D z = D z * P (t - s) x z
    exact mul_comm _ _
  have hzero : ∫ z, D z * P (t - s) x z = ∫ z, D z * (P (t - s) x z - m) := by
    have h1 : (fun z => D z * (P (t - s) x z - m)) = fun z => D z * P (t - s) x z - m * D z := by
      funext z
      ring
    rw [h1, integral_sub hDf (hD.const_mul m), integral_const_mul, hD0, mul_zero, sub_zero]
  -- the pointwise bound of `D`
  have hDb : ∀ z, |D z| ≤ CD * gaussianDecay α' s (z - y) := fun z => hDbound s hs z y
  rw [(greenInitialValueApprox_sub_green_eq_integral hd hsymm hA hP hs hst x y).2, hzero,
    ← integral_const_mul]
  have h := norm_integral_le_of_norm_le (hR.const_mul CD)
    (f := fun z => D z * (P (t - s) x z - m)) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hDb z) (abs_nonneg _))
  rwa [Real.norm_eq_abs] at h

end Green

/-! ## The triangle inequality between the means on two balls -/

/-- **Two means on nested sets**: for `s₁ ⊆ s₂` with `0 < |s₁|`, `|s₂| < ∞` and `f` integrable on
`s₂`, `∫_{s₂} |f - (f)_{s₁}| ≤ (1 + |s₂|/|s₁|) ∫_{s₂} |f - (f)_{s₂}|`. -/
theorem setIntegral_abs_sub_setAverage_le {s₁ s₂ : Set (Vec d)} (h12 : s₁ ⊆ s₂)
    (h1 : volume s₁ ≠ 0) (h2 : volume s₂ ≠ ⊤) {f : Vec d → ℝ}
    (hf : IntegrableOn f s₂) :
    ∫ x in s₂, |f x - ⨍ z in s₁, f z| ≤
      (1 + volume.real s₂ / volume.real s₁) * ∫ x in s₂, |f x - ⨍ z in s₂, f z| := by
  set m₁ := ⨍ z in s₁, f z with hm₁
  set m₂ := ⨍ z in s₂, f z with hm₂
  have h1' : volume s₁ ≠ ⊤ := ne_top_of_le_ne_top h2 (measure_mono h12)
  have hV₁ : 0 < volume.real s₁ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos h1 h1'
  have hf1 : IntegrableOn f s₁ := hf.mono_set h12
  have hI2 : IntegrableOn (fun x => |f x - m₂|) s₂ :=
    (hf.sub (integrableOn_const h2)).abs
  have hI1 : IntegrableOn (fun x => |f x - m₂|) s₁ := hI2.mono_set h12
  -- `m₁ - m₂` is the mean of `f - m₂` on `s₁`
  have hdiff : m₁ - m₂ = (volume.real s₁)⁻¹ * ∫ x in s₁, (f x - m₂) := by
    rw [integral_sub hf1 (integrableOn_const h1'), setIntegral_const, smul_eq_mul, hm₁,
      setAverage_eq, smul_eq_mul]
    field_simp
  have hkey : |m₁ - m₂| ≤ (volume.real s₁)⁻¹ * ∫ x in s₂, |f x - m₂| := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hV₁)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hV₁).le
    calc |∫ x in s₁, (f x - m₂)| ≤ ∫ x in s₁, |f x - m₂| := abs_integral_le_integral_abs
      _ ≤ ∫ x in s₂, |f x - m₂| :=
          setIntegral_mono_set hI2 (Eventually.of_forall fun x => abs_nonneg _)
            (Eventually.of_forall h12)
  calc ∫ x in s₂, |f x - m₁|
      ≤ ∫ x in s₂, (|f x - m₂| + |m₁ - m₂|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hI2.add (integrableOn_const h2)) (Eventually.of_forall fun x => ?_)
        calc |f x - m₁| = |(f x - m₂) - (m₁ - m₂)| := by ring_nf
          _ ≤ |f x - m₂| + |m₁ - m₂| := abs_sub _ _
    _ = (∫ x in s₂, |f x - m₂|) + volume.real s₂ * |m₁ - m₂| := by
        rw [integral_add hI2 (integrableOn_const h2), setIntegral_const, smul_eq_mul]
    _ ≤ (∫ x in s₂, |f x - m₂|) +
          volume.real s₂ * ((volume.real s₁)⁻¹ * ∫ x in s₂, |f x - m₂|) := by
        gcongr
    _ = (1 + volume.real s₂ / volume.real s₁) * ∫ x in s₂, |f x - m₂| := by
        ring

/-- **The triangle inequality of the proof of Lemma 8.22** (AKM 20771-20777, first inequality):
for `ρ > 0`, `r ≥ 1` and `f` integrable on `B_{rρ}(y)`,
`⨍_{B_{rρ}(y)} |f - (f)_{B_ρ(y)}| ≤ 2 r^d ⨍_{B_{rρ}(y)} |f - (f)_{B_{rρ}(y)}|`. -/
theorem setAverage_abs_sub_setAverage_ball_le (y : Vec d) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 1 ≤ r)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball y (r * ρ))) :
    ⨍ x in ball y (r * ρ), |f x - ⨍ z in ball y ρ, f z| ≤
      2 * r ^ d * ⨍ x in ball y (r * ρ), |f x - ⨍ z in ball y (r * ρ), f z| := by
  set m₁ := ⨍ z in ball y ρ, f z with hm₁
  set m₂ := ⨍ z in ball y (r * ρ), f z with hm₂
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hrρ : 0 < r * ρ := mul_pos hr0 hρ
  have hsub : ball y ρ ⊆ ball y (r * ρ) := fun z hz => by
    simp only [ball, mem_ofPred_eq] at hz ⊢
    nlinarith
  have hratio : volume.real (ball y (r * ρ)) / volume.real (ball y ρ) = r ^ d := by
    have hu := volume_real_ball_pos (0 : Vec d) one_pos
    rw [measureReal_def, measureReal_def, volume_ball_eq_ofReal_pow_mul y hrρ,
      volume_ball_eq_ofReal_pow_mul y hρ, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow]
    rw [measureReal_def] at hu
    field_simp
  have h := setIntegral_abs_sub_setAverage_le hsub (volume_ball_pos y hρ).ne'
    (volume_ball_lt_top y (r * ρ)).ne hf
  rw [hratio] at h
  have hV : 0 < volume.real (ball y (r * ρ)) := volume_real_ball_pos y hrρ
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hJ : 0 ≤ ∫ x in ball y (r * ρ), |f x - m₂| :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun x => abs_nonneg _)
  have hrd : 1 ≤ r ^ d := one_le_pow₀ hr
  calc (volume.real (ball y (r * ρ)))⁻¹ * ∫ x in ball y (r * ρ), |f x - m₁|
      ≤ (volume.real (ball y (r * ρ)))⁻¹ *
          ((1 + r ^ d) * ∫ x in ball y (r * ρ), |f x - m₂|) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hV).le
    _ ≤ (volume.real (ball y (r * ρ)))⁻¹ *
          ((2 * r ^ d) * ∫ x in ball y (r * ρ), |f x - m₂|) := by
        gcongr
        linarith
    _ = 2 * r ^ d * ((volume.real (ball y (r * ρ)))⁻¹ *
          ∫ x in ball y (r * ρ), |f x - m₂|) := by ring

/-! ## The end of the proof: layer cake, Poincaré, (8.65) and (8.62) -/

private theorem euclideanSq_sub_comm_822 (u v : Vec d) :
    euclideanSq (u - v) = euclideanSq (v - u) := by
  simp only [euclideanSq, dot]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem euclideanHeatKernel_sub_comm_822 (t : ℝ) (u v : Vec d) :
    euclideanHeatKernel t (u - v) = euclideanHeatKernel t (v - u) := by
  unfold euclideanHeatKernel
  rw [euclideanSq_sub_comm_822]

private theorem gaussianDecay_sub_comm_822 (α t : ℝ) (u v : Vec d) :
    gaussianDecay α t (u - v) = gaussianDecay α t (v - u) := by
  unfold gaussianDecay
  rw [euclideanSq_sub_comm_822]

private theorem setAverage_nonneg_822 (y : Vec d) (R : ℝ) {h : Vec d → ℝ}
    (hnn : ∀ x, 0 ≤ h x) : 0 ≤ ⨍ x in ball y R, h x := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall hnn))

/-- The mean of a nonnegative function on a ball as a ratio of a lower integral and the volume. -/
theorem ofReal_setAverage_ball_eq (y : Vec d) {R : ℝ} (hR : 0 < R) {h : Vec d → ℝ}
    (hh : IntegrableOn h (ball y R)) (hnn : ∀ x, 0 ≤ h x) :
    ENNReal.ofReal (⨍ x in ball y R, h x) =
      (volume (ball y R))⁻¹ * ∫⁻ x in ball y R, ENNReal.ofReal (h x) := by
  rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hnn), measureReal_def,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (volume_ball_pos y hR).ne'
      (volume_ball_lt_top y R).ne), ENNReal.ofReal_toReal (volume_ball_lt_top y R).ne]

/-- `r^{n} e^{-c r²} ≤ n!/cⁿ` for `r ≥ 1` (it absorbs the powers of `r`, AKM 20806-20810). -/
theorem pow_mul_exp_neg_sq_le {c r : ℝ} (hc : 0 < c) (hr : 1 ≤ r) (n : ℕ) :
    r ^ n * Real.exp (-(c * r ^ 2)) ≤ (n.factorial : ℝ) / c ^ n := by
  have hx : 0 ≤ c * r ^ 2 := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx n
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  have hr2 : r ^ n ≤ (r ^ 2) ^ n := pow_le_pow_left₀ (by linarith) (by nlinarith) n
  have h2 : (r ^ 2) ^ n ≤ (n.factorial : ℝ) / c ^ n * Real.exp (c * r ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have he : Real.exp (c * r ^ 2) * Real.exp (-(c * r ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc r ^ n * Real.exp (-(c * r ^ 2)) ≤ (r ^ 2) ^ n * Real.exp (-(c * r ^ 2)) :=
        mul_le_mul_of_nonneg_right hr2 (Real.exp_pos _).le
    _ ≤ (n.factorial : ℝ) / c ^ n * Real.exp (c * r ^ 2) * Real.exp (-(c * r ^ 2)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (n.factorial : ℝ) / c ^ n := by rw [mul_assoc, he, mul_one]

/-- **The Gaussian convolution of (8.62)** in the form used at the end of the proof of Lemma 8.22:
`∫ Φ(s/α, y - w) t^{-d/2}e^{-α|w - x|²/(4τ)} dw = (s + τ)^{-d/2} e^{-α|y - x|²/(4(s + τ))}`. -/
theorem lintegral_heatKernel_mul_gaussianDecay {α s τ : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hτ : 0 < τ) (x y : Vec d) :
    ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / α) (y - w)) *
        ENNReal.ofReal (gaussianDecay α τ (w - x)) =
      ENNReal.ofReal (gaussianDecay α (s + τ) (y - x)) := by
  set K : ℝ := (4 * Real.pi / α) ^ ((d : ℝ) / 2)
  have hpt : ∀ w : Vec d, euclideanHeatKernel (s / α) (y - w) * gaussianDecay α τ (w - x) =
      K * (euclideanHeatKernel (s / α) (y - w) * euclideanHeatKernel (τ / α) (w - x)) := by
    intro w
    rw [gaussianDecay_eq_mul_euclideanHeatKernel hα hτ]
    ring
  have hI : ∫ w, euclideanHeatKernel (s / α) (y - w) * gaussianDecay α τ (w - x) =
      gaussianDecay α (s + τ) (y - x) := by
    simp_rw [hpt]
    rw [integral_const_mul, integral_euclideanHeatKernel_mul (div_pos hs hα) (div_pos hτ hα) y x,
      gaussianDecay_eq_mul_euclideanHeatKernel hα (add_pos hs hτ), add_div]
  have hint : Integrable (fun w => euclideanHeatKernel (s / α) (y - w) *
      gaussianDecay α τ (w - x)) := by
    by_contra hn
    rw [integral_undef hn] at hI
    exact (gaussianDecay_pos (α := α) (add_pos hs hτ) (y - x)).ne' hI.symm
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w =>
    mul_nonneg (euclideanHeatKernel_nonneg (div_pos hs hα).le _) (gaussianDecay_pos hτ _).le)]
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (div_pos hs hα).le _)]

section Green

variable {Λ : ℝ}

/-- **Lemma 8.22 from the gradient bound (8.65)** (AKM 20744-20815). For `α ∈ (0, Λ⁻¹)` and
`α' = (α + Λ⁻¹)/2`, and the constant `C65` of (8.65), there is `C` such that the
following holds. The bound of `P̄` is the uniform one of `HomogenizedHeatKernel.lean`. If `P` satisfies the Aronson bound, `DP(τ, ·, x)` is
the weak gradient of `P(τ, ·, x)`, and at the time `τ = t - s` the bound (8.65) with `q = 1` holds on
the balls `B_{r√s}(y)`, `r ≥ 1`:
`⨍_{B_{r√s}(y)} |∇P(τ, ·, x)| ≤ C65 τ^{-1/2} ⨍_{B_{r√s}(y)} τ^{-d/2} e^{-α|w - x|²/(4τ)} dw`,
then `|Q(t, x, s, y) - P(t, x, y)| ≤ C (s/t)^{1/2} t^{-d/2} exp(-α|x - y|²/(4t))` for `3s ≤ t`.

The steps, in the printed order: Duhamel and the zero mass (`abs_greenInitialValueApprox_sub_green_le`
with `m = (P(τ, x, ·))_{B_{√s}(y)}`), the layer-cake formula (8.61), the triangle inequality between
the means, Poincaré's inequality (`setAverage_abs_sub_setAverage_le_ball`), (8.65), the absorption
`r^{d+1} e^{-α' r²/4} ≤ C e^{-α r²/4}`, and (8.62) with the Gaussian convolution, using `t ≥ 3s`. -/
theorem abs_greenInitialValueApprox_sub_green_le_of_gradientBound (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hαΛ : α < Λ⁻¹) (CA : ℝ → ℝ) {C65 : ℝ} (hC65 : 0 ≤ C65) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ →
      ∀ (P : ℝ → Vec d → Vec d → ℝ) (DP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      IsNashAronsonBounded Λ P CA →
      ∀ (x y : Vec d) (s t : ℝ), 0 < s → 3 * s ≤ t →
      (∀ r : ℝ, 1 ≤ r →
        (∀ i : Fin d, IntegrableOn (fun w => DP (t - s) w x i) (ball y (r * Real.sqrt s))) ∧
        IntegrableOn (fun w => euclideanNorm (DP (t - s) w x)) (ball y (r * Real.sqrt s)) ∧
        ⨍ w in ball y (r * Real.sqrt s), euclideanNorm (DP (t - s) w x) ≤
          C65 * (t - s) ^ (-(1 : ℝ) / 2) *
            ⨍ w in ball y (r * Real.sqrt s), gaussianDecay α (t - s) (w - x)) →
      Integrable (fun z => homogenizedHeatKernel A s (z - y) * P (t - s) x z) ∧
      |greenInitialValueApprox A P t x s y - P t x y| ≤
        C * Real.sqrt (s / t) * gaussianDecay α t (x - y) := by
  set β : ℝ := (α + Λ⁻¹) / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hαβ : α < β := by rw [hβdef]; linarith
  have hβΛ : β < Λ⁻¹ := by rw [hβdef]; linarith
  obtain ⟨C1, hC10, hDb⟩ := exists_abs_homogenizedHeatKernel_sub_green_le (d := d) (Λ := Λ)
    (CA := CA) hβ hβΛ
  obtain ⟨Cb, Cb', -, hCb', hLCb⟩ := heatKernel_layerCake d β hd hβ
  obtain ⟨Ca, Ca', hCa, -, hLCa⟩ := heatKernel_layerCake d α hd hα
  set c : ℝ := (β - α) / 4 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set Kab : ℝ := ((d + 1).factorial : ℝ) / c ^ (d + 1) with hKab
  have hKab0 : 0 ≤ Kab := by rw [hKab]; positivity
  set K1 : ℝ := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hK1
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  set Cd : ℝ := C1 * (K1 * (Cb' * ((2 ^ (d + 2) * C65 * Real.sqrt (3 / 2) * Kab) *
    (1 / Ca)))) with hCd
  have h1Ca : 0 ≤ 1 / Ca := (one_div_pos.mpr hCa).le
  have hCd0 : 0 ≤ Cd :=
    mul_nonneg hC10 (mul_nonneg hK10 (mul_nonneg hCb'.le (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) hC65) (Real.sqrt_nonneg _)) hKab0) h1Ca)))
  refine ⟨Cd + 1, by linarith, ?_⟩
  intro a A hsymm hA P DP DyP hP hDP hNA x y s t hs hst h865
  have hDbound := hDb P hNA A hsymm hA
  have hst' : s < t := by linarith
  set τ : ℝ := t - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  refine ⟨integrable_homogenizedHeatKernel_mul_green hsymm hA hP hs hτ x y, ?_⟩
  -- the function `f = P(τ, ·, x) = P(τ, x, ·)` and its mean on `B_{√s}(y)`
  set f : Vec d → ℝ := fun z => P τ z x with hfdef
  have hfc : Continuous f := continuous_green_slice hP hτ x
  have hfi : Integrable f := integrable_green_slice hP hτ x
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  set m : ℝ := ⨍ z in ball y (Real.sqrt s), f z with hmdef
  set F : Vec d → ℝ := fun z => |f z - m| with hFdef
  set G : Vec d → ℝ := fun w => gaussianDecay α τ (w - x) with hGdef
  have hFm : Measurable fun z => ENNReal.ofReal (F z) :=
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp (hfc.sub continuous_const))).measurable
  have hGc : Continuous G := by
    simp only [hGdef, gaussianDecay, euclideanSq, dot]
    fun_prop
  have hGm : Measurable fun w => ENNReal.ofReal (G w) :=
    (ENNReal.continuous_ofReal.comp hGc).measurable
  have hGi : Integrable G := (integrable_gaussianDecay hα hτ).comp_sub_right x
  have hG0 : ∀ w, 0 ≤ G w := fun w => (gaussianDecay_pos hτ _).le
  -- Step 1: Duhamel and the zero mass
  obtain ⟨hR, hQP⟩ := abs_greenInitialValueApprox_sub_green_le (by omega) hsymm hA hP hβ
    hDbound hs hst' x y m
  have hsym : ∀ z, gaussianDecay β s (z - y) * |P (t - s) x z - m| =
      gaussianDecay β s (z - y) * F z := fun z => by
    simp only [hFdef, hfdef]
    rw [hP.symm _ hτ x z]
  have hRF : Integrable (fun z => gaussianDecay β s (z - y) * F z) :=
    hR.congr (Eventually.of_forall hsym)
  have hIeq : ∫ z, gaussianDecay β s (z - y) * |P (t - s) x z - m| =
      ∫ z, gaussianDecay β s (z - y) * F z := integral_congr_ae (Eventually.of_forall hsym)
  rw [hIeq] at hQP
  set I : ℝ := ∫ z, gaussianDecay β s (z - y) * F z with hIdef
  -- the averages on the balls `B_{r√s}(y)`
  have hFB : ∀ r : ℝ, 1 ≤ r → IntegrableOn F (ball y (r * Real.sqrt s)) := fun r _ =>
    (hfi.integrableOn.sub (integrableOn_const (volume_ball_lt_top y _).ne)).abs
  -- Steps 3-5: triangle inequality, Poincaré, (8.65)
  set Kc : ℝ := 2 ^ (d + 2) * Real.sqrt s * C65 * τ ^ (-(1 : ℝ) / 2) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    hC65) (Real.rpow_nonneg hτ.le _)
  have hstep : ∀ r : ℝ, 1 ≤ r →
      ⨍ z in ball y (r * Real.sqrt s), F z ≤ Kc * r ^ (d + 1) * ⨍ w in ball y (r * Real.sqrt s), G w := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hrs : 0 < r * Real.sqrt s := mul_pos hr0 hsq
    obtain ⟨hgi, hgn, h65⟩ := h865 r hr
    have hfB : IntegrableOn f (ball y (r * Real.sqrt s)) := hfi.integrableOn
    have hB := setAverage_abs_sub_setAverage_ball_le y hsq hr hfB
    have hPo := setAverage_abs_sub_setAverage_le_ball (u := f) (g := fun w => DP τ w x) y hrs
      hfB hgi hgn ((hDP τ hτ x).mono (subset_univ _))
    have h2r : 0 ≤ 2 * r ^ d := mul_nonneg zero_le_two (pow_nonneg hr0.le _)
    have h2s : 0 ≤ 2 ^ d * (2 * (r * Real.sqrt s)) :=
      mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg zero_le_two hrs.le)
    have hA0 : 0 ≤ ⨍ x' in ball y (r * Real.sqrt s),
        |f x' - ⨍ z in ball y (r * Real.sqrt s), f z| :=
      setAverage_nonneg_822 y _ fun _ => abs_nonneg _
    have hN0 : 0 ≤ ⨍ w in ball y (r * Real.sqrt s), euclideanNorm (DP (t - s) w x) :=
      setAverage_nonneg_822 y _ fun _ => Real.sqrt_nonneg _
    calc ⨍ z in ball y (r * Real.sqrt s), F z
        ≤ 2 * r ^ d * ⨍ x' in ball y (r * Real.sqrt s),
            |f x' - ⨍ z in ball y (r * Real.sqrt s), f z| := hB
      _ ≤ 2 * r ^ d * (2 ^ d * (2 * (r * Real.sqrt s)) *
            ⨍ w in ball y (r * Real.sqrt s), euclideanNorm (DP τ w x)) :=
          mul_le_mul_of_nonneg_left hPo h2r
      _ ≤ 2 * r ^ d * (2 ^ d * (2 * (r * Real.sqrt s)) *
            (C65 * τ ^ (-(1 : ℝ) / 2) * ⨍ w in ball y (r * Real.sqrt s), G w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h65 h2s) h2r
      _ = Kc * r ^ (d + 1) * ⨍ w in ball y (r * Real.sqrt s), G w := by
          rw [hKc]
          ring
  -- the weights
  have hweight : ∀ r : ℝ, 1 ≤ r →
      r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * (Kc * r ^ (d + 1)) ≤
        Kc * Kab * (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) := by
    intro r hr
    have hsplit : Real.exp (-(β * r ^ 2) / 4) =
        Real.exp (-(α * r ^ 2) / 4) * Real.exp (-(c * r ^ 2)) := by
      rw [← Real.exp_add, hcdef]
      congr 1
      ring
    have habs := pow_mul_exp_neg_sq_le hc hr (d + 1)
    rw [hsplit]
    have he : 0 ≤ Real.exp (-(α * r ^ 2) / 4) := (Real.exp_pos _).le
    have hrp : 0 ≤ r ^ (d + 1) := pow_nonneg (by linarith) _
    calc r ^ (d + 1) * (Real.exp (-(α * r ^ 2) / 4) * Real.exp (-(c * r ^ 2))) *
          (Kc * r ^ (d + 1))
        = Kc * (r ^ (d + 1) * Real.exp (-(c * r ^ 2))) *
            (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) := by ring
      _ ≤ Kc * Kab * (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hKc0) (mul_nonneg hrp he)
  -- Step 2 and 6: the layer cake, the bound in `r`, and (8.62)
  have hconv : ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / α) (y - w)) *
      ENNReal.ofReal (G w) = ENNReal.ofReal (gaussianDecay α t (y - x)) := by
    have h := lintegral_heatKernel_mul_gaussianDecay (d := d) hα hs hτ x y
    rw [show s + τ = t by rw [hτdef]; ring] at h
    exact h
  have hLa := (hLCa s hs (fun w => ENNReal.ofReal (G w)) hGm y).1
  have hLb := (hLCb s hs (fun z => ENNReal.ofReal (F z)) hFm y).2
  beta_reduce at hLa hLb
  have hI1 : ENNReal.ofReal I = ENNReal.ofReal K1 *
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * ENNReal.ofReal (F z) := by
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal hRF (Eventually.of_forall fun z =>
      mul_nonneg (gaussianDecay_pos hs _).le (abs_nonneg _)),
      ← lintegral_const_mul' (ENNReal.ofReal K1) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [gaussianDecay_eq_mul_euclideanHeatKernel hβ hs, euclideanHeatKernel_sub_comm_822,
      ENNReal.ofReal_mul (mul_nonneg hK10 (euclideanHeatKernel_nonneg (div_pos hs hβ).le _)),
      ENNReal.ofReal_mul hK10, mul_assoc]
  have hr_bound : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
        ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ z in ball y (r * Real.sqrt s), ENNReal.ofReal (F z)) ≤
      ENNReal.ofReal (Kc * Kab) * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
          ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), ENNReal.ofReal (G w)) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (Kc * Kab)) _ ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun r (hr : 1 < r) => ?_))) (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    have hr1 : 1 ≤ r := hr.le
    have hrs : 0 < r * Real.sqrt s := mul_pos (by linarith) hsq
    have hwβ : 0 ≤ r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) :=
      mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    have hwα : 0 ≤ r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4) :=
      mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    rw [← ofReal_setAverage_ball_eq y hrs (hFB r hr1) fun _ => abs_nonneg _,
      ← ofReal_setAverage_ball_eq y hrs hGi.integrableOn hG0, ← ENNReal.ofReal_mul hwβ,
      ← ENNReal.ofReal_mul hwα, ← ENNReal.ofReal_mul (mul_nonneg hKc0 hKab0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG' : 0 ≤ ⨍ w in ball y (r * Real.sqrt s), G w := setAverage_nonneg_822 y _ hG0
    calc r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * ⨍ z in ball y (r * Real.sqrt s), F z
        ≤ r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * (Kc * r ^ (d + 1) * ⨍ w in ball y (r * Real.sqrt s), G w) :=
          mul_le_mul_of_nonneg_left (hstep r hr1) hwβ
      _ = r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * (Kc * r ^ (d + 1)) * ⨍ w in ball y (r * Real.sqrt s), G w := by
          ring
      _ ≤ Kc * Kab * (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) * ⨍ w in ball y (r * Real.sqrt s), G w :=
          mul_le_mul_of_nonneg_right (hweight r hr1) hG'
      _ = Kc * Kab * (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4) * ⨍ w in ball y (r * Real.sqrt s), G w) := by ring
  have hT : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
        ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), ENNReal.ofReal (G w)) =
      ENNReal.ofReal (1 / Ca) * ENNReal.ofReal (gaussianDecay α t (y - x)) := by
    rw [← hconv, hLa, ← mul_assoc, ← ENNReal.ofReal_mul h1Ca,
      one_div_mul_cancel hCa.ne', ENNReal.ofReal_one, one_mul]
  have hmain : ENNReal.ofReal I ≤ ENNReal.ofReal (K1 * (Cb' * ((Kc * Kab) *
      ((1 / Ca) * gaussianDecay α t (x - y))))) := by
    rw [hI1, gaussianDecay_sub_comm_822 α t x y]
    calc ENNReal.ofReal K1 *
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * ENNReal.ofReal (F z)
        ≤ ENNReal.ofReal K1 * (ENNReal.ofReal Cb' * ∫⁻ r in Ioi (1 : ℝ),
            ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
              ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ z in ball y (r * Real.sqrt s), ENNReal.ofReal (F z))) := by
          exact mul_le_mul_right hLb _
      _ ≤ ENNReal.ofReal K1 * (ENNReal.ofReal Cb' * (ENNReal.ofReal (Kc * Kab) *
            (ENNReal.ofReal (1 / Ca) * ENNReal.ofReal (gaussianDecay α t (y - x))))) := by
          rw [← hT]
          exact mul_le_mul_right (mul_le_mul_right hr_bound _) _
      _ = _ := by
          rw [ENNReal.ofReal_mul hK10, ENNReal.ofReal_mul hCb'.le,
            ENNReal.ofReal_mul (mul_nonneg hKc0 hKab0), ENNReal.ofReal_mul h1Ca]
  have hIle : I ≤ K1 * (Cb' * ((Kc * Kab) * ((1 / Ca) * gaussianDecay α t (x - y)))) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK10 (mul_nonneg hCb'.le (mul_nonneg
      (mul_nonneg hKc0 hKab0) (mul_nonneg h1Ca
        (gaussianDecay_pos (α := α) (by linarith : (0 : ℝ) < t) (x - y)).le))))).mp hmain
  -- the factor `√s τ^{-1/2} ≤ √(3/2) √(s/t)`
  have hfac : Real.sqrt s * τ ^ (-(1 : ℝ) / 2) ≤ Real.sqrt (3 / 2) * Real.sqrt (s / t) := by
    have ht : 0 < t := by linarith
    have e : τ ^ (-(1 : ℝ) / 2) = (Real.sqrt τ)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]
      norm_num
    rw [e, ← div_eq_mul_inv, ← Real.sqrt_div' s hτ.le,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 1 ≤ 3 * τ / (2 * t) := by
      rw [le_div_iff₀ (by positivity)]
      rw [hτdef]
      linarith
    rw [div_le_iff₀ hτ]
    calc s = s * 1 := (mul_one s).symm
      _ ≤ s * (3 * τ / (2 * t)) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = 3 / 2 * (s / t) * τ := by ring
  have hg0 := (gaussianDecay_pos (α := α) (by linarith : (0 : ℝ) < t) (x - y)).le
  have hss : 0 ≤ Real.sqrt (s / t) := Real.sqrt_nonneg _
  set M : ℝ := C1 * K1 * Cb' * 2 ^ (d + 2) * C65 * Kab * (1 / Ca) * gaussianDecay α t (x - y)
    with hMdef
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg hC10 hK10) hCb'.le) (by positivity)) hC65) hKab0) h1Ca) hg0
  calc |greenInitialValueApprox A P t x s y - P t x y| ≤ C1 * I := hQP
    _ ≤ C1 * (K1 * (Cb' * ((Kc * Kab) * ((1 / Ca) * gaussianDecay α t (x - y))))) :=
        mul_le_mul_of_nonneg_left hIle hC10
    _ = M * (Real.sqrt s * τ ^ (-(1 : ℝ) / 2)) := by
        rw [hKc, hMdef]
        ring
    _ ≤ M * (Real.sqrt (3 / 2) * Real.sqrt (s / t)) := mul_le_mul_of_nonneg_left hfac hM
    _ = Cd * Real.sqrt (s / t) * gaussianDecay α t (x - y) := by
        rw [hMdef, hCd]
        ring
    _ ≤ (Cd + 1) * Real.sqrt (s / t) * gaussianDecay α t (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hss) hg0

end Green

end QSH
