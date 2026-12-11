import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientCentering
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup

/-!
# The weak gradient of the heat smoothing of `v - ℓ_ξ - c` for `v ∈ A₁`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 2: the Poincaré inequality is applied on `B_{S/θ}` to
`Φ_{σS} ∗ (v_j - ℓ_{e_j})`, whose gradient is `Φ_{σS} ∗ (∇v_j - e_j)`.

* `HeatCalculusData.hasWeakGradient_heatSmooth`: under the hypotheses of the heat calculus,
  `Φ(t) ∗ f` has the weak gradient `Φ(t) ∗ g` in every set (it is differentiable with continuous
  gradient `Φ(t) ∗ g`).
* `HeatCalculusData.sub`, `HarmonicA1.heatCalculusData`, `heatCalculusData_affine`,
  `HarmonicA1.heatCalculusData_sub_affine`: the hypotheses of the heat calculus hold for
  `v - ξ·x - c` with gradient `∇v - ξ` (the potential of `v ∈ A₁` has polynomial growth and its
  gradient is Gaussian-integrable by the Caccioppoli inequality).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace HeatCalculusData

/-- **The weak gradient of the heat smoothing**: `∇(Φ(t) ∗ f) = Φ(t) ∗ g` weakly in every set. -/
theorem hasWeakGradient_heatSmooth {f : Vec d → ℝ} {g : Vec d → Vec d} (H : HeatCalculusData f g)
    {t : ℝ} (ht : 0 < t) (U : Set (Vec d)) :
    HasWeakGradient U (heatSmooth t f) (fun p j => heatSmooth t (fun y => g y j) p) := by
  have h := Lemma415Approx.hasWeakGradient_gradient_of_differentiable
    (H.differentiable_heatSmooth ht) (H.continuous_gradient_heatSmooth ht) U
  rwa [H.gradient_heatSmooth ht] at h

/-- The hypotheses of the heat calculus are stable under differences. -/
theorem sub {f₁ f₂ : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d} (H₁ : HeatCalculusData f₁ g₁)
    (H₂ : HeatCalculusData f₂ g₂) :
    HeatCalculusData (fun x => f₁ x - f₂ x) (fun x => g₁ x - g₂ x) where
  weak_gradient := hasWeakGradient_sub H₁.weak_gradient H₂.weak_gradient
  memLp_ball R hR := (H₁.memLp_ball R hR).sub (H₂.memLp_ball R hR)
  lintegral_expMask_lt_top R hR := by
    have hm₁ : AEMeasurable (fun y => ENNReal.ofReal (expMask d R y * f₁ y ^ 2)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((continuous_expMask (d := d) R).measurable.aemeasurable).mul
          (H₁.aestronglyMeasurable.aemeasurable.pow_const 2))
    calc ∫⁻ y, ENNReal.ofReal (expMask d R y * (f₁ y - f₂ y) ^ 2)
        ≤ ∫⁻ y, (2 * ENNReal.ofReal (expMask d R y * f₁ y ^ 2) +
            2 * ENNReal.ofReal (expMask d R y * f₂ y ^ 2)) := by
          refine lintegral_mono fun y => ?_
          have hm := (expMask_pos (d := d) hR y).le
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg (f₁ y + f₂ y), mul_nonneg hm (sq_nonneg (f₁ y + f₂ y))]
      _ = 2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * f₁ y ^ 2)) +
            2 * ∫⁻ y, ENNReal.ofReal (expMask d R y * f₂ y ^ 2) := by
          rw [lintegral_add_left' (hm₁.const_mul 2), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num)
            (H₁.lintegral_expMask_lt_top R hR),
          ENNReal.mul_lt_top (by norm_num) (H₂.lintegral_expMask_lt_top R hR)⟩
  integrable_grad s hs x j := by
    refine ((H₁.integrable_grad s hs x j).add (H₂.integrable_grad s hs x j)).mono'
      (((continuous_euclideanHeatKernel s).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable
          ((H₁.aestronglyMeasurable_grad j).sub (H₂.aestronglyMeasurable_grad j))))
      (Eventually.of_forall fun y => ?_)
    have hK0 := euclideanHeatKernel_nonneg (d := d) hs.le (x - y)
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (abs_nonneg _)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) hK0

end HeatCalculusData

/-- `∫_{B_ρ} f² ≤ M ρ^N` for every `ρ ≥ 1` from the same bound for every `ρ ≥ R₀`. -/
private theorem lintegral_ball_sq_le_of_ge {f : Vec d → ℝ} (N : ℕ) {M R₀ : ℝ} (hM : 0 ≤ M)
    (hR₀ : 0 < R₀)
    (hball : ∀ ρ : ℝ, R₀ ≤ ρ → IntegrableOn (fun y => f y ^ 2) (ball 0 ρ) ∧
      ∫ y in ball 0 ρ, f y ^ 2 ≤ M * ρ ^ N) :
    ∀ ρ : ℝ, 1 ≤ ρ → ∫⁻ y in ball 0 ρ, ‖f y‖ₑ ^ 2 ≤
      ENNReal.ofReal (M * (max R₀ 1) ^ N * ρ ^ N) := by
  intro ρ hρ
  set ρ' := max ρ (R₀ * ρ) with hρ'
  have hρ'R : R₀ ≤ ρ' := le_trans (by nlinarith) (le_max_right _ _)
  have hsub : ball (0 : Vec d) ρ ⊆ ball 0 ρ' := fun y (hy : euclideanNorm (y - 0) < ρ) =>
    show euclideanNorm (y - 0) < ρ' from lt_of_lt_of_le hy (le_max_left _ _)
  obtain ⟨hi, hle⟩ := hball ρ' hρ'R
  have hpt : ∀ y, ‖f y‖ₑ ^ 2 = ENNReal.ofReal (f y ^ 2) := fun y => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpt]
  calc ∫⁻ y in ball 0 ρ, ENNReal.ofReal (f y ^ 2)
      ≤ ∫⁻ y in ball 0 ρ', ENNReal.ofReal (f y ^ 2) := lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ y in ball 0 ρ', f y ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (M * ρ' ^ N) := ENNReal.ofReal_le_ofReal hle
    _ ≤ ENNReal.ofReal (M * (max R₀ 1) ^ N * ρ ^ N) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hρ0 : 0 ≤ ρ := by linarith
        have h1 : ρ' ≤ max R₀ 1 * ρ :=
          max_le (by nlinarith [le_max_right R₀ 1]) (by nlinarith [le_max_left R₀ 1])
        have h2 : ρ' ^ N ≤ (max R₀ 1 * ρ) ^ N :=
          pow_le_pow_left₀ (le_trans hρ0 (le_max_left _ _)) h1 N
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left h2 hM

/-- **An element of `A₁` satisfies the hypotheses of the heat calculus**: its potential has
`∫_{B_R} v² ≤ |B_1| R^{d+4}` for large `R`, and its gradient is Gaussian-integrable by the
Caccioppoli inequality. -/
theorem HarmonicA1.heatCalculusData {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ}
    (u : HarmonicA1 a) : HeatCalculusData u.potential u.grad where
  weak_gradient := u.weak_gradient
  memLp_ball R hR := (u.local_energy R hR).1
  lintegral_expMask_lt_top R hR := by
    obtain ⟨R₀, hR₀, hgrow⟩ := u.exists_integral_ball_sq_potential_le
    exact lintegral_expMask_mul_sq_lt_top_of_pow_growth u.aestronglyMeasurable_potential (d + 4)
      (by positivity) (lintegral_ball_sq_le_of_ge (d + 4) measureReal_nonneg hR₀ hgrow) hR
  integrable_grad s hs x j := by
    have hE := u.integrable_heatKernel_mul_euclideanSq_grad hΛ x (Real.sqrt_pos.mpr hs)
    simp only [heatKernel, Real.sq_sqrt hs.le] at hE
    refine integrable_heatKernel_mul_abs_of_sq hs (u.aestronglyMeasurable_grad_apply j) (hE.mono'
      (((continuous_euclideanHeatKernel s).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
          ((u.aestronglyMeasurable_grad_apply j).pow 2))
      (Eventually.of_forall fun y => ?_))
    have hK0 := euclideanHeatKernel_nonneg (d := d) hs.le (y - x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [euclideanSq_eq_euclideanNorm_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_component_le_euclideanNorm _ j) 2

/-- **The affine function `ξ·x - c` satisfies the hypotheses of the heat calculus.** -/
theorem heatCalculusData_affine (ξ : Vec d) (c : ℝ) :
    HeatCalculusData (fun x => dot ξ x - c) (fun _ => ξ) := by
  have hcont : Continuous fun x : Vec d => dot ξ x - c := by unfold dot; fun_prop
  set K : ℝ := d * euclideanNorm ξ with hK
  have hK0 : 0 ≤ K := by rw [hK]; unfold euclideanNorm; positivity
  have hbd : ∀ x : Vec d, |dot ξ x - c| ≤ K * euclideanNorm x + |c| := fun x =>
    (abs_sub _ _).trans (add_le_add_left (show |dot ξ x| ≤ K * euclideanNorm x by
      have := abs_dot_le_sum_mul ξ x
      rw [hK]; linarith) _)
  have hnorm : ∀ ρ : ℝ, ∀ y ∈ ball (0 : Vec d) ρ, euclideanNorm y < ρ := fun ρ y hy => by
    have h : euclideanNorm (y - 0) < ρ := hy
    rwa [sub_zero] at h
  refine ⟨hasWeakGradient_sub_const _ (hasWeakGradient_dot ξ) c, fun R hR => ?_, fun R hR => ?_,
    fun s hs x j => (integrable_euclideanHeatKernel_sub hs x).mul_const _⟩
  · have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    refine MemLp.of_bound hcont.aestronglyMeasurable (K * R + |c|)
      ((ae_restrict_iff' (measurableSet_ball 0 R)).2 (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs]
    exact (hbd y).trans (by nlinarith [hnorm R y hy])
  · refine lintegral_expMask_mul_sq_lt_top_of_pow_growth hcont.aestronglyMeasurable (d + 2)
      (M := (K + |c|) ^ 2 * volume.real (ball (0 : Vec d) 1)) (by positivity)
      (fun ρ hρ => ?_) hR
    have hρ0 : 0 < ρ := by linarith
    calc ∫⁻ y in ball 0 ρ, ‖dot ξ y - c‖ₑ ^ 2
        ≤ ∫⁻ _ in ball (0 : Vec d) ρ, ENNReal.ofReal (((K + |c|) * ρ) ^ 2) := by
          refine setLIntegral_mono' (measurableSet_ball 0 ρ) fun y hy => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
          have := hnorm ρ y hy
          refine (hbd y).trans ?_
          nlinarith [abs_nonneg c]
      _ = ENNReal.ofReal (((K + |c|) * ρ) ^ 2) * volume (ball (0 : Vec d) ρ) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((K + |c|) ^ 2 * volume.real (ball (0 : Vec d) 1) * ρ ^ (d + 2)) := by
          rw [← ofReal_measureReal (volume_ball_ne_top' 0 ρ), ← ENNReal.ofReal_mul (by positivity),
            volume_real_ball_eq_pow_mul 0 hρ0]
          congr 1
          ring

/-- **`v - ξ·x - c` satisfies the hypotheses of the heat calculus** for `v ∈ A₁`, with gradient
`∇v - ξ`. -/
theorem HarmonicA1.heatCalculusData_sub_affine {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ}
    (u : HarmonicA1 a) (ξ : Vec d) (c : ℝ) :
    HeatCalculusData (fun x => u.potential x - dot ξ x + c) (fun x => u.grad x - ξ) := by
  have h := (u.heatCalculusData hΛ).sub (heatCalculusData_affine ξ c)
  convert h using 2 with x
  ring

end QSH
