import QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianSublinearity
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareScaling
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatKernelThirdDerivative
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives

/-!
# Lemma 4.14: the gradient of `u ∗ Φ_r` for `u ∈ A₁`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.14, the first equality in the proof of (4.46), which uses
`∇(u ∗ Φ_r)(x) = ∫_{Φ_{x,r}} ∇u` for `u ∈ A₁` (a function growing at most linearly).

* `HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad`: for every coefficient field and every
  `u ∈ A₁`, the energy `Φ_{z,r} |∇u|²` is integrable. The growth condition of `A₁` gives
  `∫_{B_R} u² ≤ |B_1| R^{d+4}` for large `R`, the Caccioppoli inequality on `B_R ⊆ B_{2R}` gives
  `∫_{B_R} |∇u|² ≤ C R^{d+2}`, and the Gaussian weight is summed over dyadic shells
  (`integral_heatKernel_mul_sq_le_of_growth`).
* `HarmonicA1.gradient_heat_convolution`: `u ∗ Φ_r` is differentiable and
  `∇(u ∗ Φ_r)(x) = ∫_{Φ_{x,r}} ∇u`. The derivative is taken under the integral, dominated by the
  Gaussian bound `|∇Φ(r², ·)| ≤ C Φ(2r², ·)` shifted to a neighbourhood of `x`, and is moved onto
  `u` by the weak derivative of `u` tested against the Gaussian `Φ_{x,r}`
  (`HasWeakPartialDerivative.integral_mul_coordinateDerivative_eq`).
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Gaussian integrability under polynomial growth -/

/-- **Gaussian integrability under polynomial growth.** If `∫_{B_R} f² ≤ M R^{d+m}` for every
`R ≥ R₀`, then `Φ_t(· - x) f²` is integrable for every `t > 0` and every `x`. -/
theorem integrable_heatKernel_mul_sq_of_growth (m : ℕ) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {M R₀ : ℝ} (hM : 0 ≤ M) (hR₀ : 0 < R₀)
    (hball : ∀ R : ℝ, R₀ ≤ R → IntegrableOn (fun y => f y ^ 2) (ball 0 R) ∧
      ∫ y in ball 0 R, f y ^ 2 ≤ M * R ^ (d + m))
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel t (y - x) * f y ^ 2) := by
  set S := max (R₀ ^ 2) (max t (euclideanNorm x ^ 2)) with hS
  have hRS : R₀ ^ 2 ≤ S := le_max_left _ _
  have htS : t ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hxS : euclideanNorm x ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (le_max_right _ _))
  have hi := (integral_heatKernel_mul_sq_le_of_growth m hf hM hR₀ hball hRS hxS).1
  refine (hi.const_mul ((S / t) ^ ((d : ℝ) / 2))).mono'
    (((continuous_euclideanHeatKernel t).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul (hf.pow 2))
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg ht.le _)
    (sq_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_mul ht htS _) (sq_nonneg _)

/-- `Φ_t(x - ·) |f|` is integrable when `Φ_t(· - x) f²` is, since `|f| ≤ (f² + 1)/2`. -/
theorem integrable_heatKernel_mul_abs_of_sq {t : ℝ} (ht : 0 < t) {x : Vec d} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (h2 : Integrable (fun y => euclideanHeatKernel t (y - x) * f y ^ 2)) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * |f y|) := by
  refine ((h2.add (integrable_euclideanHeatKernel_sub ht x)).div_const 2).mono'
    (((continuous_euclideanHeatKernel t).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hf)) (Eventually.of_forall fun y => ?_)
  show _ ≤ (euclideanHeatKernel t (y - x) * f y ^ 2 + euclideanHeatKernel t (x - y)) / 2
  have hK0 := euclideanHeatKernel_nonneg (d := d) ht.le (x - y)
  have hsym : euclideanHeatKernel t (y - x) = euclideanHeatKernel t (x - y) := by
    rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (abs_nonneg _)), hsym]
  have h1 : |f y| ≤ (f y ^ 2 + 1) / 2 := by
    nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]
  calc euclideanHeatKernel t (x - y) * |f y|
      ≤ euclideanHeatKernel t (x - y) * ((f y ^ 2 + 1) / 2) :=
        mul_le_mul_of_nonneg_left h1 hK0
    _ = _ := by ring

/-! ## Growth and energy of `A₁` -/

/-- The potential of an element of `A₁` is measurable. -/
theorem HarmonicA1.aestronglyMeasurable_potential {Λ : ℝ} {a : CoefficientField d Λ}
    (u : HarmonicA1 a) : AEStronglyMeasurable u.potential volume := by
  have hU : (Set.univ : Set (Vec d)) = ⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1) := by
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm y)
    exact Set.mem_iUnion.mpr ⟨n, show euclideanNorm (y - 0) < (n : ℝ) + 1 by
      rw [sub_zero]; linarith⟩
  rw [← Measure.restrict_univ (μ := volume), hU, aestronglyMeasurable_iUnion_iff]
  exact fun n => (u.local_energy _ (by positivity)).1.aestronglyMeasurable

/-- The components of the gradient of an element of `A₁` are measurable. -/
theorem HarmonicA1.aestronglyMeasurable_grad_apply {Λ : ℝ} {a : CoefficientField d Λ}
    (u : HarmonicA1 a) (i : Fin d) : AEStronglyMeasurable (fun y => u.grad y i) volume :=
  (locallyIntegrableOn_univ.mp (u.weak_gradient i).2.1).aestronglyMeasurable

/-- **Polynomial growth of `A₁`**: there is `R₀ > 0` with `∫_{B_R} u² ≤ |B_1| R^{d+4}` for every
`R ≥ R₀`, from the growth condition `R^{-2} (⨍_{B_R} u²)^{1/2} → 0`. -/
theorem HarmonicA1.exists_integral_ball_sq_potential_le {Λ : ℝ} {a : CoefficientField d Λ}
    (u : HarmonicA1 a) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      IntegrableOn (fun y => u.potential y ^ 2) (ball 0 R) ∧
      ∫ y in ball 0 R, u.potential y ^ 2 ≤ volume.real (ball (0 : Vec d) 1) * R ^ (d + 4) := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (u.growth.eventually (Iic_mem_nhds one_pos))
  refine ⟨max R₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  refine ⟨(u.local_energy R hR0).1.integrable_sq, ?_⟩
  have hg : R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |u.potential x| ^ 2) ≤ 1 :=
    hR₁ R ((le_max_left _ _).trans hR)
  have hVpos : 0 < volume.real (ball (0 : Vec d) R) := ball_volume_pos_finite d R hR0
  have hV := volume_real_euclideanBall (d := d) R hR0
  simp only [sq_abs] at hg
  set A := ⨍ x in ball (0 : Vec d) R, u.potential x ^ 2 with hA
  have h0 : 0 ≤ A := by
    rw [hA, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hVpos.le) (integral_nonneg fun x => sq_nonneg _)
  have hz : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, sq]
  have hsq : Real.sqrt A ≤ R ^ 2 := by
    rw [hz, inv_mul_le_iff₀ (by positivity), mul_one] at hg
    exact hg
  have hA4 : A ≤ R ^ 4 := by
    calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      _ = R ^ 4 := by ring
  have hintR : ∫ x in ball (0 : Vec d) R, u.potential x ^ 2 =
      volume.real (ball (0 : Vec d) R) * A := by
    rw [hA, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
  rw [hintR, hV]
  calc R ^ d * volume.real (ball (0 : Vec d) 1) * A
      ≤ R ^ d * volume.real (ball (0 : Vec d) 1) * R ^ 4 := by gcongr
    _ = _ := by ring

/-- **The Gaussian integrability of the energy of `A₁`**, for every coefficient field: the
Caccioppoli inequality on `B_R ⊆ B_{2R}` and the growth of `A₁` give
`∫_{B_R} |∇u|² ≤ C R^{d+2}`, and the Gaussian weight is summed over dyadic shells. -/
theorem HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} (u : HarmonicA1 a) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => heatKernel z r y * euclideanSq (u.grad y)) := by
  obtain ⟨R₀, hR₀, hgrow⟩ := u.exists_integral_ball_sq_potential_le
  set V₁ := volume.real (ball (0 : Vec d) 1) with hV₁
  have hV₁0 : 0 ≤ V₁ := measureReal_nonneg
  set f : Vec d → ℝ := fun y => euclideanNorm (u.grad y) with hf
  have hs : AEStronglyMeasurable (fun y => ∑ i, u.grad y i * u.grad y i) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (u.aestronglyMeasurable_grad_apply i).mul (u.aestronglyMeasurable_grad_apply i)
  have hfm : AEStronglyMeasurable f volume := by
    show AEStronglyMeasurable (fun y => Real.sqrt (∑ i, u.grad y i * u.grad y i)) volume
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hs
  have hf2 : ∀ y, f y ^ 2 = euclideanSq (u.grad y) := fun y =>
    (euclideanSq_eq_euclideanNorm_sq _).symm
  set M := 4 * Λ * 32 ^ 2 * V₁ * 2 ^ (d + 4) with hM
  have hM0 : 0 ≤ M :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) hV₁0) (by positivity)
  have hball : ∀ R : ℝ, R₀ ≤ R → IntegrableOn (fun y => f y ^ 2) (ball 0 R) ∧
      ∫ y in ball 0 R, f y ^ 2 ≤ M * R ^ (d + 2) := by
    intro R hR
    have hR0 : 0 < R := hR₀.trans_le hR
    refine ⟨(u.local_energy R hR0).2.integrable_sq, ?_⟩
    have h2R : 0 < 2 * R := by positivity
    have hv := (u.local_energy (2 * R) h2R).1
    have hg : ∀ i, MemLp (fun x => u.grad x i) 2 (volume.restrict (ball 0 (2 * R))) := fun i =>
      (u.local_energy (2 * R) h2R).2.of_le (u.aestronglyMeasurable_grad_apply i).restrict
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm (u.grad x) from Real.sqrt_nonneg _)]
          exact abs_component_le_euclideanNorm _ i)
    have hc := caccioppoli_ball hΛ a hR0 (by linarith : R < 2 * R) hv hg
      u.weak_gradient.mono_univ u.harmonic.mono_univ 0
    have h2 := (hgrow (2 * R) (by linarith)).2
    simp only [sub_zero, show 2 * R - R = R by ring] at hc
    simp only [hf2]
    calc ∫ y in ball 0 R, euclideanSq (u.grad y)
        ≤ 4 * Λ * (32 / R) ^ 2 * ∫ x in ball 0 (2 * R), u.potential x ^ 2 := hc
      _ ≤ 4 * Λ * (32 / R) ^ 2 * (V₁ * (2 * R) ^ (d + 4)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) (sq_nonneg _))
      _ = M * R ^ (d + 2) := by
          rw [hM, div_pow, mul_pow, pow_add, pow_add, pow_add]
          field_simp
  refine (integrable_heatKernel_mul_sq_of_growth 2 hfm hM0 hR₀ hball (by positivity : 0 < r ^ 2)
    z).congr (Eventually.of_forall fun y => ?_)
  simp only [heatKernel, hf2]

/-! ## Differentiation under the integral -/

/-- `|z|² ≤ 2|z + a|² + 2|a|²`. -/
theorem euclideanSq_le_two_mul_sq_add (z a : Vec d) :
    euclideanSq z ≤ 2 * euclideanSq (z + a) + 2 * euclideanSq a := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (z i + 2 * a i)]

/-- `|v|² ≤ d` when every coordinate of `v` is at most one in absolute value. -/
theorem euclideanSq_le_of_norm_le_one {v : Vec d} (hv : ‖v‖ ≤ 1) : euclideanSq v ≤ d := by
  unfold euclideanSq dot
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h := (norm_le_pi_norm v i).trans hv
        rw [Real.norm_eq_abs] at h
        have := abs_le.mp h
        nlinarith
    _ = d := by simp

/-- **Shifting the heat kernel**: `Φ_t(z + a) ≤ 2^{d/2} e^{|a|²/(4t)} Φ_{2t}(z)`. -/
theorem euclideanHeatKernel_add_le {t : ℝ} (ht : 0 < t) (z a : Vec d) :
    euclideanHeatKernel t (z + a) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq a / (4 * t)) *
        euclideanHeatKernel (2 * t) z := by
  have h2 := euclideanHeatKernel_eq_two_mul ht z
  have hle : -euclideanSq (z + a) / (4 * t) ≤
      euclideanSq a / (4 * t) + euclideanSq z / (8 * t) + -euclideanSq z / (4 * t) := by
    have h8 : ∀ x : ℝ, x / (4 * t) = 2 * (x / (8 * t)) := fun x => by
      field_simp
      ring
    simp only [h8, neg_div]
    have := div_le_div_of_nonneg_right (euclideanSq_le_two_mul_sq_add z a)
      (by positivity : (0 : ℝ) ≤ 8 * t)
    rw [add_div, mul_div_assoc, mul_div_assoc] at this
    linarith
  have key : euclideanHeatKernel t (z + a) ≤
      Real.exp (euclideanSq a / (4 * t)) * Real.exp (euclideanSq z / (8 * t)) *
        euclideanHeatKernel t z := by
    unfold euclideanHeatKernel
    calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (z + a) / (4 * t))
        ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (euclideanSq a / (4 * t) +
          euclideanSq z / (8 * t) + -euclideanSq z / (4 * t)) := by gcongr
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have hone : Real.exp (euclideanSq z / (8 * t)) * Real.exp (-euclideanSq z / (8 * t)) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  rw [h2] at key
  calc euclideanHeatKernel t (z + a) ≤ _ := key
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq a / (4 * t)) *
          euclideanHeatKernel (2 * t) z *
          (Real.exp (euclideanSq z / (8 * t)) * Real.exp (-euclideanSq z / (8 * t))) := by ring
    _ = _ := by rw [hone, mul_one]

/-- **Differentiation of a heat convolution under Gaussian integrability**: if
`Φ_{4t}(x - ·) |w|` is integrable, then `x' ↦ ∫ Φ_t(x' - y) w(y) dy` is differentiable at `x`, with
`∂_j` given by `∫ ∂_jΦ_t(x - y) w(y) dy`. -/
theorem hasFDerivAt_heat_convolution_of_gaussian {t : ℝ} (ht : 0 < t) {w : Vec d → ℝ}
    (hwm : AEStronglyMeasurable w volume) {x : Vec d}
    (hw : Integrable (fun y => euclideanHeatKernel (2 * (2 * t)) (x - y) * |w y|)) :
    HasFDerivAt (fun x => ∫ y, euclideanHeatKernel t (x - y) * w y)
        (∫ y, w y • fderiv ℝ (euclideanHeatKernel t) (x - y)) x ∧
      ∀ j, coordinateDerivative j (fun x => ∫ y, euclideanHeatKernel t (x - y) * w y) x =
        ∫ y, coordinateDerivative j (euclideanHeatKernel t) (x - y) * w y := by
  set K := euclideanHeatKernel (d := d) t with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_euclideanHeatKernel t
  have hcontd : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  have hKc : Continuous K := continuous_euclideanHeatKernel t
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hfd : ∀ v, ‖fderiv ℝ K v‖ ≤
      d * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) * euclideanHeatKernel (2 * t) v := by
    intro v
    refine (norm_clm_le_sum_coordinate _).trans ?_
    calc ∑ j, |fderiv ℝ K v (unitVector j)|
        ≤ ∑ _j : Fin d, (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) *
            euclideanHeatKernel (2 * t) v :=
          Finset.sum_le_sum fun j _ => abs_heatGrad_le ht j v
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  set C := (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) *
    ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / (4 * (2 * t)))) with hC
  have hC0 : 0 ≤ C := by positivity
  have hbound : ∀ y, ∀ x' ∈ Metric.ball x 1, ‖w y • fderiv ℝ K (x' - y)‖ ≤
      C * (euclideanHeatKernel (2 * (2 * t)) (x - y) * |w y|) := by
    intro y x' hx'
    have ha : euclideanSq (x' - x) ≤ d :=
      euclideanSq_le_of_norm_le_one (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx').le)
    have hsh := euclideanHeatKernel_add_le h2t (x - y) (x' - x)
    rw [show x - y + (x' - x) = x' - y by abel] at hsh
    have hexp : Real.exp (euclideanSq (x' - x) / (4 * (2 * t))) ≤
        Real.exp (d / (4 * (2 * t))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ha (by positivity))
    have hΦ0 := euclideanHeatKernel_nonneg (d := d) (by positivity : (0 : ℝ) ≤ 2 * (2 * t))
      (x - y)
    have hsh' : euclideanHeatKernel (2 * t) (x' - y) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / (4 * (2 * t))) *
          euclideanHeatKernel (2 * (2 * t)) (x - y) := by
      refine hsh.trans (mul_le_mul_of_nonneg_right ?_ hΦ0)
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hc₁ : 0 ≤ (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) := by positivity
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    calc ‖fderiv ℝ K (x' - y)‖ * |w y|
        ≤ (d * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) *
            euclideanHeatKernel (2 * t) (x' - y)) * |w y| :=
          mul_le_mul_of_nonneg_right (hfd _) (abs_nonneg _)
      _ ≤ (d * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) *
            ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / (4 * (2 * t))) *
              euclideanHeatKernel (2 * (2 * t)) (x - y))) * |w y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsh' hc₁) (abs_nonneg _)
      _ = C * (euclideanHeatKernel (2 * (2 * t)) (x - y) * |w y|) := by rw [hC]; ring
  have hF : ∀ x y, HasFDerivAt (fun x => K (x - y) * w y) (w y • fderiv ℝ K (x - y)) x :=
    fun x y => by
      have h1 : HasFDerivAt (fun x => K (x - y)) (fderiv ℝ K (x - y)) x :=
        (hasFDerivAt_comp_sub y).mpr (((hK.differentiable (by simp)) (x - y)).hasFDerivAt)
      simpa [mul_comm] using h1.mul_const (w y)
  have hmeasF : ∀ x', AEStronglyMeasurable (fun y => K (x' - y) * w y) volume := fun x' =>
    (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hwm
  have htt : t ≤ 2 * (2 * t) := by linarith
  have hFint : Integrable (fun y => K (x - y) * w y) := by
    refine (hw.const_mul ((2 * (2 * t) / t) ^ ((d : ℝ) / 2))).mono' (hmeasF x)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_mul ht htt _) (abs_nonneg _)
  have hF'm : AEStronglyMeasurable (fun y => w y • fderiv ℝ K (x - y)) volume :=
    hwm.smul (hcontd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := x)
    (F := fun x y => K (x - y) * w y) (F' := fun x y => w y • fderiv ℝ K (x - y))
    (bound := fun y => C * (euclideanHeatKernel (2 * (2 * t)) (x - y) * |w y|))
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall hmeasF) hFint hF'm
    (Eventually.of_forall fun y x' hx' => hbound y x' hx') (hw.const_mul C)
    (Eventually.of_forall fun y x' _ => hF x' y)
  refine ⟨hmain, fun j => ?_⟩
  have hint : Integrable (fun y => w y • fderiv ℝ K (x - y)) :=
    (hw.const_mul C).mono' hF'm
      (Eventually.of_forall fun y => hbound y x (Metric.mem_ball_self one_pos))
  unfold coordinateDerivative
  rw [hmain.fderiv, ContinuousLinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_apply, smul_eq_mul]
  ring

/-! ## The gradient of `u ∗ Φ_r` -/

/-- **The gradient of `u ∗ Φ_r`** for `u ∈ A₁` with Gaussian-integrable energy: `u ∗ Φ_r` is
differentiable and `∇(u ∗ Φ_r)(x) = ∫_{Φ_{x,r}} ∇u`. -/
theorem HarmonicA1.gradient_heat_convolution {d : ℕ} {Λ : ℝ} {a : CoefficientField d Λ}
    (u : HarmonicA1 a)
    (hE : ∀ (z : Vec d) (r : ℝ), 0 < r →
      Integrable (fun y => heatKernel z r y * euclideanSq (u.grad y)))
    {r : ℝ} (hr : 0 < r) :
    Differentiable ℝ (fun x => ∫ y, heatKernel x r y * u.potential y) ∧
    ∀ x, gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x =
      ∫ y, heatKernel x r y • u.grad y := by
  have ht : 0 < r ^ 2 := by positivity
  have hwm := u.aestronglyMeasurable_potential
  have hgm := u.aestronglyMeasurable_grad_apply
  obtain ⟨R₀, hR₀, hgrow⟩ := u.exists_integral_ball_sq_potential_le
  -- Gaussian integrability of the potential and of the gradient
  have hwi : ∀ s : ℝ, 0 < s → ∀ x : Vec d,
      Integrable (fun y => euclideanHeatKernel s (x - y) * |u.potential y|) := fun s hs x =>
    integrable_heatKernel_mul_abs_of_sq hs hwm
      (integrable_heatKernel_mul_sq_of_growth 4 hwm measureReal_nonneg hR₀ hgrow hs x)
  have hgi : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x - y) * |u.grad y j|) := by
    intro s hs x j
    have hE' := hE x (Real.sqrt s) (Real.sqrt_pos.mpr hs)
    simp only [heatKernel, Real.sq_sqrt hs.le] at hE'
    refine integrable_heatKernel_mul_abs_of_sq hs (hgm j) (hE'.mono'
      (((continuous_euclideanHeatKernel s).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable.mul ((hgm j).pow 2))
      (Eventually.of_forall fun y => ?_))
    have hK0 := euclideanHeatKernel_nonneg (d := d) hs.le (y - x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [euclideanSq_eq_euclideanNorm_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_component_le_euclideanNorm _ j) 2
  -- the convolution form
  have hF : (fun x' => ∫ y, heatKernel x' r y * u.potential y) =
      fun x' => ∫ y, euclideanHeatKernel (r ^ 2) (x' - y) * u.potential y := by
    funext x'
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [heatKernel]
    rw [show y - x' = -(x' - y) by abel, euclideanHeatKernel_neg]
  have hD := fun x : Vec d =>
    hasFDerivAt_heat_convolution_of_gaussian ht hwm (hwi _ (by positivity) x)
  rw [hF]
  refine ⟨fun x => (hD x).1.differentiableAt, fun x => ?_⟩
  -- the test `Φ_{x,r}` and its Gaussian bounds
  set K := euclideanHeatKernel (d := d) (r ^ 2) with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_euclideanHeatKernel _
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (heatKernel x r) :=
    (contDiff_euclideanHeatKernel_top _).comp (contDiff_id.sub contDiff_const)
  have hsym : ∀ (s : ℝ) (v v' : Vec d),
      euclideanHeatKernel s (v - v') = euclideanHeatKernel s (v' - v) := fun s v v' => by
    rw [show v - v' = -(v' - v) by abel, euclideanHeatKernel_neg]
  have hψd : ∀ (l : Fin d) (y : Vec d),
      coordinateDerivative l (heatKernel x r) y = -coordinateDerivative l K (x - y) := by
    intro l y
    have h1 : HasFDerivAt (fun y => K (y - x)) (fderiv ℝ K (y - x)) y :=
      (hasFDerivAt_comp_sub x).mpr (((hK.differentiable (by simp)) (y - x)).hasFDerivAt)
    have h2 : coordinateDerivative l (heatKernel x r) y = coordinateDerivative l K (y - x) := by
      unfold coordinateDerivative
      exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (unitVector l)) h1.fderiv
    rw [h2, hKdef, heatGrad_eq, show y - x = -(x - y) by abel]
    simp only [heatGradKernel, euclideanHeatKernel_neg, Pi.neg_apply]
    ring
  have h2r : (0 : ℝ) < 2 * r ^ 2 := by positivity
  have hψb : ∀ y, |heatKernel x r y| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * r ^ 2) (x - y) := by
    intro y
    simp only [heatKernel]
    rw [abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _), hsym (r ^ 2) y x]
    have h := euclideanHeatKernel_le_mul (d := d) ht (by linarith : r ^ 2 ≤ 2 * r ^ 2) (x - y)
    rwa [show 2 * r ^ 2 / r ^ 2 = 2 by field_simp] at h
  have hψg : ∀ y, euclideanNorm (gradient (heatKernel x r) y) ≤
      Real.sqrt d * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt (r ^ 2))) *
        euclideanHeatKernel (2 * r ^ 2) (x - y) := by
    intro y
    rw [mul_assoc]
    refine euclideanNorm_le_sqrt_mul_of_abs_le fun l => ?_
    show |coordinateDerivative l (heatKernel x r) y| ≤ _
    rw [hψd, abs_neg]
    exact abs_heatGrad_le ht l (x - y)
  -- moving the derivative onto `u`
  have hint : ∀ j, Integrable (fun y => heatKernel x r y * u.grad y j) := fun j =>
    (integrable_mul_of_gaussian (hgi _ h2r x j) (hgm j)
      hψ.continuous.aestronglyMeasurable hψb).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  have hintv : ∀ j, Integrable (fun y => (heatKernel x r y • u.grad y) j) := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using hint j
  funext i
  have hweak := (u.weak_gradient i).integral_mul_coordinateDerivative_eq hψ h2r hψb hψg
    (hwi _ h2r x) (hgi _ h2r x i)
  calc gradient (fun x' => ∫ y, K (x' - y) * u.potential y) x i
      = ∫ y, coordinateDerivative i K (x - y) * u.potential y := (hD x).2 i
    _ = -∫ y, u.potential y * coordinateDerivative i (heatKernel x r) y := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hψd]
        ring
    _ = ∫ y, u.grad y i * heatKernel x r y := by rw [hweak, neg_neg]
    _ = (∫ y, heatKernel x r y • u.grad y) i := by
        rw [eval_integral hintv i]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        ring

end QSH
