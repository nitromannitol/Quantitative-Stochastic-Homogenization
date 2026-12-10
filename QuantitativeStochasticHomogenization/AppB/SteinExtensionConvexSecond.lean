import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexDeriv
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# Proposition B.14 on convex domains: the moment term, by Poincaré on the cubes of the samples

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28487-28505: citation of Stein;
statement), the extension theorem. Filled gap: the book gives no proof and cites Stein, Chapter VI.
The construction versus Stein's weight `ψ`: see the Filled gap note of
`AppB/SteinExtensionConvex.lean`. Plan row X4, the step after
`AppB/SteinExtensionConvexDeriv.lean`: the term of the second derivatives that multiplies
`∇²δ = O(1/δ)` through `Dρ`, the moment average

  `B^k_λ h(x) = ∫ φ(w) w_k h(c_λ(x) + ρ(x) w) dw`,

is small because `∫ φ(w) w_k dw = 0`: subtracting the average `m` of `h` on the cube
`{|y - c_λ(x)|_∞ < ρ(x)}` of the samples, `(B^k_λ h)² ≤ ∫ φ (h(c + ρ w) - m)²`, and the Poincaré
inequality on that cube (`setIntegral_sq_sub_setAverage_le`, (1.43)) gives
`(B^k_λ h / δ)² ≤ C ρ^{-d} ∫_{cube} |Dh|²`. The kernel bound for the cubes
(`exists_lintegral_steinRegion_cube_le`) then gives `∫_T (B^k_λ h/δ)² ≤ C ∫_U |Dh|²`.

* `steinMoment`: `B^k_λ h`.
* `sq_integral_steinBump_mul_apply_le`: `(∫ φ w_k g)² ≤ ∫ φ (g - m)²` for every `m`.
* `ofReal_sq_steinMoment_div_le`: the pointwise bound on `T`.
* `exists_lintegral_steinRegion_sq_steinMoment_div_le`: the bound in `L²(T)`.

The gradient of `2 A_1 u - A_2 u` outside `Ū` and its singular coefficient:
* `fderiv_steinAvg_apply`, `fderiv_steinRaw_apply`: for `u ∈ C¹` with bounded derivative,
  `D(2 A_1 u - A_2 u)(x) v = (2 A_1 - A_2)(∂_v u) - (4/r) δ (A_1 - A_2)(∂_v u) + (Dδ(x) v) P(x)`,
  where `P = steinNormalCoeff` collects the terms of `Dc_λ` and `Dρ` along `Dδ`. Only `Dδ` has a
  singular derivative (`|D²δ| ≤ 2/δ`), so the second derivatives need `P/δ ∈ L²(T)`.
* `sq_steinNormalCoeff_div_le`, `exists_lintegral_steinRegion_sq_steinNormalCoeff_div_le`: for
  `u ∈ C²`, `∫_T (P/δ)² ≤ C ∫_U ‖D²u‖²`. `P` is a sum of the differences `(A_1 - A_2)(∂_k u)`
  (`∑ c_λ λ = 0`; the segment bound of `AppB/SteinExtensionConvexDeriv.lean`) and of the moment
  averages `B^k_λ(∂_k u)` (`∫ φ w = 0`; Poincaré above).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The moment average `B^k_λ h(x) = ∫ φ(w) w_k h(c_λ(x) + ρ(x) w) dw`. -/
def steinMoment (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (k : Fin d) (h : Vec d → ℝ)
    (x : Vec d) : ℝ :=
  steinAvgW U a r lam (fun w => steinBump d w * w k) h x

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

/-! ## Preliminaries -/

/-- A `C¹` function has its gradient as weak gradient in every set. -/
private theorem hasWeakGradient_gradient_of_contDiff_sc {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (V : Set (Vec d)) : HasWeakGradient V f (gradient f) := by
  intro j
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hgj : Continuous (fun x => gradient f x j) := by
    show Continuous fun x => fderiv ℝ f x (unitVector j)
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgj.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  have hψc : Continuous ψ := hψ.1.continuous
  have hdψ := isSpatialTest_coordinateDerivative hψ j
  have hdψc : Continuous (coordinateDerivative j ψ) := hdψ.1.continuous
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d))) (f := f) (g := ψ) (v := unitVector j)
    ((hgj.mul hψc).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hf.continuous.mul hdψc).integrable_of_hasCompactSupport hdψ.2.1.mul_left)
    ((hf.continuous.mul hψc).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hfd x) (fun x _ => hψ.1.differentiable (by simp) x)
  have hU1 : ∫ x in V, f x * coordinateDerivative j ψ x =
      ∫ x, f x * coordinateDerivative j ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hdψ.2.2 h)), mul_zero]
  have hU2 : ∫ x in V, gradient f x j * ψ x = ∫ x, gradient f x j * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h)), mul_zero]
  rw [hU1, hU2]
  exact hibp

private theorem norm_unitVector_le_sc (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases hj : j = i
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]

private theorem norm_le_euclideanNorm_sd' (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

/-- `|∇h|² ≤ d ‖Dh‖²`. -/
theorem euclideanSq_gradient_le_card_mul_sq_norm_fderiv (h : Vec d → ℝ) (y : Vec d) :
    euclideanSq (gradient h y) ≤ d * ‖fderiv ℝ h y‖ ^ 2 := by
  have hi : ∀ i, gradient h y i * gradient h y i ≤ ‖fderiv ℝ h y‖ ^ 2 := fun i => by
    have h1 : |gradient h y i| ≤ ‖fderiv ℝ h y‖ := by
      show |fderiv ℝ h y (unitVector i)| ≤ _
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_unitVector_le_sc i))
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc euclideanSq (gradient h y) = ∑ i, gradient h y i * gradient h y i := rfl
    _ ≤ ∑ _i : Fin d, ‖fderiv ℝ h y‖ ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = d * ‖fderiv ℝ h y‖ ^ 2 := by simp

/-- The cube `□_{2ρ}(c)` is the ball of radius `ρ` of the norm of `Vec d`. -/
theorem cube_two_mul_eq_ball (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    cube c (2 * ρ) = Metric.ball c ρ := by
  ext y
  rw [Metric.mem_ball, dist_pi_lt_iff hρ]
  show (∀ i, |y i - c i| < 2 * ρ / 2) ↔ ∀ i, dist (y i) (c i) < ρ
  rw [show 2 * ρ / 2 = ρ by ring]
  simp only [Real.dist_eq]

/-! ## The moment term -/

/-- **The moment of `φ` against a continuous `g`**: since `∫ φ(w) w_k dw = 0` and `|w_k| < 1` on
the support of `φ`, `(∫ φ(w) w_k g(w) dw)² ≤ ∫ φ(w) (g(w) - m)² dw` for every `m`. -/
theorem sq_integral_steinBump_mul_apply_le (k : Fin d) {g : Vec d → ℝ} (hg : Continuous g)
    (m : ℝ) :
    (∫ w, steinBump d w * w k * g w) ^ 2 ≤ ∫ w, steinBump d w * (g w - m) ^ 2 := by
  have hk : Continuous fun w : Vec d => w k := continuous_apply k
  have i1 : Integrable fun w => steinBump d w * w k * g w :=
    ((continuous_steinBump.mul hk).mul hg).integrable_of_hasCompactSupport
      (hasCompactSupport_steinBump.mul_right.mul_right)
  have i2 : Integrable fun w => steinBump d w * w k * m :=
    ((continuous_steinBump.mul hk).mul continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_steinBump.mul_right.mul_right)
  have i3 : Integrable fun w => steinBump d w * |g w - m| :=
    (continuous_steinBump.mul (hg.sub continuous_const).abs).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  have i4 : Integrable fun w => steinBump d w * |g w - m| ^ 2 :=
    (continuous_steinBump.mul ((hg.sub continuous_const).abs.pow 2)).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  have e : ∫ w, steinBump d w * w k * g w = ∫ w, steinBump d w * w k * (g w - m) := by
    have h0 : ∫ w, steinBump d w * w k * m = 0 := by
      rw [integral_mul_const, integral_steinBump_mul_apply k, zero_mul]
    have e' : (fun w => steinBump d w * w k * (g w - m)) =
        fun w => steinBump d w * w k * g w - steinBump d w * w k * m := by
      funext w
      ring
    rw [e', integral_sub i1 i2, h0, sub_zero]
  have hab : |∫ w, steinBump d w * w k * g w| ≤ ∫ w, steinBump d w * |g w - m| := by
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i3 (ae_of_all _ fun w => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (steinBump_nonneg w)]
    by_cases hw : steinBump d w = 0
    · rw [hw]
      simp
    have hwk : |w k| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w k).trans (norm_lt_one_of_steinBump_ne_zero hw).le
    have := mul_le_mul_of_nonneg_left hwk (steinBump_nonneg w)
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hI0 : 0 ≤ ∫ w, steinBump d w * |g w - m| :=
    integral_nonneg fun w => mul_nonneg (steinBump_nonneg w) (abs_nonneg _)
  calc (∫ w, steinBump d w * w k * g w) ^ 2 = |∫ w, steinBump d w * w k * g w| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∫ w, steinBump d w * |g w - m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
    _ ≤ ∫ w, steinBump d w * |g w - m| ^ 2 := sq_integral_steinBump_mul_le i4
    _ = ∫ w, steinBump d w * (g w - m) ^ 2 := by simp only [sq_abs]

/-- **Poincaré on the cube of the samples**: for `h ∈ C¹`, `ρ > 0` and the average `m` of `h` on
`{|y - c|_∞ < ρ}`, `∫_{cube} (h - m)² ≤ 4 C_P d ρ² ∫_{cube} ‖Dh‖²`, in `ℝ≥0∞`. -/
theorem lintegral_ball_sq_sub_setAverage_le {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) (c : Vec d)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y in Metric.ball c ρ, ENNReal.ofReal ((h y - ⨍ z in Metric.ball c ρ, h z) ^ 2) ≤
      ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2 * d) *
        ∫⁻ y in Metric.ball c ρ, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
  have hgc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hgrad : Continuous (gradient h) := continuous_pi fun i => by
    show Continuous fun x => fderiv ℝ h x (unitVector i)
    exact hgc.clm_apply continuous_const
  have : IsFiniteMeasure (volume.restrict (Metric.ball c ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hK := isCompact_closedBall c ρ
  have hint : ∀ {f : Vec d → ℝ}, Continuous f → IntegrableOn f (Metric.ball c ρ) := fun hf =>
    (hf.continuousOn.integrableOn_compact hK).mono_set Metric.ball_subset_closedBall
  have hmem : ∀ {E : Type} [NormedAddCommGroup E] {f : Vec d → E}, Continuous f →
      MemLp f 2 (volume.restrict (Metric.ball c ρ)) := fun {E} _ {f} hf => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable B
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy =>
        hB y (Metric.ball_subset_closedBall hy))
  have hH1 : H1 (cube c (2 * ρ)) h (gradient h) := by
    rw [cube_two_mul_eq_ball c hρ]
    exact ⟨hmem hh.continuous, hmem hgrad, hasWeakGradient_gradient_of_contDiff_sc hh _⟩
  have hP := setIntegral_sq_sub_setAverage_le c (by linarith : 0 < 2 * ρ) hH1
  rw [cube_two_mul_eq_ball c hρ] at hP
  have hc1 : Continuous fun y => (h y - ⨍ z in Metric.ball c ρ, h z) ^ 2 :=
    (hh.continuous.sub continuous_const).pow 2
  have hc2 : Continuous fun y => euclideanSq (gradient h y) := by
    show Continuous fun y => ∑ i, gradient h y i * gradient h y i
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hgrad).mul ((continuous_apply i).comp hgrad)
  have hCP := cubePoincareConstant_nonneg d
  rw [← ofReal_integral_eq_lintegral_ofReal (hint hc1) (ae_of_all _ fun _ => sq_nonneg _)]
  calc ENNReal.ofReal (∫ y in Metric.ball c ρ, (h y - ⨍ z in Metric.ball c ρ, h z) ^ 2)
      ≤ ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2 *
          ∫ y in Metric.ball c ρ, euclideanSq (gradient h y)) := ENNReal.ofReal_le_ofReal hP
    _ = ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2) *
          ∫⁻ y in Metric.ball c ρ, ENNReal.ofReal (euclideanSq (gradient h y)) := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (hint hc2)
          (ae_of_all _ fun y => by
            show 0 ≤ ∑ i, gradient h y i * gradient h y i
            exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    _ ≤ ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2) *
          ∫⁻ y in Metric.ball c ρ, ENNReal.ofReal d * ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
        refine mul_le_mul_right (lintegral_mono fun y => ?_) _
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        exact ENNReal.ofReal_le_ofReal (euclideanSq_gradient_le_card_mul_sq_norm_fderiv h y)
    _ = ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2 * d) *
          ∫⁻ y in Metric.ball c ρ, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **The pointwise bound of the moment term** on `T`:
`(B^k_λ h(x)/δ(x))² ≤ C ρ(x)^{-d} ∫_{|y - c_λ(x)|_∞ < ρ(x)} ‖Dh‖²`, `C` depending on `d` only. -/
theorem ofReal_sq_steinMoment_div_le (hne : U.Nonempty) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h)
    {M : ℝ} (hM : ∀ w : Vec d, |steinBump d w| ≤ M) (lam : ℝ) (k : Fin d) {x : Vec d}
    (hx : x ∉ closure U) :
    ENNReal.ofReal ((steinMoment U a r lam k h x / euclideanInfDist U x) ^ 2) ≤
      ENNReal.ofReal (M * (cubePoincareConstant d * 4 * d) / (2 * d + 2) ^ 2) *
        (ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
          ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator
            (fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) y) := by
  have hd2 : (0 : ℝ) < 2 * d + 2 := by positivity
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hx
  have hρ : 0 < steinRadius U x := div_pos hδ0 hd2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hCP := cubePoincareConstant_nonneg d
  generalize hc : steinCenter U a r lam x = c
  have hδ : euclideanInfDist U x = (2 * d + 2) * steinRadius U x := by
    rw [steinRadius, mul_div_cancel₀ _ hd2.ne']
  generalize hρdef : steinRadius U x = ρ at hρ hδ
  set m := ⨍ z in Metric.ball c ρ, h z with hm
  have hgc : Continuous fun w : Vec d => h (c + ρ • w) := hh.continuous.comp (by fun_prop)
  have hB : steinMoment U a r lam k h x = ∫ w, steinBump d w * w k * h (c + ρ • w) := by
    rw [steinMoment, steinAvgW, hc, hρdef]
  have h1 := sq_integral_steinBump_mul_apply_le k hgc m
  rw [← hB] at h1
  have hiJ : Integrable fun w => steinBump d w * (h (c + ρ • w) - m) ^ 2 :=
    (continuous_steinBump.mul ((hgc.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  -- the change of variables and Poincaré
  have h2 : ENNReal.ofReal (steinMoment U a r lam k h x ^ 2) ≤
      ENNReal.ofReal M * ENNReal.ofReal ((ρ ^ d)⁻¹) *
        (ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2 * d) *
          ∫⁻ y, (Metric.ball c ρ).indicator (fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) y) := by
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hiJ (ae_of_all _ fun w =>
      mul_nonneg (steinBump_nonneg w) (sq_nonneg _))]
    have e : ∀ w : Vec d, ENNReal.ofReal (steinBump d w * (h (c + ρ • w) - m) ^ 2) =
        ENNReal.ofReal (steinBump d w) *
          (fun y => ENNReal.ofReal ((h y - m) ^ 2)) (c + ρ • w) := fun w =>
      ENNReal.ofReal_mul (steinBump_nonneg w)
    rw [lintegral_congr e]
    refine (lintegral_steinBump_mul_comp_le (fun y => ENNReal.ofReal ((h y - m) ^ 2)) c hρ
      hM).trans (mul_le_mul_right ?_ _)
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
      lintegral_indicator Metric.isOpen_ball.measurableSet]
    exact lintegral_ball_sq_sub_setAverage_le hh c hρ
  -- the constants
  rw [div_pow, div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _))]
  have hP0 : 0 ≤ cubePoincareConstant d * (2 * ρ) ^ 2 * d := by positivity
  have hδi : 0 ≤ (euclideanInfDist U x ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  have hρi : 0 ≤ (ρ ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hρ.le d)
  have hX : (euclideanInfDist U x ^ 2)⁻¹ * M * (cubePoincareConstant d * (2 * ρ) ^ 2 * d) =
      M * (cubePoincareConstant d * 4 * d) / (2 * d + 2) ^ 2 := by
    rw [hδ]
    field_simp
    ring
  calc ENNReal.ofReal (euclideanInfDist U x ^ 2)⁻¹ *
        ENNReal.ofReal (steinMoment U a r lam k h x ^ 2)
      ≤ ENNReal.ofReal (euclideanInfDist U x ^ 2)⁻¹ * (ENNReal.ofReal M *
          ENNReal.ofReal ((ρ ^ d)⁻¹) * (ENNReal.ofReal (cubePoincareConstant d * (2 * ρ) ^ 2 * d) *
          ∫⁻ y, (Metric.ball c ρ).indicator (fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) y)) :=
        mul_le_mul_right h2 _
    _ = ENNReal.ofReal ((euclideanInfDist U x ^ 2)⁻¹ * M *
          (cubePoincareConstant d * (2 * ρ) ^ 2 * d)) * (ENNReal.ofReal ((ρ ^ d)⁻¹) *
          ∫⁻ y, (Metric.ball c ρ).indicator (fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) y) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hδi hM0), ENNReal.ofReal_mul hδi]
        ring
    _ = _ := by rw [hX]

/-- **The moment term in `L²(T)`**: for `h ∈ C¹`, `λ ∈ [1, 2]` and every `k`,
`∫_T (B^k_λ h / δ)² ≤ C ∫_U ‖Dh‖²`. -/
theorem exists_lintegral_steinRegion_sq_steinMoment_div_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → lam ≤ 2 → ∀ k : Fin d, ∀ h : Vec d → ℝ,
      ContDiff ℝ 1 h →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal
          ((steinMoment U a r lam k h x / euclideanInfDist U x) ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
  obtain ⟨M, hM⟩ := exists_abs_steinBump_le (d := d)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨C, hC, hK⟩ := exists_lintegral_steinRegion_cube_le hU hUo hne hr ha hR
  have hCP := cubePoincareConstant_nonneg d
  set K0 : ℝ := M * (cubePoincareConstant d * 4 * d) / (2 * d + 2) ^ 2 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨K0 * C, mul_nonneg hK00 hC, fun lam h1 h2 k h hh => ?_⟩
  have hFm : Measurable fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) :=
    (((hh.continuous_fderiv one_ne_zero).norm.pow 2).measurable).ennreal_ofReal
  calc ∫⁻ x in steinRegion U r, ENNReal.ofReal
        ((steinMoment U a r lam k h x / euclideanInfDist U x) ^ 2)
      ≤ ∫⁻ x in steinRegion U r, ENNReal.ofReal K0 *
          (ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
            ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator
              (fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) y) :=
        setLIntegral_mono' (measurableSet_steinRegion U r) fun x hx =>
          ofReal_sq_steinMoment_div_le hne hh hM lam k hx.1
    _ = ENNReal.ofReal K0 * ∫⁻ x in steinRegion U r,
          ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
            ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator
              (fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K0 * (ENNReal.ofReal C *
          ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)) :=
        mul_le_mul_right (hK lam h1 h2 _ hFm) _
    _ = ENNReal.ofReal (K0 * C) * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hK00]

/-! ## The coefficient of `Dδ` in the gradient, divided by `δ` -/

theorem measurable_steinAvgW (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) {ψ u : Vec d → ℝ}
    (hψ : Continuous ψ) (hu : Measurable u) : Measurable (steinAvgW U a r lam ψ u) := by
  have hcc := continuous_steinCenter U a r lam
  have hρc := continuous_steinRadius U
  have hm : StronglyMeasurable (Function.uncurry fun x w : Vec d =>
      ψ w * u (steinCenter U a r lam x + steinRadius U x • w)) :=
    ((hψ.measurable.comp measurable_snd).mul (hu.comp
      ((hcc.comp continuous_fst).add
        ((hρc.comp continuous_fst).smul continuous_snd)).measurable)).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (Vec d))) hm).measurable

/-- A directional derivative `∂_v u` of `u ∈ C²` is `C¹`. -/
theorem contDiff_fderiv_apply {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) (v : Vec d) :
    ContDiff ℝ 1 fun y => fderiv ℝ u y v :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- `‖D(∂_v u)‖ ≤ ‖D²u‖ ‖v‖`. -/
theorem norm_fderiv_fderiv_apply_le {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) (v y : Vec d) :
    ‖fderiv ℝ (fun y => fderiv ℝ u y v) y‖ ≤ ‖fderiv ℝ (fderiv ℝ u) y‖ * ‖v‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  rw [h.fderiv, ContinuousLinearMap.comp_zero, zero_add]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])

/-- The coefficient of `Dδ(x) v` in `D(2 A_1 u - A_2 u)(x) v` (outside `Ū`):
`P(x) = -(4/r) ∑_k (x - a)_k (A_1 - A_2)(∂_k u)(x)
  + (2d + 2)^{-1} ∑_k (2 B^k_1 - B^k_2)(∂_k u)(x)`. -/
def steinNormalCoeff (U : Set (Vec d)) (a : Vec d) (r : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  -(4 / r) * ∑ k, (x - a) k * (steinAvg U a r 1 (fun y => fderiv ℝ u y (unitVector k)) x -
      steinAvg U a r 2 (fun y => fderiv ℝ u y (unitVector k)) x) +
    ((2 : ℝ) * d + 2)⁻¹ * ∑ k, (2 * steinMoment U a r 1 k (fun y => fderiv ℝ u y (unitVector k)) x -
      steinMoment U a r 2 k (fun y => fderiv ℝ u y (unitVector k)) x)

private theorem sq_sum_le_sd (f : Fin d → ℝ) : (∑ k, f k) ^ 2 ≤ d * ∑ k, f k ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  simpa using this

/-- The pointwise bound of `P/δ` on `T` by the three families of `L²(T)` quantities. -/
theorem sq_steinNormalCoeff_div_le (hU : Convex ℝ U) (hne : U.Nonempty) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) (u : Vec d → ℝ) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) :
    (steinNormalCoeff U a r u x / euclideanInfDist U x) ^ 2 ≤
      2 * d * ((4 / r) ^ 2 * (r / 8 + R₀) ^ 2 + 8) * ∑ k,
        (((steinAvg U a r 1 (fun y => fderiv ℝ u y (unitVector k)) x -
            steinAvg U a r 2 (fun y => fderiv ℝ u y (unitVector k)) x) / euclideanInfDist U x) ^ 2 +
          (steinMoment U a r 1 k (fun y => fderiv ℝ u y (unitVector k)) x /
            euclideanInfDist U x) ^ 2 +
          (steinMoment U a r 2 k (fun y => fderiv ℝ u y (unitVector k)) x /
            euclideanInfDist U x) ^ 2) := by
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hx
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_sd' _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith))
  generalize hδ' : euclideanInfDist U x = δ at hδ0 ⊢
  set Q : Fin d → ℝ := fun k => (steinAvg U a r 1 (fun y => fderiv ℝ u y (unitVector k)) x -
    steinAvg U a r 2 (fun y => fderiv ℝ u y (unitVector k)) x) / δ with hQ
  set B1 : Fin d → ℝ := fun k => steinMoment U a r 1 k (fun y => fderiv ℝ u y (unitVector k)) x / δ
    with hB1
  set B2 : Fin d → ℝ := fun k => steinMoment U a r 2 k (fun y => fderiv ℝ u y (unitVector k)) x / δ
    with hB2
  set X : ℝ := ∑ k, (x - a) k * Q k with hX
  set Y : ℝ := ∑ k, (2 * B1 k - B2 k) with hY
  have he : steinNormalCoeff U a r u x / δ = -(4 / r) * X + ((2 : ℝ) * d + 2)⁻¹ * Y := by
    simp only [steinNormalCoeff, hX, hY, hQ, hB1, hB2, add_div, mul_div_assoc, Finset.sum_div]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  have hc : ((2 : ℝ) * d + 2)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hX2 : X ^ 2 ≤ d * ((r / 8 + R₀) ^ 2 * ∑ k, Q k ^ 2) := by
    refine (sq_sum_le_sd _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    have hk : |(x - a) k| ≤ r / 8 + R₀ :=
      (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - a) k :
        |(x - a) k| ≤ ‖x - a‖).trans hxa
    have := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hY2 : Y ^ 2 ≤ d * ∑ k, (8 * B1 k ^ 2 + 2 * B2 k ^ 2) := by
    refine (sq_sum_le_sd _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (2 * B1 k + B2 k)]
  have hS : 0 ≤ ∑ k, (Q k ^ 2 + B1 k ^ 2 + B2 k ^ 2) :=
    Finset.sum_nonneg fun k _ => by positivity
  have hsplit : ∑ k, (Q k ^ 2 + B1 k ^ 2 + B2 k ^ 2) =
      ∑ k, Q k ^ 2 + ∑ k, B1 k ^ 2 + ∑ k, B2 k ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hQs : 0 ≤ ∑ k, Q k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hB1s : 0 ≤ ∑ k, B1 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hB2s : 0 ≤ ∑ k, B2 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hY2' : Y ^ 2 ≤ d * (8 * ∑ k, B1 k ^ 2 + 2 * ∑ k, B2 k ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact hY2
  rw [he]
  have hdd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : 0 ≤ (4 / r) ^ 2 := sq_nonneg _
  have hR2 : 0 ≤ (r / 8 + R₀) ^ 2 := sq_nonneg _
  have hab : (-(4 / r) * X + ((2 : ℝ) * d + 2)⁻¹ * Y) ^ 2 ≤
      2 * ((4 / r) ^ 2 * X ^ 2) + 2 * (((2 : ℝ) * d + 2)⁻¹ ^ 2 * Y ^ 2) := by
    nlinarith [sq_nonneg (-(4 / r) * X - ((2 : ℝ) * d + 2)⁻¹ * Y)]
  have hY3 : ((2 : ℝ) * d + 2)⁻¹ ^ 2 * Y ^ 2 ≤ Y ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hc
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hX2 h4, mul_nonneg h4 (mul_nonneg hdd (mul_nonneg hR2 hQs)),
    mul_nonneg hdd hB1s, mul_nonneg hdd hB2s, mul_nonneg (mul_nonneg hdd hR2) hQs,
    mul_nonneg (mul_nonneg hdd h4) (mul_nonneg hR2 hQs), mul_nonneg hdd hQs,
    mul_nonneg (mul_nonneg hdd h4) hB1s, mul_nonneg (mul_nonneg hdd h4) hB2s,
    mul_nonneg (mul_nonneg hdd h4) (mul_nonneg hR2 hB1s),
    mul_nonneg (mul_nonneg hdd h4) (mul_nonneg hR2 hB2s), mul_nonneg (mul_nonneg hdd hR2) hB1s,
    mul_nonneg (mul_nonneg hdd hR2) hB2s]

/-- **The coefficient of `Dδ`, divided by `δ`, in `L²(T)`**: for `u ∈ C²`,
`∫_T (P/δ)² ≤ C ∫_U ‖D²u‖²`. The two parts of `P` cancel the singular factor `1/δ` through
`∑ c_λ λ = 0` (the segment, `exists_lintegral_steinRegion_sq_steinAvg_sub_div_le`) and through
`∫ φ w = 0` (Poincaré, `exists_lintegral_steinRegion_sq_steinMoment_div_le`). -/
theorem exists_lintegral_steinRegion_sq_steinNormalCoeff_div_le (hU : Convex ℝ U)
    (hUo : IsOpen U) (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, ContDiff ℝ 2 u →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal
          ((steinNormalCoeff U a r u x / euclideanInfDist U x) ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2) := by
  obtain ⟨C1, hC1, hK1⟩ := exists_lintegral_steinRegion_sq_steinAvg_sub_div_le hU hUo hne hr ha hR
  obtain ⟨C2, hC2, hK2⟩ := exists_lintegral_steinRegion_sq_steinMoment_div_le hU hUo hne hr ha hR
  set α : ℝ := 2 * d * ((4 / r) ^ 2 * (r / 8 + R₀) ^ 2 + 8) with hα
  have hα0 : 0 ≤ α := by positivity
  refine ⟨α * (d * (C1 + 2 * C2)), by positivity, fun u hu => ?_⟩
  set I := ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2) with hI
  have hδm : Measurable (euclideanInfDist U) := (continuous_euclideanInfDist U).measurable
  -- the derivatives `∂_k u`
  have hk1 : ∀ k : Fin d, ContDiff ℝ 1 fun y => fderiv ℝ u y (unitVector k) := fun k =>
    contDiff_fderiv_apply hu _
  have hkm : ∀ k : Fin d, Measurable fun y => fderiv ℝ u y (unitVector k) := fun k =>
    (hk1 k).continuous.measurable
  have hkI : ∀ k : Fin d, ∫⁻ y in U, ENNReal.ofReal
      (‖fderiv ℝ (fun y => fderiv ℝ u y (unitVector k)) y‖ ^ 2) ≤ I := fun k =>
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_fderiv_fderiv_apply_le hu _ y).trans
        (mul_le_of_le_one_right (by positivity) (norm_unitVector_le_sc k))) 2)
  -- the three families
  set E : Fin d → Vec d → ℝ≥0∞ := fun k x =>
    ENNReal.ofReal (((steinAvg U a r 1 (fun y => fderiv ℝ u y (unitVector k)) x -
        steinAvg U a r 2 (fun y => fderiv ℝ u y (unitVector k)) x) / euclideanInfDist U x) ^ 2) +
      ENNReal.ofReal ((steinMoment U a r 1 k (fun y => fderiv ℝ u y (unitVector k)) x /
        euclideanInfDist U x) ^ 2) +
      ENNReal.ofReal ((steinMoment U a r 2 k (fun y => fderiv ℝ u y (unitVector k)) x /
        euclideanInfDist U x) ^ 2) with hE
  have hψ : ∀ k : Fin d, Continuous fun w : Vec d => steinBump d w * w k := fun k =>
    continuous_steinBump.mul (continuous_apply k)
  have hm1 : ∀ k : Fin d, Measurable fun x => ENNReal.ofReal
      (((steinAvg U a r 1 (fun y => fderiv ℝ u y (unitVector k)) x -
        steinAvg U a r 2 (fun y => fderiv ℝ u y (unitVector k)) x) / euclideanInfDist U x) ^ 2) :=
    fun k => ((((measurable_steinAvg U a r 1 (hkm k)).sub
      (measurable_steinAvg U a r 2 (hkm k))).div hδm).pow_const 2).ennreal_ofReal
  have hm2 : ∀ (k : Fin d) (lam : ℝ), Measurable fun x => ENNReal.ofReal
      ((steinMoment U a r lam k (fun y => fderiv ℝ u y (unitVector k)) x /
        euclideanInfDist U x) ^ 2) :=
    fun k lam => (((measurable_steinAvgW U a r lam (hψ k) (hkm k)).div hδm).pow_const
      2).ennreal_ofReal
  have hEm : ∀ k, Measurable (E k) := fun k => ((hm1 k).add (hm2 k 1)).add (hm2 k 2)
  have hpt : ∀ x ∈ steinRegion U r, ENNReal.ofReal
      ((steinNormalCoeff U a r u x / euclideanInfDist U x) ^ 2) ≤
      ENNReal.ofReal α * ∑ k, E k x := fun x hx => by
    refine (ENNReal.ofReal_le_ofReal
      (sq_steinNormalCoeff_div_le hU hne hR u hx.1 hx.2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hα0, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hEk : ∀ k, ∫⁻ x in steinRegion U r, E k x ≤ ENNReal.ofReal (C1 + 2 * C2) * I := fun k => by
    simp only [hE]
    have hmA : Measurable fun x => ENNReal.ofReal
        (((steinAvg U a r 1 (fun y => fderiv ℝ u y (unitVector k)) x -
          steinAvg U a r 2 (fun y => fderiv ℝ u y (unitVector k)) x) / euclideanInfDist U x) ^ 2) +
        ENNReal.ofReal ((steinMoment U a r 1 k (fun y => fderiv ℝ u y (unitVector k)) x /
          euclideanInfDist U x) ^ 2) := (hm1 k).add (hm2 k 1)
    rw [lintegral_add_left hmA, lintegral_add_left (hm1 k)]
    calc _ ≤ ENNReal.ofReal C1 * I + ENNReal.ofReal C2 * I + ENNReal.ofReal C2 * I := by
          gcongr
          · exact (hK1 _ (hk1 k)).trans (mul_le_mul_right (hkI k) _)
          · exact (hK2 1 le_rfl one_le_two k _ (hk1 k)).trans (mul_le_mul_right (hkI k) _)
          · exact (hK2 2 one_le_two le_rfl k _ (hk1 k)).trans (mul_le_mul_right (hkI k) _)
      _ = ENNReal.ofReal (C1 + 2 * C2) * I := by
          rw [ENNReal.ofReal_add hC1 (by positivity), ENNReal.ofReal_mul (by norm_num)]
          norm_num
          ring
  calc ∫⁻ x in steinRegion U r, ENNReal.ofReal
        ((steinNormalCoeff U a r u x / euclideanInfDist U x) ^ 2)
      ≤ ∫⁻ x in steinRegion U r, ENNReal.ofReal α * ∑ k, E k x :=
        setLIntegral_mono' (measurableSet_steinRegion U r) hpt
    _ = ENNReal.ofReal α * ∑ k, ∫⁻ x in steinRegion U r, E k x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun k _ => hEm k]
    _ ≤ ENNReal.ofReal α * ∑ _k : Fin d, ENNReal.ofReal (C1 + 2 * C2) * I :=
        mul_le_mul_right (Finset.sum_le_sum fun k _ => hEk k) _
    _ = ENNReal.ofReal (α * (d * (C1 + 2 * C2))) * I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul hα0, ENNReal.ofReal_mul (Nat.cast_nonneg d),
          ENNReal.ofReal_natCast]
        ring

/-! ## The gradient of Stein's combination: the coefficient of `Dδ` -/

private theorem clm_apply_eq_sum_sd (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = ∑ k, v k * L (unitVector k) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (Pi.single k (v k) : Vec d) = v k • unitVector k := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul]

private theorem integrable_mul_comp_sd {ψ g : Vec d → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hg : Continuous g) (c : Vec d) (ρ : ℝ) :
    Integrable fun w => ψ w * g (c + ρ • w) :=
  (hψ.mul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport hψs.mul_right

/-- **The derivative of `A_λ u` in a direction `v`**, outside `Ū`, for `u ∈ C¹` with bounded
derivative: `D A_λ u(x) v = (1 - λ(2/r)δ) A_λ(∂_v u) - λ(2/r)(Dδ v) ∑_k (x - a)_k A_λ(∂_k u)
+ (2d + 2)^{-1} (Dδ v) ∑_k B^k_λ(∂_k u)`. -/
theorem fderiv_steinAvg_apply (hU : Convex ℝ U) (hne : U.Nonempty) {u : Vec d → ℝ}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (huM : ∀ y, ‖fderiv ℝ u y‖ ≤ M) (lam : ℝ) {x : Vec d}
    (hx : x ∉ closure U) (v : Vec d) :
    fderiv ℝ (steinAvg U a r lam u) x v =
      (1 - lam * (2 / r) * euclideanInfDist U x) * steinAvg U a r lam (fun y => fderiv ℝ u y v) x -
        lam * (2 / r) * fderiv ℝ (euclideanInfDist U) x v *
          ∑ k, (x - a) k * steinAvg U a r lam (fun y => fderiv ℝ u y (unitVector k)) x +
        ((2 : ℝ) * d + 2)⁻¹ * fderiv ℝ (euclideanInfDist U) x v *
          ∑ k, steinMoment U a r lam k (fun y => fderiv ℝ u y (unitVector k)) x := by
  have hD := hasFDerivAt_steinAvgW (a := a) (r := r) hU hne lam continuous_steinBump
    hasCompactSupport_steinBump hu huM hx
  have hgc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  set c := steinCenter U a r lam x with hc
  set ρ := steinRadius U x with hρ
  have hSc : Continuous fun w : Vec d => c + ρ • w := by fun_prop
  have hDc : Continuous fun w => steinSampleDeriv U a r lam x w := by
    unfold steinSampleDeriv
    exact continuous_const.add
      ((ContinuousLinearMap.smulRightL ℝ (Vec d) (Vec d)
        (((2 : ℝ) * d + 2)⁻¹ • fderiv ℝ (euclideanInfDist U) x)).continuous)
  have hint : Integrable fun w => steinBump d w • (fderiv ℝ u (c + ρ • w)).comp
      (steinSampleDeriv U a r lam x w) :=
    (continuous_steinBump.smul ((hgc.comp hSc).clm_comp hDc)).integrable_of_hasCompactSupport
      (hasCompactSupport_steinBump.smul_right)
  rw [← steinAvgW_steinBump, hD.fderiv, ContinuousLinearMap.integral_apply hint]
  set t := lam * (2 / r) with ht
  set e := fderiv ℝ (euclideanInfDist U) x v with he
  set q := ((2 : ℝ) * d + 2)⁻¹ with hq
  have hpk : ∀ k : Fin d, Continuous fun y => fderiv ℝ u y (unitVector k) := fun k =>
    hgc.clm_apply continuous_const
  have key : ∀ w : Vec d, (steinBump d w • (fderiv ℝ u (c + ρ • w)).comp
      (steinSampleDeriv U a r lam x w)) v =
      (1 - t * euclideanInfDist U x) * (steinBump d w * fderiv ℝ u (c + ρ • w) v) -
        t * e * ∑ k, (x - a) k * (steinBump d w * fderiv ℝ u (c + ρ • w) (unitVector k)) +
        q * e * ∑ k, steinBump d w * w k * fderiv ℝ u (c + ρ • w) (unitVector k) := by
    intro w
    simp only [steinSampleDeriv, steinCenterDeriv, smul_apply,
      ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_sub, map_smul, smul_eq_mul]
    rw [← map_sub (fderiv ℝ u (c + ρ • w)) x a]
    rw [clm_apply_eq_sum_sd (fderiv ℝ u (c + ρ • w)) (x - a),
      clm_apply_eq_sum_sd (fderiv ℝ u (c + ρ • w)) w]
    have e1 : ∑ k, (x - a) k * (steinBump d w * fderiv ℝ u (c + ρ • w) (unitVector k)) =
        steinBump d w * ∑ k, (x - a) k * fderiv ℝ u (c + ρ • w) (unitVector k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, steinBump d w * w k * fderiv ℝ u (c + ρ • w) (unitVector k) =
        steinBump d w * ∑ k, w k * fderiv ℝ u (c + ρ • w) (unitVector k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2]
    ring
  rw [integral_congr_ae (ae_of_all _ key)]
  have i0 := integrable_mul_comp_sd continuous_steinBump hasCompactSupport_steinBump
    (hgc.clm_apply continuous_const) c ρ (g := fun y => fderiv ℝ u y v)
  have i1 : ∀ k : Fin d, Integrable fun w => (x - a) k *
      (steinBump d w * fderiv ℝ u (c + ρ • w) (unitVector k)) := fun k =>
    (integrable_mul_comp_sd continuous_steinBump hasCompactSupport_steinBump (hpk k) c
      ρ).const_mul _
  have i2 : ∀ k : Fin d, Integrable fun w =>
      steinBump d w * w k * fderiv ℝ u (c + ρ • w) (unitVector k) := fun k =>
    integrable_mul_comp_sd (continuous_steinBump.mul (continuous_apply k))
      hasCompactSupport_steinBump.mul_right (hpk k) c ρ
  have iS1 : Integrable fun w => ∑ k, (x - a) k *
      (steinBump d w * fderiv ℝ u (c + ρ • w) (unitVector k)) :=
    integrable_finsetSum _ fun k _ => i1 k
  have iS2 : Integrable fun w => ∑ k,
      steinBump d w * w k * fderiv ℝ u (c + ρ • w) (unitVector k) :=
    integrable_finsetSum _ fun k _ => i2 k
  have hA : Integrable fun w => (1 - t * euclideanInfDist U x) *
      (steinBump d w * fderiv ℝ u (c + ρ • w) v) := i0.const_mul _
  have hB : Integrable fun w => t * e * ∑ k, (x - a) k *
      (steinBump d w * fderiv ℝ u (c + ρ • w) (unitVector k)) := iS1.const_mul _
  have hC : Integrable fun w => q * e * ∑ k,
      steinBump d w * w k * fderiv ℝ u (c + ρ • w) (unitVector k) := iS2.const_mul _
  have hAB : Integrable fun w => (1 - t * euclideanInfDist U x) *
      (steinBump d w * fderiv ℝ u (c + ρ • w) v) - t * e * ∑ k, (x - a) k *
      (steinBump d w * fderiv ℝ u (c + ρ • w) (unitVector k)) := hA.sub hB
  rw [integral_add hAB hC, integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun k _ => i1 k,
    integral_finsetSum _ fun k _ => i2 k]
  simp only [integral_const_mul]
  rfl

/-- **The gradient of `2 A_1 u - A_2 u`**, outside `Ū`, in a direction `v`:
`(2 A_1 - A_2)(∂_v u) - (4/r) δ (A_1 - A_2)(∂_v u) + (Dδ v) P`, where `P = steinNormalCoeff`
carries the cancellations of the singular second derivatives. -/
theorem fderiv_steinRaw_apply (hU : Convex ℝ U) (hne : U.Nonempty) {u : Vec d → ℝ}
    (hu : ContDiff ℝ 1 u) {M : ℝ} (huM : ∀ y, ‖fderiv ℝ u y‖ ≤ M) {x : Vec d}
    (hx : x ∉ closure U) (v : Vec d) :
    fderiv ℝ (steinRaw U a r u) x v =
      (2 * steinAvg U a r 1 (fun y => fderiv ℝ u y v) x -
          steinAvg U a r 2 (fun y => fderiv ℝ u y v) x) -
        4 / r * euclideanInfDist U x * (steinAvg U a r 1 (fun y => fderiv ℝ u y v) x -
          steinAvg U a r 2 (fun y => fderiv ℝ u y v) x) +
        fderiv ℝ (euclideanInfDist U) x v * steinNormalCoeff U a r u x := by
  have hD1 : DifferentiableAt ℝ (steinAvg U a r 1 u) x :=
    (hasFDerivAt_steinAvgW (a := a) (r := r) hU hne 1 continuous_steinBump
      hasCompactSupport_steinBump hu huM hx).differentiableAt
  have hD2 : DifferentiableAt ℝ (steinAvg U a r 2 u) x :=
    (hasFDerivAt_steinAvgW (a := a) (r := r) hU hne 2 continuous_steinBump
      hasCompactSupport_steinBump hu huM hx).differentiableAt
  have hraw : steinRaw U a r u = fun y => 2 * steinAvg U a r 1 u y - steinAvg U a r 2 u y := rfl
  rw [hraw, fderiv_fun_sub (hD1.const_mul 2) hD2, fderiv_const_mul hD1,
    sub_apply, smul_apply, smul_eq_mul,
    fderiv_steinAvg_apply hU hne hu huM 1 hx v, fderiv_steinAvg_apply hU hne hu huM 2 hx v]
  unfold steinNormalCoeff
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  ring

end QSH
