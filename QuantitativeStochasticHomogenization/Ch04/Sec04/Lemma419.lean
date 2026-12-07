import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareSmooth
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianCauchy
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatConvolutionMeasurability
import QuantitativeStochasticHomogenization.AppD.HeatGradientL2

/-!
# Lemma 4.19: the multiscale Poincaré inequality, heat kernel version

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4 (localization estimates), Lemma 4.19 and its proof: for `f ∈ L²(Ψ_R)`, with `Ψ_R` the
weight (4.71) and `w(t) = Φ(t) ∗ f` the heat extension of `f`,
`∫ Ψ_R f² ≤ C ∫ Ψ_R w((σR)²)² + C ∫₀^{(σR)²} ∫ Ψ_R |∇w(t)|² dt`, (4.72).

The inequality and the weighted energy bound `∫₀^{(σR)²} ∫ Ψ_R |∇w|² ≤ C ∫ Ψ_R f²` are proved for
smooth compactly supported data in `MultiscalePoincareSmooth.lean`; here they are extended to
`L²(Ψ_R)` by density.

Proved here:
* the heat extension of `g ∈ L²(Ψ_R)` is differentiable for `t > 0`, with
  `∂_j(Φ(t) ∗ g)(x) = ∫ ∂_jΦ(t, x - y) g(y) dy` (`coordinateDerivative_heatSmooth_eq_integral`),
  and it is linear in `g`; `(t, x) ↦ ∫ Ψ_R |∇w(t)|²` is measurable in `t`;
* the weighted density: smooth compactly supported functions are dense in `L²(Ψ_R)`
  (`exists_smoothCompact_expMask_sub_le`: truncation to a ball, where `Ψ_R` is bounded below,
  then density in `L²`, with `Ψ_R ≤ R^{-d}`);
* `∂_j w_k(t, x) → ∂_j w(t, x)` for `t > 0` when `f_k → f` in `L²(Ψ_R)`, by Cauchy–Schwarz against
  the weight (the Gaussian beats the exponential weight);
* the weighted energy bound for `f ∈ L²(Ψ_R)` (`lemma_4_19_energy`), by Fatou's lemma;
* Lemma 4.19, (4.72) (`lemma_4_19`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary inequalities -/

/-- `2 ofReal Y + 2 ofReal Z = ofReal (2Y + 2Z)` for `Y, Z ≥ 0`. -/
theorem two_mul_ofReal_add_two_mul_ofReal {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    2 * ENNReal.ofReal Y + 2 * ENNReal.ofReal Z = ENNReal.ofReal (2 * Y + 2 * Z) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- From `X ≤ 2Y + 2Z` to the same bound for `ofReal X`, `Y, Z ≥ 0`. -/
theorem ofReal_le_two_mul_add_of_le {X Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : X ≤ 2 * Y + 2 * Z) :
    ENNReal.ofReal X ≤ 2 * ENNReal.ofReal Y + 2 * ENNReal.ofReal Z := by
  rw [two_mul_ofReal_add_two_mul_ofReal hY hZ]
  exact ENNReal.ofReal_le_ofReal h

/-- A pointwise bound `F ≤ 2G + 2H` integrates to a bound on lower integrals. -/
theorem lintegral_le_two_mul_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G H : α → ℝ≥0∞} (hG : AEMeasurable G μ) (h : ∀ᵐ x ∂μ, F x ≤ 2 * G x + 2 * H x) :
    ∫⁻ x, F x ∂μ ≤ 2 * ∫⁻ x, G x ∂μ + 2 * ∫⁻ x, H x ∂μ := by
  calc ∫⁻ x, F x ∂μ ≤ ∫⁻ x, (2 * G x + 2 * H x) ∂μ := lintegral_mono_ae h
    _ = ∫⁻ x, 2 * G x ∂μ + ∫⁻ x, 2 * H x ∂μ := lintegral_add_left' (hG.const_mul 2) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

/-- `∑ⱼ (bⱼ + cⱼ)² ≤ 2 ∑ⱼ bⱼ² + 2 ∑ⱼ cⱼ²`. -/
theorem sum_sq_add_le_two_mul (b c : Fin d → ℝ) :
    ∑ j, (b j + c j) ^ 2 ≤ 2 * ∑ j, b j ^ 2 + 2 * ∑ j, c j ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (b j - c j)]

/-- `Ψ_R ≤ R^{-d}`. -/
theorem expMask_le_rpow {R : ℝ} (hR : 0 < R) (x : Vec d) : expMask d R x ≤ R ^ (-(d : ℝ)) := by
  unfold expMask
  refine mul_le_of_le_one_right (Real.rpow_pos_of_pos hR _).le (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (euclideanNorm_nonneg' x)) hR.le

/-! ## The norm of `L²(Ψ_R)` -/

/-- `∫ Ψ_R u² ≤ 2 ∫ Ψ_R v² + 2 ∫ Ψ_R w²` for `u = v + w`. -/
theorem lintegral_expMask_mul_sq_le_two_mul_add {R : ℝ} (hR : 0 < R) {u v w : Vec d → ℝ}
    (hv : AEStronglyMeasurable v volume) (huvw : ∀ y, u y = v y + w y) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * u y ^ 2) ≤
      2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * v y ^ 2)) +
        2 * ∫⁻ y, ENNReal.ofReal (expMask d R y * w y ^ 2) := by
  refine lintegral_le_two_mul_add (G := fun y => ENNReal.ofReal (expMask d R y * v y ^ 2))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_expMask R).aestronglyMeasurable.mul (hv.pow 2)).aemeasurable)
    (Eventually.of_forall fun y => ?_)
  have hP := (expMask_pos hR y).le
  refine ofReal_le_two_mul_add_of_le (by positivity) (by positivity) ?_
  rw [huvw y]
  nlinarith [mul_nonneg hP (sq_nonneg (v y - w y))]

/-- Symmetry: `∫ Ψ_R (f - g)²` is unchanged under swapping `f` and `g`. -/
theorem lintegral_expMask_mul_sub_sq_comm (R : ℝ) (f g : Vec d → ℝ) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * (f - g) y ^ 2) =
      ∫⁻ y, ENNReal.ofReal (expMask d R y * (g - f) y ^ 2) := by
  refine lintegral_congr fun y => ?_
  simp only [Pi.sub_apply]
  congr 1
  ring

/-- If `f, g ∈ L²(Ψ_R)` then `∫ Ψ_R (f - g)²` is finite. -/
theorem lintegral_expMask_mul_sub_sq_lt_top {R : ℝ} (hR : 0 < R) {f g : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hffin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * (f - g) y ^ 2) < ⊤ := by
  have h := lintegral_expMask_mul_sq_le_two_mul_add hR (u := f - g) (w := fun y => -g y) hf
    (fun y => by simp [sub_eq_add_neg])
  simp only [neg_sq] at h
  exact h.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hffin, ENNReal.mul_lt_top (by simp) hgfin⟩)

/-! ## The heat extension of `f ∈ L²(Ψ_R)` -/

/-- For `g ∈ L²(Ψ_R)`, `y ↦ Φ(t, x - y) |g(y)|` is integrable. -/
theorem integrable_euclideanHeatKernel_sub_mul_abs_of_expMask {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * |g y|) := by
  refine (integrable_euclideanHeatKernel_sub_mul ht hR hg hgfin x).abs.congr
    (Eventually.of_forall fun y => ?_)
  simp only [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le (x - y))]

/-- For `t > 0` and `g ∈ L²(Ψ_R)`, the heat extension `Φ(t) ∗ g` is differentiable. -/
theorem differentiable_heatSmooth {t R : ℝ} (ht : 0 < t) (hR : 0 < R) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) :
    Differentiable ℝ (heatSmooth t g) := by
  intro x
  rw [show heatSmooth t g = fun x => ∫ y, euclideanHeatKernel t (x - y) * g y from
    funext (heatSmooth_eq_integral_sub t g)]
  exact (hasFDerivAt_heat_convolution_of_gaussian ht hg
    (integrable_euclideanHeatKernel_sub_mul_abs_of_expMask (by positivity) hR hg hgfin x)).1
    |>.differentiableAt

/-- **The gradient of the heat extension on `L²(Ψ_R)`**: for `t > 0` and `g ∈ L²(Ψ_R)`,
`∂_j(Φ(t) ∗ g)(x) = ∫ ∂_jΦ(t, x - y) g(y) dy`. -/
theorem coordinateDerivative_heatSmooth_eq_integral {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (heatSmooth t g) x =
      ∫ y, coordinateDerivative j (euclideanHeatKernel t) (x - y) * g y := by
  rw [show heatSmooth t g = fun x => ∫ y, euclideanHeatKernel t (x - y) * g y from
    funext (heatSmooth_eq_integral_sub t g)]
  exact (hasFDerivAt_heat_convolution_of_gaussian ht hg
    (integrable_euclideanHeatKernel_sub_mul_abs_of_expMask (by positivity) hR hg hgfin x)).2 j

/-- The heat extension is linear on `L²(Ψ_R)`. -/
theorem heatSmooth_sub {t R : ℝ} (ht : 0 < t) (hR : 0 < R) {f g : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hffin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤)
    (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) (x : Vec d) :
    heatSmooth t (f - g) x = heatSmooth t f x - heatSmooth t g x := by
  rw [heatSmooth_eq_integral_sub, heatSmooth_eq_integral_sub, heatSmooth_eq_integral_sub,
    ← integral_sub (integrable_euclideanHeatKernel_sub_mul ht hR hf hffin x)
      (integrable_euclideanHeatKernel_sub_mul ht hR hg hgfin x)]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  ring

/-- The gradient of the heat extension is linear on `L²(Ψ_R)`. -/
theorem coordinateDerivative_heatSmooth_sub {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f g : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hffin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤)
    (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (heatSmooth t (f - g)) x =
      coordinateDerivative j (heatSmooth t f) x - coordinateDerivative j (heatSmooth t g) x := by
  rw [coordinateDerivative_heatSmooth_eq_integral ht hR (hf.sub hg)
      (lintegral_expMask_mul_sub_sq_lt_top hR hf hffin hgfin),
    coordinateDerivative_heatSmooth_eq_integral ht hR hf hffin,
    coordinateDerivative_heatSmooth_eq_integral ht hR hg hgfin,
    ← integral_sub (integrable_coordinateDerivative_euclideanHeatKernel_sub_mul ht hR hf hffin j x)
      (integrable_coordinateDerivative_euclideanHeatKernel_sub_mul ht hR hg hgfin j x)]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  ring

/-! ## Measurability of the weighted energy -/

/-- The coordinate derivative of a function is measurable. -/
theorem measurable_coordinateDerivative (j : Fin d) (h : Vec d → ℝ) :
    Measurable (coordinateDerivative j h) := by
  unfold coordinateDerivative
  exact measurable_fderiv_apply_const ℝ h (unitVector j)

/-- The weighted squared gradient integrand is measurable. -/
theorem measurable_expMask_mul_sum_sq (R t : ℝ) (g : Vec d → ℝ) :
    Measurable (fun y => ENNReal.ofReal
      (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t g) y ^ 2)) :=
  ENNReal.measurable_ofReal.comp ((continuous_expMask R).measurable.mul
    (Finset.measurable_sum _ fun j _ => (measurable_coordinateDerivative j _).pow_const 2))

/-- For `g ∈ L²(Ψ_R)`, `t ↦ ∫ Ψ_R |∇(Φ(t) ∗ g)|²` is measurable on `(0, T]`. -/
theorem aemeasurable_lintegral_expMask_mul_sum_sq {R T : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤) :
    AEMeasurable (fun t => ∫⁻ y, ENNReal.ofReal
      (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t g) y ^ 2))
      (volume.restrict (Ioc 0 T)) := by
  have hΦ : Measurable (fun q : (ℝ × Vec d) × Vec d => euclideanHeatKernel q.1.1 (q.1.2 - q.2)) :=
    measurable_euclideanHeatKernel_joint.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  have hI : ∀ j : Fin d, AEStronglyMeasurable (fun p : ℝ × Vec d =>
      ∫ z, euclideanHeatKernel p.1 (p.2 - z) * (-(1 / (2 * p.1)) * (p.2 - z) j) * g z)
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))) := by
    intro j
    have hK : Measurable (fun q : (ℝ × Vec d) × Vec d => -(1 / (2 * q.1.1)) * (q.1.2 - q.2) j) := by
      fun_prop
    have hF : AEStronglyMeasurable (fun q : (ℝ × Vec d) × Vec d =>
        euclideanHeatKernel q.1.1 (q.1.2 - q.2) * (-(1 / (2 * q.1.1)) * (q.1.2 - q.2) j) * g q.2)
        (((volume : Measure ℝ).prod (volume : Measure (Vec d))).prod volume) :=
      (hΦ.mul hK).aestronglyMeasurable.mul hg.comp_snd
    exact hF.integral_prod_right'
  have hJ : AEMeasurable (fun p : ℝ × Vec d => ENNReal.ofReal (expMask d R p.2 *
      ∑ j, (∫ z, euclideanHeatKernel p.1 (p.2 - z) * (-(1 / (2 * p.1)) * (p.2 - z) j) * g z) ^ 2))
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_expMask R).measurable.comp measurable_snd).aestronglyMeasurable.mul
        (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hI j).pow 2)).aemeasurable)
  refine hJ.lintegral_prod_right'.restrict.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
  refine lintegral_congr fun y => ?_
  have e : ∀ j, coordinateDerivative j (heatSmooth t g) y =
      ∫ z, euclideanHeatKernel t (y - z) * (-(1 / (2 * t)) * (y - z) j) * g z := fun j => by
    rw [coordinateDerivative_heatSmooth_eq_integral ht.1 hR hg hgfin]
    simp only [coordinateDerivative_euclideanHeatKernel_weight]
  simp only [e]

/-! ## Density of smooth compactly supported functions in `L²(Ψ_R)` -/

/-- **Smooth compactly supported functions are dense in `L²(Ψ_R)`**. -/
theorem exists_smoothCompact_expMask_sub_le {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hffin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∫⁻ y, ENNReal.ofReal (expMask d R y * (f - ψ) y ^ 2) ≤ ENNReal.ofReal η := by
  -- truncation to the balls `S n = {|x| < n}`
  set S : ℕ → Set (Vec d) := fun n => {x | euclideanNorm x < n} with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_lt continuous_euclideanNorm_weight.measurable measurable_const
  have htr : Tendsto (fun n : ℕ =>
      ∫⁻ y, ENNReal.ofReal (expMask d R y * (f - (S n).indicator f) y ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun n y => ENNReal.ofReal (expMask d R y * (f - (S n).indicator f) y ^ 2))
      (f := fun _ => 0) (fun y => ENNReal.ofReal (expMask d R y * f y ^ 2))
      (fun n => ENNReal.measurable_ofReal.comp_aemeasurable
        ((continuous_expMask R).aestronglyMeasurable.mul
          ((hf.sub (hf.indicator (hSm n))).pow 2)).aemeasurable)
      (fun n => Eventually.of_forall fun y => ?_) hffin.ne (Eventually.of_forall fun y => ?_)
    · simpa only [lintegral_zero] using h
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (expMask_pos hR y).le)
      by_cases hy : y ∈ S n <;> simp [hy, sq_nonneg]
    · obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm y)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hy : y ∈ S n := by
        show euclideanNorm y < n
        exact hN.trans_le (by exact_mod_cast hn)
      simp [hy]
  have hη4 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨n, hn⟩ := (htr.eventually (Iio_mem_nhds hη4)).exists
  have hn' := hn.le
  -- the truncation is in `L²`
  have hhm : AEStronglyMeasurable ((S n).indicator f) volume := hf.indicator (hSm n)
  have hc : 0 < R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R) := by positivity
  have hcle : ∀ y ∈ S n, R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R) ≤ expMask d R y := by
    intro y hy
    have hy' : euclideanNorm y < n := hy
    unfold expMask
    gcongr
  have hL2 : MemLp ((S n).indicator f) 2 volume := by
    rw [memLp_two_iff_integrable_sq hhm]
    refine ⟨hhm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg _)]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R))⁻¹ *
      ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2)) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hffin)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : y ∈ S n
    · rw [Set.indicator_of_mem hy]
      calc f y ^ 2 = (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R))⁻¹ *
            ((R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R)) * f y ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ _ := by
            gcongr
            exact hcle y hy
    · rw [Set.indicator_of_notMem hy, zero_pow two_ne_zero]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (expMask_pos hR y).le (sq_nonneg _))
  -- density in `L²`, and `Ψ_R ≤ R^{-d}`
  have hRd : 0 < R ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hR _
  obtain ⟨ψ, ⟨hψs, hψc⟩, hψ⟩ := exists_smoothCompact_eLpNorm_sub_le hL2
    (η := Real.sqrt (η / 4 / R ^ (-(d : ℝ)))) (by positivity)
  have hψm : AEStronglyMeasurable ψ volume := hψs.continuous.aestronglyMeasurable
  have h2 : ∫⁻ y, ENNReal.ofReal (expMask d R y * ((S n).indicator f - ψ) y ^ 2) ≤
      ENNReal.ofReal (η / 4) := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ENNReal.ofReal (((S n).indicator f - ψ) y ^ 2) :=
          lintegral_mono fun y => by
            rw [← ENNReal.ofReal_mul hRd.le]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (expMask_le_rpow hR y) (sq_nonneg _))
      _ = ENNReal.ofReal (R ^ (-(d : ℝ))) * eLpNorm ((S n).indicator f - ψ) 2 volume ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_ofReal_sq_eq_eLpNorm_sq (hhm.sub hψm)]
      _ ≤ ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ENNReal.ofReal (Real.sqrt (η / 4 / R ^ (-(d : ℝ)))) ^ 2 := by gcongr
      _ = ENNReal.ofReal (η / 4) := by
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hRd.le,
            Real.sq_sqrt (by positivity)]
          congr 1
          field_simp
  refine ⟨ψ, hψs, hψc, ?_⟩
  calc _ ≤ 2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * (f - (S n).indicator f) y ^ 2)) +
        2 * ∫⁻ y, ENNReal.ofReal (expMask d R y * ((S n).indicator f - ψ) y ^ 2) :=
        lintegral_expMask_mul_sq_le_two_mul_add hR (hf.sub hhm)
          (fun y => by simp only [Pi.sub_apply]; ring)
    _ ≤ 2 * ENNReal.ofReal (η / 4) + 2 * ENNReal.ofReal (η / 4) := by gcongr
    _ = ENNReal.ofReal η := by
        rw [two_mul_ofReal_add_two_mul_ofReal (by positivity) (by positivity)]
        congr 1
        ring

/-! ## Convergence of the gradient of the heat extension -/

/-- Cauchy–Schwarz against the weight (4.71), with a parameter `c > 0`:
`|∫ k(x - y) h(y) dy| ≤ (c R^d e^{|x|/R} ∫ k² e^{|·|/R} + c⁻¹ ∫ Ψ_R h²) / 2`. -/
theorem abs_integral_sub_mul_le {R : ℝ} (hR : 0 < R) {k : Vec d → ℝ} (hk : Continuous k)
    (hki : Integrable (fun z => k z ^ 2 * Real.exp (euclideanNorm z / R)))
    {h : Vec d → ℝ} (hh : AEStronglyMeasurable h volume)
    (hhfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * h y ^ 2) < ⊤) (x : Vec d) {c : ℝ}
    (hc : 0 < c) :
    |∫ y, k (x - y) * h y| ≤
      (c * (R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
          ∫ z, k z ^ 2 * Real.exp (euclideanNorm z / R)) +
        c⁻¹ * ∫ y, expMask d R y * h y ^ 2) / 2 := by
  have hK : Integrable (fun y => k (x - y) ^ 2 * Real.exp (euclideanNorm (x - y) / R)) :=
    hki.comp_sub_left x
  have hΨ := integrable_expMask_mul_sq hh hhfin hR
  have hkh := integrable_sub_mul_of_integrable_sq_mul_exp hR hk hki hh hhfin x
  have hA : ∫ y, k (x - y) ^ 2 * Real.exp (euclideanNorm (x - y) / R) =
      ∫ z, k z ^ 2 * Real.exp (euclideanNorm z / R) :=
    integral_sub_left_eq_self (fun z => k z ^ 2 * Real.exp (euclideanNorm z / R)) volume x
  have hB : 0 < R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) := by positivity
  have hbd : Integrable (fun y => (c * (R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
      (k (x - y) ^ 2 * Real.exp (euclideanNorm (x - y) / R))) +
      c⁻¹ * (expMask d R y * h y ^ 2)) / 2) :=
    (((hK.const_mul _).const_mul c).add (hΨ.const_mul c⁻¹)).div_const 2
  calc |∫ y, k (x - y) * h y| ≤ ∫ y, |k (x - y) * h y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y => k (x - y) * h y)
    _ ≤ ∫ y, (c * (R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
          (k (x - y) ^ 2 * Real.exp (euclideanNorm (x - y) / R))) +
          c⁻¹ * (expMask d R y * h y ^ 2)) / 2 := by
        refine integral_mono hkh.abs hbd fun y => ?_
        have hPB := one_le_expMask_mul hR x y
        set a := k (x - y)
        set b := h y
        set P := expMask d R y
        set B := R ^ (d : ℝ) * Real.exp (euclideanNorm x / R)
        set E := Real.exp (euclideanNorm (x - y) / R)
        have hP : 0 < P := expMask_pos hR y
        have hE : 0 < E := Real.exp_pos _
        have hu : 0 ≤ c * (B * (a ^ 2 * E)) := by positivity
        have hv : 0 ≤ c⁻¹ * (P * b ^ 2) := by positivity
        have huv : (a * b) ^ 2 ≤ (c * (B * (a ^ 2 * E))) * (c⁻¹ * (P * b ^ 2)) := by
          have e : (c * (B * (a ^ 2 * E))) * (c⁻¹ * (P * b ^ 2)) =
              (c * c⁻¹) * ((a * b) ^ 2 * (P * (B * E))) := by ring
          rw [e, mul_inv_cancel₀ hc.ne', one_mul]
          exact le_mul_of_one_le_right (sq_nonneg _) hPB
        have hsq : (2 * |a * b|) ^ 2 ≤ (c * (B * (a ^ 2 * E)) + c⁻¹ * (P * b ^ 2)) ^ 2 := by
          nlinarith [sq_nonneg (c * (B * (a ^ 2 * E)) - c⁻¹ * (P * b ^ 2)), sq_abs (a * b)]
        have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
        show |a * b| ≤ (c * (B * (a ^ 2 * E)) + c⁻¹ * (P * b ^ 2)) / 2
        linarith
    _ = _ := by
        rw [integral_div, integral_add ((hK.const_mul _).const_mul c) (hΨ.const_mul c⁻¹),
          integral_const_mul, integral_const_mul, integral_const_mul, hA]

/-- **Convergence of the gradient of the heat extension**: if `ψ_k → g` in `L²(Ψ_R)` (with
`∫ Ψ_R (ψ_k - g)² ≤ (k + 1)^{-2}`), then `∂_j(Φ(t) ∗ ψ_k)(x) → ∂_j(Φ(t) ∗ g)(x)` for `t > 0`. -/
theorem tendsto_coordinateDerivative_heatSmooth {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume)
    (hgfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤)
    {ψ : ℕ → Vec d → ℝ} (hψ : ∀ k, AEStronglyMeasurable (ψ k) volume)
    (hψfin : ∀ k, ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ k y ^ 2) < ⊤)
    (hψg : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (expMask d R y * (ψ k - g) y ^ 2) ≤
      ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ 2)) (j : Fin d) (x : Vec d) :
    Tendsto (fun k => coordinateDerivative j (heatSmooth t (ψ k)) x) atTop
      (𝓝 (coordinateDerivative j (heatSmooth t g) x)) := by
  have hKc : Continuous (coordinateDerivative j (euclideanHeatKernel (d := d) t)) := by
    rw [show coordinateDerivative j (euclideanHeatKernel (d := d) t) =
      fun z => euclideanHeatKernel t z * (-(1 / (2 * t)) * z j) from
        funext (coordinateDerivative_euclideanHeatKernel_weight t j)]
    exact (continuous_euclideanHeatKernel_weight t).mul (continuous_const.mul (continuous_apply j))
  have hKi := integrable_coordinateDerivative_euclideanHeatKernel_sq_mul_exp (d := d) ht hR j
  set M := R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
    ∫ z, coordinateDerivative j (euclideanHeatKernel t) z ^ 2 * Real.exp (euclideanNorm z / R)
    with hMdef
  have hM : 0 ≤ M :=
    mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
  have hbound : ∀ k : ℕ, ‖coordinateDerivative j (heatSmooth t (ψ k)) x -
      coordinateDerivative j (heatSmooth t g) x‖ ≤ (M + 1) / 2 * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hfin' := (hψg k).trans_lt ENNReal.ofReal_lt_top
    have hm := (hψ k).sub hg
    rw [Real.norm_eq_abs, ← coordinateDerivative_heatSmooth_sub ht hR (hψ k) (hψfin k) hg hgfin,
      coordinateDerivative_heatSmooth_eq_integral ht hR hm hfin']
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hcs := abs_integral_sub_mul_le hR hKc hKi hm hfin' x hε
    rw [← hMdef] at hcs
    have hn : ∫ y, expMask d R y * (ψ k - g) y ^ 2 ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by
      have hint := integrable_expMask_mul_sq hm hfin' hR
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun y => mul_nonneg (expMask_pos hR y).le (sq_nonneg _))]
      exact hψg k
    have hinv : (1 / ((k : ℝ) + 1))⁻¹ * ∫ y, expMask d R y * (ψ k - g) y ^ 2 ≤
        1 / ((k : ℝ) + 1) := by
      calc _ ≤ (1 / ((k : ℝ) + 1))⁻¹ * (1 / ((k : ℝ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 1 / ((k : ℝ) + 1) := by
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    calc _ ≤ _ := hcs
      _ ≤ (1 / ((k : ℝ) + 1) * M + 1 / ((k : ℝ) + 1)) / 2 := by linarith
      _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((M + 1) / 2)
  rwa [mul_zero] at h

/-! ## The weighted energy bound on `L²(Ψ_R)` -/

/-- **The weighted energy bound** (proof of Lemma 4.19, Section 4.4) for `f ∈ L²(Ψ_R)`: there is
`C` such that for every `R > 0` and `σ ∈ (0, 1]`, with `w(t) = Φ(t) ∗ f`,
`∫₀^{(σR)²} ∫ Ψ_R |∇w(t)|² dt ≤ C ∫ Ψ_R f²`. From `lemma_4_19_smooth_energy` by density and
Fatou's lemma; `C = 6e`. -/
theorem lemma_4_19_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (R σ : ℝ), 0 < R → 0 < σ → σ ≤ 1 →
      ∀ g : Vec d → ℝ, AEStronglyMeasurable g volume →
        ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) < ⊤ →
        ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
            (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t g) y ^ 2) ≤
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) := by
  obtain ⟨C, hC, hE⟩ := lemma_4_19_smooth_energy (d := d)
  refine ⟨2 * C, by positivity, fun R σ hR hσ hσ1 g hg hgfin => ?_⟩
  have hex : ∀ k : ℕ, ∃ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∫⁻ y, ENNReal.ofReal (expMask d R y * (g - ψ) y ^ 2) ≤
        ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ 2) :=
    fun k => exists_smoothCompact_expMask_sub_le hR hg hgfin (by positivity)
  choose ψ hψs hψc hψ using hex
  have hψm : ∀ k, AEStronglyMeasurable (ψ k) volume := fun k =>
    (hψs k).continuous.aestronglyMeasurable
  have hψg : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (expMask d R y * (ψ k - g) y ^ 2) ≤
      ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ 2) := fun k =>
    (lintegral_expMask_mul_sub_sq_comm R (ψ k) g).trans_le (hψ k)
  have hψle : ∀ k, ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ k y ^ 2) ≤
      2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2)) +
        2 * ∫⁻ y, ENNReal.ofReal (expMask d R y * (ψ k - g) y ^ 2) := fun k =>
    lintegral_expMask_mul_sq_le_two_mul_add hR hg (fun y => by simp only [Pi.sub_apply]; ring)
  have hψfin : ∀ k, ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ k y ^ 2) < ⊤ := fun k =>
    (hψle k).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hgfin,
      ENNReal.mul_lt_top (by simp) ((hψg k).trans_lt ENNReal.ofReal_lt_top)⟩)
  -- pointwise convergence of the integrand
  have hlim : ∀ t ∈ Ioc (0 : ℝ) ((σ * R) ^ 2), ∀ y, Tendsto (fun k => ENNReal.ofReal
      (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t (ψ k)) y ^ 2)) atTop
      (𝓝 (ENNReal.ofReal
        (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t g) y ^ 2))) := by
    intro t ht y
    refine (ENNReal.continuous_ofReal.tendsto _).comp
      (Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => ?_))
    exact (tendsto_coordinateDerivative_heatSmooth hR ht.1 hg hgfin hψm hψfin hψg j y).pow 2
  have hU : Tendsto (fun k : ℕ => ENNReal.ofReal C *
      (2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2)) +
        2 * ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ 2))) atTop
      (𝓝 (ENNReal.ofReal C * (2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2)) + 2 * 0))) := by
    refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp)))) (Or.inr ENNReal.ofReal_ne_top)
    have h0 := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat).pow 2)
    rwa [zero_pow two_ne_zero, ENNReal.ofReal_zero] at h0
  calc ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
          (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t g) y ^ 2)
      = ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, liminf (fun k => ENNReal.ofReal
          (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t (ψ k)) y ^ 2)) atTop :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht =>
          lintegral_congr fun y => ((hlim t ht y).liminf_eq).symm
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), liminf (fun k => ∫⁻ y, ENNReal.ofReal
          (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t (ψ k)) y ^ 2)) atTop :=
        lintegral_mono fun t => lintegral_liminf_le' fun k =>
          (measurable_expMask_mul_sum_sq R t (ψ k)).aemeasurable
    _ ≤ liminf (fun k => ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
          (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t (ψ k)) y ^ 2)) atTop :=
        lintegral_liminf_le' fun k =>
          aemeasurable_lintegral_expMask_mul_sum_sq hR (hψm k) (hψfin k)
    _ ≤ liminf (fun k : ℕ => ENNReal.ofReal C *
          (2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2)) +
            2 * ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ 2))) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        calc _ ≤ ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ k y ^ 2) :=
              hE R σ hR hσ hσ1 (ψ k) (hψs k) (hψc k)
          _ ≤ _ := by
              gcongr
              exact (hψle k).trans (by gcongr; exact hψg k)
    _ = ENNReal.ofReal C * (2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2)) + 2 * 0) :=
        hU.liminf_eq
    _ = ENNReal.ofReal (2 * C) * ∫⁻ y, ENNReal.ofReal (expMask d R y * g y ^ 2) := by
        rw [mul_zero, add_zero, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ## Lemma 4.19 -/

/-- **Lemma 4.19** (multiscale Poincaré inequality, heat kernel version), (4.72): there is `C(d)`
such that for every `R > 0`, `σ ∈ (0, 1]` and every measurable `f ∈ L²(Ψ_R)`, with
`w(t) = Φ(t) ∗ f` the heat extension of `f`,
`∫ Ψ_R f² ≤ C ∫ Ψ_R w((σR)²)² + C ∫₀^{(σR)²} ∫ Ψ_R |∇w(t)|² dt`. -/
theorem lemma_4_19 :
    ∃ C : ℝ, 0 < C ∧ ∀ (R σ : ℝ), 0 < R → 0 < σ → σ ≤ 1 →
      ∀ f : Vec d → ℝ, AEStronglyMeasurable f volume →
        ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤ →
          ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) ≤
            ENNReal.ofReal C * (∫⁻ y, ENNReal.ofReal
                (expMask d R y * heatSmooth ((σ * R) ^ 2) f y ^ 2)) +
            ENNReal.ofReal C * (∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
                (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t f) y ^ 2)) := by
  obtain ⟨C₁, hC₁, h1⟩ := lemma_4_19_smooth (d := d)
  obtain ⟨C₂, hC₂, h2⟩ := lemma_4_19_energy (d := d)
  refine ⟨4 * C₁, by positivity, fun R σ hR hσ hσ1 f hf hffin => ?_⟩
  have hT : 0 < (σ * R) ^ 2 := by positivity
  have hTR : (σ * R) ^ 2 ≤ R ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg R) (pow_le_one₀ hσ.le hσ1)
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : ℝ, CJ = 2 ^ ((d : ℝ) / 2) * Real.exp 2 := ⟨_, rfl⟩
  have hCJ0 : 0 ≤ CJ := by rw [hCJ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 + 4 * C₁ * CJ + 4 * C₁ * C₂ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨ψ, hψs, hψc, hψ⟩ :=
    exists_smoothCompact_expMask_sub_le hR hf hffin (η := ε / K) (div_pos hε' hK0)
  have hψm : AEStronglyMeasurable ψ volume := hψs.continuous.aestronglyMeasurable
  have hδ : ∫⁻ y, ENNReal.ofReal (expMask d R y * (ψ - f) y ^ 2) ≤ ENNReal.ofReal (ε / K) :=
    (lintegral_expMask_mul_sub_sq_comm R ψ f).trans_le hψ
  have hdm : AEStronglyMeasurable (ψ - f) volume := hψm.sub hf
  have hdfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * (ψ - f) y ^ 2) < ⊤ :=
    hδ.trans_lt ENNReal.ofReal_lt_top
  have hψfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ y ^ 2) < ⊤ := by
    have h := lintegral_expMask_mul_sq_le_two_mul_add hR (u := ψ) (w := ψ - f) hf
      (fun y => by simp only [Pi.sub_apply]; ring)
    exact h.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by simp) hffin, ENNReal.mul_lt_top (by simp) hdfin⟩)
  -- (i) `f = ψ + (f - ψ)`
  have hi := lintegral_expMask_mul_sq_le_two_mul_add hR (u := f) (w := f - ψ) hψm
    (fun y => by simp only [Pi.sub_apply]; ring)
  -- (ii) Lemma 4.19 for `ψ`
  have hii := h1 R σ hR hσ hσ1 ψ hψs hψc
  -- (iii) `w_ψ((σR)²) = w_f((σR)²) + w_{ψ - f}((σR)²)`, and Jensen's inequality
  have hiii := lintegral_expMask_mul_sq_le_two_mul_add hR (u := heatSmooth ((σ * R) ^ 2) ψ)
    (v := heatSmooth ((σ * R) ^ 2) f) (w := heatSmooth ((σ * R) ^ 2) (ψ - f))
    (differentiable_heatSmooth hT hR hf hffin).continuous.aestronglyMeasurable
    (fun y => by rw [heatSmooth_sub hT hR hψm hψfin hf hffin y]; ring)
  have hiv := lintegral_expMask_mul_heatSmooth_sq_le hT hR hTR hdm hdfin
  rw [← hCJ] at hiv
  -- (v) `∇w_ψ = ∇w_f + ∇w_{ψ - f}`
  have hv : ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
        (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2) ≤
      2 * (∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
        (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t f) y ^ 2)) +
      2 * ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
        (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t (ψ - f)) y ^ 2) := by
    refine lintegral_le_two_mul_add (aemeasurable_lintegral_expMask_mul_sum_sq hR hf hffin)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
    refine lintegral_le_two_mul_add (measurable_expMask_mul_sum_sq R t f).aemeasurable
      (Eventually.of_forall fun y => ?_)
    have hP := (expMask_pos hR y).le
    refine ofReal_le_two_mul_add_of_le (by positivity) (by positivity) ?_
    have hs : ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2 =
        ∑ j, (coordinateDerivative j (heatSmooth t f) y +
          coordinateDerivative j (heatSmooth t (ψ - f)) y) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        rw [coordinateDerivative_heatSmooth_sub ht.1 hR hψm hψfin hf hffin]
        ring
    rw [hs]
    calc _ ≤ expMask d R y * (2 * ∑ j, coordinateDerivative j (heatSmooth t f) y ^ 2 +
          2 * ∑ j, coordinateDerivative j (heatSmooth t (ψ - f)) y ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sq_add_le_two_mul _ _) hP
      _ = _ := by ring
  -- (vi) the weighted energy bound for `ψ - f`
  have hvi := h2 R σ hR hσ hσ1 (ψ - f) hdm hdfin
  -- assembling
  have e4 : ENNReal.ofReal (4 * C₁) = 4 * ENNReal.ofReal C₁ := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have eK : (2 : ℝ≥0∞) + 4 * ENNReal.ofReal C₁ * ENNReal.ofReal CJ +
      4 * ENNReal.ofReal C₁ * ENNReal.ofReal C₂ = ENNReal.ofReal K := by
    rw [hK, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * C₁),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * C₁), e4, ENNReal.ofReal_ofNat]
  have eε : ENNReal.ofReal K * ENNReal.ofReal (ε / K) = ε := by
    rw [← ENNReal.ofReal_mul hK0.le, show K * (ε / K) = (ε : ℝ) by field_simp,
      ENNReal.ofReal_coe_nnreal]
  set Nf := ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2)
  set Nψ := ∫⁻ y, ENNReal.ofReal (expMask d R y * ψ y ^ 2)
  set Nd := ∫⁻ y, ENNReal.ofReal (expMask d R y * (ψ - f) y ^ 2)
  set Ne := ∫⁻ y, ENNReal.ofReal (expMask d R y * (f - ψ) y ^ 2)
  set Hf := ∫⁻ y, ENNReal.ofReal (expMask d R y * heatSmooth ((σ * R) ^ 2) f y ^ 2)
  set Hψ := ∫⁻ y, ENNReal.ofReal (expMask d R y * heatSmooth ((σ * R) ^ 2) ψ y ^ 2)
  set Hd := ∫⁻ y, ENNReal.ofReal (expMask d R y * heatSmooth ((σ * R) ^ 2) (ψ - f) y ^ 2)
  set Ef := ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
    (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t f) y ^ 2)
  set Eψ := ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
    (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t ψ) y ^ 2)
  set Ed := ∫⁻ t in Set.Ioc (0 : ℝ) ((σ * R) ^ 2), ∫⁻ y, ENNReal.ofReal
    (expMask d R y * ∑ j, coordinateDerivative j (heatSmooth t (ψ - f)) y ^ 2)
  set δ := ENNReal.ofReal (ε / K)
  have hHψ : Hψ ≤ 2 * Hf + 2 * (ENNReal.ofReal CJ * δ) := by
    calc Hψ ≤ 2 * Hf + 2 * Hd := hiii
      _ ≤ 2 * Hf + 2 * (ENNReal.ofReal CJ * Nd) := by gcongr
      _ ≤ 2 * Hf + 2 * (ENNReal.ofReal CJ * δ) := by gcongr
  have hEψ : Eψ ≤ 2 * Ef + 2 * (ENNReal.ofReal C₂ * δ) := by
    calc Eψ ≤ 2 * Ef + 2 * Ed := hv
      _ ≤ 2 * Ef + 2 * (ENNReal.ofReal C₂ * Nd) := by gcongr
      _ ≤ 2 * Ef + 2 * (ENNReal.ofReal C₂ * δ) := by gcongr
  calc Nf ≤ 2 * Nψ + 2 * Ne := hi
    _ ≤ 2 * (ENNReal.ofReal C₁ * Hψ + ENNReal.ofReal C₁ * Eψ) + 2 * δ := by gcongr
    _ ≤ 2 * (ENNReal.ofReal C₁ * (2 * Hf + 2 * (ENNReal.ofReal CJ * δ)) +
          ENNReal.ofReal C₁ * (2 * Ef + 2 * (ENNReal.ofReal C₂ * δ))) + 2 * δ := by gcongr
    _ = 4 * ENNReal.ofReal C₁ * Hf + 4 * ENNReal.ofReal C₁ * Ef +
          ((2 : ℝ≥0∞) + 4 * ENNReal.ofReal C₁ * ENNReal.ofReal CJ +
            4 * ENNReal.ofReal C₁ * ENNReal.ofReal C₂) * δ := by ring
    _ = ENNReal.ofReal (4 * C₁) * Hf + ENNReal.ofReal (4 * C₁) * Ef + ε := by
        rw [eK, eε, e4]

end QSH

end
