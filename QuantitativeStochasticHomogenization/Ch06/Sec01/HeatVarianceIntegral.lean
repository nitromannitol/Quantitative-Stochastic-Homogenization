import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceDerivative

/-!
# Time integrals of the Gaussian heat variance

The backward Gaussian weighted gradient energy is integrable in time and gives the
change in variance on compact subintervals of positive time.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The backward Gaussian weighted gradient energy is uniformly bounded on the time interval. -/
theorem exists_heatVariance_energy_bound {T : ℝ} (z : Vec d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T,
      |∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2| ≤ C := by
  classical
  have hbounds : ∀ j : Fin d, ∃ M : ℝ, ∀ x, |coordinateDerivative j ψ x| ≤ M := by
    intro j
    obtain ⟨M, hM⟩ := (hψ.coordinateDerivative j).1.continuous.bounded_above_of_compact_support
      (hψ.coordinateDerivative j).2
    exact ⟨M, fun x => by simpa only [Real.norm_eq_abs] using hM x⟩
  choose M hM using hbounds
  refine ⟨∑ j, M j ^ 2, Finset.sum_nonneg (fun j _ => sq_nonneg _), ?_⟩
  intro t ht
  have hr : 0 < Real.sqrt (T - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hbound : ∀ x : Vec d, |heatSmooth t (coordinateDerivative j ψ) x| ^ 2 ≤ M j ^ 2 :=
    fun x => pow_le_pow_left₀ (abs_nonneg _) (abs_heatSmooth_le_of_abs_le ht.1 (hM j) x) 2
  calc
    |∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2| ≤
        ∫ x, heatKernel z (Real.sqrt (T - t)) x * M j ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((integrable_heatKernel z hr).mul_const _) ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _), abs_pow]
      exact mul_le_mul_of_nonneg_left (hbound x) (heatKernel_nonneg _ _ _)
    _ = M j ^ 2 := by rw [integral_mul_const, integral_heatKernel z hr, one_mul]

/-- The backward Gaussian weighted gradient energy is integrable up to both endpoints. -/
theorem integrableOn_heatVariance_energy {T : ℝ} (z : Vec d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) :
    IntegrableOn (fun t => ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
      heatSmooth t (coordinateDerivative j ψ) x ^ 2) (Ioo 0 T) := by
  let F : ℝ → ℝ := fun t => ∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2
  let E : ℝ → ℝ := fun t => ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
    heatSmooth t (coordinateDerivative j ψ) x ^ 2
  obtain ⟨C, -, hbound⟩ := exists_heatVariance_energy_bound (T := T) z hψ
  have hmeas : AEStronglyMeasurable E (volume.restrict (Ioo 0 T)) := by
    refine ((aestronglyMeasurable_deriv F (volume.restrict (Ioo 0 T))).const_mul (-1 / 2 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hd := (hasDerivAt_integral_heatKernel_heatSmooth_variance ht.1 ht.2 z hψ).deriv
    change deriv F t = -2 * E t at hd
    change (-1 / 2 : ℝ) * deriv F t = E t
    rw [hd]
    ring
  refine (integrableOn_const (C := C) (s := Ioo 0 T) (measure_Ioo_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (show ‖E t‖ ≤ C by simpa only [Real.norm_eq_abs] using hbound t ht)

/-- The change in Gaussian weighted variance on a positive compact time interval. -/
theorem integral_heatVariance_energy_of_pos {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < T) (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, euclideanHeatKernel (T - a) (x - z) * heatSmooth a ψ x ^ 2) -
      (∫ x, euclideanHeatKernel (T - b) (x - z) * heatSmooth b ψ x ^ 2) =
      2 * ∫ t in a..b, ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
  have hint : IntervalIntegrable (fun t => ∑ j : Fin d, ∫ x,
      heatKernel z (Real.sqrt (T - t)) x * heatSmooth t (coordinateDerivative j ψ) x ^ 2)
      volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    exact (integrableOn_heatVariance_energy (T := T) z hψ).mono_set (fun t ht =>
      ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
      exact hasDerivAt_integral_heatKernel_heatSmooth_variance
        (ha.trans_le ht'.1) (ht'.2.trans_lt hb) z hψ) (hint.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- The Gaussian weighted square converges to its initial-data value as time tends to zero. -/
theorem tendsto_integral_heatVariance_zero {T : ℝ} (hT : 0 < T) (z : Vec d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Tendsto (fun t => ∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2)
      (𝓝[>] 0) (𝓝 (∫ x, euclideanHeatKernel T (x - z) * ψ x ^ 2)) := by
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hM' : ∀ x, |ψ x| ≤ M := fun x => by simpa only [Real.norm_eq_abs] using hM x
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : Vec d => (C * M ^ 2) * euclideanHeatKernel T (x - z)) ?_ ?_ ?_ ?_
  · filter_upwards [] with t
    have hs : Continuous (heatSmooth t ψ) :=
      hψ.2.continuous_convolution_right _ (continuous_euclideanHeatKernel t).locallyIntegrable
        hψ.1.continuous
    exact (((continuous_euclideanHeatKernel (T - t)).comp (continuous_id.sub continuous_const)).mul
      (hs.pow 2)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show 0 < T / 2 by linarith)] with t ht
    filter_upwards [] with x
    have htT : 0 < T - t := by linarith [ht.2]
    have hk : euclideanHeatKernel (T - t) (x - z) ≤ C * euclideanHeatKernel T (x - z) := by
      calc
        euclideanHeatKernel (T - t) (x - z) ≤ (T / (T - t)) ^ ((d : ℝ) / 2) *
            euclideanHeatKernel T (x - z) := euclideanHeatKernel_le_mul htT (by linarith [ht.1]) _
        _ ≤ C * euclideanHeatKernel T (x - z) := by
          apply mul_le_mul_of_nonneg_right _ (euclideanHeatKernel_nonneg hT.le _)
          dsimp [C]
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          rw [div_le_iff₀ htT]
          linarith [ht.2]
    have hu := abs_heatSmooth_le_of_abs_le ht.1 hM' x
    have hu2 : |heatSmooth t ψ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg htT.le _), abs_pow]
    calc
      euclideanHeatKernel (T - t) (x - z) * |heatSmooth t ψ x| ^ 2 ≤
          (C * euclideanHeatKernel T (x - z)) * M ^ 2 := by
        have hk0 : 0 ≤ C * euclideanHeatKernel T (x - z) :=
          mul_nonneg hC (euclideanHeatKernel_nonneg hT.le _)
        exact mul_le_mul hk hu2 (sq_nonneg _) hk0
      _ = _ := by ring
  · exact ((integrable_euclideanHeatKernel (d := d) hT).comp_sub_right z).const_mul _
  · filter_upwards [] with x
    have htlim : Tendsto (fun t : ℝ => T - t) (𝓝[>] 0) (𝓝 T) := by
      have hcont : Continuous (fun t : ℝ => T - t) := by fun_prop
      simpa only [sub_zero] using (hcont.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hk := ((hasDerivAt_euclideanHeatKernel_time hT (x - z)).continuousAt.tendsto).comp htlim
    have hu := tendsto_heatSmooth_zero hψ.1.continuous hψ.2 x
    simpa only [Function.comp_apply, sub_zero] using hk.mul (hu.pow 2)

/-- The heat smoothing tends to an integrable continuous function at time zero. -/
theorem tendsto_heatSmooth_zero_of_integrable {f : Vec d → ℝ} (hf : Continuous f)
    (hfi : Integrable f) (x : Vec d) :
    Tendsto (fun t => heatSmooth t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure (Vec d)))
    (φ := euclideanHeatKernel 1) (fun y => euclideanHeatKernel_nonneg zero_le_one y)
    (integral_euclideanHeatKernel one_pos)
    (by rw [Module.finrank_fin_fun]; exact tendsto_norm_pow_mul_euclideanHeatKernel_one)
    hfi hf.continuousAt (x₀ := x)
  have hc := h.comp (tendsto_rpow_neg_nhdsGT_zero (y := -(1 : ℝ) / 2) (by norm_num))
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp, Module.finrank_fin_fun, heatSmooth, convolution_eq_swap,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [euclideanHeatKernel_eq_scale ht]

/-- Positive-time heat smoothings vary uniformly in space with a bounded time derivative. -/
theorem exists_abs_heatSmooth_sub_le {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ x,
      |heatSmooth b ψ x - heatSmooth a ψ x| ≤ C * (b - a) := by
  have hΔ := contDiff_coordLaplacian hψ.1
  have hcΔ := hasCompactSupport_coordLaplacian hψ.2
  obtain ⟨C, hC⟩ := hΔ.continuous.bounded_above_of_compact_support hcΔ
  have hC' : ∀ x, |coordLaplacian ψ x| ≤ C := fun x => by
    simpa only [Real.norm_eq_abs] using hC x
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' 0)
  refine ⟨C, hC0, ?_⟩
  intro a b ha hab x
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => heatSmooth t ψ x)
    (f' := fun t => heatSmooth t (coordLaplacian ψ) x)
    (fun t ht => (hasDerivAt_heatSmooth (ha.trans_le ht.1) hψ.1 hψ.2 x).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact abs_heatSmooth_le_of_abs_le (ha.trans_le ht.1) hC' x) b ⟨hab, le_rfl⟩
  simpa only [Real.norm_eq_abs] using h

/-- The Gaussian average of a fixed heat-smoothed square converges at its center. -/
theorem tendsto_heatSmooth_sq_zero {T : ℝ} (hT : 0 < T) (z : Vec d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Tendsto (fun s => ∫ x, euclideanHeatKernel s (x - z) * heatSmooth T ψ x ^ 2)
      (𝓝[>] 0) (𝓝 (heatSmooth T ψ z ^ 2)) := by
  let f : Vec d → ℝ := fun x => heatSmooth T ψ x ^ 2
  have hf : Continuous f := by
    exact (hψ.2.continuous_convolution_right _
      (continuous_euclideanHeatKernel T).locallyIntegrable hψ.1.continuous).pow 2
  have hfi : Integrable f := by
    simpa only [f, sq, heatSmooth_eq_kconv] using integrable_kconv_mul (measurable_euclideanHeatKernel T)
      (lintegral_enorm_euclideanHeatKernel_ne_top hT) hψ hψ
  have h := tendsto_heatSmooth_zero_of_integrable hf hfi z
  refine h.congr' (Filter.Eventually.of_forall fun s => ?_)
  rw [heatSmooth_eq_integral]
  change (∫ y, euclideanHeatKernel s y * f (z - y)) =
    ∫ x, euclideanHeatKernel s (x - z) * f x
  rw [← integral_sub_left_eq_self (fun x : Vec d => euclideanHeatKernel s (x - z) * f x) (μ := volume) z]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel_left, euclideanHeatKernel_neg]

/-- The squared heat flow varies uniformly in space on positive time intervals. -/
theorem exists_abs_heatSmooth_sq_sub_le {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ x,
      |heatSmooth b ψ x ^ 2 - heatSmooth a ψ x ^ 2| ≤ C * (b - a) := by
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hM' : ∀ x, |ψ x| ≤ M := fun x => by simpa only [Real.norm_eq_abs] using hM x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  obtain ⟨C, hC, hC'⟩ := exists_abs_heatSmooth_sub_le hψ
  refine ⟨2 * M * C, by positivity, ?_⟩
  intro a b ha hab x
  have h1 := abs_heatSmooth_le_of_abs_le ha hM' x
  have h2 := abs_heatSmooth_le_of_abs_le (ha.trans_le hab) hM' x
  have h3 := hC' ha hab x
  have h4 : |heatSmooth b ψ x + heatSmooth a ψ x| ≤ 2 * M := by
    linarith [abs_add_le (heatSmooth b ψ x) (heatSmooth a ψ x)]
  calc
    |heatSmooth b ψ x ^ 2 - heatSmooth a ψ x ^ 2| =
        |heatSmooth b ψ x - heatSmooth a ψ x| *
          |heatSmooth b ψ x + heatSmooth a ψ x| := by
            rw [← abs_mul]; congr 1; ring
    _ ≤ (C * (b - a)) * (2 * M) := by
      exact mul_le_mul h3 h4 (abs_nonneg _) (mul_nonneg hC (sub_nonneg.mpr hab))
    _ = (2 * M * C) * (b - a) := by ring

/-- A Gaussian-weighted square of the heat flow is integrable. -/
theorem integrable_heatKernel_heatSmooth_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Integrable (fun x => euclideanHeatKernel s (x - z) * heatSmooth t ψ x ^ 2) := by
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hM' : ∀ x, |ψ x| ≤ M := fun x => by simpa only [Real.norm_eq_abs] using hM x
  have hf : Continuous (heatSmooth t ψ) := hψ.2.continuous_convolution_right _
    (continuous_euclideanHeatKernel t).locallyIntegrable hψ.1.continuous
  refine (((integrable_euclideanHeatKernel (d := d) hs).comp_sub_right z).mul_const (M ^ 2)).mono'
    ((((continuous_euclideanHeatKernel s).comp (continuous_id.sub continuous_const)).mul
      (hf.pow 2)).aestronglyMeasurable) ?_
  filter_upwards [] with x
  have hu := abs_heatSmooth_le_of_abs_le ht hM' x
  have hu2 : |heatSmooth t ψ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _), abs_pow]
  exact mul_le_mul_of_nonneg_left hu2 (euclideanHeatKernel_nonneg hs.le _)

/-- Replacing the heat flow by its terminal value changes the Gaussian average at most linearly. -/
theorem exists_abs_integral_heatVariance_sub_le {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T t : ℝ}, 0 < t → t < T → ∀ z : Vec d,
      |(∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2) -
       (∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth T ψ x ^ 2)| ≤ C * (T - t) := by
  obtain ⟨C, hC, hC'⟩ := exists_abs_heatSmooth_sq_sub_le hψ
  refine ⟨C, hC, ?_⟩
  intro T t ht htT z
  have hs : 0 < T - t := sub_pos.mpr htT
  have hi₁ := integrable_heatKernel_heatSmooth_sq hs ht z hψ
  have hi₂ := integrable_heatKernel_heatSmooth_sq hs (ht.trans htT) z hψ
  rw [← integral_sub hi₁ hi₂]
  calc
    |∫ x : Vec d, (euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2 -
        euclideanHeatKernel (T - t) (x - z) * heatSmooth T ψ x ^ 2)| ≤
      ∫ x : Vec d, euclideanHeatKernel (T - t) (x - z) * (C * (T - t)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le
          (((integrable_euclideanHeatKernel (d := d) hs).comp_sub_right z).mul_const _) ?_
        filter_upwards [] with x
        rw [← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hC' ht htT.le x) (euclideanHeatKernel_nonneg hs.le _)
    _ = C * (T - t) := by
      rw [integral_mul_const, integral_sub_right_eq_self, integral_euclideanHeatKernel hs, one_mul]

/-- The Gaussian weighted square converges to the square at the center as time tends to `T`. -/
theorem tendsto_integral_heatVariance_terminal {T : ℝ} (hT : 0 < T) (z : Vec d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Tendsto (fun t => ∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2)
      (𝓝[<] T) (𝓝 (heatSmooth T ψ z ^ 2)) := by
  let F : ℝ → ℝ := fun t => ∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2
  let G : ℝ → ℝ := fun t => ∫ x, euclideanHeatKernel (T - t) (x - z) * heatSmooth T ψ x ^ 2
  have hs : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => T - t) := by fun_prop
      simpa only [sub_self] using (hc.tendsto T).mono_left
        (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t < T at ht
      exact sub_pos.mpr ht
  have hg : Tendsto G (𝓝[<] T) (𝓝 (heatSmooth T ψ z ^ 2)) :=
    (tendsto_heatSmooth_sq_zero hT z hψ).comp hs
  obtain ⟨C, -, hC⟩ := exists_abs_integral_heatVariance_sub_le hψ
  have hdiff : Tendsto (fun t => F t - G t) (𝓝[<] T) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => C * (T - t))
    · filter_upwards [self_mem_nhdsWithin, lt_mem_nhds hT |>.filter_mono nhdsWithin_le_nhds] with t ht ht0
      simpa only [Real.norm_eq_abs, F, G] using hC ht0 ht z
    · have hh := (tendsto_nhdsWithin_iff.mp hs).1.const_mul C
      simpa only [mul_zero] using hh
  have hh := hdiff.add hg
  simpa only [sub_add_cancel, zero_add] using hh

/-- The Gaussian heat variance equals twice the integrated backward gradient energy. -/
theorem integral_heatVariance_eq {T : ℝ} (hT : 0 < T) (z : Vec d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, euclideanHeatKernel T (x - z) * ψ x ^ 2) - heatSmooth T ψ z ^ 2 =
      2 * ∫ t in Ioo 0 T, ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
  have hint : IntervalIntegrable (fun t => ∑ j : Fin d, ∫ x,
      heatKernel z (Real.sqrt (T - t)) x * heatSmooth t (coordinateDerivative j ψ) x ^ 2)
      volume 0 T := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
        (integrableOn_heatVariance_energy z hψ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
    (fun t ht => hasDerivAt_integral_heatKernel_heatSmooth_variance ht.1 ht.2 z hψ)
    (hint.const_mul (-2)) (tendsto_integral_heatVariance_zero hT z hψ)
    (tendsto_integral_heatVariance_terminal hT z hψ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo] at hftc
  linarith

end QSH
