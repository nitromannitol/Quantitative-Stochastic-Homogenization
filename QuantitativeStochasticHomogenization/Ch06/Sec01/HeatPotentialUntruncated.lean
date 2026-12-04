import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialSmallTime

/-!
# The untruncated small-time heat potential

The absolute heat gradient is time integrable almost everywhere and obeys the
small-time spatial L² estimate under polynomial L² ball growth.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace QSH

variable {d : ℕ}

theorem lintegral_Ioc_rpow_neg_half_le {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) :
    ∫⁻ t in Ioc 0 T, ENNReal.ofReal (c * t ^ (-(1 / 2 : ℝ))) ≤
      ENNReal.ofReal (c * (2 * T ^ (1 / 2 : ℝ))) := by
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (-(1 / 2 : ℝ))) (Ioc 0 T) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg ht.1.le _))]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  have e : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  norm_num
  ring_nf
  exact le_rfl

/-- The absolute heat gradient satisfies the untruncated small-time estimate. -/
theorem lintegral_heatGradConv_time_sq_le {F : Vec d → ℝ} (hFm : Measurable F) {M R₀ : ℝ}
    (hM : 0 ≤ M) (hR₀ : 0 < R₀)
    (hgrowth : ∀ R : ℝ, R₀ ≤ R → ∫⁻ y in ball 0 R, ‖F y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * R ^ d))
    (i : Fin d) {r T : ℝ} (hr : R₀ ≤ r) (hT0 : 0 < T) (hTr : T ≤ r ^ 2) :
    ∫⁻ x in ball 0 r, (∫⁻ t in Ioc 0 T, ‖heatGradConv t i F x‖ₑ) ^ 2 ≤
      ENNReal.ofReal (smallTimeConst d * M * T * r ^ d) := by
  have hc₁0 := smallTimeGradConst_nonneg d
  have hGc := smallTimeGaussConst_nonneg d
  have hI : ∫⁻ t in Ioc 0 T, smallTimeWeight d t ≤
      ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) :=
    lintegral_Ioc_rpow_neg_half_le hT0 hc₁0
  have hpt : ∀ x, (∫⁻ t in Ioc 0 T, ‖heatGradConv t i F x‖ₑ) ^ 2 ≤
      ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
        ∫⁻ t in Ioc 0 T, smallTimeWeight d t * heatConvEnorm F 2 t x := by
    intro x
    have h1 : (∫⁻ t in Ioc 0 T, ‖heatGradConv t i F x‖ₑ) ≤
        ∫⁻ t in Ioc 0 T, smallTimeWeight d t * heatConvEnorm F 1 t x :=
      setLIntegral_mono' measurableSet_Ioc fun t ht => enorm_heatGradConv_le ht.1 i F x
    have h2 := sq_lintegral_mul_le (μ := volume.restrict (Ioc 0 T))
      (measurable_smallTimeWeight d).aemeasurable
      (measurable_heatConvEnorm_time hFm 1 x).aemeasurable
    calc (∫⁻ t in Ioc 0 T, ‖heatGradConv t i F x‖ₑ) ^ 2
        ≤ (∫⁻ t in Ioc 0 T, smallTimeWeight d t * heatConvEnorm F 1 t x) ^ 2 := by gcongr
      _ ≤ (∫⁻ t in Ioc 0 T, smallTimeWeight d t) *
          ∫⁻ t in Ioc 0 T, smallTimeWeight d t * heatConvEnorm F 1 t x ^ 2 := h2
      _ ≤ _ := by
          refine mul_le_mul' hI (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
          exact mul_le_mul' le_rfl (heatConvEnorm_sq_le ht.1 hFm x)
  have hw2 : Measurable (fun p : Vec d × ℝ => smallTimeWeight d p.2) :=
    (measurable_smallTimeWeight d).comp measurable_snd
  have hswapm : Measurable (fun p : Vec d × ℝ =>
      smallTimeWeight d p.2 * heatConvEnorm F 2 p.2 p.1) :=
    hw2.mul (measurable_heatConvEnorm_swap hFm 2)
  have hT2 : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    norm_num
  calc ∫⁻ x in ball 0 r, (∫⁻ t in Ioc 0 T, ‖heatGradConv t i F x‖ₑ) ^ 2
      ≤ ∫⁻ x in ball 0 r, ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          ∫⁻ t in Ioc 0 T, smallTimeWeight d t * heatConvEnorm F 2 t x := lintegral_mono hpt
    _ = ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          ∫⁻ x in ball 0 r, ∫⁻ t in Ioc 0 T, smallTimeWeight d t * heatConvEnorm F 2 t x :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          ∫⁻ t in Ioc 0 T, ∫⁻ x in ball 0 r, smallTimeWeight d t * heatConvEnorm F 2 t x := by
        rw [lintegral_lintegral_swap hswapm.aemeasurable]
    _ = ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          ∫⁻ t in Ioc 0 T, smallTimeWeight d t * ∫⁻ x in ball 0 r, heatConvEnorm F 2 t x := by
        congr 1
        refine lintegral_congr fun t => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          ∫⁻ t in Ioc 0 T, smallTimeWeight d t * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (1 / 16) * (smallTimeGaussConst d * M * r ^ d)) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun t ht =>
          mul_le_mul' le_rfl (lintegral_ball_heatConvEnorm_sq_le hFm hM hR₀ hgrowth hr
            ht.1 (ht.2.trans hTr)))
    _ = ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          ((∫⁻ t in Ioc 0 T, smallTimeWeight d t) * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (1 / 16) * (smallTimeGaussConst d * M * r ^ d))) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
          (ENNReal.ofReal (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ))) *
            ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 16) *
              (smallTimeGaussConst d * M * r ^ d))) :=
        mul_le_mul' le_rfl (mul_le_mul' hI le_rfl)
    _ = ENNReal.ofReal (smallTimeConst d * M * T * r ^ d) := by
        have hr0 : 0 < r := lt_of_lt_of_le hR₀ hr
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold smallTimeConst
        calc smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ)) *
              (smallTimeGradConst d * (2 * T ^ (1 / 2 : ℝ)) *
                ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 16) * (smallTimeGaussConst d * M * r ^ d)))
            = 4 * smallTimeGradConst d ^ 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) *
                Real.exp (1 / 16) * smallTimeGaussConst d) * M * (T ^ (1 / 2 : ℝ)) ^ 2 *
                r ^ d := by ring
          _ = _ := by rw [hT2]


/-- The heat-gradient convolution is time integrable at almost every point of the ball. -/
theorem ae_integrableOn_heatGradConv {F : Vec d → ℝ} (hFm : Measurable F) {M R₀ : ℝ}
    (hM : 0 ≤ M) (hR₀ : 0 < R₀)
    (hgrowth : ∀ R : ℝ, R₀ ≤ R → ∫⁻ y in ball 0 R, ‖F y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * R ^ d))
    (i : Fin d) {r T : ℝ} (hr : R₀ ≤ r) (hT0 : 0 < T) (hTr : T ≤ r ^ 2) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Vec d) r),
      IntegrableOn (fun t => heatGradConv t i F x) (Ioc 0 T) volume := by
  have hm : Measurable (fun p : Vec d × ℝ => ‖heatGradConv p.2 i F p.1‖ₑ) := by
    have h := (stronglyMeasurable_heatGradKernelConv i hFm).measurable.comp
      (measurable_snd.prodMk measurable_fst)
    simpa only [heatGradConv_eq_kernel, Function.comp_apply] using h.enorm
  have hm' : Measurable (fun x : Vec d => (∫⁻ t in Ioc 0 T,
      ‖heatGradConv t i F x‖ₑ) ^ 2) :=
    (Measurable.lintegral_prod_right' hm).pow_const 2
  have hb := lintegral_heatGradConv_time_sq_le hFm hM hR₀ hgrowth i hr hT0 hTr
  have hfin := ae_lt_top' hm'.aemeasurable (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  filter_upwards [hfin] with x hx
  refine ⟨aestronglyMeasurable_heatGradConv_restrict _ i hFm x, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (ENNReal.pow_lt_top_iff.mp hx).resolve_right (by norm_num)

end QSH
