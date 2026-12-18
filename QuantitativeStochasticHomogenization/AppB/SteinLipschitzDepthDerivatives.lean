import QuantitativeStochasticHomogenization.AppB.SteinLipschitzAverageDerivatives

/-!
# Derivatives of the mollified Lipschitz depth

Subtract the depth at the center inside each differentiated kernel integral.
This removes the zeroth-order value of the depth, leaving a factor of the
scale from its Lipschitz bound. The resulting joint bound includes all
spatial and mixed scale derivatives.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution ContDiff

noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

private theorem constant_scaledAverage (c : ℝ) (q : ℝ × Vec d)
    (hq : q ∈ positiveScales d) :
    scaledAverage PDE.unitConvexApproxKernel (fun _ => c) q = c := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  unfold scaledAverage
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_mul_const, PDE.integral_scaledConvexApproxKernel hρ hq.1, one_mul]

/-- Every positive-order total derivative of the mollified depth is
bounded by C t^{1-j}, uniformly in the center. In particular the mixed
derivatives with one scale derivative are included. -/
theorem smoothDepth_deriv_bound (H : Depth d) (j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ y : Vec d,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Vec d => smoothDepth H q.1 q.2) (t,y)‖ ≤
        C * t * t⁻¹ ^ j := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  let f := jointKernel (PDE.unitConvexApproxKernel (d := d))
  obtain ⟨M, hM, hbound⟩ := norm_jointKernel_deriv_le hρ.smooth one_pos
    hρ.support_subset_closedBall j
  refine ⟨M * (H.L : ℝ) * 2 ^ d, by positivity, fun t ht y => ?_⟩
  let B := Metric.closedBall y t
  let A : Vec d → ((ℝ × Vec d) [×j]→L[ℝ] ℝ) :=
    fun z => iteratedFDeriv ℝ j f (t,y-z)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hL : LocallyIntegrable H.h volume := H.lip.continuous.locallyIntegrable
  have hAb (z : Vec d) : ‖A z‖ ≤ M * t⁻¹ ^ (d+j) := hbound (t,y-z) ht
  have hAc : Continuous A := by
    have hc := ContinuousOn.continuousOn_iteratedFDeriv (jointKernel_smooth hρ.smooth)
      (positiveScales_open d) (k := j) (by exact_mod_cast le_top)
    exact hc.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
      (fun _ => ⟨ht, mem_univ _⟩)
  have hM' : 0 ≤ M * t⁻¹ ^ (d+j) := by positivity
  have hi : ∀ {v : Vec d → ℝ}, IntegrableOn v B → IntegrableOn (fun z => v z • A z) B := by
    intro v hv
    refine (hv.norm.const_mul (M * t⁻¹ ^ (d+j))).mono'
      (hv.aestronglyMeasurable.smul hAc.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hAb z) (norm_nonneg _)
  have hI := hi (hL.integrableOn_isCompact hB)
  have hI0 := hi (v := fun _ => H.h y) (integrableOn_const hB.measure_lt_top.ne)
  have hconst : ∫ z in B, H.h y • A z = 0 := by
    have he := scaledAverage_deriv hρ.smooth one_pos hρ.support_subset_closedBall
      (continuous_const.locallyIntegrable (μ := volume)) j t ht y
        (f := fun _ => H.h y)
    simp only [mul_one] at he
    rw [← he]
    have hty : (t,y) ∈ positiveScales d := ⟨ht, mem_univ _⟩
    have hE : scaledAverage PDE.unitConvexApproxKernel (fun _ => H.h y) =ᶠ[𝓝 (t,y)]
        fun _ => H.h y :=
      Filter.eventuallyEq_of_mem ((positiveScales_open d).mem_nhds hty) fun q hq =>
        constant_scaledAverage _ q hq
    rw [(hE.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne']
    rfl
  change ‖iteratedFDeriv ℝ j (scaledAverage PDE.unitConvexApproxKernel H.h) (t,y)‖ ≤ _
  rw [scaledAverage_deriv hρ.smooth one_pos hρ.support_subset_closedBall hL j t ht y, mul_one]
  change ‖∫ z in B, H.h z • A z‖ ≤ _
  have hsub : (∫ z in B, (H.h z - H.h y) • A z) = ∫ z in B, H.h z • A z := by
    calc (∫ z in B, (H.h z - H.h y) • A z) =
        (∫ z in B, H.h z • A z - H.h y • A z) :=
          integral_congr_ae (Eventually.of_forall fun z => sub_smul (H.h z) (H.h y) (A z))
      _ = (∫ z in B, H.h z • A z) - (∫ z in B, H.h y • A z) := integral_sub hI hI0
      _ = _ := by rw [hconst, sub_zero]
  rw [← hsub]
  have hp (z : Vec d) (hz : z ∈ B) : ‖H.h z - H.h y‖ ≤ (H.L : ℝ) * t := by
    have hh := H.lip.dist_le_mul z y
    rw [Real.dist_eq] at hh
    rw [Real.norm_eq_abs]
    exact hh.trans (mul_le_mul_of_nonneg_left hz NNReal.zero_le_coe)
  have hconstI : IntegrableOn (fun _ : Vec d => ((H.L : ℝ) * t) *
      (M * t⁻¹ ^ (d+j))) B := integrableOn_const hB.measure_lt_top.ne
  have hnorm : ‖∫ z in B, (H.h z - H.h y) • A z‖ ≤
      ∫ _z in B, ((H.L : ℝ) * t) * (M * t⁻¹ ^ (d+j)) := by
    refine norm_integral_le_of_norm_le hconstI ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
    change ‖(H.h z - H.h y) • A z‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hp z hz) (hAb z) (norm_nonneg _) (by positivity)
  calc _ ≤ ∫ _z in B, ((H.L : ℝ) * t) * (M * t⁻¹ ^ (d+j)) := hnorm
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, show volume.real B = (2*t)^d from
        volume_real_metric_closedBall y ht.le]
      rw [mul_pow, pow_add]
      calc _ = (t^d * t⁻¹^d) * (M * (H.L : ℝ) * 2^d * t * t⁻¹^j) := by ring
        _ = _ := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]

end QSH.SteinLipschitz
