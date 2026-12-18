import QuantitativeStochasticHomogenization.AppB.SteinLipschitzKernelBounds

/-!
# Differentiation of the scaled average

For positive scale the derivatives of the average are obtained by
differentiating its kernel inside the integral over the corresponding
sampling support. The proof uses one compact integration region in a
neighborhood of the evaluation point and local integrability of the input.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution ContDiff

noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

private theorem scaledAverage_integral (ρ f : Vec d → ℝ) (q : ℝ × Vec d) :
    scaledAverage ρ f q = ∫ z, f z * jointKernel ρ (q.1, q.2 - z) := by
  unfold scaledAverage
  rw [← convolution_flip]
  simp [convolution_def, jointKernel, smul_eq_mul, mul_comm]

private theorem jointKernel_translate_deriv (ρ : Vec d → ℝ) (j : ℕ) (z : Vec d)
    (q : ℝ × Vec d) :
    iteratedFDeriv ℝ j (fun p : ℝ × Vec d => jointKernel ρ (p.1, p.2-z)) q =
      iteratedFDeriv ℝ j (jointKernel ρ) (q.1, q.2-z) := by
  have he : (fun p : ℝ × Vec d => jointKernel ρ (p.1,p.2-z)) =
      fun p => jointKernel ρ (p-(0,z)) := by
    funext p
    congr 1
    ext <;> simp
  rw [he, iteratedFDeriv_comp_sub]
  congr 1
  ext <;> simp

/-- All mixed derivatives of the scaled average, at positive scale, have
a local integral representation over the kernel support. -/
theorem scaledAverage_deriv {ρ f : Vec d → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    {R : ℝ} (hR : 0 < R) (hρR : tsupport ρ ⊆ Metric.closedBall 0 R)
    (hf : LocallyIntegrable f volume) (j : ℕ) (t : ℝ) (ht : 0 < t) (y : Vec d) :
    iteratedFDeriv ℝ j (scaledAverage ρ f) (t,y) =
      ∫ z in Metric.closedBall y (t*R),
        f z • iteratedFDeriv ℝ j (jointKernel ρ) (t,y-z) := by
  let N : Set (ℝ × Vec d) := Ioo (t/2) (2*t) ×ˢ Metric.ball y 1
  let K := Metric.closedBall y (2*t*R+1)
  let w := K.indicator f
  let F := fun (q : ℝ × Vec d) (z : Vec d) => jointKernel ρ (q.1,q.2-z)
  have hN : IsOpen N := isOpen_Ioo.prod Metric.isOpen_ball
  have hp : (t,y) ∈ N :=
    ⟨⟨half_lt_self ht, by linarith⟩, Metric.mem_ball_self one_pos⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  have hw : Integrable w := (integrable_indicator_iff hK.measurableSet).2
    (hf.integrableOn_isCompact hK)
  have hNp : ∀ p ∈ N, 0 < p.1 := fun p hp => (half_pos ht).trans hp.1.1
  have hs : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => F q z) N := by
    intro z
    refine (jointKernel_smooth hρ).comp
      ((contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn) ?_
    exact fun q hq => ⟨hNp q hq, mem_univ _⟩
  have hm : ∀ m : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ m (fun q => F q z) p) volume := by
    intro m p hp
    have h := (contDiffOn_infty.1 (jointKernel_smooth hρ) m).continuousOn_iteratedFDerivWithin
      le_rfl (positiveScales_open d).uniqueDiffOn
    have hc : ContinuousOn (iteratedFDeriv ℝ m (jointKernel ρ)) (positiveScales d) :=
      h.congr fun q hq => (iteratedFDerivWithin_of_isOpen m (positiveScales_open d) hq).symm
    simp only [F, jointKernel_translate_deriv]
    exact (hc.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
      (fun _ => ⟨hNp p hp, mem_univ _⟩)).aestronglyMeasurable
  have hb : ∀ m : ℕ, ∃ C : ℝ, ∀ᵐ z ∂(volume : Measure (Vec d)), ∀ p ∈ N,
      ‖iteratedFDeriv ℝ m (fun q => F q z) p‖ ≤ C := by
    intro m
    obtain ⟨C, hC, hc⟩ := norm_jointKernel_deriv_le hρ hR hρR m
    refine ⟨C * ((t/2)⁻¹) ^ (d+m), Eventually.of_forall fun z p hp => ?_⟩
    rw [show (fun q => F q z) = fun q => jointKernel ρ (q.1,q.2-z) from rfl,
      jointKernel_translate_deriv]
    exact (hc (p.1,p.2-z) (hNp p hp)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (hNp p hp).le)
        (inv_anti₀ (half_pos ht) hp.1.1.le) _) hC)
  have he : EqOn (scaledAverage ρ f) (fun q => ∫ z, w z * F q z) N := by
    intro p hp
    rw [scaledAverage_integral]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K
    · simp [w, hz, F]
    · have hd : 2*t*R+1 < dist z y := by
        exact lt_of_not_ge hz
      have hc := dist_triangle z p.2 y
      have hpy : dist p.2 y < 1 := hp.2
      have hh : p.1 * R < ‖p.2-z‖ := by
        rw [← dist_eq_norm, dist_comm p.2 z]
        have h := mul_lt_mul_of_pos_right hp.1.2 hR
        linarith
      simp [w, hz, F, jointKernel_zero hρR (q := (p.1,p.2-z)) (hNp p hp) hh]
  rw [((Filter.eventuallyEq_of_mem (hN.mem_nhds hp) he).iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_integral_mul_eq hN hw hs hm hb j hp]
  let B := Metric.closedBall y (t*R)
  have hBK : B ⊆ K := Metric.closedBall_subset_closedBall (by nlinarith)
  rw [← integral_indicator (Metric.isClosed_closedBall.measurableSet)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change w z • iteratedFDeriv ℝ j (fun q => F q z) (t,y) = _
  rw [show (fun q => F q z) = fun q => jointKernel ρ (q.1,q.2-z) from rfl,
    jointKernel_translate_deriv]
  by_cases hz : z ∈ B
  · rw [indicator_of_mem (show z ∈ Metric.closedBall y (t*R) from hz),
      show w z = f z from indicator_of_mem (hBK hz) f]
  · have hh : t*R < ‖y-z‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_not_ge hz
    rw [jointKernel_deriv_zero hρR j (q := (t,y-z)) ht hh, smul_zero, indicator_of_notMem hz]

end QSH.SteinLipschitz
