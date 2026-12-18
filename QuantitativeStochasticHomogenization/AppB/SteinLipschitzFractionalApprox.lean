import QuantitativeStochasticHomogenization.AppB.SteinLipschitzDensity
import QuantitativeStochasticHomogenization.AppB.HigherFractionalSampling
import PDEFoundation.PDE.HarmonicConvolution
import QuantitativeStochasticHomogenization.Front.MultiIndexIterated

/-!
# Quantitative one-scale approximation on a special Lipschitz domain

For the higher noninteger extension estimate, the inward shift and its
sampling ball are the same as in the integer density proof. Apply the
normalized and cancelling kernel estimates to the value and derivative
of the shifted mollifier, respectively.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Convolution Topology
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- Uniform norm bounds for the unit kernel at the scale t/(2(L+1)). -/
private theorem shiftedUnitKernel_deriv_bound (H : Depth d) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ z : Vec d,
      ‖iteratedFDeriv ℝ j (PDE.scaledConvexApproxKernel PDE.unitConvexApproxKernel
        (t/(2*((H.L:ℝ)+1)))) z‖ ≤ C * t ^ (-(d : ℝ)-(j : ℝ)) := by
  let ρ := PDE.unitConvexApproxKernel (d := d)
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  obtain ⟨C,hC,hb⟩ := norm_jointKernel_deriv_le hρ.smooth one_pos hρ.support_subset_closedBall j
  let B : ℝ := 2*((H.L:ℝ)+1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C*B^(d+j),by positivity,fun t ht z => ?_⟩
  let a := t/B
  have ha : 0 < a := div_pos ht hB
  have hs := spatialSection_deriv_bound ha (jointKernel_smooth hρ.smooth) j z 0
  simp only [sub_zero,jointKernel] at hs
  refine (hs.trans (hb (a,z) ha)).trans_eq ?_
  change C * a⁻¹^(d+j) = C*B^(d+j)*t^(-(d:ℝ)-(j:ℝ))
  have he : t⁻¹^(d+j) = t ^ (-(d:ℝ)-(j:ℝ)) := by
    rw [← Real.rpow_natCast,Real.inv_rpow ht.le,← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  rw [show a⁻¹ = B*t⁻¹ by dsimp [a]; rw [inv_div,div_eq_mul_inv],mul_pow,he]
  ring

private theorem reflect_kernel_integral (κ f : Vec d → ℝ) (y : Vec d) :
    (∫ z, κ z * f (y-z)) = ∫ z, κ (y-z) * f z := by
  rw [← integral_sub_left_eq_self (fun z => κ z * f (y-z)) volume y]
  simp only [sub_sub_cancel]

private theorem integrable_sampling_product {κ F : Vec d → ℝ} {S : Set (Vec d)}
    (hκ : Continuous κ) (hS : IsCompact S) (hκ0 : ∀ y ∉ S, κ y = 0)
    (hF : LocallyIntegrable F volume) : Integrable (fun y => κ y*F y) := by
  have hc : HasCompactSupport κ := hS.of_isClosed_subset (isClosed_tsupport κ)
    (closure_minimal (fun y hy => by by_contra hn; exact hy (hκ0 y hn)) hS.isClosed)
  obtain ⟨M,hM⟩ := hκ.bounded_above_of_compact_support hc
  have hI := (hF.integrableOn_isCompact hS).bdd_mul hκ.aestronglyMeasurable (Eventually.of_forall hM)
  have hs : Function.support (fun y => κ y*F y) ⊆ S := by
    intro y hy
    by_contra hn
    exact hy (show κ y * F y = 0 by rw [hκ0 y hn,zero_mul])
  exact (integrableOn_iff_integrable_of_support_subset hs).1 hI

/-- At every x in the special domain, for t>0, the actual mollified value
and the extra derivative obey the local averaging bounds required in the
common-order interpolation estimate. The same sampling region works for
both, and the constants are uniform in the W^{s,p} input. -/
theorem shiftedMollifier_pointwise_rpow_bounds (H : Depth d) {p : ℝ} (hp : 1 < p) :
    ∃ L C₀ C₁ : ℝ, 0 < L ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (g : Vec d → ℝ), MemLp g (ENNReal.ofReal p) (volume.restrict H.interior) →
      ∀ t : ℝ, 0 < t → ∀ x ∈ H.interior,
        let a := t/(2*((H.L:ℝ)+1))
        let φ := fun y => PDE.wholeSpaceMollify a (H.interior.indicator g) (y+t • H.n)
        let I := ∫⁻ z in H.interior ∩ ball x (L*t), ENNReal.ofReal (|g z-g x|^p)
        ENNReal.ofReal (|φ x-g x|^p) ≤ ENNReal.ofReal (C₀*t^(-(d:ℝ)))*I ∧
        ∀ i : Fin d, ENNReal.ofReal (|coordinateDerivative i φ x|^p) ≤
          ENNReal.ofReal (C₁*t^(-(d:ℝ)-p))*I := by
  obtain ⟨M₀,hM₀,hb₀⟩ := shiftedUnitKernel_deriv_bound H 0
  obtain ⟨M₁,hM₁,hb₁⟩ := shiftedUnitKernel_deriv_bound H 1
  let L : ℝ := 2*d+2
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,M₀^p,M₁^p,hL,Real.rpow_nonneg hM₀ _,Real.rpow_nonneg hM₁ _,?_⟩
  intro g hg t ht x hx
  dsimp only
  let a := t/(2*((H.L:ℝ)+1))
  let F := H.interior.indicator g
  let y := x+t • H.n
  let K := PDE.scaledConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) a
  let φ := fun z => PDE.wholeSpaceMollify a F (z+t • H.n)
  let S := Metric.closedBall y a
  let V := H.interior ∩ ball x (L*t)
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have ha : 0 < a := div_pos ht (by positivity)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSD : S ⊆ H.interior := inward_ball_subset H hx ht le_rfl
  have ha2 : 2*a ≤ t := by
    dsimp [a]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [show 0 ≤ (H.L:ℝ) from NNReal.zero_le_coe])
  have hSV : S ⊆ V := by
    intro z hz
    refine ⟨hSD hz,?_⟩
    change euclideanNorm (z-x) < L*t
    have hz' : ‖z-y‖ ≤ a := by
      change dist z y ≤ a at hz
      rw [dist_eq_norm] at hz
      exact hz
    have hy : ‖y-x‖ ≤ t := by
      rw [show y-x = t • H.n by dsimp [y]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le H.norm_n
    have hd : ‖z-x‖ ≤ a+t := by
      rw [show z-x = (z-y)+(y-x) by abel]
      exact (norm_add_le _ _).trans (add_le_add hz' hy)
    exact (GraphCylinderGeometry.euclideanNorm_le_mul_norm (z-x)).trans_lt
      (by dsimp [L]; nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) d),
        mul_le_mul_of_nonneg_left ha2 (Nat.cast_nonneg (α:=ℝ) d)])
  have hvol : volume S ≤ ENNReal.ofReal (1*t^(d:ℝ)) := by
    rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,← measureReal_def,
      volume_real_metric_closedBall y ha.le,one_mul,Real.rpow_natCast]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ha2 _)
  have hVdiff : (∫⁻ z in S, ENNReal.ofReal (|F z-g x|^p)) ≤
      ∫⁻ z in V, ENNReal.ofReal (|g z-g x|^p) := by
    calc _ = ∫⁻ z in S, ENNReal.ofReal (|g z-g x|^p) := by
          refine setLIntegral_congr_fun hS.measurableSet fun z hz => ?_
          rw [show F z = g z from indicator_of_mem (hSD hz) _]
      _ ≤ _ := lintegral_mono_set hSV
  have hFM : MemLp F (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict H.interior_open.measurableSet).2 hg
  have hF := hFM.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)
  have hFm := hFM.aemeasurable.restrict (s:=S)
  have hK := PDE.contDiff_scaledConvexApproxKernel hρ a
  have hKc := PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha
  have hκ0 : ∀ z ∉ S, K (y-z) = 0 := by
    intro z hz
    apply PDE.scaledUnitKernel_eq_zero_of_lt_norm ha
    have hz' : ¬ dist z y ≤ a := hz
    rw [dist_comm,dist_eq_norm] at hz'
    exact lt_of_not_ge hz'
  have hκ₀ : Continuous (fun z => K (y-z)) := hK.continuous.comp (continuous_const.sub continuous_id)
  have hKzero : ∀ i, ∀ z ∉ S, coordinateDerivative i K (y-z) = 0 := by
    intro i z hz
    have hz' : ¬ dist z y ≤ a := hz
    rw [dist_comm,dist_eq_norm] at hz'
    have he : a < ‖y-z‖ := lt_of_not_ge hz'
    have ho : IsOpen {w : Vec d | a < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hm : ∀ᶠ w in 𝓝 (y-z), a < ‖w‖ := ho.mem_nhds he
    have hloc : K =ᶠ[𝓝 (y-z)] (fun _ => 0) := hm.mono fun w hw =>
      PDE.scaledUnitKernel_eq_zero_of_lt_norm ha hw
    simp [coordinateDerivative,hloc.fderiv_eq]
  have hInt (κ : Vec d → ℝ) (hκ : Continuous κ) (h0 : ∀ z ∉ S, κ z = 0) :
      Integrable κ ∧ Integrable (fun z => κ z*F z) :=
    ⟨by
      refine hκ.integrable_of_hasCompactSupport (hS.of_isClosed_subset (isClosed_tsupport κ)
        (closure_minimal (fun z hz => by by_contra hn; exact hz (h0 z hn)) hS.isClosed)),
      integrable_sampling_product hκ hS h0 hF⟩
  constructor
  · obtain ⟨hi,hif⟩ := hInt (fun z => K (y-z)) hκ₀ hκ0
    have hb : ∀ z ∈ S, |K (y-z)| ≤ M₀*t^(-(d:ℝ)-(0:ℕ)) := by
      intro z _
      have h := hb₀ t ht (y-z)
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero] using h
    have h := scaled_kernelDifference_rpow_le hp ht zero_le_one hM₀ 0 hS.measurableSet hvol
      hκ0 hb hi hif hFm (g x)
    have hmass : ∫ z, K (y-z) = 1 :=
      (integral_sub_left_eq_self K volume y).trans (PDE.integral_scaledConvexApproxKernel hρ ha)
    have hφ : φ x = ∫ z, K (y-z)*F z := by
      change PDE.wholeSpaceMollify a F y = _
      simp only [PDE.wholeSpaceMollify,convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul]
      exact reflect_kernel_integral K F y
    change ENNReal.ofReal (|φ x-g x|^p) ≤ ENNReal.ofReal (M₀^p*t^(-(d:ℝ)))*_
    simp only [hmass,one_mul,← hφ,Nat.cast_zero,zero_mul,sub_zero,Real.one_rpow,mul_one] at h
    exact h.trans (mul_le_mul_right hVdiff _)
  · intro i
    let κ := fun z => coordinateDerivative i K (y-z)
    have hκ : Continuous κ := (continuous_coordinateDerivative (hK.of_le (by simp)) i).comp
      (continuous_const.sub continuous_id)
    obtain ⟨hi,hif⟩ := hInt κ hκ (hKzero i)
    have hb : ∀ z ∈ S, |κ z| ≤ M₁*t^(-(d:ℝ)-(1:ℕ)) := by
      intro z _
      have h := hb₁ t ht (y-z)
      rw [norm_iteratedFDeriv_one] at h
      rw [← Real.norm_eq_abs,show κ z = fderiv ℝ K (y-z) (unitVector i) from rfl]
      have hn := (fderiv ℝ K (y-z)).le_opNorm (unitVector i)
      rw [norm_unitVector,mul_one] at hn
      exact hn.trans h
    have h := scaled_kernelDifference_rpow_le hp ht zero_le_one hM₁ 1 hS.measurableSet hvol
      (hKzero i) hb hi hif hFm (g x)
    have hmass : ∫ z, κ z = 0 := (integral_sub_left_eq_self (coordinateDerivative i K) volume y).trans
      (integral_coordinateDerivative_univ_eq_zero ⟨hK,hKc,subset_univ _⟩ i)
    have hφ : coordinateDerivative i φ x = ∫ z, κ z*F z := by
      unfold coordinateDerivative φ
      rw [fderiv_comp_add_right]
      change PDE.euclideanCoordDeriv i (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] F) y = _
      rw [PDE.euclideanCoordDeriv_convolution_left hKc hK hF i]
      simp only [convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul]
      exact reflect_kernel_integral (coordinateDerivative i K) F y
    change ENNReal.ofReal (|coordinateDerivative i φ x|^p) ≤ ENNReal.ofReal (M₁^p*t^(-(d:ℝ)-p))*_
    change ENNReal.ofReal (|(∫ z, κ z*F z)-(∫ z,κ z)*g x|^p) ≤ _ at h
    rw [hmass,zero_mul,sub_zero,← hφ] at h
    simp only [Nat.cast_one,one_mul,Real.one_rpow,mul_one] at h
    exact h.trans (mul_le_mul_right hVdiff _)

end QSH.SteinLipschitz
