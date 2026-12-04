import QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import PDEFoundation.PDE.HarmonicFirstDerivCore

/-!
# Endpoint negative Sobolev norm and mollification

The order-one endpoint norm tests against smooth compactly supported functions with
normalized `W^{1,∞}` norm at most one. The scaled smooth kernel carries tests on a ball
to tests on a larger concentric ball.
-/

open MeasureTheory Set Filter
open scoped ENNReal Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The normalized order-one negative Sobolev norm at exponent one. -/
def negativeSobolevOneEndpointNorm (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧ sobolevOneTestNorm ⊤ U ψ ≤ 1},
    ENNReal.ofReal |⨍ x in U, f x * ψ.1 x ∂volume|

/-- The defining bound for a test in the unit ball of `W^{1,∞}`. -/
theorem ofReal_abs_setAverage_le_negativeSobolevOneEndpointNorm {U : Set (Vec d)}
    {f ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) (hψ1 : sobolevOneTestNorm ⊤ U ψ ≤ 1) :
    ENNReal.ofReal |⨍ x in U, f x * ψ x ∂volume| ≤ negativeSobolevOneEndpointNorm U f :=
  le_iSup (fun ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧
    sobolevOneTestNorm ⊤ U ψ ≤ 1} =>
      ENNReal.ofReal |⨍ x in U, f x * ψ.1 x ∂volume|) ⟨ψ, hψ, hψ1⟩

/-- A uniform bound on all endpoint test pairings bounds the endpoint norm. -/
theorem negativeSobolevOneEndpointNorm_le {U : Set (Vec d)} {f : Vec d → ℝ} {B : ℝ≥0∞}
    (h : ∀ ψ : Vec d → ℝ, IsSpatialTest U ψ → sobolevOneTestNorm ⊤ U ψ ≤ 1 →
      ENNReal.ofReal |⨍ x in U, f x * ψ x ∂volume| ≤ B) :
    negativeSobolevOneEndpointNorm U f ≤ B :=
  iSup_le fun ψ => h ψ.1 ψ.2.1 ψ.2.2

/-- Smoothing a test on `B_r` at scale `ℓ` produces a test on `B_R` whenever `r + ℓ ≤ R`. -/
theorem IsSpatialTest.kernelSmooth {ℓ r R : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (hR : r + ℓ ≤ R) {ψ : Vec d → ℝ} (hψ : IsSpatialTest (ball 0 r) ψ) :
    IsSpatialTest (ball 0 R) (kernelSmooth ℓ ψ) := by
  refine ⟨contDiff_kernelSmooth hψ.1 hψ.2.1, hasCompactSupport_kernelSmooth hℓ hψ.2.1, ?_⟩
  have hsmall : tsupport ψ ⊆ PDE.euclideanBall 0 r := by
    intro x hx
    apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).2
    exact hψ.2.2 hx
  intro x hx
  have hx' := tsupport_kernelSmooth_subset hℓ hr hψ.2.1 hsmall hx
  have hx'' := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by linarith)).1 hx'
  change euclideanNorm (x - 0) < R
  exact lt_of_lt_of_le hx'' hR

/-- One derivative falls on the scaled kernel and one on the test function. -/
theorem abs_coordinateDerivative_coordinateDerivative_kernelSmooth_le {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (i j : Fin d) {M : ℝ} (hM : ∀ x, |coordinateDerivative i ψ x| ≤ M) (x : Vec d) :
    |coordinateDerivative j (coordinateDerivative i (kernelSmooth ℓ ψ)) x| ≤
      PDE.harmonicKernelDerivConst d / ℓ * M := by
  have hψi : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i ψ) := by
    exact PDE.contDiff_euclideanCoordDeriv hψ i
  have hcomm : coordinateDerivative i (kernelSmooth ℓ ψ) =
      PDE.harmonicKernelScaled ℓ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        coordinateDerivative i ψ := by
    change PDE.euclideanCoordDeriv i (kernelSmooth ℓ ψ) = _
    rw [euclideanCoordDeriv_kernelSmooth hψ hψc i]
    unfold kernelSmooth
    exact PDE.harmonicScalarConvolution_comm _ _
  rw [hcomm]
  change |PDE.euclideanCoordDeriv j
    (PDE.harmonicKernelScaled ℓ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      coordinateDerivative i ψ) x| ≤ _
  rw [PDE.euclideanCoordDeriv_harmonicKernelScaled_convolution hℓ
    hψi.continuous.locallyIntegrable]
  exact PDE.abs_euclideanCoordDeriv_convolution_le_DerivConst hℓ
    hψi.continuous.locallyIntegrable x M (fun y _ => hM y) j

/-- A global coordinate-gradient bound controls translations of a smooth function. -/
theorem abs_sub_comp_sub_le_of_coordinateDerivative_le_one {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hgrad : ∀ (i : Fin d) x, |coordinateDerivative i ψ x| ≤ 1)
    (x y : Vec d) :
    |ψ x - ψ (x - y)| ≤ Real.sqrt d * PDE.vecEuclideanNorm y := by
  have hG : ∀ z, gradSq ψ z ≤ d := by
    intro z
    unfold gradSq
    calc
      ∑ j : Fin d, coordinateDerivative j ψ z ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := hgrad j z
        have hp : 0 ≤ |coordinateDerivative j ψ z| := abs_nonneg _
        have hs : |coordinateDerivative j ψ z| ^ 2 = coordinateDerivative j ψ z ^ 2 := sq_abs _
        nlinarith
      _ = d := by simp
  have hint : IntegrableOn (fun t : ℝ => gradSq ψ (x - y + t • y)) (Ioc 0 1) := by
    have hc : Continuous (fun t : ℝ => gradSq ψ (x - y + t • y)) := by
      exact (continuous_gradSq hψ).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    exact (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hI : (∫ t in Ioc (0 : ℝ) 1, gradSq ψ (x - y + t • y)) ≤ d := by
    calc
      _ ≤ ∫ _t in Ioc (0 : ℝ) 1, (d : ℝ) :=
        integral_mono hint (integrable_const _) (fun t => hG _)
      _ = d := by simp
  have hsq := sq_sub_comp_sub_le hψ x y
  have hy : 0 ≤ euclideanSq y := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hnorm : PDE.vecEuclideanNorm y ^ 2 = euclideanSq y := by
    unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot euclideanSq dot
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hdim : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hbound : (ψ x - ψ (x - y)) ^ 2 ≤ (d : ℝ) * euclideanSq y := by
    calc
      _ ≤ euclideanSq y * ∫ t in Ioc (0 : ℝ) 1, gradSq ψ (x - y + t • y) := hsq
      _ ≤ euclideanSq y * d := mul_le_mul_of_nonneg_left hI hy
      _ = d * euclideanSq y := mul_comm _ _
  have hsqrt := Real.sq_sqrt hdim
  have hn : 0 ≤ PDE.vecEuclideanNorm y := by
    unfold PDE.vecEuclideanNorm
    exact Real.sqrt_nonneg _
  have ha := abs_nonneg (ψ x - ψ (x - y))
  have hb := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hn
  have habs : |ψ x - ψ (x - y)| ^ 2 = (ψ x - ψ (x - y)) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|ψ x - ψ (x - y)| - Real.sqrt d * PDE.vecEuclideanNorm y),
    mul_self_nonneg (Real.sqrt d * PDE.vecEuclideanNorm y)]

/-- A smooth function with coordinate gradients bounded by one is uniformly approximated by its
scaled-kernel smoothing, with error at most `√d ℓ`. -/
theorem abs_sub_kernelSmooth_le_of_coordinateDerivative_le_one {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hgrad : ∀ (i : Fin d) x, |coordinateDerivative i ψ x| ≤ 1) (x : Vec d) :
    |ψ x - kernelSmooth ℓ ψ x| ≤ Real.sqrt d * ℓ := by
  let ρ : Vec d → ℝ := PDE.harmonicKernelScaled ℓ
  have hρc : Continuous ρ := (PDE.harmonicKernelScaled_smooth ℓ).continuous
  have hρs : HasCompactSupport ρ := PDE.harmonicKernelScaled_hasCompactSupport hℓ
  have hρ0 : ∀ y, 0 ≤ ρ y := PDE.harmonicKernelScaled_nonneg hℓ
  have hρ1 : ∫ y, ρ y = 1 := PDE.harmonicKernelScaled_integral_eq_one hℓ
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hprod : Integrable (fun y => ψ (x - y) * ρ y) := by
    have hc : Continuous (fun y => ψ (x - y) * ρ y) :=
      (hψ.continuous.comp (continuous_const.sub continuous_id)).mul hρc
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_mul_of_right hρs)
  have hpt : ψ x - kernelSmooth ℓ ψ x = ∫ y, (ψ x - ψ (x - y)) * ρ y := by
    rw [kernelSmooth_apply]
    change ψ x - ∫ y, ρ y * ψ (x - y) = _
    have heq : (fun y => (ψ x - ψ (x - y)) * ρ y) =
        fun y => ψ x * ρ y - ψ (x - y) * ρ y := by
      funext y
      ring
    rw [heq, integral_sub (hρi.const_mul _) hprod, integral_const_mul, hρ1, mul_one]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hpoint : ∀ y, ‖(ψ x - ψ (x - y)) * ρ y‖ ≤ (Real.sqrt d * ℓ) * ρ y := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 y)]
    by_cases hy : ρ y = 0
    · simp [hy]
    · have hy' : PDE.vecEuclideanNorm y < ℓ := by
        have hm := PDE.harmonicKernelScaled_tsupport_subset hℓ (subset_tsupport ρ hy)
        simpa only [sub_zero] using (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hℓ).1 hm
      exact mul_le_mul_of_nonneg_right
        ((abs_sub_comp_sub_le_of_coordinateDerivative_le_one hψ hgrad x y).trans
          (mul_le_mul_of_nonneg_left hy'.le (Real.sqrt_nonneg _))) (hρ0 y)
  calc
    |ψ x - kernelSmooth ℓ ψ x| = |∫ y, (ψ x - ψ (x - y)) * ρ y| := by rw [hpt]
    _ ≤ ∫ y, (Real.sqrt d * ℓ) * ρ y := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hρi.const_mul _) (Eventually.of_forall hpoint)
    _ = Real.sqrt d * ℓ := by rw [integral_const_mul, hρ1, mul_one]

/-- The unit `W^{1,∞}` test bound controls each coordinate derivative everywhere. -/
theorem IsSpatialTest.abs_coordinateDerivative_le_one {U : Set (Vec d)}
    (hUt : volume U ≠ ⊤) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ)
    (hψ1 : sobolevOneTestNorm ⊤ U ψ ≤ 1) (i : Fin d) (x : Vec d) :
    |coordinateDerivative i ψ x| ≤ 1 := by
  let g := coordinateDerivative i ψ
  have hg : Continuous g := continuous_coordinateDerivative (hψ.1.of_le (by norm_num)) i
  have hgc : HasCompactSupport g := PDE.hasCompactSupport_euclideanCoordDeriv hψ.2.1 i
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  have hnorm : eLpNorm g ⊤ (PDE.normalizedVolumeOn U) ≠ ⊤ := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact (eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall hM)).ne
  have hle : (PDE.eLpMeanNormOn U ⊤ g).toReal ≤ 1 := by
    have hs : (PDE.eLpMeanNormOn U ⊤ g).toReal ≤
        ∑ j : Fin d, (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative j ψ)).toReal :=
      by
        simpa only [g] using (Finset.single_le_sum
          (f := fun j : Fin d => (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative j ψ)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
    have hn : 0 ≤ (volume U).toReal ^ (-(1 : ℝ) / d) *
        (PDE.eLpMeanNormOn U ⊤ ψ).toReal := by positivity
    unfold sobolevOneTestNorm at hψ1
    linarith
  have hle' : eLpNorm g ⊤ (PDE.normalizedVolumeOn U) ≤ 1 := by
    apply (ENNReal.toReal_le_toReal hnorm ENNReal.one_ne_top).1
    simpa only [PDE.eLpMeanNormOn, ENNReal.toReal_one] using hle
  have hae : ∀ᵐ y ∂(PDE.normalizedVolumeOn U), |g y| ≤ 1 := by
    have hh := (ae_le_eLpNormEssSup (f := g) (μ := PDE.normalizedVolumeOn U)).mono
      (fun y hy => hy.trans (eLpNormEssSup_le_eLpNorm_top.trans hle'))
    filter_upwards [hh] with y hy
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_one] using hy
  have hae' : ∀ᵐ y ∂(volume.restrict U), |g y| ≤ 1 := by
    have hne : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hUt
    simpa only [PDE.normalizedVolumeOn, PDE.volumeOn, Measure.ae_ennreal_smul_measure_eq hne] using hae
  have hall : ∀ᵐ y ∂volume, |g y| ≤ 1 := by
    filter_upwards [ae_imp_of_ae_restrict hae'] with y hy
    by_cases hyU : y ∈ U
    · exact hy hyU
    · have hz : coordinateDerivative i ψ y = 0 :=
        coordinateDerivative_eq_zero_of_notMem_tsupport (fun h => hyU (hψ.2.2 h)) i
      simp [g, hz]
  have heq : (fun y => min |g y| 1) = (fun y => |g y|) := by
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := volume) ?_ (hg.abs.min continuous_const) hg.abs
    filter_upwards [hall] with y hy
    exact min_eq_left hy
  have hx := congrFun heq x
  exact min_eq_left_iff.mp hx

/-- Endpoint unit tests are uniformly approximated by the scaled-kernel smoothing. -/
theorem IsSpatialTest.abs_sub_kernelSmooth_le {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) (hψ1 : sobolevOneTestNorm ⊤ U ψ ≤ 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Vec d) :
    |ψ x - QSH.kernelSmooth ℓ ψ x| ≤ Real.sqrt d * ℓ :=
  abs_sub_kernelSmooth_le_of_coordinateDerivative_le_one hℓ
    (hψ.1.of_le (by norm_num)) (fun i x => hψ.abs_coordinateDerivative_le_one hUt hψ1 i x) x

/-- Second derivatives of the smoothing of an endpoint unit test are bounded by the kernel's
first derivative constant divided by the smoothing scale. -/
theorem IsSpatialTest.abs_coordinateDerivative_coordinateDerivative_kernelSmooth_le
    {U : Set (Vec d)} (hUt : volume U ≠ ⊤) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ)
    (hψ1 : sobolevOneTestNorm ⊤ U ψ ≤ 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i j : Fin d) (x : Vec d) :
    |coordinateDerivative j (coordinateDerivative i (QSH.kernelSmooth ℓ ψ)) x| ≤
      PDE.harmonicKernelDerivConst d / ℓ := by
  simpa only [mul_one] using
    (QSH.abs_coordinateDerivative_coordinateDerivative_kernelSmooth_le hℓ hψ.1 hψ.2.1 i j
      (fun x => hψ.abs_coordinateDerivative_le_one hUt hψ1 i x) x)

end QSH
