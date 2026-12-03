import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianOfHeatConv
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing

/-!
# Stochastic heat Hessian bounds from Gaussian averages

After splitting the heat time, the Hessian majorant integrates the absolute
Gaussian averages against a nonnegative Gaussian of unit mass.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- Gaussian average bounds give a mixed Hessian bound at the sum of the two times. -/
theorem osBound_abs_heatHessianConv_add {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Vec d → ℝ}
    (hFm : Measurable (fun p : Ω × Vec d => F p.1 p.2))
    (hF : ∀ᵐ a ∂P, HasGaussianMoments (F a))
    {t u q θ : ℝ} (ht : 0 < t) (hu : 0 < u) (hq : 1 ≤ q) (hθ : 0 < θ)
    (havg : ∀ y : Vec d, OsBound P (fun a => |heatConv u (F a) y|) q θ)
    (i j : Fin d) (x : Vec d) :
    OsBound P (fun a => |heatHessianConv (t + u) i j (F a) x|) q
      ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t) * θ) := by
  let k : Vec d → ℝ := fun y => euclideanHeatKernel (2 * t) (x - y)
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t)
  have hC : 0 < C := by dsimp [C]; positivity
  have hkt : 0 < 2 * t := by positivity
  have hk : Continuous k := (continuous_euclideanHeatKernel (2 * t)).comp
    (continuous_const.sub continuous_id)
  have hkpos (y : Vec d) : 0 < k y := by
    unfold k euclideanHeatKernel
    positivity
  have hconv : Measurable (fun p : Vec d × Ω => heatConv u (F p.2) p.1) := by
    unfold heatConv
    have hkernel : Measurable (fun p : (Vec d × Ω) × Vec d =>
        euclideanHeatKernel u (p.1.1 - p.2)) :=
      (continuous_euclideanHeatKernel u).measurable.comp
        ((measurable_fst.comp measurable_fst).sub measurable_snd)
    have hflux : Measurable (fun p : (Vec d × Ω) × Vec d => F p.1.2 p.2) :=
      hFm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ((hkernel.mul hflux).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  have hmass : (∫ y, k y * θ) = θ := by
    rw [integral_mul_const]
    change (∫ y, euclideanHeatKernel (2 * t) (x - y)) * θ = θ
    rw [integral_euclideanHeatKernel_sub hkt, one_mul]
  obtain ⟨hInt, hMean⟩ := osBound_integral (P := P) (μ := (volume : Measure (Vec d)))
    (X := fun y a => k y * |heatConv u (F a) y|) (θ := fun y => k y * θ) hq
    ((hk.measurable.comp measurable_fst).mul hconv.abs)
    (fun y a => mul_nonneg (hkpos y).le (abs_nonneg _))
    (hk.measurable.mul_const θ) ((integrable_euclideanHeatKernel_sub hkt x).mul_const θ)
    (by rwa [hmass]) (fun y => (havg y).const_mul (hkpos y))
  rw [hmass] at hMean
  have hH : Measurable (fun a => |heatHessianConv (t + u) i j (F a) x|) := by
    unfold heatHessianConv
    have hkernel : Measurable (fun p : Ω × Vec d =>
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel (t + u))) (x - p.2)) := by
      exact (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top
        (contDiff_euclideanHeatKernel (t + u)) i) j).continuous.measurable.comp
        (measurable_const.sub measurable_snd)
    exact (((hkernel.mul hFm).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable).abs
  refine (hMean.const_mul hC).of_le_ae hH ?_
  filter_upwards [hF, hInt] with a ha hi
  have hm : Measurable (F a) := hFm.comp (measurable_const.prodMk measurable_id)
  rw [heatHessianConv_add ht hu i j hm.aestronglyMeasurable ha x]
  unfold heatHessianConv
  calc |∫ y, coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) (x - y) *
        heatConv u (F a) y| ≤
      ∫ y, |coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) (x - y) *
        heatConv u (F a) y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, C * (k y * |heatConv u (F a) y|) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
        (hi.const_mul C) (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_heatHessian_le ht i j (x - y)) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

end QSH
