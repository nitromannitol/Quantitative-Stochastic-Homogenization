import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives

/-!
# Smoothing the heat Hessian

The heat semigroup smooths the Hessian convolution by adding its time parameter.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A positive heat smoothing adds its time to the heat Hessian convolution. -/
theorem heatConv_heatHessianConv {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i j : Fin d) {f : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hf : HasGaussianMoments f) (x : Vec d) :
    heatConv s (heatHessianConv t i j f) x = heatHessianConv (t + s) i j f x := by
  set K := coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel (d := d) t)) with hK
  set C := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t) with hC
  have hC0 : 0 ≤ C := by positivity
  have h2t : 0 < 2 * t := by positivity
  have hKc : Continuous K :=
    (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top
      (contDiff_euclideanHeatKernel t) i) j).continuous
  have hΦc : ∀ τ : ℝ, Continuous (euclideanHeatKernel (d := d) τ) := fun τ =>
    (contDiff_euclideanHeatKernel τ).continuous
  obtain ⟨B, hB⟩ := hf (s + 2 * t) (by positivity) (euclideanNorm x)
  have hF := (hB x le_rfl).1
  set G : Vec d × Vec d → ℝ := fun p => |f p.1| *
    (euclideanHeatKernel s (x - p.2) * euclideanHeatKernel (2 * t) (p.2 - p.1)) with hG
  have hGm : AEStronglyMeasurable G ((volume : Measure (Vec d)).prod volume) :=
    (hfm.norm.comp_fst).mul (((hΦc s).comp (continuous_const.sub continuous_snd)).mul
      ((hΦc (2 * t)).comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (abs_nonneg _)
    (mul_nonneg (euclideanHeatKernel_nonneg hs.le _) (euclideanHeatKernel_nonneg h2t.le _))
  have hGi : Integrable G ((volume : Measure (Vec d)).prod volume) := by
    refine (integrable_prod_iff hGm).mpr ⟨Eventually.of_forall fun z => by
      simp only [hG]
      exact (integrable_euclideanHeatKernel_mul hs h2t x z).const_mul _, ?_⟩
    refine hF.congr (Eventually.of_forall fun z => ?_)
    simp only [hG, Real.norm_eq_abs]
    have h1 : ∀ y, |(|f z| * (euclideanHeatKernel s (x - y) *
        euclideanHeatKernel (2 * t) (y - z)))| = |f z| * (euclideanHeatKernel s (x - y) *
        euclideanHeatKernel (2 * t) (y - z)) := fun y => abs_of_nonneg (hG0 (z, y))
    simp_rw [h1]
    rw [integral_const_mul, integral_euclideanHeatKernel_mul hs h2t x z]
    ring
  have hint : Integrable (Function.uncurry fun z y =>
      f z * (euclideanHeatKernel s (x - y) * K (y - z)))
      ((volume : Measure (Vec d)).prod volume) := by
    refine (hGi.const_mul C).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact hfm.comp_fst.mul (((hΦc s).comp (continuous_const.sub continuous_snd)).mul
        (hKc.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable
    · simp only [Function.uncurry, hG, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
      have hk := abs_heatHessian_le ht i j (p.2 - p.1)
      have hΦ := euclideanHeatKernel_nonneg (d := d) hs.le (x - p.2)
      calc |f p.1| * (euclideanHeatKernel s (x - p.2) * |K (p.2 - p.1)|)
          ≤ |f p.1| * (euclideanHeatKernel s (x - p.2) *
              (C * euclideanHeatKernel (2 * t) (p.2 - p.1))) := by gcongr
        _ = _ := by ring
  have hkernel (z : Vec d) :
      coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel (d := d) (t + s))) (x - z) =
        ∫ y, euclideanHeatKernel s (x - y) * K (y - z) := by
    have h := foldr_euclideanHeatKernel_semigroup ht hs [j, i] x z
    simp only [List.foldr_cons, List.foldr_nil] at h
    rw [h]
    have hsub := integral_sub_left_eq_self (fun y : Vec d => K (x - y) *
      euclideanHeatKernel s (y - z)) (volume : Measure (Vec d)) (x + z)
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    have h1 : x - (x + z - y) = y - z := by abel
    have h2 : x + z - y - z = x - y := by abel
    rw [h1, h2, mul_comm]
  unfold heatConv heatHessianConv
  calc ∫ y, euclideanHeatKernel s (x - y) * ∫ z, K (y - z) * f z
      = ∫ y, ∫ z, f z * (euclideanHeatKernel s (x - y) * K (y - z)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        ring
    _ = ∫ z, ∫ y, f z * (euclideanHeatKernel s (x - y) * K (y - z)) :=
        (integral_integral_swap hint).symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [integral_const_mul, ← hkernel]
        ring

end QSH
