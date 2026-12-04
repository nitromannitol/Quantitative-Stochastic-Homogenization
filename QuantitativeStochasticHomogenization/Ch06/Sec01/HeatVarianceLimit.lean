import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceApproximation
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch04.Sec05.Proposition412Fields

/-!
# Heat variance under weighted approximation

The Gaussian heat variance identity for limits of smooth compactly supported functions.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Weighted approximation of values and gradients yields the heat variance identity. -/
theorem heatVariance_eq_of_approximation {T : ℝ} (hT : 0 < T) (z : Vec d)
    {f : Vec d → ℝ} {g : Vec d → Vec d} {ψ : ℕ → Vec d → ℝ}
    (hf : MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)))
    (hψlp : ∀ n, MemLp (ψ n) 2
      (volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)))
    (hvalues : Tendsto (fun n => ∫ x, (ψ n x - f x) ^ 2 ∂(volume.withDensity
      fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x))) atTop (𝓝 0))
    (hg : Measurable g) (hψ : ∀ n, IsSmoothCompact (ψ n))
    (hgrad : ∀ n, Measurable (gradient (ψ n)))
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x))
    (hgradenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x *
      euclideanSq (gradient (ψ n) x))
    (hdenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x *
      euclideanSq (gradient (ψ n) x - g x))
    (hgradlim : Tendsto (fun n => ∫ x, heatKernel z (Real.sqrt T) x *
      euclideanSq (gradient (ψ n) x - g x)) atTop (𝓝 0)) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)
    Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ ∧
    Integrable (fun p => euclideanSq (heatVectorConvolution g p)) (backwardHeatMeasure T z) ∧
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 =
      2 * ∫ p, euclideanSq (heatVectorConvolution g p) ∂backwardHeatMeasure T z := by
  let μ : Measure (Vec d) := volume.withDensity fun x =>
    ENNReal.ofReal (heatKernel z (Real.sqrt T) x)
  have hμ : μ = heatMeasure z (Real.sqrt T) := rfl
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    exact ⟨heatMeasure_univ z (Real.sqrt_pos.2 hT)⟩
  have hmean : Tendsto (fun n => ∫ x, ψ n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simpa only [mul_one] using
      (tendsto_integral_mul_of_tendsto_integral_sq_sub hf (memLp_const (1 : ℝ)) hψlp hvalues)
  have hsq := tendsto_integral_sq_of_tendsto_integral_sq_sub hf hψlp hvalues
  have henergy := tendsto_heatVariance_energy_of_approximation hT z hg hψ hgrad hgenergy
    hgradenergy hdenergy hgradlim
  have hweighted (u : Vec d → ℝ) : (∫ x, u x ∂μ) =
      ∫ x, heatKernel z (Real.sqrt T) x * u x := by
    change (∫ x, u x ∂volume.withDensity (fun x =>
      ENNReal.ofReal (heatKernel z (Real.sqrt T) x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_heatKernel z (Real.sqrt T)).ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (heatKernel_nonneg _ _ _), smul_eq_mul]
  have hsmooth (n : ℕ) : heatSmooth T (ψ n) z = ∫ x, ψ n x ∂μ := by
    rw [hweighted, heatSmooth_eq_kconv, kconv_apply]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [heatKernel_eq_euclideanHeatKernel_sub, Real.sq_sqrt hT.le]
  have hsecond (n : ℕ) : (∫ x, euclideanHeatKernel T (x - z) * ψ n x ^ 2) =
      ∫ x, ψ n x ^ 2 ∂μ := by
    rw [hweighted]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [heatKernel, Real.sq_sqrt hT.le]
  have heq (n : ℕ) : (∫ x, ψ n x ^ 2 ∂μ) - (∫ x, ψ n x ∂μ) ^ 2 =
      2 * ∫ t in Ioo (0 : ℝ) T, ∑ j : Fin d, ∫ x,
        heatKernel z (Real.sqrt (T - t)) x *
          heatSmooth t (coordinateDerivative j (ψ n)) x ^ 2 := by
    simpa only [hsecond, hsmooth] using integral_heatVariance_eq hT z (hψ n)
  have hl := hsq.sub (hmean.pow 2)
  have hr := henergy.const_mul 2
  refine ⟨hf.integrable one_le_two, hf.integrable_sq,
    (integrable_heatVectorConvolution_energy hT z hg hgenergy).1, ?_⟩
  exact tendsto_nhds_unique hl (hr.congr fun n => (heq n).symm)

end QSH
