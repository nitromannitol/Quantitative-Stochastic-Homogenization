import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch04.Sec04.AffineHighContrastTransport

/-!
# Dilation of zero-boundary Sobolev data

Positive dilations preserve zero-boundary Sobolev data, with the function scaled
by the inverse dilation factor and its gradient composed with the dilation.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Pulling a compactly supported smooth test back under a positive dilation preserves its support. -/
theorem IsSpatialTest.comp_smul_inv {W : Set (Vec d)} {c : ℝ} (hc : 0 < c)
    {v : Vec d → ℝ} (hv : IsSpatialTest (c • W) v) :
    IsSpatialTest W (fun y => c⁻¹ * v (c • y)) := by
  refine ⟨contDiff_const.mul (hv.1.comp (contDiff_const_smul c)),
    (hv.2.1.comp_smul hc.ne').mul_left, ?_⟩
  intro y hy
  have hy' : y ∈ tsupport (fun y => v (c • y)) := tsupport_mul_subset_right hy
  have h1 : c • y ∈ tsupport v :=
    tsupport_comp_subset_preimage v (continuous_const_smul c) hy'
  exact (Set.smul_mem_smul_set_iff₀ hc.ne' W y).1 (hv.2.2 h1)

/-- The gradient of a rescaled smooth function is its original gradient pulled back. -/
theorem gradient_inv_mul_comp_smul {c : ℝ} (hc : 0 < c) {v : Vec d → ℝ}
    (hv : Differentiable ℝ v) (y : Vec d) :
    gradient (fun z => c⁻¹ * v (c • z)) y = gradient v (c • y) := by
  ext i
  change coordinateDerivative i (fun z => c⁻¹ * v (c • z)) y = _
  rw [TwoScale.coordinateDerivative_const_mul_comp_smul hv, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]
  rfl

/-- Positive dilation preserves zero-boundary data and their weak gradients. -/
theorem H01.comp_smul_inv {W : Set (Vec d)} (hWm : MeasurableSet W) (hWt : volume W ≠ ⊤)
    {c : ℝ} (hc : 0 < c) {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H01 (c • W) v g) :
    H01 W (fun y => c⁻¹ * v (c • y)) (fun y => g (c • y)) := by
  obtain ⟨hv₂, hg₂, hw, ψ, hψ, hψv, hψg⟩ := hv
  have hSm : MeasurableSet (c • W) := hWm.const_smul_of_ne_zero hc.ne'
  have hmap : ∀ y ∈ W, c • y + 0 ∈ c • W := fun y hy => by
    simpa only [add_zero] using Set.smul_mem_smul_set hy
  have hv₂' : MemLp (fun y => v (c • y)) 2 (volume.restrict W) := by
    simpa only [add_zero] using MemLp.comp_smul_add_restrict hSm hWm hc.ne' 0 hmap hv₂
  have hg₂' : MemLp (fun y => g (c • y)) 2 (volume.restrict W) := by
    simpa only [add_zero] using MemLp.comp_smul_add_restrict hSm hWm hc.ne' 0 hmap hg₂
  have hw' := hasWeakGradientOn_comp_smul_add hc 0 hmap hw
  simp only [add_zero] at hw'
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  refine ⟨hv₂'.const_mul _, hg₂', hasWeakGradient_of_hasWeakGradientOn' hw'
    (IntegrableOn.locallyIntegrableOn ((hv₂'.const_mul _).integrable one_le_two))
    (fun i => IntegrableOn.locallyIntegrableOn ((hg₂'.eval i).integrable one_le_two)),
    fun n y => c⁻¹ * ψ n (c • y), fun n => (hψ n).comp_smul_inv hc, ?_, ?_⟩
  · have heq : ∀ n, (∫ y in W, (c⁻¹ * ψ n (c • y) - c⁻¹ * v (c • y)) ^ 2) =
        (c⁻¹ ^ 2 * (c ^ d)⁻¹) * ∫ x in c • W, (ψ n x - v x) ^ 2 := by
      intro n
      calc
        _ = c⁻¹ ^ 2 * ∫ y in W, (ψ n (c • y) - v (c • y)) ^ 2 := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = _ := by
          rw [Measure.setIntegral_comp_smul_of_pos volume (fun x => (ψ n x - v x) ^ 2) W hc,
            Module.finrank_fin_fun, smul_eq_mul, mul_assoc]
    simpa only [heq, mul_zero] using hψv.const_mul (c⁻¹ ^ 2 * (c ^ d)⁻¹)
  · have heq : ∀ n, (∫ y in W, euclideanSq
          (gradient (fun z => c⁻¹ * ψ n (c • z)) y - g (c • y))) =
        (c ^ d)⁻¹ * ∫ x in c • W, euclideanSq (gradient (ψ n) x - g x) := by
      intro n
      simp_rw [gradient_inv_mul_comp_smul hc ((hψ n).1.differentiable (by simp))]
      rw [Measure.setIntegral_comp_smul_of_pos volume
        (fun x => euclideanSq (gradient (ψ n) x - g x)) W hc, Module.finrank_fin_fun,
        smul_eq_mul]
    simpa only [heq, mul_zero] using hψg.const_mul ((c ^ d)⁻¹)

end QSH
