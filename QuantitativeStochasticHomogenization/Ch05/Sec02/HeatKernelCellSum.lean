import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarCancellation
import QuantitativeStochasticHomogenization.AppD.HeatKernelComparison
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Heat kernel samples on dyadic cells

A finite sum of squared heat kernel samples at lower corners is controlled by
an integral over the corresponding disjoint cells.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace QSH.WhiteNoise

/-- The dimension-dependent constant in the dyadic sample bound. -/
def heatKernelCellSumConst (d : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 8)) ^ 2

/-- The squared sample at a lower corner is controlled by the heat mass of its cell. -/
theorem volume_mul_heatKernel_sq_le_integral_dyadicCell {d : ℕ} (n : ℤ)
    (z : Fin d → ℤ) {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d) :
    volume.real (dyadicCell n z) *
        (euclideanHeatKernel (4 * t)
          ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y)) ^ 2 ≤
      heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
        ∫ x in dyadicCell n z, euclideanHeatKernel (8 * t) (x - y) ∂volume := by
  let a : Vec d := fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 8)
  let P : ℝ := (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2)
  have hint : Integrable (fun x : Vec d => euclideanHeatKernel (8 * t) (x - y)) volume :=
    (integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 8 * t)).comp_sub_right y
  have hpoint (x : Vec d) (hx : x ∈ dyadicCell n z) :
      (euclideanHeatKernel (4 * t) (a - y)) ^ 2 ≤
        C ^ 2 * P * euclideanHeatKernel (8 * t) (x - y) := by
    have hdist : ‖(a - y) - (x - y)‖ ≤ Real.sqrt (2 * t) := by
      have heq : (a - y) - (x - y) = -(x - a) := by abel
      rw [heq, norm_neg]
      exact (norm_sub_dyadicCell_lowerCorner_le n z hx).trans
        (hs.trans (Real.sqrt_le_sqrt (by linarith)))
    have hc := euclideanHeatKernel_two_mul_le_four_mul (d := d)
      (t := 2 * t) (by positivity) hdist
    have hc' : euclideanHeatKernel (4 * t) (a - y) ≤
        C * euclideanHeatKernel (8 * t) (x - y) := by
      simpa only [C, show 2 * (2 * t) = 4 * t by ring,
        show 4 * (2 * t) = 8 * t by ring] using hc
    have hk : 0 ≤ euclideanHeatKernel (4 * t) (a - y) :=
      euclideanHeatKernel_nonneg (by positivity) _
    have hk' : 0 ≤ euclideanHeatKernel (8 * t) (x - y) :=
      euclideanHeatKernel_nonneg (by positivity) _
    have hp : euclideanHeatKernel (8 * t) (x - y) ≤ P := euclideanHeatKernel_le_const (by positivity) _
    calc
      (euclideanHeatKernel (4 * t) (a - y)) ^ 2 ≤
          (C * euclideanHeatKernel (8 * t) (x - y)) ^ 2 := pow_le_pow_left₀ hk hc' 2
      _ = C ^ 2 * (euclideanHeatKernel (8 * t) (x - y) *
          euclideanHeatKernel (8 * t) (x - y)) := by ring
      _ ≤ C ^ 2 * (P * euclideanHeatKernel (8 * t) (x - y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hk') (sq_nonneg C)
      _ = C ^ 2 * P * euclideanHeatKernel (8 * t) (x - y) := by ring
  have hfinite : volume (dyadicCell n z) ≠ ⊤ := by
    rw [volume_dyadicCell]
    exact ENNReal.ofReal_ne_top
  have hmono := setIntegral_mono_on (integrableOn_const hfinite :
      IntegrableOn (fun _ : Vec d => (euclideanHeatKernel (4 * t) (a - y)) ^ 2)
        (dyadicCell n z) volume) (hint.integrableOn.const_mul (C ^ 2 * P))
      (measurableSet_dyadicCell n z) hpoint
  simpa only [integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, integral_const_mul, a, C, P, heatKernelCellSumConst] using hmono

/-- Squared lower-corner samples are controlled by heat mass on the union of the cells. -/
theorem sum_volume_mul_heatKernel_sq_le_integral_iUnion_dyadicCell {d : ℕ} (n : ℤ)
    (S : Finset (Fin d → ℤ)) {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d) :
    ∑ z ∈ S, volume.real (dyadicCell n z) *
        (euclideanHeatKernel (4 * t)
          ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y)) ^ 2 ≤
      heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
        ∫ x in ⋃ z ∈ S, dyadicCell n z, euclideanHeatKernel (8 * t) (x - y) ∂volume := by
  classical
  have hint : Integrable (fun x : Vec d => euclideanHeatKernel (8 * t) (x - y)) volume :=
    (integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 8 * t)).comp_sub_right y
  rw [integral_biUnion_finset S (fun z _ => measurableSet_dyadicCell n z)
    (fun _ _ _ _ h => pairwise_disjoint_dyadicCell n h) (fun _ _ => hint.integrableOn),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => volume_mul_heatKernel_sq_le_integral_dyadicCell n z ht hs y

end QSH.WhiteNoise
