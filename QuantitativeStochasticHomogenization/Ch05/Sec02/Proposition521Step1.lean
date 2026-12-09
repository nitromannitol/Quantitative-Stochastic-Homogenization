import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Localization
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarOs
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelScaling
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Steps
import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreen

/-!
# Proposition 5.21, Step 1: the estimate (5.53)

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Step 1 (AKM 13379-13387):
"By (5.47), we have, for every `x ∈ ℝ^d` and `t ∈ (0, 1]`,
`|W(χ₄ P_ā(χ Φ(t, · - x)))| ≤ O₂(C ‖χ Φ(t, · - x)‖_{L²(ℝ^d)})
≤ O₂(C t^{-d/4} exp(-(|x| - 2)₊² / (C t)))`."

Here `W` is a vector white noise of covariance `Q` with `|Q| ≤ 1` (the proof's normalization), the
test is the vector field `χ Φ(t, · - x) e_j` (`cutoffHeatVecTest`), and `χ = euclideanCutoff 1`.
* `vecTestVariance_le_matrixSize_mul`: `∫ f·Qf ≤ |Q| ∫ |f|²`;
* `osBound_abs_vecPairing_of_le`: `|W(f)| ≤ O₂(C B)` when `|Q| ∫ |f|² ≤ B²` (first inequality);
* `integral_sum_sq_cutoffProjection_le`: `∫ |χ_r P_ā f|² ≤ ∫ |f|²`, by (5.47) and `0 ≤ χ_r ≤ 1`;
* `integral_sq_cutoff_mul_heatKernel_le`:
  `‖χ Φ(t, · - x)‖²_{L²} ≤ (4πt)^{-d/2} exp(-(|x| - 2)₊²/(4t))`
  (second inequality; it holds for every `t > 0`);
* `osBound_abs_cutoffGradientField_cutoffHeat`: (5.53).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- `v·Qv ≤ |Q| |v|²`, with `|Q|` the Frobenius norm. -/
theorem sum_mul_mul_le_matrixSize_mul (Q : Mat d) (v : Vec d) :
    ∑ i, ∑ k, v i * Q i k * v k ≤ matrixSize Q * ∑ i, v i ^ 2 := by
  have e1 : ∑ i, ∑ k, v i * Q i k * v k =
      ∑ p ∈ Finset.univ ×ˢ Finset.univ, Q p.1 p.2 * (v p.1 * v p.2) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.univ, (v p.1 * v p.2) ^ 2 =
      (∑ i, v i ^ 2) ^ 2 := by
    rw [Finset.sum_product, sq (∑ i, v i ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e3 : matrixSize Q = Real.sqrt (∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.univ,
      Q p.1 p.2 ^ 2) := by
    rw [matrixSize, Finset.sum_product]
  rw [e1, e3]
  calc ∑ p ∈ Finset.univ ×ˢ Finset.univ, Q p.1 p.2 * (v p.1 * v p.2)
      ≤ Real.sqrt (∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.univ, Q p.1 p.2 ^ 2) *
          Real.sqrt (∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.univ, (v p.1 * v p.2) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        rw [e2, Real.sqrt_sq (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- `∫ f·Qf ≤ |Q| ∫ |f|²` for a smooth vector test `f`. -/
theorem vecTestVariance_le_matrixSize_mul (Q : Mat d) (f : Fin d → NoiseTest d) :
    vecTestVariance Q f ≤ matrixSize Q * ∫ y, ∑ i, f i y ^ 2 := by
  have hI : Integrable fun y => ∑ i, f i y ^ 2 := by
    refine integrable_finsetSum _ fun i _ => ?_
    simpa [sq] using integrable_test_mul_test (f i) (f i) 1
  rw [vecTestVariance, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_test_mul_test (f i) (f k) (Q i k)) (hI.const_mul _) fun y => ?_
  exact sum_mul_mul_le_matrixSize_mul Q fun i => f i y

/-- **The first inequality of (5.53)**: under a vector white noise law of covariance `Q`,
`|W(f)| ≤ O₂(√8 · 2B)` as soon as `|Q| ∫ |f|² ≤ B²`. -/
theorem osBound_abs_vecPairing_of_le {Q : Mat d} (hQ : Q.PosSemidef)
    {P : Measure (VecNoiseSample d)} (h : IsVectorWhiteNoiseLaw Q P) (f : Fin d → NoiseTest d)
    {B : ℝ} (hB : 0 < B) (hv : matrixSize Q * ∫ y, ∑ i, f i y ^ 2 ≤ B ^ 2) :
    OsBound P (fun w => |vecPairing w f|) 2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * B)) := by
  have := h.1
  have hm := measurable_vecPairing (d := d) f
  refine osBound_abs_gaussian_of_variance_le hm ⟨hm.aemeasurable, h.map_vecPairing hQ f⟩ hB ?_
  rw [Real.coe_toNNReal']
  exact max_le ((vecTestVariance_le_matrixSize_mul Q f).trans hv) (sq_nonneg B)

section Projection

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- **(5.47) for the cutoff projection**: `∫ |χ_r P_ā f|² ≤ ∫ |f|²`. -/
theorem integral_sum_sq_cutoffProjection_le {r : ℝ} (hr : 0 < r) (f : Fin d → NoiseTest d) :
    ∫ y, ∑ i, cutoffProjection hd hsym ha hr f i y ^ 2 ≤ ∫ y, ∑ i, f i y ^ 2 := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) fun y (k : Fin d) => f k y :=
    contDiff_pi.2 fun k => (f k).contDiff
  have hFc : HasCompactSupport fun y (k : Fin d) => f k y :=
    HasCompactSupport.intro (Finset.univ.isCompact_biUnion fun k _ =>
      (f k).hasCompactSupport.isCompact) fun y hy => funext fun k =>
        image_eq_zero_of_notMem_tsupport fun h => hy (Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, h⟩)
  set u := constantCoefficientPotential a fun y k => f k y
  have h47 := integral_euclideanSq_gradient_constantCoefficientPotential_le hd hsym ha hF hFc
  have hG2 := integrable_sq_coordinateDerivative_constantCoefficientPotential hd hsym ha hF hFc
  have hG : Integrable fun y => euclideanSq (gradient u y) := by
    simp only [euclideanSq, dot, gradient]
    exact integrable_finsetSum _ fun i _ => by simpa [sq] using hG2 i
  have hT : Integrable fun y => ∑ i, cutoffProjection hd hsym ha hr f i y ^ 2 := by
    refine integrable_finsetSum _ fun i _ => ?_
    simpa [sq] using integrable_test_mul_test (cutoffProjection hd hsym ha hr f i)
      (cutoffProjection hd hsym ha hr f i) 1
  calc ∫ y, ∑ i, cutoffProjection hd hsym ha hr f i y ^ 2
      ≤ ∫ y, euclideanSq (gradient u y) := by
        refine integral_mono hT hG fun y => ?_
        simp only [cutoffProjection_apply, euclideanSq, dot, gradient]
        refine Finset.sum_le_sum fun i _ => ?_
        have h0 := euclideanCutoff_nonneg (d := d) r y
        have h1 := euclideanCutoff_le_one (d := d) r y
        rw [mul_pow, ← sq]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    _ ≤ ∫ y, euclideanSq (fun k => f k y) := h47
    _ = ∫ y, ∑ i, f i y ^ 2 := by simp only [euclideanSq, dot, sq]

end Projection

/-! ## The test `χ Φ(t, · - x)` -/

private theorem euclideanNorm_sub_comm' (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- The scalar test `χ Φ(t, · - x)`, `χ = euclideanCutoff 1`. -/
def cutoffHeatTest (t : ℝ) (x : Vec d) : NoiseTest d :=
  ⟨fun y => euclideanCutoff 1 y * euclideanHeatKernel t (y - x),
    (contDiff_euclideanCutoff 1).mul ((contDiff_euclideanHeatKernel_top t).comp
      (contDiff_id.sub contDiff_const)),
    (hasCompactSupport_euclideanCutoff one_pos).mul_right, by simp⟩

theorem cutoffHeatTest_apply (t : ℝ) (x y : Vec d) :
    cutoffHeatTest t x y = euclideanCutoff 1 y * euclideanHeatKernel t (y - x) := rfl

/-- The vector test `χ Φ(t, · - x) e_j`. -/
def cutoffHeatVecTest (t : ℝ) (x : Vec d) (j : Fin d) : Fin d → NoiseTest d :=
  Pi.single j (cutoffHeatTest t x)

theorem sum_sq_cutoffHeatVecTest (t : ℝ) (x : Vec d) (j : Fin d) (y : Vec d) :
    ∑ i, cutoffHeatVecTest t x j i y ^ 2 = cutoffHeatTest t x y ^ 2 := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [cutoffHeatVecTest, hij])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp [cutoffHeatVecTest]

/-- **The second inequality of (5.53)**:
`‖χ Φ(t, · - x)‖²_{L²} ≤ (4πt)^{-d/2} exp(-(|x| - 2)₊² / (4t))` for every `t > 0`. -/
theorem integral_sq_cutoff_mul_heatKernel_le {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫ y, (euclideanCutoff 1 y * euclideanHeatKernel t (y - x)) ^ 2 ≤
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-(max (euclideanNorm x - 2) 0 ^ 2 / (4 * t))) := by
  set P := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) with hP
  set E := Real.exp (-(max (euclideanNorm x - 2) 0 ^ 2 / (4 * t))) with hE
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpt : ∀ y, (euclideanCutoff 1 y * euclideanHeatKernel t (y - x)) ^ 2 ≤
      P * E * euclideanHeatKernel t (y - x) := fun y => by
    have hΦ0 := euclideanHeatKernel_nonneg ht.le (y - x)
    by_cases hy : 2 ≤ euclideanNorm y
    · rw [euclideanCutoff_eq_zero one_pos (by linarith), zero_mul]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have h0 := euclideanCutoff_nonneg (d := d) 1 y
      have h1 := euclideanCutoff_le_one (d := d) 1 y
      have hsq : (euclideanCutoff 1 y * euclideanHeatKernel t (y - x)) ^ 2 ≤
          euclideanHeatKernel t (y - x) * euclideanHeatKernel t (y - x) := by
        rw [mul_pow, ← sq]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      have hm : max (euclideanNorm x - 2) 0 ^ 2 ≤ euclideanSq (y - x) := by
        have htri : euclideanNorm x ≤ euclideanNorm y + euclideanNorm (y - x) := by
          have := euclideanNorm_add_le y (x - y)
          rwa [add_sub_cancel, euclideanNorm_sub_comm'] at this
        have hn0 := euclideanNorm_nonneg (y - x)
        rw [show euclideanSq (y - x) = euclideanNorm (y - x) ^ 2 from
          (Real.sq_sqrt (euclideanSq_nonneg (y - x))).symm]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hn0) 2
      have hK : euclideanHeatKernel t (y - x) ≤ P * E := by
        rw [euclideanHeatKernel, hP, hE]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP0
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hm (by positivity))
      calc _ ≤ euclideanHeatKernel t (y - x) * euclideanHeatKernel t (y - x) := hsq
        _ ≤ P * E * euclideanHeatKernel t (y - x) := by nlinarith
  calc ∫ y, (euclideanCutoff 1 y * euclideanHeatKernel t (y - x)) ^ 2
      ≤ ∫ y, P * E * euclideanHeatKernel t (y - x) :=
        integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
          ((integrable_euclideanHeatKernel_sub_right ht x).const_mul _) (ae_of_all _ hpt)
    _ = P * E := by rw [integral_const_mul, integral_euclideanHeatKernel_sub' ht x, mul_one]

section Estimate

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- **(5.53)**: for a vector white noise `W` of covariance `Q` with `|Q| ≤ 1`, every `x`, every
`t > 0` and every direction `j`,
`|W(χ₄ P_ā(χ Φ(t, · - x) e_j))| ≤ O₂(C t^{-d/4} exp(-(|x| - 2)₊² / (8t)))`, with
`C = 2√8 (4π)^{-d/4}`, written as `√8 · 2 ((4πt)^{-d/2} exp(-(|x| - 2)₊²/(4t)))^{1/2}`. -/
theorem osBound_abs_cutoffGradientField_cutoffHeat {Q : Mat d} (hQ : Q.PosSemidef)
    (hQ1 : matrixSize Q ≤ 1) {P : Measure (VecNoiseSample d)} (h : IsVectorWhiteNoiseLaw Q P)
    {t : ℝ} (ht : 0 < t) (x : Vec d) (j : Fin d) :
    OsBound P (fun w => |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
        (cutoffHeatVecTest t x j)|) 2
      ((8 : ℝ) ^ (2 : ℝ)⁻¹ * (2 * Real.sqrt ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-(max (euclideanNorm x - 2) 0 ^ 2 / (4 * t)))))) := by
  set V := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    Real.exp (-(max (euclideanNorm x - 2) 0 ^ 2 / (4 * t))) with hV
  have hV0 : 0 < V := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hQ0 : 0 ≤ matrixSize Q := Real.sqrt_nonneg _
  refine osBound_abs_vecPairing_of_le hQ h _ (Real.sqrt_pos.2 hV0) ?_
  rw [Real.sq_sqrt hV0.le]
  have h1 := integral_sum_sq_cutoffProjection_le hd hsym ha (by norm_num : (0 : ℝ) < 4)
    (cutoffHeatVecTest t x j)
  have h2 : ∫ y, ∑ i, cutoffHeatVecTest t x j i y ^ 2 ≤ V := by
    simp only [sum_sq_cutoffHeatVecTest, cutoffHeatTest_apply]
    exact integral_sq_cutoff_mul_heatKernel_le ht x
  have h3 : 0 ≤ ∫ y, ∑ i, cutoffProjection hd hsym ha (by norm_num : (0 : ℝ) < 4)
      (cutoffHeatVecTest t x j) i y ^ 2 :=
    integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  calc matrixSize Q * ∫ y, ∑ i, cutoffProjection hd hsym ha (by norm_num : (0 : ℝ) < 4)
        (cutoffHeatVecTest t x j) i y ^ 2
      ≤ 1 * V := mul_le_mul hQ1 (h1.trans h2) h3 zero_le_one
    _ = V := one_mul V

end Estimate

end QSH.WhiteNoise
