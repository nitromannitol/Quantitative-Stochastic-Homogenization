import QuantitativeStochasticHomogenization.AppB.SteinLipschitzWeightBounds
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzPolynomial

/-!
# Uniform interior sampling for the extrapolation operator

The measure of the short interval of permitted scales is proportional to
exterior depth. All dilated sampling kernels for these scales and all
Lagrange nodes have support strictly inside the same interior cube.
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

def sampleEpsilon (H : Depth d) : ℝ := 1 / (100 * ((H.L : ℝ) + 1))
def sampleA (H : Depth d) : ℝ := 100 * ((H.L : ℝ) + 1)^2
def sampleB (H : Depth d) : ℝ := sampleA H + ((H.L : ℝ) + 1)

theorem sampleEpsilon_pos (H : Depth d) : 0 < sampleEpsilon H := by
  unfold sampleEpsilon
  positivity

theorem sampleA_pos (H : Depth d) : 0 < sampleA H := by unfold sampleA; positivity

theorem sampleA_gt_L (H : Depth d) : (H.L : ℝ) < sampleA H := by
  unfold sampleA
  nlinarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe]

theorem sampleAB (H : Depth d) : sampleA H < sampleB H := by
  unfold sampleB
  linarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe]

theorem sampleEpsilon_le_one (H : Depth d) : sampleEpsilon H ≤ 1 := by
  unfold sampleEpsilon
  exact (div_le_one (by positivity)).mpr (by linarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe])

private theorem sampleEpsilon_small (H : Depth d) : sampleEpsilon H ≤ 1 / 100 := by
  unfold sampleEpsilon
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe])

private theorem sampleA_mul_epsilon (H : Depth d) : sampleA H * sampleEpsilon H = H.L + 1 := by
  unfold sampleA sampleEpsilon
  field_simp

/-- At all allowed scales and nodes, the integration point has a strict
margin inside the interior sampling cube. -/
theorem sample_point_inside (H : Depth d) {y v : Vec d} (hy : y ∈ H.exterior) {t s : ℝ}
    (ht : t ∈ Icc (lowerScale H (sampleB H) y) (upperScale H (sampleA H) y))
    (hs : s ∈ Icc 1 (1 + sampleEpsilon H))
    (hv : ‖v - (2 * sampleA H) • H.n‖ ≤ 1) :
    y + (s * t) • v ∈ H.sampleCube y := by
  let b := H.h y
  let A := sampleA H
  let ε := sampleEpsilon H
  have hb : 0 < b := hy
  have hA : 0 < A := sampleA_pos H
  have hε : 0 < ε := sampleEpsilon_pos H
  have hε' : ε ≤ 1/100 := sampleEpsilon_small H
  have hL : 0 ≤ (H.L : ℝ) := NNReal.zero_le_coe
  have hAe : A * ε = H.L + 1 := sampleA_mul_epsilon H
  have hhi : t * (A - (H.L : ℝ)) ≤ b :=
    (le_div_iff₀ (sub_pos.mpr (sampleA_gt_L H))).mp ht.2
  have hlo : b ≤ t * (A + ((H.L : ℝ) + 1) + H.L) :=
    (div_le_iff₀ (by unfold A; positivity : 0 < A + ((H.L : ℝ) + 1) + H.L)).mp ht.1
  have ht0 : 0 < t := (div_pos hb (by unfold sampleB; positivity) :
    0 < lowerScale H (sampleB H) y).trans_le ht.1
  have hsmall : (H.L : ℝ) ≤ A * ε := by linarith
  have hAt : A*t ≤ 2*b := by
    have h1 : A / 2 ≤ A - (H.L : ℝ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
    linarith
  have hAt_upper : A*t - b ≤ 2*ε*b := by
    have h1 := mul_le_mul_of_nonneg_left hsmall ht0.le
    have h2 := mul_le_mul_of_nonneg_left hAt hε.le
    nlinarith
  have hAt_lower : b - A*t ≤ 4*ε*b := by
    have h1 := mul_le_mul_of_nonneg_left (show (H.L : ℝ) + 1 + H.L ≤ 2 * (A*ε) by linarith) ht0.le
    have h2 := mul_le_mul_of_nonneg_left hAt (show 0 ≤ 2*ε by positivity)
    nlinarith
  have hdiff : |A*(s*t)-b| ≤ 4*ε*b := by
    have h1 := mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hA.le ht0.le)
    have h2 := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hA.le ht0.le)
    have h3 := mul_le_mul_of_nonneg_left hAt hε.le
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have ht_le : t ≤ 2*ε*b := by
    have h1 := mul_le_mul_of_nonneg_right hAt hε.le
    have h2 : t ≤ t * (A*ε) := le_mul_of_one_le_right ht0.le (by linarith)
    nlinarith
  have hst : s*t ≤ 4*ε*b := by
    have h1 := mul_le_mul_of_nonneg_right hs.2 ht0.le
    have h2 := mul_le_mul_of_nonneg_right (show 1+ε ≤ 2 by linarith) ht0.le
    linarith
  have hst0 : 0 ≤ s*t := mul_nonneg (zero_le_one.trans hs.1) ht0.le
  have he : y + (s*t) • v - H.sampleCenter y =
      (s*t) • (v - (2*A) • H.n) + (2*(A*(s*t)-b)) • H.n := by
    unfold Depth.sampleCenter
    dsimp [A,b]
    module
  change ‖y + (s*t) • v - H.sampleCenter y‖ < H.sampleRadius y
  rw [he]
  calc _ ≤ ‖(s*t) • (v - (2*A) • H.n)‖ + ‖(2*(A*(s*t)-b)) • H.n‖ := norm_add_le _ _
    _ ≤ s*t + 2*|A*(s*t)-b| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hst0, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact add_le_add (mul_le_of_le_one_right hst0 hv)
        (mul_le_of_le_one_right (by positivity) H.norm_n)
    _ ≤ 12*ε*b := by linarith
    _ < _ := by
      change 12 * (1 / (100 * ((H.L : ℝ) + 1))) * b < b / (2 * ((H.L : ℝ) + 1))
      have h : 0 < (H.L : ℝ) + 1 := by positivity
      field_simp [h.ne']
      nlinarith

/-- A smooth probability density centered along the inward direction. The
sign is chosen for the convolution convention ρ(y−z). -/
def samplingKernel (H : Depth d) (x : Vec d) : ℝ :=
  PDE.unitConvexApproxKernel (x + (2 * sampleA H) • H.n)

theorem samplingKernel_smooth (H : Depth d) : ContDiff ℝ (⊤ : ℕ∞) (samplingKernel H) :=
  (PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)).smooth.comp (contDiff_id.add contDiff_const)

theorem samplingKernel_tsupport (H : Depth d) :
    tsupport (samplingKernel H) ⊆ Metric.closedBall (-(2 * sampleA H) • H.n) 1 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have he : x + (2 * sampleA H) • H.n ∈ Function.support PDE.unitConvexApproxKernel := hx
  have h := hρ.support_subset_closedBall (subset_tsupport _ he)
  simpa [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, neg_smul] using h

theorem samplingKernel_support (H : Depth d) :
    tsupport (samplingKernel H) ⊆ Metric.closedBall 0 (2 * sampleA H + 1) := by
  intro x hx
  have h := samplingKernel_tsupport H hx
  have ht := dist_triangle x (-(2 * sampleA H) • H.n) 0
  have hn : ‖-(2 * sampleA H) • H.n‖ ≤ 2 * sampleA H := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos two_pos (sampleA_pos H))]
    exact mul_le_of_le_one_right (mul_pos two_pos (sampleA_pos H)).le H.norm_n
  rw [Metric.mem_closedBall, dist_zero_right] at ⊢
  rw [dist_zero_right, dist_zero_right] at ht
  exact ht.trans (by linarith [show dist x (-(2 * sampleA H) • H.n) ≤ 1 from h])

theorem samplingKernel_integral (H : Depth d) : ∫ x, samplingKernel H x = 1 := by
  change (∫ x : Vec d, PDE.unitConvexApproxKernel (x + (2 * sampleA H) • H.n)) = 1
  rw [integral_add_right_eq_self (PDE.unitConvexApproxKernel (d := d)) ((2 * sampleA H) • H.n)]
  simpa [PDE.scaledConvexApproxKernel] using
    PDE.integral_scaledConvexApproxKernel (PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)) one_pos

end QSH.SteinLipschitz
