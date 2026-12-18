import QuantitativeStochasticHomogenization.AppB.SteinLipschitzGeometry
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322Sobolev
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceMollify
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth positive-scale averages for the Lipschitz extension

A fixed smooth compactly supported kernel, dilated by a positive parameter,
gives jointly smooth averages of any locally integrable input. Applying the
unit probability kernel to the signed Lipschitz depth gives approximation
with an error at most the Lipschitz constant times the dilation scale.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

def positiveScales (d : ℕ) : Set (ℝ × Vec d) := Ioi (0 : ℝ) ×ˢ univ

theorem positiveScales_open (d : ℕ) : IsOpen (positiveScales d) :=
  isOpen_Ioi.prod isOpen_univ

def jointKernel (ρ : Vec d → ℝ) (q : ℝ × Vec d) : ℝ :=
  PDE.scaledConvexApproxKernel ρ q.1 q.2

theorem jointKernel_smooth {ρ : Vec d → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (jointKernel ρ) (positiveScales d) := by
  have htne : ∀ x ∈ positiveScales d, x.1 ≠ 0 := fun x hx => (show 0 < x.1 from hx.1).ne'
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec d => (x.1 ^ d)⁻¹)
      (positiveScales d) :=
    (contDiff_fst.contDiffOn.pow d).inv fun x hx => pow_ne_zero d (htne x hx)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec d => x.1⁻¹ • x.2)
      (positiveScales d) :=
    (contDiff_fst.contDiffOn.inv htne).smul contDiff_snd.contDiffOn
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec d =>
    (x.1 ^ d)⁻¹ * ρ (x.1⁻¹ • x.2)) (positiveScales d)
  exact h1.mul (hρ.contDiffOn.comp h2 (mapsTo_univ _ _))

def scaledAverage (ρ f : Vec d → ℝ) (q : ℝ × Vec d) : ℝ :=
  (PDE.scaledConvexApproxKernel ρ q.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) q.2

/-- Joint smoothness for all positive scales, proved locally in the scale
parameter so that the compact support is fixed there. -/
theorem scaledAverage_smooth {ρ f : Vec d → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    {R : ℝ} (hR : 0 < R) (hρR : tsupport ρ ⊆ Metric.closedBall 0 R)
    (hf : LocallyIntegrable f volume) :
    ContDiffOn ℝ (⊤ : ℕ∞) (scaledAverage ρ f) (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d))) := by
  refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
  have ht : 0 < q.1 := hq.1
  let J : Set ℝ := Ioo (q.1 / 2) (2 * q.1)
  let K : Set (Vec d) := Metric.closedBall 0 (2 * q.1 * R)
  have hJo : IsOpen J := isOpen_Ioo
  have hJ : q.1 ∈ J := ⟨half_lt_self ht, by linarith⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  have hJpos : J ⊆ Ioi (0 : ℝ) := fun t htJ => (half_pos ht).trans htJ.1
  have hzero : ∀ t (z : Vec d), t ∈ J → z ∉ K →
      PDE.scaledConvexApproxKernel ρ t z = 0 := by
    intro t z htJ hz
    have ht' := hJpos htJ
    have h0 : ρ (t⁻¹ • z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      apply hz
      have hh := hρR hm
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht')] at hh
      have hle := (inv_mul_le_iff₀ ht').mp hh
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hle.trans (mul_le_mul_of_nonneg_right htJ.2.le hR.le)
    simp [PDE.scaledConvexApproxKernel, h0]
  have hKernel : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × Vec d => PDE.scaledConvexApproxKernel ρ x.1 x.2)
      (J ×ˢ (univ : Set (Vec d))) :=
    (jointKernel_smooth hρ).mono (Set.prod_mono hJpos subset_rfl)
  have h := contDiffOn_convolution_left_with_param
    (ContinuousLinearMap.lsmul ℝ ℝ) hJo hK hzero hf hKernel
  refine ⟨J ×ˢ univ, hJo.prod isOpen_univ, ⟨hJ, mem_univ _⟩, ?_⟩
  exact h.mono inter_subset_right

/-- The smooth approximation of a signed depth. -/
def smoothDepth (H : Depth d) (t : ℝ) (y : Vec d) : ℝ :=
  PDE.wholeSpaceMollify t H.h y

theorem smoothDepth_smooth (H : Depth d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec d => smoothDepth H q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d))) := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  exact scaledAverage_smooth hρ.smooth one_pos hρ.support_subset_closedBall
    H.lip.continuous.locallyIntegrable

theorem smoothDepth_error (H : Depth d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    |smoothDepth H t y - H.h y| ≤ (H.L : ℝ) * t := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  let K := PDE.scaledConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) t
  have hKnn : ∀ x, 0 ≤ K x := PDE.scaledConvexApproxKernel_nonneg hρ ht
  have hKi : Integrable K := PDE.integrable_scaledConvexApproxKernel hρ ht
  have hK1 : ∫ x, K x = 1 := PDE.integral_scaledConvexApproxKernel hρ ht
  have hKl := PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ht
  have hi : Integrable (fun z => K z * H.h (y-z)) := by
    have hconv := hKl.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (PDE.continuous_scaledConvexApproxKernel hρ.continuous t)
      (H.lip.continuous.locallyIntegrable (μ := volume)) y
    simpa [ConvolutionExistsAt, K] using hconv
  have he : smoothDepth H t y - H.h y =
      ∫ z, K z * (H.h (y-z) - H.h y) := by
    have h1 : smoothDepth H t y = ∫ z, K z * H.h (y-z) := by
      simp [smoothDepth, PDE.wholeSpaceMollify, convolution_def, K]
    have h2 : H.h y = ∫ z, K z * H.h y := by rw [integral_mul_const, hK1, one_mul]
    rw [h1]
    conv_lhs => rw [h2]
    rw [← integral_sub hi (hKi.mul_const _)]
    congr 1
    funext z
    ring
  rw [he]
  have hbound : |∫ z, K z * (H.h (y-z) - H.h y)| ≤ ∫ z, K z * ((H.L : ℝ) * t) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (μ := (volume : Measure (Vec d)))
      (f := fun z => K z * (H.h (y-z) - H.h y))
      (g := fun z => K z * ((H.L : ℝ) * t))
      (hKi.mul_const _) (Eventually.of_forall fun z => ?_)
    change ‖K z * (H.h (y-z) - H.h y)‖ ≤ K z * ((H.L : ℝ) * t)
    by_cases hz : t < ‖z‖
    · have h0 : K z = 0 := PDE.scaledUnitKernel_eq_zero_of_lt_norm ht hz
      simp [h0]
    · have h := H.lip.dist_le_mul (y-z) y
      simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKnn z)]
      exact mul_le_mul_of_nonneg_left
        (h.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hz) NNReal.zero_le_coe)) (hKnn z)
  calc _ ≤ ∫ z, K z * ((H.L : ℝ) * t) := hbound
    _ = _ := by rw [integral_mul_const, hK1, one_mul]

end QSH.SteinLipschitz
