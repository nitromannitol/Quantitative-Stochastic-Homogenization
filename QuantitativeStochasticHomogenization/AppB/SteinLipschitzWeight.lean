import QuantitativeStochasticHomogenization.AppB.SteinLipschitzDepthDerivatives
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth scale weight supported near the vertical boundary depth

The cutoff of the mollified depth divided by scale goes from one to zero
as the scale increases. Its negative scale derivative has integral one and
is supported in an explicit short interval of scales.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff

noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

/-- A smooth step from zero at A to one at B. -/
def depthStep (A B : ℝ) (r : ℝ) : ℝ := Real.smoothTransition ((r-A)/(B-A))

theorem depthStep_smooth (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (depthStep A B) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem depthStep_zero {A B r : ℝ} (hAB : A < B) (hr : r ≤ A) :
    depthStep A B r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
    (sub_nonneg.mpr hAB.le))

theorem depthStep_one {A B r : ℝ} (hAB : A < B) (hr : B ≤ r) :
    depthStep A B r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hAB)).mpr (by linarith))

def depthRatio (H : Depth d) (q : ℝ × Vec d) : ℝ :=
  smoothDepth H q.1 q.2 / q.1

def depthCutoff (H : Depth d) (A B : ℝ) (q : ℝ × Vec d) : ℝ :=
  depthStep A B (depthRatio H q)

def scaleWeight (H : Depth d) (A B : ℝ) (q : ℝ × Vec d) : ℝ :=
  -fderiv ℝ (depthCutoff H A B) q (1,0)

theorem depthRatio_smooth (H : Depth d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (depthRatio H) (positiveScales d) :=
  (smoothDepth_smooth H).div contDiff_fst.contDiffOn fun _ hq => hq.1.ne'

theorem depthCutoff_smooth (H : Depth d) (A B : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (depthCutoff H A B) (positiveScales d) :=
  (depthStep_smooth A B).contDiffOn.comp (depthRatio_smooth H) (mapsTo_univ _ _)

theorem scaleWeight_smooth (H : Depth d) (A B : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (scaleWeight H A B) (positiveScales d) :=
  (((depthCutoff_smooth H A B).fderiv_of_isOpen (positiveScales_open d)
    (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const).neg

theorem cutoff_low (H : Depth d) {A B : ℝ} (hAB : A < B) {q : ℝ × Vec d}
    (hq : q ∈ positiveScales d) (h : depthRatio H q < A) :
    depthCutoff H A B =ᶠ[𝓝 q] fun _ => 0 := by
  have hcont := (depthRatio_smooth H).continuousOn.continuousAt
    ((positiveScales_open d).mem_nhds hq)
  have hnear : ∀ᶠ p in 𝓝 q, depthRatio H p < A := hcont (gt_mem_nhds h)
  exact hnear.mono fun p hp => depthStep_zero hAB hp.le

theorem cutoff_high (H : Depth d) {A B : ℝ} (hAB : A < B) {q : ℝ × Vec d}
    (hq : q ∈ positiveScales d) (h : B < depthRatio H q) :
    depthCutoff H A B =ᶠ[𝓝 q] fun _ => 1 := by
  have hcont := (depthRatio_smooth H).continuousOn.continuousAt
    ((positiveScales_open d).mem_nhds hq)
  have hnear : ∀ᶠ p in 𝓝 q, B < depthRatio H p := hcont (lt_mem_nhds h)
  exact hnear.mono fun p hp => depthStep_one hAB hp.le

theorem weight_zero_below_ratio (H : Depth d) {A B : ℝ} (hAB : A < B) {q : ℝ × Vec d}
    (hq : q ∈ positiveScales d) (h : depthRatio H q < A) :
    scaleWeight H A B q = 0 := by
  rw [scaleWeight, (cutoff_low H hAB hq h).fderiv_eq]
  simp

theorem weight_zero_above_ratio (H : Depth d) {A B : ℝ} (hAB : A < B) {q : ℝ × Vec d}
    (hq : q ∈ positiveScales d) (h : B < depthRatio H q) :
    scaleWeight H A B q = 0 := by
  rw [scaleWeight, (cutoff_high H hAB hq h).fderiv_eq]
  simp

/-- The upper and lower possible scales for a nonzero scale weight. -/
def lowerScale (H : Depth d) (B : ℝ) (y : Vec d) : ℝ := H.h y / (B + H.L)
def upperScale (H : Depth d) (A : ℝ) (y : Vec d) : ℝ := H.h y / (A - H.L)

theorem weight_support (H : Depth d) {A B : ℝ} (hA : (H.L : ℝ) < A) (hAB : A < B)
    {t : ℝ} (ht : 0 < t) (y : Vec d) :
    t ∉ Icc (lowerScale H B y) (upperScale H A y) → scaleWeight H A B (t,y) = 0 := by
  have hE := abs_le.mp (smoothDepth_error H ht y)
  have hB : 0 < B + (H.L : ℝ) := by linarith [show 0 ≤ (H.L : ℝ) from NNReal.zero_le_coe]
  intro hout
  rcases not_and_or.mp hout with hlo | hhi
  · have he := (lt_div_iff₀ hB).mp (lt_of_not_ge hlo)
    apply weight_zero_above_ratio H hAB (q := (t,y)) ⟨ht, mem_univ _⟩
    change B < smoothDepth H t y / t
    exact (lt_div_iff₀ ht).mpr (by linarith)
  · have he := (div_lt_iff₀ (sub_pos.mpr hA)).mp (lt_of_not_ge hhi)
    apply weight_zero_below_ratio H hAB (q := (t,y)) ⟨ht, mem_univ _⟩
    change smoothDepth H t y / t < A
    exact (div_lt_iff₀ ht).mpr (by linarith)

private theorem cutoff_deriv (H : Depth d) (A B : ℝ) (y : Vec d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => depthCutoff H A B (r,y)) (-scaleWeight H A B (t,y)) t := by
  have hd := ((depthCutoff_smooth H A B).differentiableOn (by simp)).differentiableAt
    ((positiveScales_open d).mem_nhds
      (show (t,y) ∈ positiveScales d from ⟨ht, mem_univ _⟩))
  have h : HasDerivAt (fun r : ℝ => (r,y)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  simpa [scaleWeight, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t h

/-- The scale weight integrates to one on the positive half-line at every
exterior point, by the fundamental theorem of calculus. -/
theorem integral_weight_eq_one (H : Depth d) {A B : ℝ}
    (hA : (H.L : ℝ) < A) (hAB : A < B) (y : Vec d) (hy : y ∈ H.exterior) :
    ∫ t in Ioi (0 : ℝ), scaleWeight H A B (t,y) = 1 := by
  have hy0 : 0 < H.h y := hy
  have hL : 0 ≤ (H.L : ℝ) := NNReal.zero_le_coe
  have hB : 0 < B + (H.L : ℝ) := by linarith
  let a := lowerScale H B y
  let b := upperScale H A y
  have ha : 0 < a := div_pos hy0 hB
  have hb : 0 < b := div_pos hy0 (sub_pos.mpr hA)
  have hab : a ≤ b := by
    unfold a b lowerScale upperScale
    exact div_le_div_of_nonneg_left hy0.le (sub_pos.mpr hA) (by linarith)
  have hsubset : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht => ha.trans_le ht.1
  have h0 : ∀ t ∈ Ioi (0 : ℝ) \ Icc a b, scaleWeight H A B (t,y) = 0 :=
    fun _ ht => weight_support H hA hAB ht.1 y ht.2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset h0,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hca : depthCutoff H A B (a,y) = 1 := by
    apply depthStep_one hAB
    change B ≤ smoothDepth H a y / a
    have hE := (abs_le.mp (smoothDepth_error H ha y)).1
    have he : a * (B + H.L) = H.h y := by dsimp [a, lowerScale]; field_simp
    exact (le_div_iff₀ ha).mpr (by nlinarith)
  have hcb : depthCutoff H A B (b,y) = 0 := by
    apply depthStep_zero hAB
    change smoothDepth H b y / b ≤ A
    have hE := (abs_le.mp (smoothDepth_error H hb y)).2
    have he : b * (A - H.L) = H.h y := by
      dsimp [b, upperScale]
      exact div_mul_cancel₀ _ (sub_pos.mpr hA).ne'
    exact (div_le_iff₀ hb).mpr (by nlinarith)
  have hc : ContinuousOn (fun t : ℝ => -scaleWeight H A B (t,y)) (Icc a b) :=
    ((scaleWeight_smooth H A B).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨hsubset ht, mem_univ _⟩)).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun s hs => cutoff_deriv H A B y (hsubset (by simpa [uIcc_of_le hab] using hs)))
    (ContinuousOn.intervalIntegrable_of_Icc hab hc)
  rw [hca, hcb, intervalIntegral.integral_neg] at he
  linarith

end QSH.SteinLipschitz
