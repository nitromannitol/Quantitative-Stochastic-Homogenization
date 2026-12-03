import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Time-truncated backward heat kernel

A smooth temporal transition removes the pole of the backward Gaussian.
-/

open Filter Set
open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A transition from one to zero on the interval `[τ - ε, τ - ε / 2]`. -/
def backwardKernelTimeCutoff (τ ε s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - (τ - ε)) / (ε / 2))

/-- The backward Gaussian with its pole removed by a smooth time cutoff. -/
def truncatedBackwardHeatKernel (x : Vec d) (τ ε : ℝ) (z : Vec d × ℝ) : ℝ :=
  backwardKernelTimeCutoff τ ε z.2 * backwardHeatKernel x τ z

/-- The temporal cutoff is smooth. -/
theorem contDiff_backwardKernelTimeCutoff (τ ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (backwardKernelTimeCutoff τ ε) := by
  unfold backwardKernelTimeCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The temporal cutoff is one before its transition. -/
theorem backwardKernelTimeCutoff_eq_one (τ ε s : ℝ) (hε : 0 < ε)
    (hs : s ≤ τ - ε) : backwardKernelTimeCutoff τ ε s = 1 := by
  unfold backwardKernelTimeCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (by positivity))]
  ring

/-- The temporal cutoff is zero after its transition. -/
theorem backwardKernelTimeCutoff_eq_zero (τ ε s : ℝ) (hε : 0 < ε)
    (hs : τ - ε / 2 ≤ s) : backwardKernelTimeCutoff τ ε s = 0 := by
  unfold backwardKernelTimeCutoff
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)]
  ring

/-- On the early plateau the truncated kernel is the backward Gaussian. -/
theorem truncatedBackwardHeatKernel_eq (x : Vec d) (τ ε : ℝ) (hε : 0 < ε)
    (z : Vec d × ℝ) (hz : z.2 ≤ τ - ε) :
    truncatedBackwardHeatKernel x τ ε z = backwardHeatKernel x τ z := by
  simp only [truncatedBackwardHeatKernel, backwardKernelTimeCutoff_eq_one τ ε z.2 hε hz,
    one_mul]

/-- On the late plateau the truncated kernel vanishes. -/
theorem truncatedBackwardHeatKernel_eq_zero (x : Vec d) (τ ε : ℝ) (hε : 0 < ε)
    (z : Vec d × ℝ) (hz : τ - ε / 2 ≤ z.2) :
    truncatedBackwardHeatKernel x τ ε z = 0 := by
  simp only [truncatedBackwardHeatKernel, backwardKernelTimeCutoff_eq_zero τ ε z.2 hε hz,
    zero_mul]

/-- The truncated backward Gaussian is globally smooth. -/
theorem contDiff_truncatedBackwardHeatKernel (x : Vec d) (τ ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (truncatedBackwardHeatKernel x τ ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 < τ
  · exact ((contDiff_backwardKernelTimeCutoff τ ε).comp contDiff_snd).contDiffAt.mul
      (contDiffAt_backwardHeatKernel x τ z hz)
  · have hz' : τ - ε / 2 < z.2 := by linarith
    apply (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Vec d × ℝ => (0 : ℝ)) z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz'] with w hw
    exact truncatedBackwardHeatKernel_eq_zero x τ ε hε w hw.le

end QSH
