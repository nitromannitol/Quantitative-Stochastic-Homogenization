import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Time-truncated backward heat kernel

A smooth temporal transition removes the pole of the backward Gaussian.
-/

open Filter Set MeasureTheory
open scoped BigOperators Topology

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

private theorem timeLift_fderiv (b : ℝ → ℝ) (hb : Differentiable ℝ b)
    (z : Vec d × ℝ) (v : Vec d × ℝ) :
    fderiv ℝ (fun w : Vec d × ℝ => b w.2) z v = deriv b z.2 * v.2 := by
  have h := (hb z.2).hasFDerivAt.comp z (hasFDerivAt_snd :
    HasFDerivAt (@Prod.snd (Vec d) ℝ) (ContinuousLinearMap.snd ℝ (Vec d) ℝ) z)
  change (fderiv ℝ (b ∘ Prod.snd) z) v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  rfl

/-- Before the pole, the spatial gradient passes through the time cutoff. -/
theorem parSpaceGrad_truncatedBackwardHeatKernel (x : Vec d) (τ ε : ℝ) (z : Vec d × ℝ)
    (hz : z.2 < τ) (i : Fin d) :
    PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i =
      backwardKernelTimeCutoff τ ε z.2 * PDE.parSpaceGrad (backwardHeatKernel x τ) z i := by
  let b := backwardKernelTimeCutoff τ ε
  have hb : Differentiable ℝ b := (contDiff_backwardKernelTimeCutoff τ ε).differentiable (by simp)
  have hl : DifferentiableAt ℝ (fun w : Vec d × ℝ => b w.2) z :=
    (hb z.2).comp z differentiableAt_snd
  have hk := (contDiffAt_backwardHeatKernel x τ z hz).differentiableAt (by simp)
  change fderiv ℝ (fun w : Vec d × ℝ => b w.2 * backwardHeatKernel x τ w) z
    (PDE.basisVec i, 0) = _
  rw [fderiv_fun_mul hl hk]
  simp only [add_apply, smul_apply, smul_eq_mul,
    timeLift_fderiv b hb, mul_zero, add_zero, PDE.parSpaceGrad]
  rfl

/-- Before the pole, the only source of the truncated Gaussian is the time transition. -/
theorem caloricOp_truncatedBackwardHeatKernel (x y : Vec d) (τ ε s : ℝ)
    (hs : s < τ) :
    caloricOp (1 : PDE.Mat d) (truncatedBackwardHeatKernel x τ ε) (y, s) =
      deriv (backwardKernelTimeCutoff τ ε) s * backwardHeatKernel x τ (y, s) := by
  let b := backwardKernelTimeCutoff τ ε
  let k := backwardHeatKernel x τ
  let z : Vec d × ℝ := (y, s)
  have hb : Differentiable ℝ b := (contDiff_backwardKernelTimeCutoff τ ε).differentiable (by simp)
  have hl : DifferentiableAt ℝ (fun w : Vec d × ℝ => b w.2) z :=
    (hb z.2).comp z differentiableAt_snd
  have hk := (contDiffAt_backwardHeatKernel x τ z hs).differentiableAt (by simp)
  have ht : PDE.parTimeDeriv (truncatedBackwardHeatKernel x τ ε) z =
      deriv b s * k z + b s * PDE.parTimeDeriv k z := by
    change fderiv ℝ (fun w : Vec d × ℝ => b w.2 * k w) z (0, 1) = _
    rw [fderiv_fun_mul hl hk]
    simp only [add_apply, smul_apply, smul_eq_mul,
      timeLift_fderiv b hb, mul_one, PDE.parTimeDeriv]
    ring
  have hspace (i j : Fin d) :
      PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) w i) z j =
      b s * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad k w i) z j := by
    have he : (fun w => PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) w i) =ᶠ[𝓝 z]
        (fun w => b w.2 * PDE.parSpaceGrad k w i) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hs] with w hw
      exact parSpaceGrad_truncatedBackwardHeatKernel x τ ε w hw i
    have hki : DifferentiableAt ℝ (fun w => PDE.parSpaceGrad k w i) z := by
      exact (((contDiffAt_backwardHeatKernel x τ z hs).fderiv_right (m := 1) (by simp)).clm_apply
        contDiffAt_const).differentiableAt (by simp)
    change fderiv ℝ (fun w => PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) w i) z
      (PDE.basisVec j, 0) = _
    rw [he.fderiv_eq, fderiv_fun_mul hl hki]
    simp only [add_apply, smul_apply, smul_eq_mul,
      timeLift_fderiv b hb, mul_zero, add_zero, PDE.parSpaceGrad]
    rfl
  have hop := caloricOp_backwardHeatKernel x y τ s hs
  change PDE.parTimeDeriv k z + ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
    PDE.parSpaceGrad (fun w => PDE.parSpaceGrad k w i) z j = 0 at hop
  unfold caloricOp
  rw [ht]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at hop ⊢
  change deriv b s * k z + b s * PDE.parTimeDeriv k z +
    (∑ i : Fin d, PDE.parSpaceGrad
      (fun w => PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) w i) z i) =
    deriv b s * k z
  simp_rw [hspace, ← Finset.mul_sum]
  linear_combination b s * hop

/-- The truncated backward Gaussian is an admissible smooth test in the cutoff identity. -/
theorem integral_constant_caloric_truncatedBackwardHeatKernel
    {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I)
    (hu : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d)) U I u)
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ U ×ˢ interior I)
    (x : Vec d) (τ ε : ℝ) (hε : 0 < ε) :
    MeasureTheory.IntegrableOn (fun z => (χ z * u.toFun z) *
      caloricOp (1 : PDE.Mat d) (truncatedBackwardHeatKernel x τ ε) z) (U ×ˢ I) ∧
    MeasureTheory.IntegrableOn (fun z => u.toFun z *
      (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
        ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
          (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
           PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i))) (U ×ˢ I) ∧
    (∫ z in U ×ˢ I, (χ z * u.toFun z) *
      caloricOp (1 : PDE.Mat d) (truncatedBackwardHeatKernel x τ ε) z) =
      -(∫ z in U ×ˢ I, u.toFun z *
        (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
          ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
            (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
             PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i))) :=
  integral_constant_caloric_cutoff 1 u hu χ (truncatedBackwardHeatKernel x τ ε) hχ
    (contDiff_truncatedBackwardHeatKernel x τ ε hε) hχc hχs

end QSH
