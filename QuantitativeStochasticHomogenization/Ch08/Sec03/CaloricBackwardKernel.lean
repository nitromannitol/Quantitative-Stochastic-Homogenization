import QuantitativeStochasticHomogenization.Ch08.Sec03.ConstantCaloricCutoff
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution

/-!
# The backward heat kernel

The Gaussian with reversed time is smooth and solves the adjoint heat equation before its pole.
-/

open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Gaussian centered at `x` with pole time `τ`. -/
def backwardHeatKernel (x : Vec d) (τ : ℝ) (z : Vec d × ℝ) : ℝ :=
  euclideanHeatKernel (τ - z.2) (z.1 - x)

/-- The backward Gaussian is smooth strictly before its pole time. -/
theorem contDiffAt_backwardHeatKernel (x : Vec d) (τ : ℝ) (z : Vec d × ℝ)
    (hz : z.2 < τ) : ContDiffAt ℝ (⊤ : ℕ∞) (backwardHeatKernel x τ) z := by
  have ht : 0 < τ - z.2 := sub_pos.mpr hz
  have hbase : (4 * Real.pi * (τ - z.2)) ≠ 0 := by positivity
  have hden : 4 * (τ - z.2) ≠ 0 := by positivity
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec d × ℝ => euclideanSq (w.1 - x)) z := by
    unfold euclideanSq dot
    fun_prop
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec d × ℝ => (4 * Real.pi * (τ - w.2)) ^ (-(d : ℝ) / 2)) z :=
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec d × ℝ => 4 * Real.pi * (τ - w.2)) z by fun_prop).rpow_const_of_ne hbase
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec d × ℝ => Real.exp (-(euclideanSq (w.1 - x)) / (4 * (τ - w.2)))) z := by
    apply ContDiffAt.exp
    exact hs.neg.div (by fun_prop) hden
  exact hpow.mul hexp

private theorem spaceGrad_slice {f : Vec d × ℝ → ℝ} {y : Vec d} {s : ℝ}
    (hf : DifferentiableAt ℝ f (y, s)) (i : Fin d) :
    PDE.parSpaceGrad f (y, s) i = fderiv ℝ (fun v => f (v, s)) y (unitVector i) := by
  have hpair : HasFDerivAt (fun v : Vec d => ((v, s) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  change PDE.parSpaceGrad f (y, s) i = fderiv ℝ (f ∘ fun v : Vec d => (v, s)) y (unitVector i)
  rw [(hf.hasFDerivAt.comp y hpair).fderiv]
  simp [PDE.parSpaceGrad, unitVector, PDE.basisVec]

private theorem backwardHeatKernel_time (x y : Vec d) (τ s : ℝ) (hs : s < τ) :
  PDE.parTimeDeriv (backwardHeatKernel x τ) (y, s) =
    -coordLaplacianFderiv (euclideanHeatKernel (τ - s)) (y - x) := by
  let ψ := backwardHeatKernel x τ
  have hψ (v : Vec d) : ContDiffAt ℝ (⊤ : ℕ∞) ψ (v, s) :=
    contDiffAt_backwardHeatKernel x τ (v, s) hs
  have hpair : HasDerivAt (fun r : ℝ => (y, r)) (0, 1) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have hc := ((hψ y).differentiableAt (by simp)).hasFDerivAt.comp s hpair
  have hslice : HasDerivAt (fun r : ℝ => ψ (y, r)) (PDE.parTimeDeriv ψ (y, s)) s := by
    simpa [Function.comp_def, PDE.parTimeDeriv] using hc.hasDerivAt
  have hh := (hasDerivAt_euclideanHeatKernel_heat (y - x) (sub_pos.mpr hs)).comp s
    ((hasDerivAt_const s τ).sub (hasDerivAt_id s))
  have hh' : HasDerivAt (fun r : ℝ => ψ (y, r))
    (-coordLaplacianFderiv (euclideanHeatKernel (τ - s)) (y - x)) s := by
    simpa [ψ, backwardHeatKernel, Function.comp_def] using hh
  exact hslice.unique hh'

private theorem backwardHeatKernel_laplacian (x y : Vec d) (τ s : ℝ) (hs : s < τ) :
    (∑ i : Fin d, PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (backwardHeatKernel x τ) w i) (y, s) i) =
      coordLaplacianFderiv (euclideanHeatKernel (τ - s)) (y - x) := by
  let ψ := backwardHeatKernel x τ
  have hψ (v : Vec d) : ContDiffAt ℝ (⊤ : ℕ∞) ψ (v, s) :=
    contDiffAt_backwardHeatKernel x τ (v, s) hs
  have hg (i : Fin d) : DifferentiableAt ℝ (fun w => PDE.parSpaceGrad ψ w i) (y, s) := by
    exact (((hψ y).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have he (i : Fin d) : (fun v : Vec d => PDE.parSpaceGrad ψ (v, s) i) =
      (fun v => fderiv ℝ (fun u => ψ (u, s)) v (unitVector i)) := by
    funext v
    exact spaceGrad_slice ((hψ v).differentiableAt (by simp)) i
  calc
    _ = coordLaplacianFderiv (fun v => ψ (v, s)) y := by
      unfold coordLaplacianFderiv
      apply Finset.sum_congr rfl
      intro i _
      rw [spaceGrad_slice (hg i) i, he i]
    _ = _ := by
      exact coordLaplacian_comp_sub (euclideanHeatKernel (τ - s)) x y

/-- Before the pole, the backward Gaussian is annihilated by the adjoint heat operator. -/
theorem caloricOp_backwardHeatKernel (x y : Vec d) (τ s : ℝ) (hs : s < τ) :
    caloricOp (1 : PDE.Mat d) (backwardHeatKernel x τ) (y, s) = 0 := by
  unfold caloricOp
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [backwardHeatKernel_time x y τ s hs, backwardHeatKernel_laplacian x y τ s hs]
  exact neg_add_cancel _

end QSH
