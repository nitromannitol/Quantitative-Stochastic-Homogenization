import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Coeff

/-!
# Lemma 9.19, setup (third part): smoothness of `P̄` in space-time, for `K` in the two-scale class

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23666-23729: the identity (9.84) is
applied to `K` (9.59) and to `K̃`; this needs the coefficients `A = Q − ∑_k (φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{x_k}Q`,
`B_k = ∂_{x_k}Q` of `K` (`kernelCoeffA`, `kernelCoeffB`) in the class `IsTwoScaleCoefficients` of
b20, which uses the space-time regularity of `Q` (9.57), hence of `P̄`.

Contents (first part of this file):
* `contDiffAt_homogenizedHeatKernel_joint`: `(t, x) ↦ P̄(t, x)` is `C^∞` at positive times;
* `coordinateDerivative_slice`, `deriv_slice`: a partial derivative of a differentiable function of
  `(t, x)` is its derivative applied to `(0, e_i)`, resp. `(1, 0)`;
* `contDiffOn_coordinateDerivative_slice`, `contDiffOn_deriv_slice`: hence partial derivatives of a
  `C^∞` function on an open set are `C^∞` there (jointly continuous, as the class asks).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **`P̄` is smooth in `(t, x)` at positive times.** -/
theorem contDiffAt_homogenizedHeatKernel_joint (A : Mat d) (p : ℝ × Vec d) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => homogenizedHeatKernel A w.1 w.2) p := by
  have hbase : 4 * Real.pi * p.1 ≠ 0 := by positivity
  have hden : 4 * p.1 ≠ 0 := by positivity
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => dot w.2 (A⁻¹.mulVec w.2)) p := by
    simp only [dot, Matrix.mulVec, dotProduct]
    fun_prop
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ × Vec d => (4 * Real.pi * w.1) ^ (-(d : ℝ) / 2)) p :=
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => 4 * Real.pi * w.1) p by
      fun_prop).rpow_const_of_ne hbase
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ × Vec d => Real.exp (-(dot w.2 (A⁻¹.mulVec w.2)) / (4 * w.1))) p :=
    (hs.neg.div (by fun_prop) hden).exp
  unfold homogenizedHeatKernel
  exact (hpow.mul contDiffAt_const).mul hexp

/-- `P̄` is `C^∞` on `(0, ∞) × ℝ^d`. -/
theorem contDiffOn_homogenizedHeatKernel_joint (A : Mat d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => homogenizedHeatKernel A w.1 w.2)
      (Ioi (0 : ℝ) ×ˢ univ) := fun p hp =>
  (contDiffAt_homogenizedHeatKernel_joint A p hp.1).contDiffWithinAt

/-- A spatial partial derivative is the space-time derivative applied to `(0, e_i)`. -/
theorem coordinateDerivative_slice {F : ℝ × Vec d → ℝ} {p : ℝ × Vec d}
    (hF : DifferentiableAt ℝ F p) (i : Fin d) :
    coordinateDerivative i (fun x' => F (p.1, x')) p.2 = fderiv ℝ F p (0, unitVector i) := by
  have h : HasFDerivAt (fun x' : Vec d => F (p.1, x'))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))) p.2 :=
    hF.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  simp only [coordinateDerivative, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

/-- The time derivative is the space-time derivative applied to `(1, 0)`. -/
theorem deriv_slice {F : ℝ × Vec d → ℝ} {p : ℝ × Vec d} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun τ => F (τ, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
  have h : HasFDerivAt (fun τ : ℝ => F (τ, p.2))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℝ (Vec d))) p.1 :=
    hF.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using h.hasDerivAt

/-- **Spatial partial derivatives of a `C^∞` function on an open set are `C^∞` there.** -/
theorem contDiffOn_coordinateDerivative_slice {F : ℝ × Vec d → ℝ} {U : Set (ℝ × Vec d)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (i : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec d => coordinateDerivative i (fun x' => F (p.1, x')) p.2) U := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p) U :=
    hF.fderiv_of_isOpen hU (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((0 : ℝ), unitVector i)))).congr fun p hp => ?_
  exact coordinateDerivative_slice
    ((hF.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)) i

/-- **The time derivative of a `C^∞` function on an open set is `C^∞` there.** -/
theorem contDiffOn_deriv_slice {F : ℝ × Vec d → ℝ} {U : Set (ℝ × Vec d)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec d => deriv (fun τ => F (τ, p.2)) p.1) U := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p) U :=
    hF.fderiv_of_isOpen hU (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : Vec d))))).congr fun p hp => ?_
  exact (deriv_slice
    ((hF.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp))).deriv

end Lemma919

end QSH
