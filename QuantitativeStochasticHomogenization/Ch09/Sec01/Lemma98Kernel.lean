import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Of
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularity
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse

/-!
# Lemma 9.8: the kernel test function

Armstrong–Kuusi–Mourrat, Lemma 9.8, AKM.txt 22367-22405.

For Lemma 9.8 the equation (9.1) is tested with `χ_R(y) P̄(s + t₂ - t, x - y)`. This file has the
calculus of that test: the identity `∫ u χ ∑ᵢⱼ Aᵢⱼ∂ᵢ∂ⱼf = -∫ u ∇χ · A∇f - ∫ χ ∇u · A∇f` for a
weak gradient `∇u` (`integral_mul_hessian_eq`), the derivatives of `y ↦ P̄(τ, x - y)` and the
heat equation for it.

Filled gap: the printed proof (AKM.txt 22376-22405) tests (9.1) with `P̄(s + t₂ - t, x - ·)` itself;
here the test is the cut-off `χ_R P̄` on the cylinder `B_{R+2} × [t₁, t₂]`, the weak form is
integrated in `t`, and `R → ∞` by dominated convergence (`kernel_identity_core`, `lemma_9_8_of`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff Matrix Interval

namespace QSH

open TwoScale (mollifiedIndicator contDiff_mollifiedIndicator mollifiedIndicator_nonneg
  mollifiedIndicator_le_one mollifiedIndicator_eq_one mollifiedIndicator_eq_zero
  abs_coordinateDerivative_mollifiedIndicator_le)

variable {d : ℕ}

section Calculus

theorem coordinateDerivative_mul_apply'' {f g : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (fun y => f y * g y) y =
      coordinateDerivative i f y * g y + f y * coordinateDerivative i g y := by
  unfold coordinateDerivative
  rw [show (fun y => f y * g y) = f * g from rfl,
    ((hf y).hasFDerivAt.mul (hg y).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem coordinateDerivative_sum_apply {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (fun y => ∑ k ∈ s, f k y) y =
      ∑ k ∈ s, coordinateDerivative i (f k) y := by
  unfold coordinateDerivative
  rw [(HasFDerivAt.fun_sum fun k hk => (hf k hk y).hasFDerivAt).fderiv]
  simp

theorem coordinateDerivative_const_mul_apply_of_differentiable {f : Vec d → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (i : Fin d) (y : Vec d) :
    coordinateDerivative i (fun y => c * f y) y = c * coordinateDerivative i f y := by
  unfold coordinateDerivative
  rw [((hf y).hasFDerivAt.const_mul c).fderiv]
  simp

theorem coordinateDerivative_neg_apply {f : Vec d → ℝ} (hf : Differentiable ℝ f) (i : Fin d)
    (y : Vec d) : coordinateDerivative i (fun y => -f y) y = -coordinateDerivative i f y := by
  unfold coordinateDerivative
  rw [show (fun y => -f y) = -f from rfl, (hf y).hasFDerivAt.neg.fderiv]
  simp

/-- `∂ᵢ` of `y ↦ f(x - y)` is `-(∂ᵢf)(x - y)`. -/
theorem coordinateDerivative_comp_sub_left {f : Vec d → ℝ} (hf : Differentiable ℝ f) (x : Vec d)
    (i : Fin d) (y : Vec d) :
    coordinateDerivative i (fun y => f (x - y)) y = -coordinateDerivative i f (x - y) := by
  unfold coordinateDerivative
  have h1 : HasFDerivAt (fun y : Vec d => x - y) (-ContinuousLinearMap.id ℝ (Vec d)) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have h2 : HasFDerivAt (fun y => f (x - y))
      ((fderiv ℝ f (x - y)).comp (-ContinuousLinearMap.id ℝ (Vec d))) y :=
    (hf (x - y)).hasFDerivAt.comp y h1
  rw [h2.fderiv]
  simp

/-- `u φ` is integrable for a locally integrable `u` and a continuous `φ` with compact support. -/
theorem integrable_mul_of_hasCompactSupport {u : Vec d → ℝ} (hu : LocallyIntegrable u)
    {φ : Vec d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable fun y => u y * φ y := by
  have := hu.integrable_smul_left_of_hasCompactSupport hφ hφc
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- **The identity behind Lemma 9.8**: for a weak gradient `Du` of `u` in `ℝ^d`, smooth `f`,
smooth compactly supported `χ` and a matrix `A`,
`∫ u χ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼf = -∫ u ∑ᵢ ∂ᵢχ (A∇f)ᵢ - ∫ χ ∑ᵢ Duᵢ (A∇f)ᵢ` (test the weak gradient with
`χ (A∇f)ᵢ`). -/
theorem integral_mul_hessian_eq {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : HasWeakGradient univ u Du) (A : Mat d) {f χ : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ y, u y * (χ y * ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y) =
      -(∫ y, u y * ∑ i, coordinateDerivative i χ y * ∑ j, A i j * coordinateDerivative j f y) -
        ∫ y, χ y * ∑ i, Du y i * ∑ j, A i j * coordinateDerivative j f y := by
  have hfj : ∀ j, ContDiff ℝ ∞ (coordinateDerivative j f) := contDiff_coordinateDerivative hf
  have hfij : ∀ i j, ContDiff ℝ ∞ (coordinateDerivative i (coordinateDerivative j f)) :=
    fun i j => contDiff_coordinateDerivative (hfj j) i
  have hχi : ∀ i, ContDiff ℝ ∞ (coordinateDerivative i χ) := contDiff_coordinateDerivative hχ
  set S : Fin d → Vec d → ℝ := fun i y => ∑ j, A i j * coordinateDerivative j f y with hS
  set T : Fin d → Vec d → ℝ :=
    fun i y => ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y with hT
  show ∫ y, u y * (χ y * ∑ i, T i y) =
    -(∫ y, u y * ∑ i, coordinateDerivative i χ y * S i y) - ∫ y, χ y * ∑ i, Du y i * S i y
  have hSd : ∀ i, ContDiff ℝ ∞ (S i) := fun i =>
    ContDiff.sum fun j _ => contDiff_const.mul (hfj j)
  have hTc : ∀ i, Continuous (T i) := fun i =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (hfij i j).continuous
  have hφ : ∀ i, ContDiff ℝ ∞ (fun y => χ y * S i y) := fun i => hχ.mul (hSd i)
  have hφc : ∀ i, HasCompactSupport (fun y => χ y * S i y) := fun i => hχc.mul_right
  have hderiv : ∀ i y, coordinateDerivative i (fun y => χ y * S i y) y =
      coordinateDerivative i χ y * S i y + χ y * T i y := by
    intro i y
    rw [coordinateDerivative_mul_apply'' (hχ.differentiable (by simp))
      ((hSd i).differentiable (by simp))]
    congr 2
    rw [hS, hT]
    simp only
    rw [coordinateDerivative_sum_apply _ (fun j _ =>
      (contDiff_const.mul (hfj j)).differentiable (by simp))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact coordinateDerivative_const_mul_apply_of_differentiable
      ((hfj j).differentiable (by simp)) _ i y
  have key : ∀ i, Integrable (fun y => u y * (χ y * T i y)) ∧
      Integrable (fun y => u y * (coordinateDerivative i χ y * S i y)) ∧
      Integrable (fun y => Du y i * (χ y * S i y)) ∧
      ∫ y, u y * (χ y * T i y) =
        -(∫ y, u y * (coordinateDerivative i χ y * S i y)) - ∫ y, Du y i * (χ y * S i y) := by
    intro i
    have huloc : LocallyIntegrable u := locallyIntegrableOn_univ.1 (hu i).1
    have hDloc : LocallyIntegrable (fun y => Du y i) := locallyIntegrableOn_univ.1 (hu i).2.1
    have hw := (hu i).2.2 _ ⟨hφ i, hφc i, subset_univ _⟩
    simp only [Measure.restrict_univ] at hw
    have hc1 : HasCompactSupport (coordinateDerivative i χ) :=
      hχc.fderiv_apply (𝕜 := ℝ) (unitVector i)
    have h1 : Integrable (fun y => u y * (coordinateDerivative i χ y * S i y)) :=
      integrable_mul_of_hasCompactSupport huloc
        ((hχi i).continuous.mul (hSd i).continuous) hc1.mul_right
    have h2 : Integrable (fun y => u y * (χ y * T i y)) :=
      integrable_mul_of_hasCompactSupport huloc (hχ.continuous.mul (hTc i)) hχc.mul_right
    have h3 := integrable_mul_of_hasCompactSupport hDloc (hφ i).continuous (hφc i)
    have e : (fun y => u y * coordinateDerivative i (fun y => χ y * S i y) y) =
        fun y => u y * (coordinateDerivative i χ y * S i y) + u y * (χ y * T i y) := by
      funext y
      rw [hderiv i y, mul_add]
    rw [e, integral_add h1 h2] at hw
    exact ⟨h2, h1, h3, by linarith⟩
  have eL : ∫ y, u y * (χ y * ∑ i, T i y) = ∑ i, ∫ y, u y * (χ y * T i y) := by
    rw [← integral_finsetSum _ fun i _ => (key i).1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Finset.mul_sum]
  have eR1 : ∫ y, u y * ∑ i, coordinateDerivative i χ y * S i y =
      ∑ i, ∫ y, u y * (coordinateDerivative i χ y * S i y) := by
    rw [← integral_finsetSum _ fun i _ => (key i).2.1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Finset.mul_sum]
  have eR2 : ∫ y, χ y * ∑ i, Du y i * S i y = ∑ i, ∫ y, Du y i * (χ y * S i y) := by
    rw [← integral_finsetSum _ fun i _ => (key i).2.2.1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eL, eR1, eR2, Finset.sum_congr rfl fun i _ => (key i).2.2.2, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]

end Calculus


section ProductTest

theorem fderiv_slice_space {Q : Vec d × ℝ → ℝ} {y : Vec d} {t : ℝ}
    (hQ : DifferentiableAt ℝ Q (y, t)) (v : Vec d) :
    fderiv ℝ (fun y' => Q (y', t)) y v = fderiv ℝ Q (y, t) (v, 0) := by
  have h1 : HasFDerivAt (fun y' : Vec d => (y', t))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have h2 : HasFDerivAt (fun y' => Q (y', t))
      ((fderiv ℝ Q (y, t)).comp ((ContinuousLinearMap.id ℝ (Vec d)).prod 0)) y :=
    hQ.hasFDerivAt.comp y h1
  rw [h2.fderiv]
  simp

theorem deriv_slice_time {Q : Vec d × ℝ → ℝ} {y : Vec d} {t : ℝ}
    (hQ : DifferentiableAt ℝ Q (y, t)) :
    deriv (fun t' => Q (y, t')) t = fderiv ℝ Q (y, t) (0, 1) := by
  have h1 : HasDerivAt (fun t' : ℝ => (y, t')) (0, 1) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  exact (hQ.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- The derivatives of `χ(y) Q(y, t)`: `∂ₜ = χ ∂ₜQ` and `∂ᵢ = ∂ᵢχ Q + χ ∂ᵢQ`. -/
theorem parDerivs_mul_cutoff {χ : Vec d → ℝ} (hχ : Differentiable ℝ χ) {Q : Vec d × ℝ → ℝ}
    (hQ : Differentiable ℝ Q) (y : Vec d) (t : ℝ) :
    PDE.parTimeDeriv (fun w => χ w.1 * Q w) (y, t) = χ y * deriv (fun t' => Q (y, t')) t ∧
      ∀ i, PDE.parSpaceGrad (fun w => χ w.1 * Q w) (y, t) i =
        coordinateDerivative i χ y * Q (y, t) +
          χ y * coordinateDerivative i (fun y' => Q (y', t)) y := by
  have h := ((hχ y).hasFDerivAt.comp (y, t) (hasFDerivAt_fst (p := (y, t)))).mul
    (hQ (y, t)).hasFDerivAt
  have e : (fun w : Vec d × ℝ => χ w.1 * Q w) = (χ ∘ Prod.fst) * Q := rfl
  refine ⟨?_, fun i => ?_⟩
  · unfold PDE.parTimeDeriv
    rw [e, h.fderiv, deriv_slice_time (hQ (y, t))]
    simp
  · unfold PDE.parSpaceGrad coordinateDerivative
    rw [show PDE.basisVec i = unitVector i from rfl, e, h.fderiv,
      fderiv_slice_space (hQ (y, t))]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst']
    ring

end ProductTest

section KernelSlice

theorem contDiff_kernelSlice (A : Mat d) (τ : ℝ) (x : Vec d) :
    ContDiff ℝ ∞ (fun y => homogenizedHeatKernel A τ (x - y)) :=
  ((contDiff_homogenizedHeatKernel A τ).of_le le_top).comp (contDiff_const.sub contDiff_id)

theorem coordinateDerivative_kernelSlice (A : Mat d) (τ : ℝ) (x : Vec d) (i : Fin d)
    (y : Vec d) :
    coordinateDerivative i (fun y => homogenizedHeatKernel A τ (x - y)) y =
      -coordinateDerivative i (homogenizedHeatKernel A τ) (x - y) :=
  coordinateDerivative_comp_sub_left
    ((contDiff_homogenizedHeatKernel A τ).differentiable (by simp)) x i y

theorem coordinateDerivative_two_kernelSlice (A : Mat d) (τ : ℝ) (x : Vec d) (i j : Fin d)
    (y : Vec d) :
    coordinateDerivative i (coordinateDerivative j
        (fun y => homogenizedHeatKernel A τ (x - y))) y =
      coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A τ)) (x - y) := by
  have hP : ContDiff ℝ ∞ (homogenizedHeatKernel A τ) :=
    (contDiff_homogenizedHeatKernel A τ).of_le le_top
  have hPj := contDiff_coordinateDerivative hP j
  have hd : Differentiable ℝ (coordinateDerivative j (homogenizedHeatKernel A τ)) :=
    hPj.differentiable (by simp)
  have e : coordinateDerivative j (fun y => homogenizedHeatKernel A τ (x - y)) =
      fun y => -coordinateDerivative j (homogenizedHeatKernel A τ) (x - y) :=
    funext fun y => coordinateDerivative_kernelSlice A τ x j y
  rw [e, coordinateDerivative_neg_apply
      (f := fun y => coordinateDerivative j (homogenizedHeatKernel A τ) (x - y))
      (hd.comp (differentiable_const x |>.sub differentiable_id)),
    coordinateDerivative_comp_sub_left hd, neg_neg]

/-- **The heat equation for `y ↦ P̄(τ, x - y)`**:
`∂_τ P̄(τ, x - y) = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ[P̄(τ, x - ·)](y)`. -/
theorem hasDerivAt_kernelSlice_heat {A : Mat d} (hsymm : A.transpose = A) (hdet : IsUnit A.det)
    {τ : ℝ} (hτ : 0 < τ) (x y : Vec d) :
    HasDerivAt (fun τ' => homogenizedHeatKernel A τ' (x - y))
      (∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j
        (fun y => homogenizedHeatKernel A τ (x - y))) y) τ := by
  simp only [coordinateDerivative_two_kernelSlice]
  exact hasDerivAt_homogenizedHeatKernel_heat hsymm hdet hτ (x - y)

end KernelSlice

section TimeSlice

variable {Λ : ℝ}

theorem dot_add_mul_eq (w p q : Vec d) (b c : ℝ) :
    dot w (fun i => p i * c + b * q i) = c * dot w p + b * dot w q := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mul_sum_mul_eq_dot {A : Mat d} (hsymm : A.transpose = A) (v w : Vec d) :
    ∑ i, v i * ∑ j, A i j * w j = dot (A.mulVec v) w := by
  unfold dot Matrix.mulVec dotProduct
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
  rw [h]
  ring

theorem euclideanNorm_coeff_mulVec_le (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ) (x v : Vec d) :
    euclideanNorm ((a x).mulVec v) ≤ Λ * euclideanNorm v :=
  euclideanNorm_mulVec_le_of_abs_dot_le (a.symmetric x) hΛ (fun w => by
    have h1 := (a.elliptic x w).1
    have h2 := (a.elliptic x w).2
    have h0 : 0 ≤ euclideanSq w := euclideanSq_nonneg' w
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2) v

/-- `a Du · c` is integrable for locally integrable `Du` and continuous compactly supported `c`. -/
theorem integrable_dot_coeff_mulVec (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ)
    {Du : Vec d → Vec d} (hDu : ∀ i, LocallyIntegrable (fun y => Du y i)) {c : Vec d → Vec d}
    (hc : Continuous c) (hcc : HasCompactSupport c) :
    Integrable (fun y => dot ((a y).mulVec (Du y)) (c y)) := by
  have hm : AEStronglyMeasurable (fun y => dot ((a y).mulVec (Du y)) (c y)) volume := by
    have : AEStronglyMeasurable
        (fun y => ∑ i, (∑ j, a.field y i j * Du y j) * c y i) volume :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
          (a.locally_integrable i j).aestronglyMeasurable.mul
            (hDu j).aestronglyMeasurable).mul
          ((continuous_apply i).comp hc).aestronglyMeasurable
    exact this
  have hnc : Continuous fun y => Λ * euclideanNorm (c y) :=
    continuous_const.mul (continuous_euclideanNorm_vec.comp hc)
  have hncc : HasCompactSupport fun y => Λ * euclideanNorm (c y) :=
    hcc.comp_left (g := fun v => Λ * euclideanNorm v) (by simp [euclideanNorm, euclideanSq, dot])
  have hb : Integrable (fun y => ∑ i, |Du y i| * (Λ * euclideanNorm (c y))) :=
    integrable_finsetSum _ fun i _ =>
      (integrable_mul_of_hasCompactSupport
        (locallyIntegrableOn_univ.1 (locallyIntegrableOn_univ.2 (hDu i)).norm) hnc hncc).congr
        (Eventually.of_forall fun y => by simp only [Real.norm_eq_abs])
  refine hb.mono' hm (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  have hn0 : 0 ≤ euclideanNorm (Du y) := Real.sqrt_nonneg _
  have hc0 : 0 ≤ euclideanNorm (c y) := Real.sqrt_nonneg _
  calc |dot ((a y).mulVec (Du y)) (c y)|
      ≤ euclideanNorm ((a y).mulVec (Du y)) * euclideanNorm (c y) :=
        abs_dot_le_euclideanNorm_mul _ _
    _ ≤ (Λ * euclideanNorm (Du y)) * euclideanNorm (c y) :=
        mul_le_mul_of_nonneg_right (euclideanNorm_coeff_mulVec_le a hΛ y _) hc0
    _ ≤ (Λ * ∑ i, |Du y i|) * euclideanNorm (c y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (euclideanNorm_le_sum_abs_apply _) hΛ) hc0
    _ = ∑ i, |Du y i| * (Λ * euclideanNorm (c y)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **The equation tested with `χ(y) P̄(τ, x - y)` at a fixed time**: if `∇u(t)` is the weak
gradient of `u(t)` in `ℝ^d` and `Q(·, t) = P̄(τ, x - ·)`, `∂ₜQ(·, t) = -∂_τP̄(τ, x - ·)`, then
`∫ u ∂ₜ(χQ) - a∇u · ∇(χQ) = ∫ χ (Ā - a)∇u · ∇P̄ + (∫ u ∇χ · Ā∇P̄ - ∫ P̄ a∇u · ∇χ)`. -/
theorem integral_pairingIntegrand_kernel_eq (hd : 0 < d) (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ)
    {A : Mat d}
    (hsymm : A.transpose = A) (hdet : IsUnit A.det) {u : Vec d × ℝ → ℝ}
    {Du : Vec d × ℝ → Vec d} {t : ℝ}
    (hu : HasWeakGradient univ (fun y => u (y, t)) (fun y => Du (y, t)))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {Q : Vec d × ℝ → ℝ} (hQ : ContDiff ℝ 1 Q) {τ : ℝ} (hτ : 0 < τ) {x : Vec d}
    (hQt : ∀ y, Q (y, t) = homogenizedHeatKernel A τ (x - y))
    (hQd : ∀ y, deriv (fun t' => Q (y, t')) t =
      -deriv (fun τ' => homogenizedHeatKernel A τ' (x - y)) τ) :
    ∫ y, pairingIntegrand a u Du (fun w => χ w.1 * Q w) (y, t) =
      (∫ y, χ y * dot ((A - a y).mulVec (Du (y, t)))
        (gradient (fun y' => homogenizedHeatKernel A τ (x - y')) y)) +
      ((∫ y, u (y, t) * ∑ i, coordinateDerivative i χ y *
          ∑ j, A i j * coordinateDerivative j (fun y' => homogenizedHeatKernel A τ (x - y')) y) -
        ∫ y, homogenizedHeatKernel A τ (x - y) *
          dot ((a y).mulVec (Du (y, t))) (gradient χ y)) := by
  set f : Vec d → ℝ := fun y' => homogenizedHeatKernel A τ (x - y') with hfdef
  have hf : ContDiff ℝ ∞ f := contDiff_kernelSlice A τ x
  have hfj : ∀ j, ContDiff ℝ ∞ (coordinateDerivative j f) := contDiff_coordinateDerivative hf
  have hχi : ∀ i, ContDiff ℝ ∞ (coordinateDerivative i χ) := contDiff_coordinateDerivative hχ
  have hslice : (fun y' => Q (y', t)) = f := funext hQt
  have hH : ∀ y, deriv (fun t' => Q (y, t')) t =
      -∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y := fun y => by
    rw [hQd y, (hasDerivAt_kernelSlice_heat hsymm hdet hτ x y).deriv]
  have hDloc : ∀ i, LocallyIntegrable (fun y => Du (y, t) i) := fun i =>
    locallyIntegrableOn_univ.1 (hu i).2.1
  have huloc : LocallyIntegrable (fun y => u (y, t)) :=
    locallyIntegrableOn_univ.1 (hu ⟨0, hd⟩).1
  -- the pointwise form of the integrand
  have hpt : ∀ y, pairingIntegrand a u Du (fun w => χ w.1 * Q w) (y, t) =
      -(u (y, t) * (χ y * ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y)) -
        (f y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i χ y) +
          χ y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i f y)) := by
    intro y
    obtain ⟨h1, h2⟩ := parDerivs_mul_cutoff (hχ.differentiable (by simp))
      (hQ.differentiable (by simp)) y t
    unfold pairingIntegrand
    rw [h1, hH y, show PDE.parSpaceGrad (fun w => χ w.1 * Q w) (y, t) =
      fun i => coordinateDerivative i χ y * f y + χ y * coordinateDerivative i f y from by
        funext i
        rw [h2 i, hslice, hQt y], dot_add_mul_eq]
    ring
  have hdotf : ∀ (w p : Vec d) (c : ℝ), c * dot w p = dot w (fun i => c * p i) := by
    intro w p c
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- integrability of the pieces
  have hHc : Continuous fun y =>
      ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (contDiff_coordinateDerivative (hfj j) i).continuous
  have I1 : Integrable fun y => u (y, t) *
      (χ y * ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y) :=
    integrable_mul_of_hasCompactSupport huloc (hχ.continuous.mul hHc) hχc.mul_right
  have I2 : Integrable fun y =>
      f y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i χ y) := by
    refine (integrable_dot_coeff_mulVec a hΛ hDloc
      (c := fun y i => f y * coordinateDerivative i χ y)
      (continuous_pi fun i => hf.continuous.mul (hχi i).continuous) ?_).congr
      (Eventually.of_forall fun y => (hdotf _ _ _).symm)
    refine HasCompactSupport.of_support_subset_isCompact hχc fun y hy => ?_
    by_contra hy'
    refine hy ?_
    have h0 : χ =ᶠ[𝓝 y] 0 := by
      have : y ∉ tsupport χ := hy'
      exact notMem_tsupport_iff_eventuallyEq.1 this
    funext i
    simp only [Pi.zero_apply]
    rw [show coordinateDerivative i χ y = 0 from by
      unfold coordinateDerivative
      rw [h0.fderiv_eq]
      simp, mul_zero]
  have I3 : Integrable fun y =>
      χ y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i f y) := by
    refine (integrable_dot_coeff_mulVec a hΛ hDloc
      (c := fun y i => χ y * coordinateDerivative i f y)
      (continuous_pi fun i => hχ.continuous.mul (hfj i).continuous) ?_).congr
      (Eventually.of_forall fun y => (hdotf _ _ _).symm)
    exact HasCompactSupport.of_support_subset_isCompact hχc fun y hy => by
      by_contra hy'
      refine hy ?_
      have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy'
      funext i
      simp [h0]
  have IG2 : Integrable fun y =>
      χ y * ∑ i, Du (y, t) i * ∑ j, A i j * coordinateDerivative j f y := by
    have hi : ∀ i, Integrable
        (fun y => Du (y, t) i * (χ y * ∑ j, A i j * coordinateDerivative j f y)) :=
      fun i => integrable_mul_of_hasCompactSupport (hDloc i)
        (hχ.continuous.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hfj j).continuous))
        hχc.mul_right
    have := integrable_finsetSum Finset.univ fun i _ => hi i
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hhess := integral_mul_hessian_eq hu A hf hχ hχc
  -- assemble
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_sub (f := fun y => -(u (y, t) *
        (χ y * ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j f) y)))
      (g := fun y => f y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i χ y) +
        χ y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i f y))
      I1.neg (I2.add I3),
    integral_neg, integral_add I2 I3, hhess]
  have hmain : ∫ y, χ y * dot ((A - a y).mulVec (Du (y, t))) (gradient f y) =
      (∫ y, χ y * ∑ i, Du (y, t) i * ∑ j, A i j * coordinateDerivative j f y) -
        ∫ y, χ y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i f y) := by
    rw [← integral_sub IG2 I3]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [sum_mul_sum_mul_eq_dot hsymm, ← mul_sub, Matrix.sub_mulVec]
    congr 1
    unfold dot gradient
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [hmain]
  have e1 : ∫ y, f y * dot ((a y).mulVec (Du (y, t))) (gradient χ y) =
      ∫ y, f y * dot ((a y).mulVec (Du (y, t))) (fun i => coordinateDerivative i χ y) := rfl
  rw [e1]
  ring

end TimeSlice

section TestFunction

private theorem norm_le_euclideanNorm_k (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

private theorem euclideanNorm_sub_comm_k (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

private theorem euclideanNorm_add_le_k (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y :=
  PDE.vecEuclideanNorm_add_le x y

/-- The Euclidean closed ball `{|y| ≤ r}` is compact. -/
theorem isCompact_euclideanNorm_le (r : ℝ) : IsCompact {y : Vec d | euclideanNorm y ≤ r} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_euclideanNorm_vec continuous_const)
    (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := r) |>.subset fun y hy => by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_euclideanNorm_k y).trans hy)

/-- A smooth time variable, `≥ c/4`, equal to `r` for `r ≥ c/2`. -/
def smoothPosTime (c r : ℝ) : ℝ :=
  c / 4 + (r - c / 4) * Real.smoothTransition ((r - c / 4) / (c / 4))

theorem posTime_eq {c r : ℝ} (hc : 0 < c) (hr : c / 2 ≤ r) : smoothPosTime c r = r := by
  unfold smoothPosTime
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  · ring
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem posTime_pos {c : ℝ} (hc : 0 < c) (r : ℝ) : 0 < smoothPosTime c r := by
  unfold smoothPosTime
  rcases le_or_gt (c / 4) r with h | h
  · have := mul_nonneg (sub_nonneg.2 h) (Real.smoothTransition.nonneg ((r - c / 4) / (c / 4)))
    linarith
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), mul_zero, add_zero]
    positivity

theorem contDiff_posTime (c : ℝ) : ContDiff ℝ 1 (smoothPosTime c) := by
  unfold smoothPosTime
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The test `P̄(s + T - t, x - y)` of Lemma 9.8, with the time made positive and smooth beyond
`t = T + s/2` (it is used for `t ≤ T`). -/
def kernelTest (A : Mat d) (s T : ℝ) (x : Vec d) (z : Vec d × ℝ) : ℝ :=
  homogenizedHeatKernel A (smoothPosTime s (s + T - z.2)) (x - z.1)

theorem contDiff_kernelTest (A : Mat d) {s : ℝ} (hs : 0 < s) (T : ℝ) (x : Vec d) :
    ContDiff ℝ 1 (kernelTest A s T x) := by
  have hτ : ContDiff ℝ 1 (fun z : Vec d × ℝ => smoothPosTime s (s + T - z.2)) :=
    (contDiff_posTime s).comp (contDiff_const.sub contDiff_snd)
  have hpos : ∀ z : Vec d × ℝ, 0 < smoothPosTime s (s + T - z.2) := fun z => posTime_pos hs _
  unfold kernelTest homogenizedHeatKernel
  have h4 : ContDiff ℝ 1 (fun z : Vec d × ℝ => 4 * Real.pi * smoothPosTime s (s + T - z.2)) :=
    contDiff_const.mul hτ
  have h4' : ContDiff ℝ 1 (fun z : Vec d × ℝ => 4 * smoothPosTime s (s + T - z.2)) :=
    contDiff_const.mul hτ
  have hq : ContDiff ℝ 1 (fun z : Vec d × ℝ => -(dot (x - z.1) (A⁻¹.mulVec (x - z.1)))) := by
    unfold dot Matrix.mulVec dotProduct
    fun_prop
  exact ((h4.rpow_const_of_ne fun z => by have := hpos z; positivity).mul contDiff_const).mul
    (Real.contDiff_exp.comp (hq.div h4' fun z => by have := hpos z; positivity))

theorem kernelTest_eq (A : Mat d) {s T t : ℝ} (hs : 0 < s) (ht : t ≤ T + s / 2) (x y : Vec d) :
    kernelTest A s T x (y, t) = homogenizedHeatKernel A (s + T - t) (x - y) := by
  unfold kernelTest
  rw [posTime_eq hs (by linarith)]

theorem deriv_kernelTest (A : Mat d) {s T t : ℝ} (hs : 0 < s) (ht : t < T + s / 2)
    (x y : Vec d) :
    deriv (fun t' => kernelTest A s T x (y, t')) t =
      -deriv (fun τ' => homogenizedHeatKernel A τ' (x - y)) (s + T - t) := by
  have hτ0 : 0 < s + T - t := by linarith
  have hP := hasDerivAt_homogenizedHeatKernel_time A hτ0 (x - y)
  have hc := hP.comp t ((hasDerivAt_id t).const_sub (s + T))
  have heq : (fun t' => kernelTest A s T x (y, t')) =ᶠ[𝓝 t]
      fun t' => homogenizedHeatKernel A (s + T - t') (x - y) := by
    filter_upwards [Iio_mem_nhds ht] with t' ht'
    exact kernelTest_eq A hs (le_of_lt ht') x y
  rw [(hc.congr_of_eventuallyEq heq).deriv, hP.deriv]
  ring

/-- The cutoff `χ_R`: smooth, `1` on `{|y| ≤ R - 1}`, `0` on `{|y| ≥ R + 1}`. -/
def cutoffR (R : ℝ) : Vec d → ℝ := mollifiedIndicator 1 (ball (0 : Vec d) R)

theorem contDiff_cutoffR (R : ℝ) : ContDiff ℝ ∞ (cutoffR (d := d) R) :=
  contDiff_mollifiedIndicator one_pos (isOpen_ball _ _).measurableSet

theorem cutoffR_eq_zero {R : ℝ} {y : Vec d} (hy : R + 1 ≤ euclideanNorm y) :
    cutoffR R y = 0 := by
  refine mollifiedIndicator_eq_zero one_pos fun y' hy' hy'R => ?_
  have h1 := euclideanNorm_add_le_k (y' - 0) (y - y')
  rw [sub_zero, add_sub_cancel] at h1
  have h2 : euclideanNorm (y' - 0) < R := hy'R
  rw [euclideanNorm_sub_comm_k] at hy'
  rw [sub_zero] at h2
  linarith

theorem cutoffR_eq_one {R : ℝ} {y : Vec d} (hy : euclideanNorm y < R - 1) :
    cutoffR R y = 1 := by
  refine mollifiedIndicator_eq_one one_pos fun y' hy' => ?_
  show euclideanNorm (y' - 0) < R
  have h1 := euclideanNorm_add_le_k (y' - y) y
  rw [sub_add_cancel] at h1
  rw [sub_zero]
  linarith

theorem hasCompactSupport_cutoffR (R : ℝ) : HasCompactSupport (cutoffR (d := d) R) :=
  HasCompactSupport.intro (isCompact_euclideanNorm_le (R + 1)) fun _ hy =>
    cutoffR_eq_zero (le_of_lt (not_le.1 hy))

end TestFunction

section KernelBounds

variable {Λ : ℝ}

theorem gradient_kernelSlice (A : Mat d) (τ : ℝ) (x y : Vec d) :
    gradient (fun y' => homogenizedHeatKernel A τ (x - y')) y =
      -gradient (homogenizedHeatKernel A τ) (x - y) := by
  funext i
  exact coordinateDerivative_kernelSlice A τ x i y

private theorem euclideanNorm_neg_k (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

/-- **Uniform Gaussian bounds for the test** on `τ ∈ [1, T]`: `|P̄(τ, z)|` and `|∇P̄(τ, z)|` are at
most `C e^{-β|z|²/(4T)}`, with `β = (2Λ)⁻¹` and `C` independent of `τ` and `T`. -/
theorem exists_kernel_le_uniform {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T τ : ℝ, 1 ≤ τ → τ ≤ T → ∀ z : Vec d,
      |homogenizedHeatKernel A τ z| ≤ C * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) ∧
      euclideanNorm (gradient (homogenizedHeatKernel A τ) z) ≤
        C * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := by
    refine ⟨by positivity, ?_⟩
    rw [inv_lt_inv₀ (by positivity) hΛ0]
    linarith
  obtain ⟨C0, hC0, h0⟩ := exists_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨C1, hC1, h1⟩ := exists_gradient_homogenizedHeatKernel_le hsymm hA hα
  have hdet : 0 ≤ A.det := by
    obtain ⟨Q, lam, hQ, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
    exact le_trans zero_le_one (one_le_det_of_frame hlam hdet)
  refine ⟨max C0 C1, le_max_of_le_left hC0, fun T τ hτ hτT z => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hpow : τ ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hτ (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hpow0 : 0 ≤ τ ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hτ0.le _
  have hS : 0 ≤ (2 * Λ)⁻¹ * euclideanSq z := mul_nonneg (by positivity) (euclideanSq_nonneg' z)
  have hexp : Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * τ)) ≤
      Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hS (by positivity) (by linarith)
  have hE0 : 0 ≤ Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := (Real.exp_pos _).le
  constructor
  · rw [abs_of_nonneg (homogenizedHeatKernel_nonneg hdet hτ0 z)]
    calc homogenizedHeatKernel A τ z
        ≤ C0 * τ ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * τ)) := h0 τ hτ0 z
      _ ≤ max C0 C1 * 1 * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := by
          gcongr
          exact le_max_left _ _
      _ = max C0 C1 * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := by ring
  · have hs1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 hτ
    have hg0 : 0 ≤ euclideanNorm (gradient (homogenizedHeatKernel A τ) z) := Real.sqrt_nonneg _
    calc euclideanNorm (gradient (homogenizedHeatKernel A τ) z)
        ≤ Real.sqrt τ * euclideanNorm (gradient (homogenizedHeatKernel A τ) z) :=
          le_mul_of_one_le_left hg0 hs1
      _ ≤ C1 * τ ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * τ)) :=
          h1 τ hτ0 z
      _ ≤ max C0 C1 * 1 * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := by
          gcongr
          exact le_max_right _ _
      _ = max C0 C1 * Real.exp (-(2 * Λ)⁻¹ * euclideanSq z / (4 * T)) := by ring

end KernelBounds

section CutoffLimit

theorem cutoffR_nonneg (R : ℝ) (y : Vec d) : 0 ≤ cutoffR R y :=
  mollifiedIndicator_nonneg one_pos _ y

theorem cutoffR_le_one (R : ℝ) (y : Vec d) : cutoffR R y ≤ 1 :=
  mollifiedIndicator_le_one one_pos (isOpen_ball _ _).measurableSet y

theorem exists_abs_coordinateDerivative_cutoffR_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (i : Fin d) (y : Vec d),
      |coordinateDerivative i (cutoffR R) y| ≤ C := by
  refine ⟨∑ i : Fin d, ∫ y, |PDE.euclideanCoordDeriv i (PDE.harmonicKernel (d := d)) y|,
    Finset.sum_nonneg fun i _ => integral_nonneg fun y => abs_nonneg _, fun R i y => ?_⟩
  refine (abs_coordinateDerivative_mollifiedIndicator_le one_pos
    (isOpen_ball _ _).measurableSet i y).trans ?_
  rw [inv_one, one_mul]
  exact Finset.single_le_sum (f := fun i => ∫ y, |PDE.euclideanCoordDeriv i
    (PDE.harmonicKernel (d := d)) y|) (fun i _ => integral_nonneg fun y => abs_nonneg _)
    (Finset.mem_univ i)

/-- `∂ᵢχ_R(y) = 0` once `|y| < R - 2` (`χ_R = 1` near `y`). -/
theorem coordinateDerivative_cutoffR_eq_zero {R : ℝ} {y : Vec d} (hy : euclideanNorm y < R - 2)
    (i : Fin d) : coordinateDerivative i (cutoffR R) y = 0 := by
  have h : cutoffR R =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    have ho : IsOpen {y' : Vec d | euclideanNorm y' < R - 1} :=
      isOpen_lt continuous_euclideanNorm_vec continuous_const
    filter_upwards [ho.mem_nhds (show euclideanNorm y < R - 1 by linarith)] with y' hy'
    exact cutoffR_eq_one hy'
  unfold coordinateDerivative
  rw [h.fderiv_eq]
  simp

theorem tendsto_cutoffR_atTop (y : Vec d) :
    Tendsto (fun n : ℕ => cutoffR ((n : ℝ) + 1) y) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈euclideanNorm y + 1⌉₊] with n hn
  have : euclideanNorm y + 1 < n := ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn))
  exact (cutoffR_eq_one (by linarith)).symm

/-- **`∫ χ_n F → ∫ F`** for integrable `F` (dominated convergence). -/
theorem tendsto_integral_cutoffR_mul {F : Vec d → ℝ} (hF : Integrable F) :
    Tendsto (fun n : ℕ => ∫ y, cutoffR ((n : ℝ) + 1) y * F y) atTop (𝓝 (∫ y, F y)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => ‖F y‖)
    (fun n => ((contDiff_cutoffR ((n : ℝ) + 1)).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable)) hF.norm (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoffR_nonneg _ y)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoffR_le_one _ y)
  · simpa using (tendsto_cutoffR_atTop y).mul_const (F y)

/-- **`∫ ∑ᵢ ∂ᵢχ_n Gᵢ → 0`** for integrable `Gᵢ`. -/
theorem tendsto_integral_cutoffR_deriv {G : Vec d → Vec d} (hG : ∀ i, Integrable fun y => G y i) :
    Tendsto (fun n : ℕ => ∫ y, ∑ i, coordinateDerivative i (cutoffR ((n : ℝ) + 1)) y * G y i) atTop
      (𝓝 0) := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_coordinateDerivative_cutoffR_le (d := d)
  have hbd : Integrable fun y => ∑ i, C * ‖G y i‖ :=
    integrable_finsetSum _ fun i _ => (hG i).norm.const_mul C
  have h0 : (0 : ℝ) = ∫ y : Vec d, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun y => ∑ i, C * ‖G y i‖)
    (fun n => Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (contDiff_coordinateDerivative (contDiff_cutoffR ((n : ℝ) + 1))
        i).continuous.aestronglyMeasurable.mul
        (hG i).aestronglyMeasurable) hbd (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hCb _ i y) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈euclideanNorm y + 2⌉₊] with n hn
    have : euclideanNorm y + 2 < n := ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn))
    symm
    exact Finset.sum_eq_zero fun i _ => by
      rw [coordinateDerivative_cutoffR_eq_zero (by linarith) i, zero_mul]

end CutoffLimit

section Assembly

variable {Λ : ℝ}

theorem measurable_homogenizedHeatKernel (A : Mat d) :
    Measurable fun p : ℝ × Vec d => homogenizedHeatKernel A p.1 p.2 := by
  unfold homogenizedHeatKernel dot Matrix.mulVec dotProduct
  fun_prop

/-- The `y`-gradient of the test, in closed form (valid for every `τ`). -/
theorem gradient_kernelSlice_eq {A : Mat d} (hsymm : A.transpose = A) (τ : ℝ) (x y : Vec d) :
    gradient (fun y' => homogenizedHeatKernel A τ (x - y')) y =
      (homogenizedHeatKernel A τ (x - y) / (2 * τ)) • (A⁻¹ *ᵥ (x - y)) := by
  rw [gradient_kernelSlice, gradient_homogenizedHeatKernel hsymm]
  funext i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem euclideanNorm_mulVec_le_of_bounds {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (v : Vec d) :
    euclideanNorm (A *ᵥ v) ≤ Λ * euclideanNorm v :=
  euclideanNorm_mulVec_le_of_abs_dot_le hsymm hΛ (fun w => by
    have h1 := (hA w).1
    have h2 := (hA w).2
    have h0 : 0 ≤ euclideanSq w := euclideanSq_nonneg' w
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2) v

/-- `|(A - a(y))v| ≤ 2Λ|v|`. -/
theorem euclideanNorm_sub_coeff_mulVec_le {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) (y v : Vec d) :
    euclideanNorm ((A - a y) *ᵥ v) ≤ 2 * Λ * euclideanNorm v := by
  rw [Matrix.sub_mulVec, sub_eq_add_neg]
  have hneg : euclideanNorm (-((a y) *ᵥ v)) = euclideanNorm ((a y) *ᵥ v) :=
    euclideanNorm_neg_k _
  calc euclideanNorm (A *ᵥ v + -((a y) *ᵥ v))
      ≤ euclideanNorm (A *ᵥ v) + euclideanNorm (-((a y) *ᵥ v)) := euclideanNorm_add_le_k _ _
    _ ≤ Λ * euclideanNorm v + Λ * euclideanNorm v := by
        rw [hneg]
        exact add_le_add (euclideanNorm_mulVec_le_of_bounds hsymm hA hΛ v)
          (euclideanNorm_coeff_mulVec_le a hΛ y v)
    _ = 2 * Λ * euclideanNorm v := by ring

/-- The Gaussian-weighted `L¹` bound for a vector field with uniform local `L²` bounds on balls. -/
theorem lintegral_norm_mul_gaussian_le {D : Vec d → Vec d} (hD : Measurable D) {ρ : ℝ}
    (hρ : 0 < ρ) {Mb : ℝ}
    (hloc : ∀ y, ∫⁻ y' in ball y ρ, ENNReal.ofReal (euclideanSq (D y')) ≤ ENNReal.ofReal Mb)
    (x : Vec d) {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    ∫⁻ y, ENNReal.ofReal (euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T))) ≤
      volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) * (ENNReal.ofReal Mb ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * T)) *
          (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) / volume (ball (0 : Vec d) ρ) := by
  have hf : Measurable fun y => ENNReal.ofReal (euclideanNorm (D y)) :=
    (continuous_euclideanNorm_vec.measurable.comp hD).ennreal_ofReal
  have hM : ∀ y, ∫⁻ y' in ball y ρ, ENNReal.ofReal (euclideanNorm (D y')) ^ (2 : ℝ) ≤
      ENNReal.ofReal Mb := fun y => by
    refine le_trans (le_of_eq (lintegral_congr fun y' => ?_)) (hloc y)
    have h0 : 0 ≤ euclideanSq (D y') := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    unfold euclideanNorm
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt h0]
  have h := lintegral_mul_gaussian_le_of_ball hf hρ hM x hβ hT
  rw [ENNReal.le_div_iff_mul_le (Or.inl (volume_ball_ne_zero' 0 hρ))
    (Or.inl (volume_ball_ne_top' 0 ρ)), mul_comm]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine lintegral_congr fun y => ?_
  exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)

/-- The real form: integrability and a bound depending only on `ρ, Mb, β, T, d`. -/
theorem integrable_norm_mul_gaussian {D : Vec d → Vec d} (hD : Measurable D) {ρ : ℝ}
    (hρ : 0 < ρ) {Mb : ℝ}
    (hloc : ∀ y, ∫⁻ y' in ball y ρ, ENNReal.ofReal (euclideanSq (D y')) ≤ ENNReal.ofReal Mb)
    (x : Vec d) {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    Integrable (fun y => euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T))) ∧
      ∫ y, euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T)) ≤
        (volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) * (ENNReal.ofReal Mb ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * T)) *
            (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) /
              volume (ball (0 : Vec d) ρ)).toReal := by
  have h := lintegral_norm_mul_gaussian_le hD hρ hloc x hβ hT
  have hfin : volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) * (ENNReal.ofReal Mb ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * T)) *
        (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) / volume (ball (0 : Vec d) ρ) ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_ball_ne_top' 0 ρ))
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)) (volume_ball_ne_zero' 0 hρ)).ne
  have hc : Continuous fun y : Vec d => Real.exp (-β * euclideanSq (x - y) / (4 * T)) := by
    unfold euclideanSq dot
    fun_prop
  have hm : AEStronglyMeasurable
      (fun y => euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T))) volume :=
    ((continuous_euclideanNorm_vec.measurable.comp hD).mul hc.measurable).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume] fun y =>
      euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T)) :=
    Eventually.of_forall fun y => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt hfin.lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_mono hfin h

/-- **The passage to the limit in time**: if `L n t₂ - L n t₁ = ∫_{t₁}^{t₂} I n`, `I n = M n + E n`
with `|M n|, |E n| ≤ B` on `(t₁, t₂)`, `M n → M`, `E n → 0` there and `L n t → L t` at
`t = t₁, t₂`, then `L t₂ - L t₁ = ∫_{t₁}^{t₂} M`. -/
theorem sub_eq_intervalIntegral_of_tendsto {t₁ t₂ : ℝ} {L : ℕ → ℝ → ℝ}
    {Lim : ℝ → ℝ} (hL₁ : Tendsto (fun n => L n t₁) atTop (𝓝 (Lim t₁)))
    (hL₂ : Tendsto (fun n => L n t₂) atTop (𝓝 (Lim t₂))) {I Mn : ℕ → ℝ → ℝ} {M : ℝ → ℝ}
    (hI : ∀ n, L n t₂ - L n t₁ = ∫ τ in t₁..t₂, I n τ)
    (hIint : ∀ n, IntervalIntegrable (I n) volume t₁ t₂)
    (hMm : ∀ n, AEStronglyMeasurable (Mn n) (volume.restrict (Ι t₁ t₂))) {B : ℝ}
    (hMB : ∀ n, ∀ τ ∈ Ι t₁ t₂, |Mn n τ| ≤ B) (hEB : ∀ n, ∀ τ ∈ Ι t₁ t₂, |I n τ - Mn n τ| ≤ B)
    (hM : ∀ τ ∈ Ι t₁ t₂, Tendsto (fun n => Mn n τ) atTop (𝓝 (M τ)))
    (hE : ∀ τ ∈ Ι t₁ t₂, Tendsto (fun n => I n τ - Mn n τ) atTop (𝓝 0)) :
    Lim t₂ - Lim t₁ = ∫ τ in t₁..t₂, M τ := by
  have hBint : IntervalIntegrable (fun _ : ℝ => B) volume t₁ t₂ := intervalIntegrable_const
  have hMint : ∀ n, IntervalIntegrable (Mn n) volume t₁ t₂ := fun n => by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := B) (by simp)).mono' (hMm n)
      ((ae_restrict_mem measurableSet_uIoc).mono fun τ hτ => ?_)
    rw [Real.norm_eq_abs]
    exact hMB n τ hτ
  have h1 : Tendsto (fun n => ∫ τ in t₁..t₂, Mn n τ) atTop (𝓝 (∫ τ in t₁..t₂, M τ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall hMm)
      (Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => by
        rw [Real.norm_eq_abs]
        exact hMB n τ hτ) hBint (Eventually.of_forall hM)
  have h2 : Tendsto (fun n => ∫ τ in t₁..t₂, (I n τ - Mn n τ)) atTop
      (𝓝 (∫ τ in t₁..t₂, (0 : ℝ))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => ((hIint n).sub (hMint n)).def'.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => by
        rw [Real.norm_eq_abs]
        exact hEB n τ hτ) hBint (Eventually.of_forall hE)
  rw [intervalIntegral.integral_zero] at h2
  have h3 : Tendsto (fun n => L n t₂ - L n t₁) atTop (𝓝 (∫ τ in t₁..t₂, M τ)) := by
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [hI n, ← intervalIntegral.integral_add (hMint n) ((hIint n).sub (hMint n))]
    exact intervalIntegral.integral_congr fun τ _ => by ring
  exact tendsto_nhds_unique (hL₂.sub hL₁) h3

end Assembly

section Core

variable {Λ : ℝ}

/-- `∫ u(t, y) χ_R(y) P̄(s + T - t, x - y) dy`. -/
def testL (U : Vec d × ℝ → ℝ) (A : Mat d) (s T : ℝ) (x : Vec d) (R t : ℝ) : ℝ :=
  ∫ y, U (y, t) * (cutoffR R y * kernelTest A s T x (y, t))

/-- The flux pairing of `u` with the test `χ_R(y) P̄(s + T - t, x - y)` at time `τ`. -/
def testI (a : CoefficientField d Λ) (U : Vec d × ℝ → ℝ) (DU : Vec d × ℝ → Vec d) (A : Mat d)
    (s T : ℝ) (x : Vec d) (R τ : ℝ) : ℝ :=
  ∫ y, pairingIntegrand a U DU (fun w => cutoffR R w.1 * kernelTest A s T x w) (y, τ)

/-- The integrand `(Ā - a)∇u · ∇_y P̄(s + T - τ, x - y)` of (9.38). -/
def fluxF (a : CoefficientField d Λ) (DU : Vec d × ℝ → Vec d) (A : Mat d) (s T : ℝ) (x : Vec d)
    (τ : ℝ) (y : Vec d) : ℝ :=
  dot ((A - a y).mulVec (DU (y, τ)))
    (gradient (fun y' => homogenizedHeatKernel A (s + T - τ) (x - y')) y)

/-- **(9.1) tested with `χ_R(y) P̄(s + t₂ - t, x - y)` on `[t₁, t₂]`**, from the slice pairing
identity on the cylinder `B_{R+2} × [t₁, t₂]` of the half-space solution. -/
theorem testL_sub_eq (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ) {A : Mat d} {U : Vec d × ℝ → ℝ}
    {DU : Vec d × ℝ → Vec d} (hhalf : IsHalfSpaceParabolicSolution a U DU) {Cu : ℝ}
    (hCu : 0 ≤ Cu) (hUb : ∀ τ : ℝ, 0 < τ → ∀ y, |U (y, τ)| ≤ Cu / Real.sqrt τ)
    {s t₁ t₂ : ℝ} (hs : 0 < s) (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (x : Vec d) {R : ℝ}
    (hR : 0 < R) :
    testL U A s t₂ x R t₂ - testL U A s t₂ x R t₁ = ∫ τ in t₁..t₂, testI a U DU A s t₂ x R τ ∧
      IntervalIntegrable (testI a U DU A s t₂ x R) volume t₁ t₂ := by
  obtain ⟨w, hwag, hwsol⟩ := hhalf (R + 2) (by linarith) t₁ t₂ ht₁ h12
  set Φ : Vec d × ℝ → ℝ := fun z => cutoffR R z.1 * kernelTest A s t₂ x z with hΦdef
  have hΦ : ContDiff ℝ 1 Φ :=
    (((contDiff_cutoffR R).of_le (by simp)).comp contDiff_fst).mul (contDiff_kernelTest A hs t₂ x)
  set K : Set (Vec d) := {y | euclideanNorm y ≤ R + 1} with hKdef
  have hK : IsCompact K := isCompact_euclideanNorm_le (R + 1)
  have hKU : K ⊆ ball (0 : Vec d) (R + 2) := fun y hy => by
    show euclideanNorm (y - 0) < R + 2
    rw [sub_zero]
    have : euclideanNorm y ≤ R + 1 := hy
    linarith
  have hχK : ∀ y, y ∉ K → cutoffR R y = 0 := fun y hy =>
    cutoffR_eq_zero (le_of_lt (not_le.1 hy))
  have hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0 := fun z hz => by
    simp only [hΦdef, hχK z.1 hz, zero_mul]
  have hM : ∀ z ∈ ball (0 : Vec d) (R + 2) ×ˢ Icc t₁ t₂, |w.toFun z| ≤ Cu / Real.sqrt t₁ := by
    intro z hz
    rw [(hwag z hz).1]
    have h1 := hUb z.2 (by linarith [hz.2.1]) z.1
    refine h1.trans (div_le_div_of_nonneg_left hCu (Real.sqrt_pos.2 ht₁)
      (Real.sqrt_le_sqrt hz.2.1))
  have hA := slicePairing_sub_eq_of_isParabolicSolution a hΛ h12 w hwsol hM hΦ hK hKU hΦK
    (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le)
  have hInt := integrableOn_slicePairing_flux a hΛ w hM hΦ hK hKU hΦK
  have hL : ∀ t ∈ Icc t₁ t₂, ∫ y, w.toFun (y, t) * Φ (y, t) = testL U A s t₂ x R t := by
    intro t ht
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Vec d) (R + 2)
    · simp only
      rw [(hwag (y, t) ⟨hy, ht⟩).1]
    · have hyK : y ∉ K := fun hk => hy (hKU hk)
      simp only [hΦdef, hχK y hyK, zero_mul, mul_zero]
  have hIeq : ∀ τ ∈ Icc t₁ t₂, ∫ y, pairingIntegrand a w.toFun w.grad Φ (y, τ) =
      testI a U DU A s t₂ x R τ := by
    intro τ hτ
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Vec d) (R + 2)
    · obtain ⟨h1, h2⟩ := hwag (y, τ) ⟨hy, hτ⟩
      simp only [pairingIntegrand]
      rw [h1, h2]
    · have hyK : y ∉ K := fun hk => hy (hKU hk)
      show pairingIntegrand a w.toFun w.grad Φ (y, τ) = pairingIntegrand a U DU Φ (y, τ)
      rw [pairingIntegrand_eq_zero a _ _ hK.isClosed hΦK (z := (y, τ)) hyK,
        pairingIntegrand_eq_zero a _ _ hK.isClosed hΦK (z := (y, τ)) hyK]
  refine ⟨?_, ?_⟩
  · rw [← hL t₂ (right_mem_Icc.2 h12.le), ← hL t₁ (left_mem_Icc.2 h12.le), hA]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le h12.le] at hτ
    exact hIeq τ hτ
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le h12.le]
    exact hInt.congr_fun (fun τ hτ => hIeq τ hτ) measurableSet_Icc

/-- **The decomposition at a fixed time**: `I_R(τ) = M_R(τ) + E_R(τ)` with
`M_R(τ) = ∫ χ_R (Ā - a)∇u · ∇P̄` and the cutoff error `E_R`. -/
theorem testI_eq (hd : 0 < d) (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ) {A : Mat d}
    (hsymm : A.transpose = A) (hdet : IsUnit A.det) {U : Vec d × ℝ → ℝ}
    {DU : Vec d × ℝ → Vec d} {τ : ℝ}
    (hgrad : HasWeakGradient univ (fun y => U (y, τ)) (fun y => DU (y, τ))) {s T : ℝ}
    (hs : 0 < s) (hτT : τ ≤ T) (x : Vec d) (R : ℝ) :
    testI a U DU A s T x R τ =
      (∫ y, cutoffR R y * fluxF a DU A s T x τ y) +
        ((∫ y, ∑ i, coordinateDerivative i (cutoffR R) y * (U (y, τ) *
            ∑ j, A i j * coordinateDerivative j
              (fun y' => homogenizedHeatKernel A (s + T - τ) (x - y')) y)) -
          ∫ y, ∑ i, coordinateDerivative i (cutoffR R) y *
            (homogenizedHeatKernel A (s + T - τ) (x - y) *
              ((a y).mulVec (DU (y, τ))) i)) := by
  have hτ' : 0 < s + T - τ := by linarith
  have h := integral_pairingIntegrand_kernel_eq hd a hΛ hsymm hdet hgrad
    (contDiff_cutoffR R) (hasCompactSupport_cutoffR R) (contDiff_kernelTest A hs T x) hτ'
    (x := x) (fun y => kernelTest_eq A hs (by linarith) x y)
    (fun y => deriv_kernelTest A hs (by linarith) x y)
  unfold testI fluxF
  rw [h]
  congr 2
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dot, gradient]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Core

section Bounds

variable {Λ : ℝ}

private theorem abs_apply_le_euclideanNorm_k (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  have h := norm_le_euclideanNorm_k v
  exact (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_le_pi_norm v i).trans h)


/-- The local `L²` bound of Lemma 9.2 on balls of radius `1/6`, uniformly for `τ ∈ [1, t₂]`. -/
theorem lintegral_ball_sixth_le {DU : Vec d × ℝ → Vec d} {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ τ : ℝ, 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (DU (y', τ))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {t₂ τ : ℝ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ t₂) (y : Vec d) :
    ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (DU (y', τ))) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t₂ / 6)) * Kg ^ 2) := by
  have hτ0 : 0 < τ := by linarith
  have hs1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 hτ
  have hsub : ball y (1 / 6) ⊆ ball y (Real.sqrt τ / 6) := fun z hz => by
    have h1 : euclideanNorm (z - y) < 1 / 6 := hz
    show euclideanNorm (z - y) < Real.sqrt τ / 6
    linarith
  refine (lintegral_mono_set hsub).trans ((hloc τ hτ0 y).trans (ENNReal.ofReal_le_ofReal ?_))
  have hv : volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) ≤
      volume.real (ball (0 : Vec d) (Real.sqrt t₂ / 6)) :=
    measureReal_mono (fun z hz => by
      have h1 : euclideanNorm (z - 0) < Real.sqrt τ / 6 := hz
      have := Real.sqrt_le_sqrt hτ2
      show euclideanNorm (z - 0) < Real.sqrt t₂ / 6
      linarith) (volume_ball_ne_top' 0 _)
  have hk : (Kg / τ) ^ 2 ≤ Kg ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hKg hτ0.le) (div_le_self hKg hτ) 2
  exact mul_le_mul hv hk (sq_nonneg _) measureReal_nonneg

end Bounds

section FixedTime

variable {Λ : ℝ}

theorem integrable_and_integral_abs_le {F g : Vec d → ℝ} (hg : Integrable g)
    (hF : AEStronglyMeasurable F volume) (hFg : ∀ y, |F y| ≤ g y) :
    Integrable F ∧ ∫ y, |F y| ≤ ∫ y, g y := by
  have hFi : Integrable F := hg.mono' hF (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hFg y)
  exact ⟨hFi, integral_mono hFi.abs hg hFg⟩

/-- **The fixed-time bounds**: with `|f| ≤ CW`, `|∇f| ≤ CW`, `|u(τ)| ≤ Cu`, the flux integrand and
the two integrands of the cutoff error are integrable, with integrals of their absolute values
bounded by `2ΛC Bw`, `Cu ΛC ∫W` and `ΛC Bw`, where `Bw ≥ ∫ |∇u(τ)| W`. -/
theorem fixedTime_bounds (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ) {A : Mat d}
    (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {U : Vec d × ℝ → ℝ}
    {DU : Vec d × ℝ → Vec d} (hDUm : Measurable DU) {τ : ℝ}
    (hcont : Continuous fun y => U (y, τ)) {Cu : ℝ} (hUτ : ∀ y, |U (y, τ)| ≤ Cu)
    {f W : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hW : Integrable W) {C : ℝ} (hC : 0 ≤ C)
    (hCf : ∀ y, |f y| ≤ C * W y) (hCg : ∀ y, euclideanNorm (gradient f y) ≤ C * W y)
    {Bw : ℝ} (hDW : Integrable (fun y => euclideanNorm (DU (y, τ)) * W y))
    (hBw : ∫ y, euclideanNorm (DU (y, τ)) * W y ≤ Bw) :
    (Integrable (fun y => dot ((A - a y).mulVec (DU (y, τ))) (gradient f y)) ∧
      ∫ y, |dot ((A - a y).mulVec (DU (y, τ))) (gradient f y)| ≤ 2 * Λ * C * Bw) ∧
    (∀ i, Integrable (fun y => U (y, τ) * ∑ j, A i j * coordinateDerivative j f y) ∧
      ∫ y, |U (y, τ) * ∑ j, A i j * coordinateDerivative j f y| ≤ Cu * (Λ * C) * ∫ y, W y) ∧
    (∀ i, Integrable (fun y => f y * ((a y).mulVec (DU (y, τ))) i) ∧
      ∫ y, |f y * ((a y).mulVec (DU (y, τ))) i| ≤ Λ * C * Bw) := by
  have hDm : Measurable fun y => DU (y, τ) := hDUm.comp (measurable_id.prodMk measurable_const)
  have hDi : ∀ j, AEStronglyMeasurable (fun y => DU (y, τ) j) volume := fun j =>
    ((measurable_pi_apply j).comp hDm).aestronglyMeasurable
  have hfj : ∀ j, Continuous (coordinateDerivative j f) := fun j =>
    (contDiff_coordinateDerivative hf j).continuous
  have hent : ∀ i j, AEStronglyMeasurable (fun y => a.field y i j) volume := fun i j =>
    (a.locally_integrable i j).aestronglyMeasurable
  have hU0 : 0 ≤ Cu := (abs_nonneg _).trans (hUτ 0)
  have hΛC : 0 ≤ Λ * C := mul_nonneg hΛ hC
  have hAg : ∀ i y, |∑ j, A i j * coordinateDerivative j f y| ≤ Λ * C * W y := fun i y =>
    calc |∑ j, A i j * coordinateDerivative j f y|
        ≤ euclideanNorm (A *ᵥ gradient f y) := abs_apply_le_euclideanNorm_k (A *ᵥ gradient f y) i
      _ ≤ Λ * euclideanNorm (gradient f y) := euclideanNorm_mulVec_le_of_bounds hsymm hA hΛ _
      _ ≤ Λ * (C * W y) := mul_le_mul_of_nonneg_left (hCg y) hΛ
      _ = Λ * C * W y := by ring
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have hm : AEStronglyMeasurable
        (fun y => dot ((A - a y).mulVec (DU (y, τ))) (gradient f y)) volume := by
      have : AEStronglyMeasurable (fun y => ∑ i, (∑ j, (A i j - a.field y i j) * DU (y, τ) j) *
          coordinateDerivative i f y) volume :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
            (aestronglyMeasurable_const.sub (hent i j)).mul (hDi j)).mul
            (hfj i).aestronglyMeasurable
      exact this
    have hpt : ∀ y, |dot ((A - a y).mulVec (DU (y, τ))) (gradient f y)| ≤
        2 * Λ * C * (euclideanNorm (DU (y, τ)) * W y) := fun y =>
      calc |dot ((A - a y).mulVec (DU (y, τ))) (gradient f y)|
          ≤ euclideanNorm ((A - a y).mulVec (DU (y, τ))) * euclideanNorm (gradient f y) :=
            abs_dot_le_euclideanNorm_mul _ _
        _ ≤ (2 * Λ * euclideanNorm (DU (y, τ))) * (C * W y) :=
            mul_le_mul (euclideanNorm_sub_coeff_mulVec_le hsymm hA hΛ a y _) (hCg y)
              (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hΛ) (Real.sqrt_nonneg _))
        _ = 2 * Λ * C * (euclideanNorm (DU (y, τ)) * W y) := by ring
    have h := integrable_and_integral_abs_le (hDW.const_mul (2 * Λ * C)) hm hpt
    refine ⟨h.1, h.2.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBw (mul_nonneg (mul_nonneg (by norm_num) hΛ) hC)
  · have hm : AEStronglyMeasurable (fun y => U (y, τ) * ∑ j, A i j * coordinateDerivative j f y)
        volume :=
      (hcont.mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hfj j))).aestronglyMeasurable
    have hpt : ∀ y, |U (y, τ) * ∑ j, A i j * coordinateDerivative j f y| ≤
        Cu * (Λ * C) * W y := fun y => by
      rw [abs_mul]
      calc |U (y, τ)| * |∑ j, A i j * coordinateDerivative j f y| ≤ Cu * (Λ * C * W y) :=
            mul_le_mul (hUτ y) (hAg i y) (abs_nonneg _) hU0
        _ = Cu * (Λ * C) * W y := by ring
    have h := integrable_and_integral_abs_le (hW.const_mul (Cu * (Λ * C))) hm hpt
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [integral_const_mul]
  · have hm : AEStronglyMeasurable (fun y => f y * ((a y).mulVec (DU (y, τ))) i) volume := by
      have : AEStronglyMeasurable (fun y => f y * ∑ j, a.field y i j * DU (y, τ) j) volume :=
        hf.continuous.aestronglyMeasurable.mul
          (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hent i j).mul (hDi j))
      exact this
    have hpt : ∀ y, |f y * ((a y).mulVec (DU (y, τ))) i| ≤
        Λ * C * (euclideanNorm (DU (y, τ)) * W y) := fun y => by
      rw [abs_mul]
      calc |f y| * |((a y).mulVec (DU (y, τ))) i|
          ≤ (C * W y) * (Λ * euclideanNorm (DU (y, τ))) :=
            mul_le_mul (hCf y) ((abs_apply_le_euclideanNorm_k _ i).trans
              (euclideanNorm_coeff_mulVec_le a hΛ y _)) (abs_nonneg _)
              ((abs_nonneg _).trans (hCf y))
        _ = Λ * C * (euclideanNorm (DU (y, τ)) * W y) := by ring
    have h := integrable_and_integral_abs_le (hDW.const_mul (Λ * C)) hm hpt
    refine ⟨h.1, h.2.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBw hΛC

end FixedTime

section Limits

variable {Λ : ℝ}

theorem integrable_sum_cutoff_mul {G : Fin d → Vec d → ℝ} (hG : ∀ i, Integrable (G i))
    {Cχ : ℝ} (hCχ : ∀ (R : ℝ) (i : Fin d) (y : Vec d), |coordinateDerivative i (cutoffR R) y| ≤ Cχ)
    (R : ℝ) : Integrable fun y => ∑ i, coordinateDerivative i (cutoffR R) y * G i y :=
  integrable_finsetSum _ fun i _ => (hG i).bdd_mul (c := Cχ)
    (contDiff_coordinateDerivative (contDiff_cutoffR R) i).continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hCχ R i y)

theorem abs_integral_sum_cutoff_mul_le {G : Fin d → Vec d → ℝ} (hG : ∀ i, Integrable (G i))
    {b : ℝ} (hb : ∀ i, ∫ y, |G i y| ≤ b) {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
    (hCχ : ∀ (R : ℝ) (i : Fin d) (y : Vec d), |coordinateDerivative i (cutoffR R) y| ≤ Cχ)
    (R : ℝ) : |∫ y, ∑ i, coordinateDerivative i (cutoffR R) y * G i y| ≤ Cχ * (d * b) := by
  have hint : Integrable fun y => ∑ i, Cχ * |G i y| :=
    integrable_finsetSum _ fun i _ => (hG i).abs.const_mul Cχ
  calc |∫ y, ∑ i, coordinateDerivative i (cutoffR R) y * G i y|
      ≤ ∫ y, |∑ i, coordinateDerivative i (cutoffR R) y * G i y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, ∑ i, Cχ * |G i y| :=
        integral_mono (integrable_sum_cutoff_mul hG hCχ R).abs hint fun y =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hCχ R i y) (abs_nonneg _))
    _ = Cχ * ∑ i, ∫ y, |G i y| := by
        rw [integral_finsetSum _ fun i _ => (hG i).abs.const_mul Cχ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ Cχ * ∑ _i : Fin d, b := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) hCχ0
    _ = Cχ * (d * b) := by simp

/-- **The limits at a fixed time**: `M_n → ∫ F`, `E_n → 0`, with bounds uniform in `n`. -/
theorem cutoff_limits_at {F : Vec d → ℝ} {G₁ G₂ : Fin d → Vec d → ℝ} {Inn : ℕ → ℝ}
    (hF : Integrable F) {b₀ : ℝ} (hb₀ : ∫ y, |F y| ≤ b₀)
    (hG₁ : ∀ i, Integrable (G₁ i)) {b₁ : ℝ} (hb₁ : ∀ i, ∫ y, |G₁ i y| ≤ b₁)
    (hG₂ : ∀ i, Integrable (G₂ i)) {b₂ : ℝ} (hb₂ : ∀ i, ∫ y, |G₂ i y| ≤ b₂)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
    (hCχ : ∀ (R : ℝ) (i : Fin d) (y : Vec d), |coordinateDerivative i (cutoffR R) y| ≤ Cχ)
    (hInn : ∀ n : ℕ, Inn n = (∫ y, cutoffR ((n : ℝ) + 1) y * F y) +
      ((∫ y, ∑ i, coordinateDerivative i (cutoffR ((n : ℝ) + 1)) y * G₁ i y) -
        ∫ y, ∑ i, coordinateDerivative i (cutoffR ((n : ℝ) + 1)) y * G₂ i y)) :
    Tendsto (fun n : ℕ => ∫ y, cutoffR ((n : ℝ) + 1) y * F y) atTop (𝓝 (∫ y, F y)) ∧
      (∀ n : ℕ, |∫ y, cutoffR ((n : ℝ) + 1) y * F y| ≤ b₀) ∧
      Tendsto (fun n : ℕ => Inn n - ∫ y, cutoffR ((n : ℝ) + 1) y * F y) atTop (𝓝 0) ∧
      (∀ n : ℕ, |Inn n - ∫ y, cutoffR ((n : ℝ) + 1) y * F y| ≤
        Cχ * (d * b₁) + Cχ * (d * b₂)) := by
  refine ⟨tendsto_integral_cutoffR_mul hF, fun n => ?_, ?_, fun n => ?_⟩
  · have hχF : Integrable fun y => cutoffR ((n : ℝ) + 1) y * F y :=
      hF.bdd_mul (c := 1) (contDiff_cutoffR _).continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (cutoffR_nonneg _ y)]
          exact cutoffR_le_one _ y)
    refine abs_integral_le_integral_abs.trans ((integral_mono hχF.abs hF.abs fun y => ?_).trans hb₀)
    rw [abs_mul, abs_of_nonneg (cutoffR_nonneg _ y)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cutoffR_le_one _ y)
  · have h := (tendsto_integral_cutoffR_deriv (G := fun y i => G₁ i y) hG₁).sub
      (tendsto_integral_cutoffR_deriv (G := fun y i => G₂ i y) hG₂)
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    rw [hInn n]
    ring
  · rw [hInn n, add_sub_cancel_left]
    exact (abs_sub _ _).trans (add_le_add
      (abs_integral_sum_cutoff_mul_le hG₁ hb₁ hCχ0 hCχ _)
      (abs_integral_sum_cutoff_mul_le hG₂ hb₂ hCχ0 hCχ _))

/-- `τ ↦ ∫ χ_R (Ā - a)∇u · ∇P̄` is measurable (closed form of `∇P̄`, joint measurability). -/
theorem aestronglyMeasurable_testM (a : CoefficientField d Λ) {A : Mat d}
    (hsymm : A.transpose = A) {DU : Vec d × ℝ → Vec d} (hDUm : Measurable DU) (s T : ℝ)
    (x : Vec d) (R : ℝ) (S : Set ℝ) :
    AEStronglyMeasurable (fun τ => ∫ y, cutoffR R y * fluxF a DU A s T x τ y)
      (volume.restrict S) := by
  set H : ℝ × Vec d → ℝ := fun p => cutoffR R p.2 *
    ∑ i, (∑ j, (A i j - a.field p.2 i j) * DU (p.2, p.1) j) *
      ((homogenizedHeatKernel A (s + T - p.1) (x - p.2) / (2 * (s + T - p.1))) *
        (A⁻¹ *ᵥ (x - p.2)) i) with hH
  have hent : ∀ i j, AEStronglyMeasurable (fun p : ℝ × Vec d => a.field p.2 i j)
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))) := fun i j =>
    (a.locally_integrable i j).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Vec d))))
  have hD : Measurable fun p : ℝ × Vec d => DU (p.2, p.1) := hDUm.comp measurable_swap
  have hP : Measurable fun p : ℝ × Vec d => homogenizedHeatKernel A (s + T - p.1) (x - p.2) :=
    (measurable_homogenizedHeatKernel A).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
  have hinv : ∀ i, Measurable fun p : ℝ × Vec d => (A⁻¹ *ᵥ (x - p.2)) i := fun i => by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hHm : AEStronglyMeasurable H ((volume : Measure ℝ).prod (volume : Measure (Vec d))) :=
    ((contDiff_cutoffR R).continuous.comp continuous_snd).aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (aestronglyMeasurable_const.sub (hent i j)).mul
            ((measurable_pi_apply j).comp hD).aestronglyMeasurable).mul
          ((hP.div (measurable_const.mul (measurable_const.sub measurable_fst))).mul
            (hinv i)).aestronglyMeasurable)
  have hHr : AEStronglyMeasurable H ((volume.restrict S).prod (volume : Measure (Vec d))) := by
    have := hHm.restrict (s := S ×ˢ univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
  refine hHr.integral_prod_right'.congr (Eventually.of_forall fun τ =>
    integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only [hH, fluxF, gradient_kernelSlice_eq hsymm]
  rfl

end Limits

section Final

variable {Λ : ℝ}

private theorem euclideanNorm_neg_f (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

/-- **Lemma 9.8 for `t₁ < t₂`**, for a half-space solution `U` with gradient `DU`, from the
bounds of Lemma 9.2 (`|u(t)| ≤ C t^{-1/2}`, local `L²` bound of `∇u(t)` on `B_{√t/6}`). -/
theorem kernel_identity_core (hd : 0 < d) (hΛ : 1 ≤ Λ) {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (a : CoefficientField d Λ)
    {U : Vec d × ℝ → ℝ} {DU : Vec d × ℝ → Vec d}
    (hhalf : IsHalfSpaceParabolicSolution a U DU) (hDUm : Measurable DU)
    (hgrad : ∀ τ : ℝ, 0 < τ → HasWeakGradient univ (fun y => U (y, τ)) (fun y => DU (y, τ)))
    (hcont : ∀ τ : ℝ, 0 < τ → Continuous fun y => U (y, τ))
    {Cu : ℝ} (hCu : 0 ≤ Cu) (hUb : ∀ τ : ℝ, 0 < τ → ∀ y, |U (y, τ)| ≤ Cu / Real.sqrt τ)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ τ : ℝ, 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (DU (y', τ))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {t₁ s t₂ : ℝ} (ht₁ : 1 ≤ t₁) (hs : 1 ≤ s) (h12 : t₁ < t₂) (x : Vec d) :
    (∫ y, U (y, t₂) * homogenizedHeatKernel A s (x - y)) -
        ∫ y, U (y, t₁) * homogenizedHeatKernel A (s + t₂ - t₁) (x - y) =
      ∫ τ in t₁..t₂, ∫ y, fluxF a DU A s t₂ x τ y := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs0 : 0 < s := by linarith
  have ht₁0 : 0 < t₁ := by linarith
  have hdet : IsUnit A.det := by
    obtain ⟨Q, lam, -, hlam, hdetA, -⟩ := exists_inverse_eigenframe hsymm hA
    exact isUnit_iff_ne_zero.2 (by linarith [one_le_det_of_frame hlam hdetA])
  obtain ⟨C, hC, hker⟩ := exists_kernel_le_uniform hsymm hA hΛ
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_abs_coordinateDerivative_cutoffR_le (d := d)
  have hT'pos : 0 < s + t₂ - t₁ := by linarith
  have hβ0 : 0 < (2 * Λ)⁻¹ := by positivity
  set W : Vec d → ℝ := fun y => Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * (s + t₂ - t₁)))
    with hW
  have hWi : Integrable W := integrable_gaussian_weight x hβ0 hT'pos
  obtain ⟨Bw, hBw⟩ : ∃ Bw : ℝ, ∀ τ : ℝ, 1 ≤ τ → τ ≤ t₂ →
      Integrable (fun y => euclideanNorm (DU (y, τ)) * W y) ∧
        ∫ y, euclideanNorm (DU (y, τ)) * W y ≤ Bw :=
    ⟨_, fun τ h1 h2 => integrable_norm_mul_gaussian (D := fun y => DU (y, τ))
      (hDUm.comp (measurable_id.prodMk measurable_const)) (by norm_num : (0 : ℝ) < 1 / 6)
      (lintegral_ball_sixth_le hKg hloc h1 h2) x hβ0 hT'pos⟩
  -- facts on `[t₁, t₂]`
  have hσ : ∀ τ ∈ Icc t₁ t₂, 1 ≤ s + t₂ - τ ∧ s + t₂ - τ ≤ s + t₂ - t₁ := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hτ1 : ∀ τ ∈ Icc t₁ t₂, 1 ≤ τ := fun τ hτ => ht₁.trans hτ.1
  have hUτ : ∀ τ ∈ Icc t₁ t₂, ∀ y, |U (y, τ)| ≤ Cu := fun τ hτ y =>
    (hUb τ (by linarith [hτ1 τ hτ]) y).trans
      (div_le_self hCu (Real.one_le_sqrt.2 (hτ1 τ hτ)))
  have hCf : ∀ τ ∈ Icc t₁ t₂, ∀ y,
      |homogenizedHeatKernel A (s + t₂ - τ) (x - y)| ≤ C * W y := fun τ hτ y =>
    (hker _ _ (hσ τ hτ).1 (hσ τ hτ).2 (x - y)).1
  have hCg : ∀ τ ∈ Icc t₁ t₂, ∀ y, euclideanNorm (gradient
      (fun y' => homogenizedHeatKernel A (s + t₂ - τ) (x - y')) y) ≤ C * W y := fun τ hτ y => by
    rw [gradient_kernelSlice, euclideanNorm_neg_f]
    exact (hker _ _ (hσ τ hτ).1 (hσ τ hτ).2 (x - y)).2
  have hfb := fun τ (hτ : τ ∈ Icc t₁ t₂) => fixedTime_bounds a hΛ0 hsymm hA hDUm
    (hcont τ (by linarith [hτ1 τ hτ])) (hUτ τ hτ) (contDiff_kernelSlice A (s + t₂ - τ) x) hWi hC
    (hCf τ hτ) (hCg τ hτ) (hBw τ (hτ1 τ hτ) hτ.2).1 (hBw τ (hτ1 τ hτ) hτ.2).2
  -- the per-time limits
  have hlim := fun τ (hτ : τ ∈ Icc t₁ t₂) => cutoff_limits_at
    (F := fluxF a DU A s t₂ x τ)
    (G₁ := fun i y => U (y, τ) * ∑ j, A i j * coordinateDerivative j
      (fun y' => homogenizedHeatKernel A (s + t₂ - τ) (x - y')) y)
    (G₂ := fun i y => homogenizedHeatKernel A (s + t₂ - τ) (x - y) *
      ((a y).mulVec (DU (y, τ))) i)
    (Inn := fun n : ℕ => testI a U DU A s t₂ x ((n : ℝ) + 1) τ)
    (hfb τ hτ).1.1 (hfb τ hτ).1.2 (fun i => ((hfb τ hτ).2.1 i).1) (fun i => ((hfb τ hτ).2.1 i).2)
    (fun i => ((hfb τ hτ).2.2 i).1) (fun i => ((hfb τ hτ).2.2 i).2) hCχ0 hCχ
    (fun n => testI_eq hd a hΛ0 hsymm hdet (hgrad τ (by linarith [hτ1 τ hτ])) hs0 hτ.2 x _)
  set B : ℝ := 2 * Λ * C * Bw + (Cχ * (d * (Cu * (Λ * C) * ∫ y, W y)) + Cχ * (d * (Λ * C * Bw)))
    with hB
  have hIoc : ∀ τ ∈ Ι t₁ t₂, τ ∈ Icc t₁ t₂ := fun τ hτ => by
    rw [uIoc_of_le h12.le] at hτ
    exact Ioc_subset_Icc_self hτ
  have hBnn : ∀ τ ∈ Icc t₁ t₂, 0 ≤ 2 * Λ * C * Bw := fun τ hτ =>
    (abs_nonneg _).trans ((hlim τ hτ).2.1 0)
  have hEnn : ∀ τ ∈ Icc t₁ t₂, 0 ≤ Cχ * (d * (Cu * (Λ * C) * ∫ y, W y)) +
      Cχ * (d * (Λ * C * Bw)) := fun τ hτ =>
    (abs_nonneg _).trans ((hlim τ hτ).2.2.2 0)
  -- the slices at `t₁, t₂`
  have hLlim : ∀ t ∈ Icc t₁ t₂, Tendsto (fun n : ℕ => testL U A s t₂ x ((n : ℝ) + 1) t) atTop
      (𝓝 (∫ y, U (y, t) * homogenizedHeatKernel A (s + t₂ - t) (x - y))) := by
    intro t ht
    have hFi : Integrable fun y => U (y, t) * homogenizedHeatKernel A (s + t₂ - t) (x - y) := by
      refine (hWi.const_mul (Cu * C)).mono'
        ((hcont t (by linarith [hτ1 t ht])).mul
          (contDiff_kernelSlice A (s + t₂ - t) x).continuous).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (hUτ t ht y) (hCf t ht y) (abs_nonneg _) hCu
    refine (tendsto_integral_cutoffR_mul hFi).congr fun n => ?_
    unfold testL
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [kernelTest_eq A hs0 (by linarith [ht.2]) x y]
    ring
  have hcyl := fun n : ℕ => testL_sub_eq a hΛ0 (A := A) hhalf hCu hUb hs0 ht₁0 h12 x
    (R := (n : ℝ) + 1) (by positivity)
  have key := sub_eq_intervalIntegral_of_tendsto
    (L := fun n t => testL U A s t₂ x ((n : ℝ) + 1) t)
    (Lim := fun t => ∫ y, U (y, t) * homogenizedHeatKernel A (s + t₂ - t) (x - y))
    (hLlim t₁ (left_mem_Icc.2 h12.le)) (hLlim t₂ (right_mem_Icc.2 h12.le))
    (I := fun n τ => testI a U DU A s t₂ x ((n : ℝ) + 1) τ)
    (Mn := fun n τ => ∫ y, cutoffR ((n : ℝ) + 1) y * fluxF a DU A s t₂ x τ y)
    (M := fun τ => ∫ y, fluxF a DU A s t₂ x τ y)
    (fun n => (hcyl n).1) (fun n => (hcyl n).2)
    (fun n => aestronglyMeasurable_testM a hsymm hDUm s t₂ x _ _) (B := B)
    (fun n τ hτ => ((hlim τ (hIoc τ hτ)).2.1 n).trans
      (le_add_of_nonneg_right (hEnn τ (hIoc τ hτ))))
    (fun n τ hτ => ((hlim τ (hIoc τ hτ)).2.2.2 n).trans
      (le_add_of_nonneg_left (hBnn τ (hIoc τ hτ))))
    (fun τ hτ => (hlim τ (hIoc τ hτ)).1) (fun τ hτ => (hlim τ (hIoc τ hτ)).2.2.1)
  rw [show s + t₂ - t₂ = s by ring] at key
  exact key

/-- **Lemma 9.8** (AKM.txt 22367-22375, (9.38); proof 22376-22405): for `1 ≤ t₁ ≤ t₂`, `s ≥ 1`
and every `x`,
`∫ u(t₂, y) P̄(s, x - y) dy = ∫ u(t₁, y) P̄(s + t₂ - t₁, x - y) dy +
  ∫_{t₁}^{t₂} ∫ (Ā - a)∇u(t, y) · ∇_y P̄(s + t₂ - t, x - y) dy dt`.

Printed step proved; inputs open: Proposition E.1 (through the bounds of Lemma 9.2) and the
regularity of the solution (9.2) of (9.1) (`semigroupSolution_regular_statement`). The printed
proof tests (9.1) against `P̄(s + t₂ - t, x - ·)`; here the test is cut off by `χ_R`, the
identity is proved on the cylinder `B_{R+2} × [t₁, t₂]` and `R → ∞` by dominated convergence,
with the Gaussian decay of `P̄, ∇P̄` and the bounds of Lemma 9.2.

Filled gap: the cut-off test `χ_R P̄` on `B_{R+2} × [t₁, t₂]` (the equation of b16 is local),
the weak form integrated in `t` in place of the printed derivative of `f`, and `R → ∞` by
dominated convergence. -/
theorem lemma_9_8_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (hreg : ∀ (d : ℕ) (Λ : ℝ), semigroupSolution_regular_statement d Λ) :
    lemma_9_8_statement := by
  intro d hd Λ hΛ P g G DxG DyG Du hD hSG a t₁ s t₂ ht₁ hs h12 x
  have hd0 : 0 < d := by omega
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
    homogenizedMatrix_transpose hD.law hΛ0
  have hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0 ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0 ξ).2⟩
  rcases h12.lt_or_eq with h12 | rfl
  swap
  · simp
  obtain ⟨Du₀, hSG₀, hhalf, hcont⟩ := hreg d Λ P g G DxG DyG hD
  obtain ⟨Cu, hCu, hub⟩ := exists_abs_semigroupSolution_le (hE1 d Λ) hΛ
  obtain ⟨Kg, hKg, hloc⟩ := exists_lintegral_ball_solutionGradient_le (hE1 d Λ) hΛ hd0
  have h := kernel_identity_core hd0 hΛ hsymm hA a (hhalf a) (hSG₀.1 a).1
    (fun τ hτ => (hSG₀.1 a).2 τ hτ) (fun τ hτ => hcont a τ hτ) hCu.le
    (fun τ hτ y => hub P g G DxG DyG hD a τ hτ y) hKg.le
    (fun τ hτ y => hloc P g G DxG DyG Du₀ hD hSG₀ hhalf a τ hτ y) ht₁ hs h12 x
  have hflux : ∫ τ in t₁..t₂, ∫ y, fluxF a (fun z => Du₀ a z.2 z.1) (homogenizedMatrix P)
        s t₂ x τ y =
      ∫ t in t₁..t₂, ∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
        (gradient (fun y' => homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t) (x - y'))
          y) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le h12.le] at hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have hae := HasWeakGradient.ae_eq isOpen_univ ((hSG₀.1 a).2 τ hτ0) ((hSG.1 a).2 τ hτ0)
    refine integral_congr_ae (hae.mono fun y hy => ?_)
    simp only [fluxF]
    rw [hy (mem_univ y)]
  simp only at h
  rw [← hflux]
  linarith

end Final

end QSH
