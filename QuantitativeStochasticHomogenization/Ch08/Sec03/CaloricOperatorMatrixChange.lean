import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernel
import PDEFoundation.Analysis.Newtonian.Matrix.ChangeCalculus

/-!
# Linear changes of coordinates for the caloric operator

A constant spatial linear map transforms the identity-coefficient operator into the
operator with coefficient matrix `S * Sᵀ`.
-/

open scoped BigOperators Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem spaceGrad_slice {f : Vec d × ℝ → ℝ} {y : Vec d} {s : ℝ}
    (hf : DifferentiableAt ℝ f (y, s)) (i : Fin d) :
    PDE.parSpaceGrad f (y, s) i = PDE.euclideanCoordDeriv i (fun v => f (v, s)) y := by
  have hpair : HasFDerivAt (fun v : Vec d => ((v, s) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  change PDE.parSpaceGrad f (y, s) i =
    fderiv ℝ (f ∘ fun v : Vec d => (v, s)) y (PDE.basisVec i)
  rw [(hf.hasFDerivAt.comp y hpair).fderiv]
  simp [PDE.parSpaceGrad]

private theorem timeDeriv_slice {f : Vec d × ℝ → ℝ} {y : Vec d} {s : ℝ}
    (hf : DifferentiableAt ℝ f (y, s)) :
    PDE.parTimeDeriv f (y, s) = deriv (fun t => f (y, t)) s := by
  have hpair : HasDerivAt (fun t : ℝ => ((y, t) : Vec d × ℝ)) (0, 1) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have h := (hf.hasFDerivAt.comp s hpair).hasDerivAt
  simpa [PDE.parTimeDeriv, Function.comp_def] using h.deriv.symm

private theorem secondGrad_slice {f : Vec d × ℝ → ℝ} {s : ℝ}
    (hf : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) f (x, s)) (x : Vec d) (i j : Fin d) :
    PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) (x, s) j =
      PDE.euclideanCoordDeriv j (PDE.euclideanCoordDeriv i (fun v => f (v, s))) x := by
  have hg : DifferentiableAt ℝ (fun w => PDE.parSpaceGrad f w i) (x, s) :=
    (((hf x).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [spaceGrad_slice hg]
  congr 1
  funext v
  exact spaceGrad_slice ((hf v).differentiableAt (by simp)) i

/-- A spatial linear change transforms the identity-coefficient caloric operator. -/
theorem caloricOp_comp_matVecMul (S : PDE.Mat d) (f : Vec d × ℝ → ℝ)
    (y : Vec d) (s : ℝ) (hf : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) f (x, s)) :
    caloricOp (1 : PDE.Mat d) (fun z => f (PDE.matVecMul S z.1, z.2)) (y, s) =
      caloricOp (S * Sᵀ) f (PDE.matVecMul S y, s) := by
  let g : Vec d × ℝ → ℝ := fun z => f (PDE.matVecMul S z.1, z.2)
  let u : Vec d → ℝ := fun x => f (x, s)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (hf x).comp x (by fun_prop)
  have hg : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) g (x, s) := by
    intro x
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ =>
        (PDE.matVecMul S z.1, z.2)) :=
      ((PDE.MatChange.contDiff_matVecMul S).comp contDiff_fst).prodMk contDiff_snd
    exact (hf (PDE.matVecMul S x)).comp (x, s) hm.contDiffAt
  have ht : PDE.parTimeDeriv g (y, s) = PDE.parTimeDeriv f (PDE.matVecMul S y, s) := by
    rw [timeDeriv_slice ((hg y).differentiableAt (by simp)),
      timeDeriv_slice ((hf _).differentiableAt (by simp))]
  have hG : ContDiff ℝ (⊤ : ℕ∞) (PDE.classicalGradient u) :=
    contDiff_pi.2 fun i => PDE.contDiff_euclideanCoordDeriv hu i
  have hlap := PDE.MatChange.euclideanCoordLaplacian_comp_matVecMul S hu y
  rw [PDE.MatChange.classicalDivergence_matVecMul hG] at hlap
  have hspace : (∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
      PDE.parSpaceGrad (fun w => PDE.parSpaceGrad g w i) (y, s) j) =
      ∑ i : Fin d, ∑ j : Fin d, (S * Sᵀ) i j *
        PDE.parSpaceGrad (fun w => PDE.parSpaceGrad f w i) (PDE.matVecMul S y, s) j := by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    simp_rw [secondGrad_slice hg, secondGrad_slice hf]
    change PDE.euclideanCoordLaplacian (fun z => u (PDE.matVecMul S z)) y = _
    rw [hlap, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(Matrix.isSymm_mul_transpose_self S).apply i j]
    rfl
  exact congrArg₂ (· + ·) ht hspace

/-- The inverse-coordinate backward Gaussian solves the transformed adjoint equation. -/
theorem caloricOp_backwardHeatKernel_comp_inv (S : PDE.Mat d) (hdet : S.det ≠ 0)
    (x y : Vec d) (τ s : ℝ) (hs : s < τ) :
    caloricOp (S * Sᵀ)
      (fun z => backwardHeatKernel x τ (PDE.matVecMul S⁻¹ z.1, z.2)) (y, s) = 0 := by
  let f : Vec d × ℝ → ℝ :=
    fun z => backwardHeatKernel x τ (PDE.matVecMul S⁻¹ z.1, z.2)
  have hf : ∀ v, ContDiffAt ℝ (⊤ : ℕ∞) f (v, s) := by
    intro v
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ =>
        (PDE.matVecMul S⁻¹ z.1, z.2)) :=
      ((PDE.MatChange.contDiff_matVecMul S⁻¹).comp contDiff_fst).prodMk contDiff_snd
    exact (contDiffAt_backwardHeatKernel x τ (PDE.matVecMul S⁻¹ v, s) hs).comp
      (v, s) hm.contDiffAt
  have h := caloricOp_comp_matVecMul S f (PDE.matVecMul S⁻¹ y) s hf
  have hleft : (fun z : Vec d × ℝ => f (PDE.matVecMul S z.1, z.2)) =
      backwardHeatKernel x τ := by
    funext z
    simp only [f, PDE.MatChange.matVecMul_matVecMul, PDE.MatChange.inv_mul_self hdet,
      PDE.MatChange.matVecMul_one, Prod.mk.eta]
  rw [hleft, caloricOp_backwardHeatKernel x (PDE.matVecMul S⁻¹ y) τ s hs] at h
  simpa only [PDE.MatChange.matVecMul_matVecMul, PDE.MatChange.mul_inv_self hdet,
    PDE.MatChange.matVecMul_one] using h.symm

end QSH
