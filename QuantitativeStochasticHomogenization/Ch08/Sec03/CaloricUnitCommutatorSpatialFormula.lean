import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineHeatKernelDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelSmooth
import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional

/-!
# Spatial parameter derivatives of the commutator kernel

The spatial derivative is expressed using ordered derivatives of the
zero-extended heat kernel, including at the heat kernel pole.
-/

open Set
open scoped BigOperators

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-- The ordered-kernel expression for the negative spatial parameter derivative. -/
def caloricUnitCommutatorSpatialKernel (i : Fin d) (p z : Vec d × ℝ) : ℝ :=
  (caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2) *
      heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1) +
    ((caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1) *
      heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1) +
      (2 * caloricUnitTimeCutoff z.2) *
        ∑ k : Fin d, PDE.euclideanCoordDeriv k caloricUnitSpatialCutoff z.1 *
          heatKernelDerivZeroExtension [i, k] (p.2 - z.2, z.1 - p.1))

/-- The ordered-kernel formula holds throughout the cutoff neighborhood. -/
theorem fderiv_caloricUnitCommutatorKernel_space (i : Fin d) (p z : Vec d × ℝ)
    (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p (PDE.basisVec i, 0) =
      -caloricUnitCommutatorSpatialKernel i p z := by
  classical
  by_cases hdom : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d
  · have hk (l : List (Fin d)) :=
      (hasFDerivAt_heatKernelDerivZeroExtension_affine l p z hdom).differentiableAt
    have hs : DifferentiableAt ℝ (fun q : Vec d × ℝ =>
        ∑ k : Fin d, PDE.euclideanCoordDeriv k caloricUnitSpatialCutoff z.1 *
          heatKernelDerivZeroExtension [k] (q.2 - z.2, z.1 - q.1)) p :=
      DifferentiableAt.fun_sum fun k _ => (hk [k]).const_mul _
    change fderiv ℝ
      ((fun q : Vec d × ℝ =>
        (caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2) *
          heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1)) +
      ((fun q : Vec d × ℝ =>
        (caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1) *
          heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1)) +
      (fun q : Vec d × ℝ => (2 * caloricUnitTimeCutoff z.2) *
        ∑ k : Fin d, PDE.euclideanCoordDeriv k caloricUnitSpatialCutoff z.1 *
          heatKernelDerivZeroExtension [k] (q.2 - z.2, z.1 - q.1)))) p _ = _
    rw [fderiv_add ((hk []).const_mul _) (((hk []).const_mul _).add (hs.const_mul _)),
      fderiv_add ((hk []).const_mul _) (hs.const_mul _),
      fderiv_const_mul (hk []), fderiv_const_mul (hk []), fderiv_const_mul hs,
      fderiv_fun_sum (fun k _ => (hk [k]).const_mul _)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      sum_apply, fderiv_const_mul (hk _),
      fderiv_heatKernelDerivZeroExtension_affine_space _ p z hdom i,
      caloricUnitCommutatorSpatialKernel]
    simp only [mul_neg, neg_add]
    rw [Finset.sum_neg_distrib, mul_neg]
  · have ht : p.2 - z.2 = 0 := by
      have h : ¬ (0 < p.2 - z.2 ∨ p.2 - z.2 < 0 ∨
          0 < euclideanNorm (z.1 - p.1)) := hdom
      rcases lt_trichotomy (p.2 - z.2) 0 with hn | he | hp'
      · exact False.elim (h (Or.inr (Or.inl hn)))
      · exact he
      · exact False.elim (h (Or.inl hp'))
    have hx : z.1 - p.1 = 0 := by
      by_contra hn
      exact hdom (Or.inr (Or.inr (euclideanNorm_pos_of_ne_zero hn)))
    have hzp : z = p := Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp ht).symm
    subst z
    have hy : p.1 ∈ ball 0 (5 / 8) := by
      have h : euclideanNorm p.1 < 9 / 16 := by
        simpa only [ball, sub_zero, mem_ofPred_eq] using hp.1
      change euclideanNorm (p.1 - 0) < 5 / 8
      rw [sub_zero]
      linarith
    have hd : deriv caloricUnitTimeCutoff p.2 = 0 := by
      by_contra hn
      have hg := caloricUnitCutoffNeighborhood_time_derivative_gap hp (le_refl p.2) hn
      linarith
    have hfirst (k : Fin d) : PDE.euclideanCoordDeriv k caloricUnitSpatialCutoff p.1 = 0 := by
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_caloricUnitSpatialCutoff_eq_zero k hy
    have hsecond (k : Fin d) : PDE.euclideanCoordDeriv k
        (PDE.euclideanCoordDeriv k caloricUnitSpatialCutoff) p.1 = 0 := by
      have heq : PDE.euclideanCoordDeriv k caloricUnitSpatialCutoff =
          coordinateDerivative k caloricUnitSpatialCutoff := by
        funext x
        simp only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector]
      rw [heq]
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero k k hy
    have hlap : PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff p.1 = 0 := by
      unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
      exact Finset.sum_eq_zero fun k _ => hsecond k
    simp only [caloricUnitCommutatorKernel, caloricUnitCommutatorTimeKernel,
      caloricUnitCommutatorSpaceKernel, caloricUnitCommutatorSpatialKernel, hlap, hd, hfirst,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, fderiv_const_apply,
      zero_apply, neg_zero]

end QSH
