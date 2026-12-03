import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineHeatKernelDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelSmooth
import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Measurability of the unit commutator derivative

The parameter derivative of the unit commutator kernel is measurable in the
integration variable, including at the heat kernel pole.
-/

open Set Filter
open scoped BigOperators Topology

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

private def affineKernelDerivative (l : List (Fin d)) (p z : Vec d × ℝ) :
    (Vec d × ℝ) →L[ℝ] ℝ :=
  (heatKernelDerivZeroExtensionFDeriv l (p.2 - z.2, z.1 - p.1)).comp
    caloricAffineHeatKernelMap

private def commutatorDerivative (p z : Vec d × ℝ) : (Vec d × ℝ) →L[ℝ] ℝ :=
  (caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2) •
      affineKernelDerivative [] p z +
    ((caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1) •
      affineKernelDerivative [] p z +
      (2 * caloricUnitTimeCutoff z.2) •
        ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 •
          affineKernelDerivative [i] p z)

private theorem measurable_affineKernelDerivative (l : List (Fin d)) (p : Vec d × ℝ) :
    Measurable (affineKernelDerivative l p) := by
  have hk (k : List (Fin d)) : Measurable (fun z : Vec d × ℝ =>
      heatKernelDerivZeroExtension k (p.2 - z.2, z.1 - p.1)) :=
    (measurable_heatKernelDerivZeroExtension_sub k).comp
      (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun z : Vec d × ℝ =>
      heatKernelDerivZeroExtensionFDeriv l (p.2 - z.2, z.1 - p.1)) := by
    unfold heatKernelDerivZeroExtensionFDeriv
    exact ((Finset.measurable_sum _ fun i _ => hk (l ++ [i, i])).smul_const _).add
      (Finset.measurable_sum _ fun i _ => (hk (i :: l)).smul_const _)
  exact ((ContinuousLinearMap.compL ℝ (Vec d × ℝ) (ℝ × Vec d) ℝ).flip
    caloricAffineHeatKernelMap).measurable.comp hm

private theorem measurable_commutatorDerivative (p : Vec d × ℝ) :
    Measurable (commutatorDerivative p) := by
  have htime : Measurable (fun z : Vec d × ℝ => caloricUnitTimeCutoff z.2) :=
    contDiff_caloricUnitTimeCutoff.continuous.measurable.comp measurable_snd
  have htd : Measurable (fun z : Vec d × ℝ => deriv caloricUnitTimeCutoff z.2) :=
    (contDiff_caloricUnitTimeCutoff.continuous_deriv (by simp)).measurable.comp measurable_snd
  have hsp : Measurable (fun z : Vec d × ℝ => caloricUnitSpatialCutoff z.1) :=
    contDiff_caloricUnitSpatialCutoff.continuous.measurable.comp measurable_fst
  have hfirst (i : Fin d) : Measurable (fun z : Vec d × ℝ =>
      PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1) :=
    ((PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i).continuous).measurable.comp
      measurable_fst
  have hlap : Measurable (fun z : Vec d × ℝ =>
      PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1) := by
    have hc : Continuous (PDE.euclideanCoordLaplacian
        (caloricUnitSpatialCutoff : Vec d → ℝ)) := by
      unfold PDE.euclideanCoordLaplacian
      refine continuous_finsetSum _ fun i _ => ?_
      exact (PDE.contDiff_euclideanCoordDeriv
        (PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i) i).continuous
    exact hc.measurable.comp measurable_fst
  unfold commutatorDerivative
  exact ((hsp.mul htd).smul (measurable_affineKernelDerivative [] p)).add
    (((htime.mul hlap).smul (measurable_affineKernelDerivative [] p)).add
      ((measurable_const.mul htime).smul
        (Finset.measurable_sum _ fun i _ =>
          (hfirst i).smul (measurable_affineKernelDerivative [i] p))))

private theorem fderiv_caloricUnitCommutatorKernel_eq (p : Vec d × ℝ)
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (z : Vec d × ℝ) :
    fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p = commutatorDerivative p z := by
  classical
  by_cases hdom : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d
  · have hk (l : List (Fin d)) :=
      hasFDerivAt_heatKernelDerivZeroExtension_affine l p z hdom
    have hs : HasFDerivAt (fun q : Vec d × ℝ =>
        ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
          heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1))
        (∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 •
          affineKernelDerivative [i] p z) p := by
      exact HasFDerivAt.fun_sum fun i _ => (hk [i]).const_mul _
    have h := (((hk []).const_mul
      (caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2)).add
      (((hk []).const_mul
        (caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1)).add
        (hs.const_mul (2 * caloricUnitTimeCutoff z.2)))).fderiv
    have hf : (fun q => caloricUnitCommutatorKernel q z) =
        (fun q : Vec d × ℝ =>
          (caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2) *
            heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1)) +
        ((fun q : Vec d × ℝ =>
          (caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1) *
            heatKernelDerivZeroExtension [] (q.2 - z.2, z.1 - q.1)) +
        (fun q : Vec d × ℝ => (2 * caloricUnitTimeCutoff z.2) *
          ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
            heatKernelDerivZeroExtension [i] (q.2 - z.2, z.1 - q.1))) := by
      funext q
      rfl
    rw [hf]
    simpa only [commutatorDerivative, affineKernelDerivative] using h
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
    have hfirst (i : Fin d) : PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff p.1 = 0 := by
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i hy
    have hsecond (i : Fin d) : PDE.euclideanCoordDeriv i
        (PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff) p.1 = 0 := by
      have heq : PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff =
          coordinateDerivative i caloricUnitSpatialCutoff := by
        funext x
        simp only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector]
      rw [heq]
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i i hy
    have hlap : PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff p.1 = 0 := by
      unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
      exact Finset.sum_eq_zero fun i _ => hsecond i
    simp only [caloricUnitCommutatorKernel, caloricUnitCommutatorTimeKernel,
      caloricUnitCommutatorSpaceKernel, commutatorDerivative, hlap, hd, hfirst,
      mul_zero, zero_mul, zero_smul,
      smul_zero, Finset.sum_const_zero, add_zero, fderiv_const_apply]

/-- At each interior parameter the actual Fréchet derivative is measurable in the
integration variable. -/
theorem measurable_fderiv_caloricUnitCommutatorKernel (p : Vec d × ℝ)
    (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    Measurable (fun z => fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p) := by
  have heq : (fun z => fderiv ℝ (fun q => caloricUnitCommutatorKernel q z) p) =
      commutatorDerivative p := by
    funext z
    exact fderiv_caloricUnitCommutatorKernel_eq p hp z
  rw [heq]
  exact measurable_commutatorDerivative p

end QSH
