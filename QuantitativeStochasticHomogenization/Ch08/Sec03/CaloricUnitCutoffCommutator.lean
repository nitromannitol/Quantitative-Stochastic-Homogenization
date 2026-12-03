import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoff
import QuantitativeStochasticHomogenization.Ch08.Sec03.ConstantCaloricCutoff
import EllipticRegularity.Parabolic.WeakSlice.Product

/-!
# Derivatives of the unit caloric cutoff

The time derivative, spatial gradient, and identity-coefficient caloric operator
of the product of the spatial and temporal unit cutoffs.
-/

open scoped BigOperators

noncomputable section

namespace QSH

open PDE.Parabolic.WeakSlice

variable {d : ℕ}

theorem parTimeDeriv_caloricUnitCutoff (z : Vec d × ℝ) :
    PDE.parTimeDeriv caloricUnitCutoff z =
      caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2 := by
  have hfun : (caloricUnitCutoff : Vec d × ℝ → ℝ) =
      fun w => caloricUnitTimeCutoff w.2 * caloricUnitSpatialCutoff w.1 := by
    funext w
    exact mul_comm _ _
  rw [hfun, parTimeDeriv_prod (contDiff_caloricUnitTimeCutoff.of_le (by simp))
    (contDiff_caloricUnitSpatialCutoff.of_le (by simp))]
  exact mul_comm _ _

theorem parSpaceGrad_caloricUnitCutoff (z : Vec d × ℝ) :
    PDE.parSpaceGrad caloricUnitCutoff z =
      caloricUnitTimeCutoff z.2 • PDE.classicalGradient caloricUnitSpatialCutoff z.1 := by
  have hfun : (caloricUnitCutoff : Vec d × ℝ → ℝ) =
      fun w => caloricUnitTimeCutoff w.2 * caloricUnitSpatialCutoff w.1 := by
    funext w
    exact mul_comm _ _
  rw [hfun]
  exact parSpaceGrad_prod (contDiff_caloricUnitTimeCutoff.of_le (by simp))
    (contDiff_caloricUnitSpatialCutoff.of_le (by simp)) z

theorem parSpaceGrad_parSpaceGrad_caloricUnitCutoff (z : Vec d × ℝ) (i j : Fin d) :
    PDE.parSpaceGrad (fun w => PDE.parSpaceGrad caloricUnitCutoff w i) z j =
      caloricUnitTimeCutoff z.2 *
        PDE.euclideanCoordSecondDeriv i j caloricUnitSpatialCutoff z.1 := by
  have hfun : (fun w : Vec d × ℝ => PDE.parSpaceGrad caloricUnitCutoff w i) =
      fun w => caloricUnitTimeCutoff w.2 *
        PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff w.1 := by
    funext w
    rw [parSpaceGrad_caloricUnitCutoff]
    rfl
  rw [hfun]
  have h := parSpaceGrad_prod (contDiff_caloricUnitTimeCutoff.of_le (by simp))
    ((PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i).of_le (by simp)) z
  simpa only [Pi.smul_apply, smul_eq_mul, PDE.spaceGradC1, PDE.euclideanCoordSecondDeriv]
    using congrFun h j

theorem caloricOp_caloricUnitCutoff (z : Vec d × ℝ) :
    caloricOp (1 : PDE.Mat d) caloricUnitCutoff z =
      caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2 +
        caloricUnitTimeCutoff z.2 *
          PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1 := by
  rw [caloricOp, parTimeDeriv_caloricUnitCutoff]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, parSpaceGrad_parSpaceGrad_caloricUnitCutoff,
    ← Finset.mul_sum, PDE.euclideanCoordLaplacian]

end QSH
