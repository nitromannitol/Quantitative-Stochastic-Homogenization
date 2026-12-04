import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoffCommutator
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelZeroExtensionMeasurable

/-!
# The unit caloric commutator kernel

The time and spatial cutoff contributions are kept separate in the kernel for
unit-cylinder caloric estimates.
-/

open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The contribution of the time derivative of the unit cutoff. -/
def caloricUnitCommutatorTimeKernel (p z : Vec d × ℝ) : ℝ :=
  caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2 *
    heatKernelDerivZeroExtension [] (p.2 - z.2, z.1 - p.1)

/-- The contributions of the spatial derivatives of the unit cutoff. -/
def caloricUnitCommutatorSpaceKernel (p z : Vec d × ℝ) : ℝ :=
  caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1 *
      heatKernelDerivZeroExtension [] (p.2 - z.2, z.1 - p.1) +
    2 * caloricUnitTimeCutoff z.2 *
      ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 *
        heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1)

/-- The scalar commutator kernel, with parameter `p` and integration variable `z`. -/
def caloricUnitCommutatorKernel (p z : Vec d × ℝ) : ℝ :=
  caloricUnitCommutatorTimeKernel p z + caloricUnitCommutatorSpaceKernel p z

/-- The kernel agrees with the commutator coefficients of the product cutoff. -/
theorem caloricUnitCommutatorKernel_eq (p z : Vec d × ℝ) :
    caloricUnitCommutatorKernel p z =
      caloricOp (1 : PDE.Mat d) caloricUnitCutoff z *
          heatKernelDerivZeroExtension [] (p.2 - z.2, z.1 - p.1) +
        2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
          heatKernelDerivZeroExtension [i] (p.2 - z.2, z.1 - p.1) := by
  rw [caloricOp_caloricUnitCutoff, parSpaceGrad_caloricUnitCutoff]
  simp only [caloricUnitCommutatorKernel, caloricUnitCommutatorTimeKernel,
    caloricUnitCommutatorSpaceKernel, Pi.smul_apply, smul_eq_mul,
    PDE.classicalGradient, PDE.euclideanCoordDeriv, mul_assoc, ← Finset.mul_sum]
  ring

/-- The time-derivative contribution is jointly measurable. -/
theorem measurable_caloricUnitCommutatorTimeKernel :
    Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) =>
      caloricUnitCommutatorTimeKernel q.1 q.2) := by
  have hy : Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hs : Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) => q.2.2) :=
    measurable_snd.comp measurable_snd
  exact ((contDiff_caloricUnitSpatialCutoff.continuous.measurable.comp hy).mul
    ((contDiff_caloricUnitTimeCutoff.continuous_deriv (by simp)).measurable.comp hs)).mul
      (measurable_heatKernelDerivZeroExtension_sub [])

/-- The spatial-derivative contributions are jointly measurable. -/
theorem measurable_caloricUnitCommutatorSpaceKernel :
    Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) =>
      caloricUnitCommutatorSpaceKernel q.1 q.2) := by
  have hy : Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hs : Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hb := contDiff_caloricUnitTimeCutoff.continuous.measurable.comp hs
  have hlap : Continuous (PDE.euclideanCoordLaplacian
      (caloricUnitSpatialCutoff : Vec d → ℝ)) := by
    unfold PDE.euclideanCoordLaplacian
    refine continuous_finsetSum _ fun i _ => ?_
    exact (PDE.contDiff_euclideanCoordDeriv
      (PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i) i).continuous
  have hsum : Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) =>
      ∑ i : Fin d, PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff q.2.1 *
        heatKernelDerivZeroExtension [i] (q.1.2 - q.2.2, q.2.1 - q.1.1)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hderiv := (PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i).continuous
    exact (hderiv.measurable.comp hy).mul (measurable_heatKernelDerivZeroExtension_sub [i])
  exact ((hb.mul (hlap.measurable.comp hy)).mul
    (measurable_heatKernelDerivZeroExtension_sub [])).add
      ((measurable_const.mul hb).mul hsum)

/-- The unit commutator kernel is jointly measurable in its two arguments. -/
theorem measurable_caloricUnitCommutatorKernel :
    Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) =>
      caloricUnitCommutatorKernel q.1 q.2) :=
  measurable_caloricUnitCommutatorTimeKernel.add measurable_caloricUnitCommutatorSpaceKernel

end QSH
