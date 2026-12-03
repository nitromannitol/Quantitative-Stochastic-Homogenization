import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitTestedTerminalRepresentation
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorFubini
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelTest

/-!
# Tested traces of the unit caloric commutator

The fixed-cylinder commutator integral represents the weak caloric trace
against compact tests supported in the inner ball.
-/

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace QSH

/-- The unit commutator integral has the same tested trace as the caloric function. -/
theorem integral_caloricUnitCommutatorIntegral_eq_trace {d : ℕ}
    (w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w)
    {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ)
    (hψs : tsupport ψ ⊆ ball 0 (1 / 2)) :
    Integrable (fun x : Vec d => ψ x * caloricUnitCommutatorIntegral w.toFun (x, τ)) ∧
      (∫ x in ball (0 : Vec d) 1, w.toFun (x, τ) * ψ x) =
        ∫ x in ball (0 : Vec d) 1, ψ x * caloricUnitCommutatorIntegral w.toFun (x, τ) := by
  have hw₁ : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsub : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 :=
      fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsub] at h
  obtain ⟨C, hC, hK⟩ := exists_abs_caloricUnitCommutatorKernel_le d
  have hF := integral_caloricUnitCommutatorIntegral_test_swap hC hK hw₁ hτ hψ hψs
  refine ⟨hF.1, ?_⟩
  have hsub : ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ ⊆
      ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hτ.2⟩
  have hzero (z : Vec d × ℝ) (hz : τ ≤ z.2) (x : Vec d) :
      caloricUnitCommutatorKernel (x, τ) z = 0 := by
    rw [caloricUnitCommutatorKernel_eq]
    have hkzero (l : List (Fin d)) :
        heatKernelDerivZeroExtension l (τ - z.2, z.1 - x) = 0 :=
      heatKernelDerivZeroExtension_of_nonpos l _ (sub_nonpos.mpr hz)
    simp only [hkzero, mul_zero, Finset.sum_const_zero, add_zero]
  have hrestrict :
      (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, w.toFun z *
        ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z) =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ, w.toFun z *
        ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((measurableSet_ball_zero (d := d) 1).prod measurableSet_Ioc) hsub
    intro z hz
    have htime : τ ≤ z.2 := le_of_not_gt fun h => hz.2 ⟨hz.1.1, hz.1.2.1, h.le⟩
    simp only [hzero z htime, mul_zero, integral_zero]
  have htest :
      (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ, w.toFun z *
        ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z) =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ, w.toFun z *
        (caloricOp (1 : PDE.Mat d) caloricUnitCutoff z * heatConv (τ - z.2) ψ z.1 +
          2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
            heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
    apply integral_congr_ae
    filter_upwards [ae_lt_terminal_of_cylinder (d := d) 1 (-1) τ] with z hz
    rw [integral_caloricUnitCommutatorKernel_test z τ hz hψ]
  have hsupport :
      (∫ x in ball (0 : Vec d) 1, ψ x * caloricUnitCommutatorIntegral w.toFun (x, τ)) =
        ∫ x, ψ x * caloricUnitCommutatorIntegral w.toFun (x, τ) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxψ : x ∉ tsupport ψ := by
      intro hxψ
      apply hx
      exact ball_subset_ball_of_le (by norm_num) (hψs hxψ)
    simp only [image_eq_zero_of_notMem_tsupport hxψ, zero_mul]
  calc
    _ = ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ, w.toFun z *
        (caloricOp (1 : PDE.Mat d) caloricUnitCutoff z * heatConv (τ - z.2) ψ z.1 +
          2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
            heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) :=
      integral_tested_unit_caloric_terminal_representation w hw hτ hψ hψs
    _ = ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ, w.toFun z *
        ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z := htest.symm
    _ = ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, w.toFun z *
        ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z := hrestrict.symm
    _ = ∫ x, ψ x * caloricUnitCommutatorIntegral w.toFun (x, τ) := hF.2.2.symm
    _ = _ := hsupport.symm

end QSH
