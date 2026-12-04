import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTestedTerminalRepresentation
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoff
import EllipticRegularity.Parabolic.NashLower.Restrict

/-! # Tested terminal traces in the unit cylinder -/

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace QSH

/-- For tests in the inner ball, the unit commutator represents the trace at any inner time. -/
theorem integral_tested_unit_caloric_terminal_representation {d : ℕ}
    (w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w)
    {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (hψs : tsupport ψ ⊆ ball 0 (1 / 2)) :
    (∫ y in ball (0 : Vec d) 1, w.toFun (y, τ) * ψ y) =
    ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) τ, w.toFun z *
      (caloricOp (1 : PDE.Mat d) caloricUnitCutoff z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad caloricUnitCutoff z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
  have ht : (-1 : ℝ) < τ := by linarith [hτ.1]
  have hsub : Ioc (-1 : ℝ) τ ⊆ Ioc (-1 : ℝ) 0 :=
    fun _ hs => ⟨hs.1, hs.2.trans hτ.2⟩
  let wτ := PDE.Parabolic.NashLower.restrictParH1 (V := ball (0 : Vec d) 1)
    subset_rfl hsub w
  have hwτ : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) τ) wτ :=
    PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict subset_rfl hsub hw
  have hχ₀ : IsSmoothCompact (caloricUnitSpatialCutoff : Vec d → ℝ) :=
    ⟨contDiff_caloricUnitSpatialCutoff, hasCompactSupport_caloricUnitSpatialCutoff⟩
  have hχU : tsupport (caloricUnitSpatialCutoff : Vec d → ℝ) ⊆ ball 0 1 :=
    tsupport_caloricUnitSpatialCutoff_subset.trans (ball_subset_ball_of_le (by norm_num))
  have hχb (y : Vec d) : |caloricUnitSpatialCutoff y| ≤ 1 := by
    obtain ⟨hn, hu⟩ := caloricUnitSpatialCutoff_nonneg_le_one y
    rwa [abs_of_nonneg hn]
  have hχt := caloricUnitCutoff_eq_spatial_of_terminal (d := d) hτ
  have htrace := (integral_tested_constant_caloric_terminal_representation ht wτ hwτ
    caloricUnitCutoff contDiff_caloricUnitCutoff hasCompactSupport_caloricUnitCutoff
    tsupport_caloricUnitCutoff_subset hχ₀ hχU hχb hψ hχt).2
  calc
    _ = ∫ y in ball (0 : Vec d) 1,
        w.toFun (y, τ) * caloricUnitSpatialCutoff y * ψ y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ tsupport ψ
      · have hy' : y ∈ ball (0 : Vec d) (5 / 8) :=
          ball_subset_ball_of_le (by norm_num) (hψs hy)
        rw [caloricUnitSpatialCutoff_eq_one hy', mul_one]
      · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    _ = _ := htrace

end QSH
