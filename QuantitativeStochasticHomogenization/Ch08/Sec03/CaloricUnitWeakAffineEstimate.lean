import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorAffineEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorCylinderIdentification

/-!
# Affine estimate for weak unit caloric solutions

The commutator representation transfers the terminal spatial tangent estimate almost everywhere.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open TwoScale

/-- A weak identity-coefficient caloric function has one affine approximation on all inner scales. -/
theorem exists_affine_ae_caloric_unit_estimate (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)),
      PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
        (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w →
      ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ), ∀ (s : ℝ), 0 < s → s ≤ 1 / 2 →
        ∀ᵐ p ∂(volume.restrict (ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0)),
          |w.toFun p - (c + L p.1)| ≤
            C * (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w.toFun z|) * s ^ 2 := by
  obtain ⟨C, hC, hest⟩ := exists_abs_caloricUnitCommutatorIntegral_sub_affine_le d
  refine ⟨C, hC, ?_⟩
  intro w hw
  have hi : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsubI : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 :=
      fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsubI] at h
  refine ⟨caloricUnitCommutatorIntegral w.toFun (0, 0),
    (fderiv ℝ (caloricUnitCommutatorIntegral w.toFun) (0, 0)).comp
      (ContinuousLinearMap.inl ℝ (Vec d) ℝ), ?_⟩
  intro s hs hs₁
  have hsq : s ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
  have hsub : ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0 ⊆
      ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0 := by
    intro p hp
    exact ⟨ball_subset_ball_of_le hs₁ hp.1, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have heq := (ae_eq_caloricUnitCommutatorIntegral_cylinder w hw).filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [heq, ae_restrict_mem ((measurableSet_ball_zero (d := d) s).prod
    measurableSet_Ioc)] with p hp he
  rw [hp]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
    hest w.toFun hi s hs hs₁ p.1 p.2 he.1 he.2

end QSH
