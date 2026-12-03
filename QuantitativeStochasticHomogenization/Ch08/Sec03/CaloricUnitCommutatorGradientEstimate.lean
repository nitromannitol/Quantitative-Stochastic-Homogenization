import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSecondIntegralDerivative
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial gradient estimate for the unit caloric commutator integral

Coordinate derivatives vary at most linearly along a radial segment at terminal time.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

open TwoScale

/-- Each coordinate derivative has a dimension-controlled radial variation. -/
theorem exists_abs_fderiv_caloricUnitCommutatorIntegral_space_sub_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ),
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ (s : ℝ), 0 < s → s ≤ 1 / 2 → ∀ (x : Vec d), x ∈ ball 0 s →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i : Fin d,
        |fderiv ℝ (caloricUnitCommutatorIntegral w) (θ • x, 0) (PDE.basisVec i, 0) -
          fderiv ℝ (caloricUnitCommutatorIntegral w) (0, 0) (PDE.basisVec i, 0)| ≤
        C * (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z|) * s := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_fderiv_caloricUnitCommutatorIntegral_space_le d
  refine ⟨C, hC, ?_⟩
  intro w hw s hs hs₁ x hx θ hθ i
  let M := C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z|
  have hM : 0 ≤ M := mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  have hxnorm : euclideanNorm x < s := by simpa [ball] using hx
  have hxbound : ‖x‖ ≤ s := (PDE.norm_le_vecEuclideanNorm x).trans hxnorm.le
  have hseg : ∀ a ∈ Icc (0 : ℝ) 1, (a • x, (0 : ℝ)) ∈ caloricUnitCutoffNeighborhood d := by
    intro a ha
    apply mem_caloricUnitCutoffNeighborhood
    · change euclideanNorm (a • x - 0) < 1 / 2
      rw [sub_zero, euclideanNorm_smul_abs, abs_of_nonneg ha.1]
      have hn : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
      have hab := mul_le_mul_of_nonneg_right ha.2 hn
      nlinarith
    · norm_num
  let g : Vec d × ℝ → ℝ := fun p =>
    fderiv ℝ (caloricUnitCommutatorIntegral w) p (PDE.basisVec i, 0)
  have hmvt : ‖g (θ • x, 0) - g ((0 : ℝ) • x, 0)‖ ≤ (M * ‖x‖) * ‖θ - 0‖ := by
    have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a : ℝ => g (a • x, 0))
      (f' := fun a => fderiv ℝ g (a • x, 0) (x, 0))
      (x := 0) (y := θ) (C := M * ‖x‖)
    apply hh
    · intro a ha
      have hd : HasFDerivAt g (fderiv ℝ g (a • x, 0)) (a • x, 0) :=
        (hasFDerivAt_fderiv_caloricUnitCommutatorIntegral_space hw i (hseg a ha)).differentiableAt.hasFDerivAt
      have hpath : HasDerivAt (fun b : ℝ => ((b • x, 0) : Vec d × ℝ)) (x, 0) a := by
        simpa using ((hasDerivAt_id a).smul_const x).prodMk (hasDerivAt_const a (0 : ℝ))
      exact (hd.comp_hasDerivAt a hpath).hasDerivWithinAt
    · intro a ha
      have hb := (hbound w hw i (a • x, 0) (hseg a ha)).2
      have he := (fderiv ℝ g (a • x, 0)).le_opNorm (x, 0)
      simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)] at he
      exact he.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg x))
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hθ
  have hθnorm : ‖θ - 0‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hθ.1] using hθ.2
  have hm : (M * ‖x‖) * ‖θ - 0‖ ≤ M * s := by
    calc
      _ ≤ (M * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hθnorm (mul_nonneg hM (norm_nonneg _))
      _ = M * ‖x‖ := mul_one _
      _ ≤ M * s := mul_le_mul_of_nonneg_left hxbound hM
  simpa only [zero_smul, Real.norm_eq_abs] using hmvt.trans hm

end QSH
