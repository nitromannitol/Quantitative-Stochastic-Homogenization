import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorIntegralDerivative

/-!
# Time estimate for the unit caloric commutator integral

The time variation up to the terminal time is controlled by the integral of the datum.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

open TwoScale

/-- The terminal-time difference has the parabolic quadratic scale. -/
theorem exists_abs_caloricUnitCommutatorIntegral_sub_top_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ),
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ (s : ℝ), 0 < s → s ≤ 1 / 2 → ∀ (x : Vec d) (t : ℝ),
      x ∈ ball 0 s → t ∈ Ioc (-(s ^ 2)) 0 →
      |caloricUnitCommutatorIntegral w (x, t) - caloricUnitCommutatorIntegral w (x, 0)| ≤
        C * (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z|) * s ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_caloricUnitCommutatorIntegral_le d
  refine ⟨C, hC, ?_⟩
  intro w hw s hs hs₁ x t hx ht
  let M := C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z|
  have hM : 0 ≤ M := mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  have hx' : x ∈ ball (0 : Vec d) (1 / 2) := by
    change euclideanNorm (x - 0) < s at hx
    change euclideanNorm (x - 0) < 1 / 2
    linarith
  have hsq : s ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
  have hp : ∀ τ ∈ Icc t 0, (x, τ) ∈ caloricUnitCutoffNeighborhood d := by
    intro τ hτ
    apply mem_caloricUnitCutoffNeighborhood hx'
    constructor <;> linarith [hτ.1, hτ.2, ht.1]
  have hmvt : ‖caloricUnitCommutatorIntegral w (x, 0) -
      caloricUnitCommutatorIntegral w (x, t)‖ ≤ M * ‖(0 : ℝ) - t‖ := by
    apply (convex_Icc t 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ : ℝ => caloricUnitCommutatorIntegral w (x, τ))
      (f' := fun τ => fderiv ℝ (caloricUnitCommutatorIntegral w) (x, τ) (0, 1))
      (x := t) (y := 0) (C := M)
    · intro τ hτ
      have hd := (hasFDerivAt_caloricUnitCommutatorIntegral hw (hp τ hτ)).differentiableAt.hasFDerivAt
      have hpath : HasDerivAt (fun a : ℝ => ((x, a) : Vec d × ℝ)) ((0 : Vec d), 1) τ :=
        (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
      exact (hd.comp_hasDerivAt τ hpath).hasDerivWithinAt
    · intro τ hτ
      have hb := (hbound w hw (x, τ) (hp τ hτ)).2
      have he := (fderiv ℝ (caloricUnitCommutatorIntegral w) (x, τ)).le_opNorm ((0 : Vec d), 1)
      have hn : ‖((0 : Vec d), (1 : ℝ))‖ = 1 := by simp
      rw [hn, mul_one] at he
      exact he.trans hb
    · exact ⟨le_rfl, ht.2⟩
    · exact ⟨ht.2, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonpos ht.2] at hmvt
  rw [abs_sub_comm]
  have ht' : -t ≤ s ^ 2 := by linarith [ht.1]
  exact hmvt.trans (mul_le_mul_of_nonneg_left ht' hM)

end QSH
