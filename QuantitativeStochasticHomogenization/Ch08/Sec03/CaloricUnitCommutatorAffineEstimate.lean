import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorTimeEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorGradientEstimate
import PDEFoundation.Ambient.Basis

/-!
# Affine approximation of the unit caloric commutator integral

The spatial tangent at the terminal origin gives a quadratic parabolic approximation.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace QSH

open TwoScale

/-- The terminal spatial tangent approximates the commutator integral on every smaller cylinder. -/
theorem exists_abs_caloricUnitCommutatorIntegral_sub_affine_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ),
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ (s : ℝ), 0 < s → s ≤ 1 / 2 → ∀ (x : Vec d) (t : ℝ),
      x ∈ ball 0 s → t ∈ Ioc (-(s ^ 2)) 0 →
      |caloricUnitCommutatorIntegral w (x, t) -
        (caloricUnitCommutatorIntegral w (0, 0) +
          fderiv ℝ (caloricUnitCommutatorIntegral w) (0, 0) (x, 0))| ≤
        C * (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z|) * s ^ 2 := by
  classical
  obtain ⟨A, hA, htime⟩ := exists_abs_caloricUnitCommutatorIntegral_sub_top_le d
  obtain ⟨B, hB, hgrad⟩ := exists_abs_fderiv_caloricUnitCommutatorIntegral_space_sub_le d
  refine ⟨A + (d : ℝ) * B, by positivity, ?_⟩
  intro w hw s hs hs₁ x t hx ht
  let I := ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z|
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
  have hsum : (∑ i : Fin d, x i • ((PDE.basisVec i, 0) : Vec d × ℝ)) = (x, 0) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst] using PDE.sum_smul_basisVec x
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
  let v := caloricUnitCommutatorIntegral w
  have hdiff (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      |fderiv ℝ v (a • x, 0) (x, 0) - fderiv ℝ v (0, 0) (x, 0)| ≤
        (d : ℝ) * (s * (B * I * s)) := by
    have heq : fderiv ℝ v (a • x, 0) (x, 0) - fderiv ℝ v (0, 0) (x, 0) =
        ∑ i : Fin d, x i * (fderiv ℝ v (a • x, 0) (PDE.basisVec i, 0) -
          fderiv ℝ v (0, 0) (PDE.basisVec i, 0)) := by
      rw [← hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, smul_eq_mul, mul_sub]
    rw [heq]
    calc
      _ ≤ ∑ i : Fin d, |x i * (fderiv ℝ v (a • x, 0) (PDE.basisVec i, 0) -
          fderiv ℝ v (0, 0) (PDE.basisVec i, 0))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, s * (B * I * s) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        apply mul_le_mul ((norm_le_pi_norm x i).trans hxbound) (hgrad w hw s hs hs₁ x hx a ha i)
          (abs_nonneg _) hs.le
      _ = _ := by simp
  have hspace : |v (x, 0) - (v (0, 0) + fderiv ℝ v (0, 0) (x, 0))| ≤
      (d : ℝ) * (s * (B * I * s)) := by
    have hmvt : ‖(v ((1 : ℝ) • x, 0) - 1 * fderiv ℝ v (0, 0) (x, 0)) -
        (v ((0 : ℝ) • x, 0) - 0 * fderiv ℝ v (0, 0) (x, 0))‖ ≤
        ((d : ℝ) * (s * (B * I * s))) * ‖(1 : ℝ) - 0‖ := by
      have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun a : ℝ => v (a • x, 0) - a * fderiv ℝ v (0, 0) (x, 0))
        (f' := fun a => fderiv ℝ v (a • x, 0) (x, 0) - fderiv ℝ v (0, 0) (x, 0))
        (x := 0) (y := 1) (C := (d : ℝ) * (s * (B * I * s)))
      apply hh
      · intro a ha
        have hd : HasFDerivAt v (fderiv ℝ v (a • x, 0)) (a • x, 0) :=
          (hasFDerivAt_caloricUnitCommutatorIntegral hw (hseg a ha)).differentiableAt.hasFDerivAt
        have hpath : HasDerivAt (fun b : ℝ => ((b • x, 0) : Vec d × ℝ)) (x, 0) a := by
          simpa using ((hasDerivAt_id a).smul_const x).prodMk (hasDerivAt_const a (0 : ℝ))
        convert ((hd.comp_hasDerivAt a hpath).sub ((hasDerivAt_id a).mul_const
          (fderiv ℝ v (0, 0) (x, 0)))).hasDerivWithinAt using 1
        all_goals first | rfl | simp only [one_mul]
      · intro a ha
        simpa only [Real.norm_eq_abs] using hdiff a ha
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hmvt' := hmvt
    simp only [one_smul, zero_smul, Real.norm_eq_abs, sub_zero, norm_one, mul_one, zero_mul] at hmvt'
    convert hmvt' using 1; congr 1; ring
  calc
    _ ≤ |v (x, t) - v (x, 0)| +
        |v (x, 0) - (v (0, 0) + fderiv ℝ v (0, 0) (x, 0))| := abs_sub_le _ _ _
    _ ≤ A * I * s ^ 2 + (d : ℝ) * (s * (B * I * s)) :=
      add_le_add (htime w hw s hs hs₁ x t hx ht) hspace
    _ = _ := by ring

end QSH
