import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineHeatKernelDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricMixedHeatKernelBounds

/-!
# Bounds for affine heat kernel derivatives

The first parameter derivative of an ordered zero-extended heat kernel is
uniformly bounded when either time or spatial distance is separated from zero.
-/

open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem exists_norm_fderiv_affine_le_of_kernel_bounds
    (l : List (Fin d)) (P : (Vec d × ℝ) → (Vec d × ℝ) → Prop)
    (hdom : ∀ p z, P p z →
      (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d)
    (hbound : ∀ w : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ p z, P p z →
      |heatKernelDerivZeroExtension w (p.2 - z.2, z.1 - p.1)| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p z, P p z →
      ‖fderiv ℝ (fun p : Vec d × ℝ =>
        heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)) p‖ ≤ C := by
  classical
  choose C hC hCbound using hbound
  refine ⟨(∑ i : Fin d, C (l ++ [i, i])) + ∑ i : Fin d, C (i :: l),
    add_nonneg (Finset.sum_nonneg fun i _ => hC (l ++ [i, i]))
      (Finset.sum_nonneg fun i _ => hC (i :: l)), ?_⟩
  intro p z hp
  rw [(hasFDerivAt_heatKernelDerivZeroExtension_affine l p z (hdom p z hp)).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (Finset.sum_nonneg fun i _ => hC (l ++ [i, i]))
      (Finset.sum_nonneg fun i _ => hC (i :: l)))
  intro q
  change ‖heatKernelDerivZeroExtensionFDeriv l (p.2 - z.2, z.1 - p.1)
    (q.2, -q.1)‖ ≤ _
  rw [heatKernelDerivZeroExtensionFDeriv_apply]
  change |q.2 * (∑ i : Fin d,
    heatKernelDerivZeroExtension (l ++ [i, i]) (p.2 - z.2, z.1 - p.1)) +
    ∑ i : Fin d, (-q.1 i) *
      heatKernelDerivZeroExtension (i :: l) (p.2 - z.2, z.1 - p.1)| ≤ _
  have htime : |q.2| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using (norm_snd_le q)
  have hspace (i : Fin d) : |q.1 i| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm q.1 i).trans (norm_fst_le q)
  calc
    _ ≤ |q.2 * (∑ i : Fin d,
        heatKernelDerivZeroExtension (l ++ [i, i]) (p.2 - z.2, z.1 - p.1))| +
        |∑ i : Fin d, (-q.1 i) *
          heatKernelDerivZeroExtension (i :: l) (p.2 - z.2, z.1 - p.1)| := abs_add_le _ _
    _ ≤ (∑ i : Fin d, C (l ++ [i, i]) * ‖q‖) +
        ∑ i : Fin d, C (i :: l) * ‖q‖ := by
      apply add_le_add
      · rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i _
        rw [abs_mul, mul_comm |q.2|]
        exact mul_le_mul (hCbound (l ++ [i, i]) p z hp) htime (abs_nonneg _) (hC _)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i _
        rw [abs_mul, abs_neg, mul_comm |q.1 i|]
        exact mul_le_mul (hCbound (i :: l) p z hp) (hspace i) (abs_nonneg _) (hC _)
    _ = _ := by rw [add_mul, Finset.sum_mul, Finset.sum_mul]

/-- The first parameter derivative is uniformly bounded at positive time separated from zero. -/
theorem norm_fderiv_heatKernelDerivZeroExtension_affine_le_of_pos_le
    (l : List (Fin d)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p z : Vec d × ℝ,
      η ≤ p.2 - z.2 → p.2 - z.2 ≤ 1 →
      ‖fderiv ℝ (fun p : Vec d × ℝ =>
        heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)) p‖ ≤ C := by
  have h := exists_norm_fderiv_affine_le_of_kernel_bounds l
    (fun p z => η ≤ p.2 - z.2 ∧ p.2 - z.2 ≤ 1)
    (by
      intro p z hp
      exact Or.inl (lt_of_lt_of_le hη hp.1))
    (by
      intro w
      obtain ⟨C, hC, hCbound⟩ :=
        abs_iteratedDeriv_heatKernelDeriv_le_of_pos_le 0 w hη
      refine ⟨C, hC, ?_⟩
      intro p z hp
      rw [heatKernelDerivZeroExtension_of_pos _ _ (lt_of_lt_of_le hη hp.1)]
      simpa only [iteratedDeriv_zero] using hCbound (p.2 - z.2) hp.1 hp.2 (z.1 - p.1))
  obtain ⟨C, hC, hbound⟩ := h
  exact ⟨C, hC, fun p z ht ht1 => hbound p z ⟨ht, ht1⟩⟩

/-- The first parameter derivative is uniformly bounded away from the spatial pole. -/
theorem norm_fderiv_heatKernelDerivZeroExtension_affine_le_of_norm_ge
    (l : List (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p z : Vec d × ℝ,
      p.2 - z.2 ≤ 1 → δ ≤ euclideanNorm (z.1 - p.1) →
      ‖fderiv ℝ (fun p : Vec d × ℝ =>
        heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)) p‖ ≤ C := by
  have h := exists_norm_fderiv_affine_le_of_kernel_bounds l
    (fun p z => p.2 - z.2 ≤ 1 ∧ δ ≤ euclideanNorm (z.1 - p.1))
    (by
      intro p z hp
      exact Or.inr (Or.inr (lt_of_lt_of_le hδ hp.2)))
    (by
      intro w
      obtain ⟨C, hC, hCbound⟩ :=
        abs_iteratedDeriv_heatKernelDeriv_le_pow_of_norm_ge 0 w 0 hδ
      refine ⟨C, hC, ?_⟩
      intro p z hp
      by_cases ht : 0 < p.2 - z.2
      · rw [heatKernelDerivZeroExtension_of_pos _ _ ht]
        simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
          hCbound (p.2 - z.2) ht hp.1 (z.1 - p.1) hp.2
      · rw [heatKernelDerivZeroExtension_of_nonpos _ _ (le_of_not_gt ht), abs_zero]
        exact hC)
  obtain ⟨C, hC, hbound⟩ := h
  exact ⟨C, hC, fun p z ht hz => hbound p z ⟨ht, hz⟩⟩

end QSH
