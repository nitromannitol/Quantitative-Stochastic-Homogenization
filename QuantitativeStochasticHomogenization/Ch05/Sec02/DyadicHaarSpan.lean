import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarBasis

/-!
# The spans of Haar functions and child indicators

The finite Walsh transform inverts itself. On the children of one parent,
each normalized indicator is therefore a finite sum of its Haar functions.
-/

open MeasureTheory

noncomputable section

namespace QSH.WhiteNoise

private theorem haarChildSign_symm {d : ℕ} (m η : Fin d → Fin 2) :
    haarChildSign m η = haarChildSign η m := by
  simp only [haarChildSign, haarSign]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hm : m i = 1 <;> by_cases hη : η i = 1 <;> simp [hm, hη]

/-- The inverse Haar transform recovers each normalized child indicator. -/
theorem normalizedChild_eq_dyadicHaar_sum {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (η : Fin d → Fin 2) :
    normalizedChild n z η =
      ∑ m, ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * haarChildSign η m) • dyadicHaar n z m := by
  classical
  let c : ℝ := (Real.sqrt ((2 : ℝ) ^ d))⁻¹
  have hc : c ^ 2 * (2 : ℝ) ^ d = 1 := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  have hcoef (θ : Fin d → Fin 2) :
      (∑ m, (c * haarChildSign η m) * (c * haarChildSign m θ)) =
        if η = θ then 1 else 0 := by
    calc
      _ = c ^ 2 * ∑ m, haarChildSign η m * haarChildSign θ m := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [haarChildSign_symm m θ]
          ring
      _ = _ := by
          rw [sum_haarChildSign_mul]
          split_ifs
          · exact hc
          · simp
  symm
  change (∑ m, (c * haarChildSign η m) •
    ∑ θ, (c * haarChildSign m θ) • normalizedChild n z θ) = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hcoef]
  rw [Finset.sum_eq_single η]
  · simp
  · intro θ _ hθη
    simp [Ne.symm hθη]
  · exact fun h => (h (Finset.mem_univ η)).elim

/-- On one parent, the Haar functions span exactly the child-indicator space. -/
theorem span_dyadicHaar_eq_span_normalizedChild {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    Submodule.span ℝ (Set.range (dyadicHaar n z)) =
      Submodule.span ℝ (Set.range (normalizedChild n z)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    unfold dyadicHaar
    exact Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨η, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨η, rfl⟩
    rw [normalizedChild_eq_dyadicHaar_sum]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, rfl⟩)

end QSH.WhiteNoise
