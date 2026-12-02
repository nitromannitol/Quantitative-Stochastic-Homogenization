import QuantitativeStochasticHomogenization.Ch05.Sec02.GaussianMaximum

/-!
# Gaussian maxima of dyadic Haar coefficients

A dyadic level in the unit cube has `2 ^ ((n + 1) * d)` indices for cell and mask.
Specializing the Gaussian maximum estimate gives growth of order `√(n + 1)`.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace QSH.WhiteNoise

/-- The cells inside the unit cube paired with the Haar masks at level `n`. -/
abbrev DyadicHaarLevelIndex (d n : ℕ) :=
  (Fin d → Fin (2 ^ n)) × (Fin d → Fin 2)

/-- The finite-family maximum estimate at a dyadic level, as in (5.35). -/
theorem osBound_dyadic_gaussian_maximum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (d n : ℕ)
    (X : DyadicHaarLevelIndex d n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    OsBound P
      (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|) -
        Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2) * Real.sqrt ((n : ℝ) + 1))
      2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2) := by
  classical
  have h := osBound_gaussian_maximum X hX hlaw
  let M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|)
  let b : ℝ := Real.sqrt (2 * Real.log (2 * Fintype.card (DyadicHaarLevelIndex d n)))
  let D : ℝ := Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2) * Real.sqrt ((n : ℝ) + 1)
  have hM : Measurable M := by
    have hm : Measurable (fun ω => M ω - b) := h.1
    convert hm.add (measurable_const (a := b)) using 1
    funext ω
    exact (sub_add_cancel (M ω) b).symm
  have hcard : Fintype.card (DyadicHaarLevelIndex d n) = 2 ^ ((n + 1) * d) := by
    simp only [DyadicHaarLevelIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      pow_mul, pow_succ, mul_pow]
  have hbD : b ≤ D := by
    dsimp [b, D]
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hcard, ← Real.sqrt_mul (by positivity)]
    have htwo : 2 * ((2 ^ ((n + 1) * d) : ℕ) : ℝ) = (2 : ℝ) ^ ((n + 1) * d + 1) := by
      push_cast
      rw [pow_succ, mul_comm]
    rw [htwo, Real.log_pow]
    apply Real.sqrt_le_sqrt
    push_cast
    have hdn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hl
    nlinarith
  exact h.of_le (hM.sub measurable_const) (fun ω => sub_le_sub_left hbD (M ω))

end QSH.WhiteNoise
