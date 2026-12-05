import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity
import QuantitativeStochasticHomogenization.Ch11.Sec04.SlopeContinuity

/-!
# The Poincaré inequality in `H¹₀(U)` for `U ⊆ □₀`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 7: for an open set `U ⊆ □₀`, `u ∈ H¹₀(U)` satisfies
`∫_U u² ≤ C ∫_U |∇u|²` with `C` depending only on `d`.

The extension by zero of `u` lies in `H¹₀(□₀)` (`H01.indicator_of_subset`), so Lemma 1.13 bounds
its `L²(□₀)` norm by the `Ĥ⁻¹(□₀)` norm of the extended gradient, which is in turn bounded by
`d` times its `L²(□₀)` norm (`vectorHatNegativeSobolevNorm_triadicCube_le`). Since `|□₀| = 1`,
normalized and unnormalized integrals agree.

* `exists_integral_sq_le_of_H01`: the Poincaré inequality.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem setAverage_triadicCube_zero (f : Vec d → ℝ) :
    ⨍ x in triadicCube d 0, f x = ∫ x in triadicCube d 0, f x := by
  rw [setAverage_eq, smul_eq_mul, volumeReal_triadicCube]
  simp

/-- **Poincaré inequality in `H¹₀(U)` for `U ⊆ □₀`**: `∫_U u² ≤ C ∫_U |∇u|²`, with `C` depending
only on `d`. -/
theorem exists_integral_sq_le_of_H01 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (Vec d)), IsOpen U → U ⊆ triadicCube d 0 →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g →
        ∫ x in U, u x ^ 2 ≤ C * ∫ x in U, euclideanSq (g x) := by
  obtain ⟨C₁, hC₁, hC⟩ := lemma_1_13 (d := d)
  refine ⟨(C₁ * d) ^ 2, by positivity, fun U hUo hU u g h => ?_⟩
  have hext := H01.indicator_of_subset hUo hU (volume_triadicCube_ne_top d 0) h
  have hg2 := hext.2.1
  have h1 := (hC 0 _ _).2 hext
  have h2 := vectorHatNegativeSobolevNorm_triadicCube_le (d := d) 0 hg2
  have h3 : ENNReal.ofReal (scalarRms volume (triadicCube d 0) (U.indicator u)) ≤
      ENNReal.ofReal (C₁ * (d * (3 : ℝ) ^ 0 * vectorRms volume (triadicCube d 0)
        (U.indicator g))) := by
    rw [ENNReal.ofReal_mul hC₁]
    exact h1.trans (mul_le_mul_right h2 _)
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁ (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg d) (by positivity)) (Real.sqrt_nonneg _)))).mp h3
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  simp only [mul_pow] at h5
  rw [Real.sq_sqrt, Real.sq_sqrt, setAverage_triadicCube_zero, setAverage_triadicCube_zero] at h5
  · have e1 : ∫ x in triadicCube d 0, (U.indicator u x) ^ 2 = ∫ x in U, u x ^ 2 := by
      have : ∀ x, (U.indicator u x) ^ 2 = U.indicator (fun x => u x ^ 2) x := fun x => by
        by_cases hx : x ∈ U <;> simp [hx]
      simp_rw [this]
      rw [setIntegral_indicator hUo.measurableSet, Set.inter_eq_right.mpr hU]
    have e2 : ∫ x in triadicCube d 0, euclideanSq (U.indicator g x) =
        ∫ x in U, euclideanSq (g x) := by
      have : ∀ x, euclideanSq (U.indicator g x) = U.indicator (fun x => euclideanSq (g x)) x :=
        fun x => by
          by_cases hx : x ∈ U <;> simp [hx, euclideanSq, dot]
      simp_rw [this]
      rw [setIntegral_indicator hUo.measurableSet, Set.inter_eq_right.mpr hU]
    rw [e1, e2] at h5
    simpa [mul_pow, mul_assoc] using h5
  · rw [setAverage_triadicCube_zero]
    exact integral_nonneg fun x => euclideanSq_nonneg _
  · rw [setAverage_triadicCube_zero]
    exact integral_nonneg fun x => sq_nonneg _
