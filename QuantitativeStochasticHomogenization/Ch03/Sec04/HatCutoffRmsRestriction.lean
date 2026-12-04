import QuantitativeStochasticHomogenization.Ch03.Sec04.HatCutoffTestBound
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# RMS norms of zero extensions from half balls

Zero extension from a half ball scales normalized scalar and vector `L²` norms
by the square root of the ratio of the ball volumes.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem sqrt_average_indicator_half_ball {r : ℝ} (hr : 0 < r)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball 0 (r / 2)) volume)
    (hf0 : ∀ x, 0 ≤ f x) :
    Real.sqrt (⨍ x in ball (0 : Vec d) r, (ball 0 (r / 2)).indicator f x) =
      Real.sqrt (⨍ x in ball (0 : Vec d) (r / 2), f x) / Real.sqrt ((2 : ℝ) ^ d) := by
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hint : (∫ x in ball (0 : Vec d) r, (ball 0 (r / 2)).indicator f x) =
      ∫ x in ball (0 : Vec d) (r / 2), f x := by
    rw [setIntegral_indicator (measurableSet_ball_zero _), inter_eq_right.mpr hsub]
  have hnonneg : 0 ≤ ∫ x in ball (0 : Vec d) (r / 2), f x := by
    simpa using integral_mono (integrable_zero _ _ _) hf hf0
  have havg : 0 ≤ ⨍ x in ball (0 : Vec d) (r / 2), f x := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hnonneg
  have heq : (⨍ x in ball (0 : Vec d) r, (ball 0 (r / 2)).indicator f x) =
      (⨍ x in ball (0 : Vec d) (r / 2), f x) / (2 : ℝ) ^ d := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hint,
      volume_real_ball_eq_two_pow_mul_half r hr]
    rw [mul_inv_rev, div_eq_mul_inv]
    ring
  rw [heq, Real.sqrt_div havg]

/-- Zero extension from the half ball scales the scalar RMS by `1 / √(2^d)`. -/
theorem scalarRms_indicator_half_ball {r : ℝ} (hr : 0 < r) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball 0 (r / 2)))) :
    scalarRms volume (ball 0 r) ((ball 0 (r / 2)).indicator u) =
      scalarRms volume (ball 0 (r / 2)) u / Real.sqrt ((2 : ℝ) ^ d) := by
  unfold scalarRms
  have heq : (fun x => ((ball (0 : Vec d) (r / 2)).indicator u x) ^ 2) =
      (ball 0 (r / 2)).indicator (fun x => u x ^ 2) := by
    funext x
    by_cases hx : x ∈ ball (0 : Vec d) (r / 2) <;> simp [hx]
  rw [heq]
  exact sqrt_average_indicator_half_ball hr hu.integrable_sq (fun x => sq_nonneg (u x))

/-- Zero extension from the half ball scales the vector RMS by `1 / √(2^d)`. -/
theorem vectorRms_indicator_half_ball {r : ℝ} (hr : 0 < r) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict (ball 0 (r / 2)))) :
    vectorRms volume (ball 0 r) ((ball 0 (r / 2)).indicator G) =
      vectorRms volume (ball 0 (r / 2)) G / Real.sqrt ((2 : ℝ) ^ d) := by
  unfold vectorRms
  have heq : (fun x => euclideanSq ((ball (0 : Vec d) (r / 2)).indicator G x)) =
      (ball 0 (r / 2)).indicator (fun x => euclideanSq (G x)) := by
    funext x
    by_cases hx : x ∈ ball (0 : Vec d) (r / 2) <;> simp [hx, euclideanSq, dot]
  rw [heq]
  exact sqrt_average_indicator_half_ball hr (integrable_euclideanSq_of_memLp hG)
    (fun x => BaseExponent.euclideanSq_nonneg (G x))

end QSH
