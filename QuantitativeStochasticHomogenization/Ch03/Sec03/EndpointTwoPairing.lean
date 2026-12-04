import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointInterpolation

/-!
# Pairings with second-order test functions

A second-order test is normalized by a positive bound for its test norm.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A positive test-norm bound controls the pairing by the negative second-order norm. -/
theorem abs_setAverage_le_mul_of_negativeSobolevTwoNorm_le {U : Set (Vec d)}
    {f ψ : Vec d → ℝ} {H T : ℝ} (hH : 0 ≤ H) (hT : 0 < T)
    (hneg : negativeSobolevTwoNorm 1 U f ≤ ENNReal.ofReal H)
    (hψ : IsSpatialTest U ψ) (hψT : sobolevTwoTestNorm ⊤ U ψ ≤ T) :
    |⨍ x in U, f x * ψ x ∂volume| ≤ H * T := by
  have hc : 0 < T⁻¹ := inv_pos.mpr hT
  have ht : IsSpatialTest U (fun x => T⁻¹ * ψ x) := isSpatialTest_const_mul hψ _
  have hn : sobolevTwoTestNorm (1 : ℝ≥0∞).conjExponent U (fun x => T⁻¹ * ψ x) ≤ 1 := by
    rw [show (1 : ℝ≥0∞).conjExponent = ⊤ by simp [ENNReal.conjExponent],
      sobolevTwoTestNorm_const_mul hψ.1 ⊤ U hc.le, inv_mul_le_iff₀ hT]
    simpa only [mul_one] using hψT
  have hp := (ofReal_abs_setAverage_le_negativeSobolevTwoNorm (q := 1) (f := f) ht hn).trans hneg
  have hp' := (ENNReal.ofReal_le_ofReal_iff hH).mp hp
  have heq : (⨍ x in U, f x * (T⁻¹ * ψ x) ∂volume) =
      T⁻¹ * (⨍ x in U, f x * ψ x ∂volume) := by
    simp only [setAverage_eq, smul_eq_mul]
    have he : (fun x => f x * (T⁻¹ * ψ x)) = fun x => T⁻¹ * (f x * ψ x) := by
      funext x
      ring
    rw [he, integral_const_mul]
    ring
  rw [heq, abs_mul, abs_of_pos hc] at hp'
  have h := (inv_mul_le_iff₀ hT).mp hp'
  nlinarith

end QSH
