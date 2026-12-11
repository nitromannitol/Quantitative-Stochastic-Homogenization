import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound

/-!
# The triangle inequality for almost surely measurable `O_s` bounds at every exponent

`osBound_add_le_sum` (Lemma A.4 form of `TrialGapCore`) for almost surely measurable variables.
Split off from `Theorem41Gradient` so that Lemma 4.21 can use it without importing Chapter 5.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

section Os

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The triangle inequality at every exponent, for almost surely measurable variables. -/
theorem AEOsBound.add_le_sum {X Y : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hX : AEOsBound P X s θ₁)
    (hY : AEOsBound P Y s θ₂) :
    AEOsBound P (fun ω => X ω + Y ω) s (2 * (2 : ℝ) ^ s⁻¹ * (θ₁ + θ₂)) := by
  obtain ⟨X', hXX', hX'⟩ := hX.exists_osBound
  obtain ⟨Y', hYY', hY'⟩ := hY.exists_osBound
  refine (osBound_add_le_sum hX' hY').aeOsBound_of_ae_eq ?_
  filter_upwards [hXX', hYY'] with ω h1 h2
  rw [h1, h2]

end Os

end QSH
