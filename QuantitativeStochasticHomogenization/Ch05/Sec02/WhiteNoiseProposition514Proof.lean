import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseProposition514
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneTestsProof

/-!
# Proposition 5.14 on one law: the proof

One law `P` from the ball majorants in every dimension (`ballMajorants_law`); on its almost sure
event, `W ∈ W^{-α,∞}_loc` (`isLocNegSobolevInfty_of_ballBounds`) and the evaluation
`mollifiedEval` (`whiteNoiseEvaluation_of_ballBounds`); its law by `integral_exp_mollifiedEval`.
-/

open MeasureTheory Set

namespace QSH.WhiteNoise

/-- **Proposition 5.14** (p. 201) on one law `P`, one evaluation map and one almost
sure event. -/
theorem proposition514 : Proposition514 := by
  intro d α hα
  obtain ⟨C, hC, P, hP, hos, -, hM⟩ := ballMajorants_law α hα
  refine ⟨C, hC, P, hP, hos, mollifiedEval, ?_, fun f g hg hfc r =>
    integral_exp_mollifiedEval hα hP hM hg hfc r⟩
  filter_upwards [hM] with w hw
  exact ⟨⟨fun f hf hfn => hw 0 f (by simpa using hf) hfn,
    isLocNegSobolevInfty_of_ballBounds (α := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩)
      (M := w.2) hw⟩, whiteNoiseEvaluation_of_ballBounds hw⟩

end QSH.WhiteNoise
