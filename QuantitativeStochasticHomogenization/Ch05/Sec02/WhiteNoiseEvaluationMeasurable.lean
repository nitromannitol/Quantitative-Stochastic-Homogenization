import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseSobolevOneTestsProof
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseProposition514

/-!
# Proposition 5.14 with measurable compactly supported Sobolev evaluations

On the law of the ball majorants, each mollified evaluation is the almost
sure limit of measurable smooth-test evaluations. The same almost sure
event gives the local Sobolev bound and the extension properties, and the
same law gives the Gaussian characteristic function.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- The compactly supported Sobolev evaluation is a real-valued random variable
on the same law and ball event used in Proposition 5.14. -/
theorem aemeasurable_mollifiedEval {α : ℝ} (hα : (d : ℝ) / 2 < α)
    {P : Measure (NoiseSample d × (ℕ → ℝ))}
    (hM : ∀ᵐ w ∂P, ∀ (R : ℕ) (f : NoiseTest d),
      tsupport (f : Vec d → ℝ) ⊆ ball 0 (R + 1) →
      smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
        |w.1 f| ≤ w.2 R)
    {f : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hg : IsWAlphaOne α f g)
    (hfc : HasCompactSupport f) :
    AEMeasurable (fun w : NoiseSample d × (ℕ → ℝ) => mollifiedEval w.1 f) P := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n w =>
    w.1 (mollifiedTest (1 / ((n : ℝ) + 1)) f)) (fun n => ?_) ?_
  · exact ((measurable_noiseSample_eval _).comp measurable_fst).aemeasurable
  · filter_upwards [hM] with w hw
    exact tendsto_mollifiedEval hw hg hfc

/-- **Proposition 5.14** with the real-valued evaluation measurable up to null sets on
its common law. The evaluation is the same map in the almost sure extension properties,
the measurability assertion and the Gaussian characteristic function. -/
theorem proposition514_measurable :
    ∀ (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α),
      ∃ C : ℝ, 0 < C ∧
        ∃ P : Measure (NoiseSample d × (ℕ → ℝ)), IsWhiteNoiseLaw (P.map Prod.fst) ∧
          OsBound P (fun w => w.2 0) 2 C ∧
          ∃ E : NoiseSample d → (Vec d → ℝ) → ℝ,
            (∀ᵐ w ∂P, ((∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
              smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
                |w.1 f| ≤ w.2 0) ∧ IsLocNegSobolevInfty α w.1) ∧
              WhiteNoiseEvaluation α E w) ∧
            ∀ (f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWAlphaOne α f g →
              HasCompactSupport f → AEMeasurable (fun w => E w.1 f) P ∧ ∀ r : ℝ,
                (∫ w, Complex.exp (Complex.I * (r : ℂ) * (E w.1 f : ℂ)) ∂P) =
                  Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y : Vec d, (f y) ^ 2) : ℂ) := by
  intro d α hα
  obtain ⟨C, hC, P, hP, hos, -, hM⟩ := ballMajorants_law α hα
  refine ⟨C, hC, P, hP, hos, mollifiedEval, ?_, fun f g hg hfc =>
    ⟨aemeasurable_mollifiedEval hα hM hg hfc, fun r =>
      integral_exp_mollifiedEval hα hP hM hg hfc r⟩⟩
  filter_upwards [hM] with w hw
  exact ⟨⟨fun f hf hfn => hw 0 f (by simpa using hf) hfn,
    isLocNegSobolevInfty_of_ballBounds (α := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩)
      (M := w.2) hw⟩, whiteNoiseEvaluation_of_ballBounds hw⟩

end QSH.WhiteNoise
