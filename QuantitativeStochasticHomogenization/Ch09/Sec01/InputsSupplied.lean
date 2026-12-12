import QuantitativeStochasticHomogenization.Ch09.Sec01.Theorem91Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Step1
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma94Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma95Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma96Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Proof
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Kernel
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityOf
import QuantitativeStochasticHomogenization.Ch09.Sec01.GreenDuhamel
import QuantitativeStochasticHomogenization.Ch09.Sec01.QuenchedGreenGradient
import QuantitativeStochasticHomogenization.Ch09.Sec02.HeatKernelGreen
import QuantitativeStochasticHomogenization.AppE.GreenHolderGainOf
import QuantitativeStochasticHomogenization.AppE.LemmaE8Holds
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds
import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectors

/-!
# Section 9.1 with the inputs proved in the library supplied

Compositions only, no step of the book. The `_of` theorems of Section 9.1 take as hypotheses
some inputs that the library proves:
* Proposition E.1: `propositionE1_holds`;
* b16, the regularity of the solution (9.2): `semigroupSolution_regular_of propositionE1_holds`;
* b17, the Duhamel identity (9.16): `greenDuhamel`;
* b24, the interior Hölder gain: `E8.greenHolderGain_of_E3 (propositionE3_balls_holds d Λ)`;
* the quenched bound of Lemma 9.10: `quenchedGreenGradient_9_10 propositionE1_holds`;
* the case `Λ = 1` of Lemma 9.6: `heatKernelIsGreen`;
* c62, homogenization data with continuous potentials: `homogenizationDataContinuous`, from
  `homogenizationDataExists_continuous` (`HasContinuousPotentials`).

Supplied here:
* `lemma_9_2`, `lemma_9_3`, `lemma_9_4`, `lemma_9_7`, `lemma_9_8`: every input supplied;
* `lemma_9_5_of_inputs`: proved from Lemma 9.6 (named input);
* `homogenizationDataContinuous`: c62;
* `lemma_9_6_of_inputs`: proved from Theorem 8.20 (named input);
* `lemma_9_10_of_inputs`: proved from Lemma 9.9 (named input);
* `theorem_9_1_of_inputs`: proved from Lemmas 9.6 and 9.9 (named inputs).

Theorem 8.20 is not supplied (`theorem_8_20_of_E1 propositionE1_holds` would supply it; its
ROADMAP row records an inherited route deviation of (6.13), rework pending).
-/

namespace QSH

/-- b16 for `d ≥ 2`, `Λ ≥ 1`, in the form taken by `theorem_9_1_of`, `lemma_9_5_of` and
`lemma_9_7_of`. -/
private theorem semigroupSolution_regular_ge :
    ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → semigroupSolution_regular_statement d Λ :=
  fun d _ Λ _ => semigroupSolution_regular_of propositionE1_holds d Λ

/-- **Lemma 9.2**: `lemma_9_2_of` with Proposition E.1 supplied (`propositionE1_holds`). -/
theorem lemma_9_2 : lemma_9_2_statement :=
  lemma_9_2_of propositionE1_holds

/-- **Lemma 9.3**: `lemma_9_3_of_duhamel` with Proposition E.1 (`propositionE1_holds`), b17
(`greenDuhamel`) and b24 (`E8.greenHolderGain_of_E3` with `propositionE3_balls_holds`)
supplied. -/
theorem lemma_9_3 : lemma_9_3_statement :=
  lemma_9_3_of_duhamel propositionE1_holds greenDuhamel
    fun d Λ => E8.greenHolderGain_of_E3 (propositionE3_balls_holds d Λ)

/-- **Lemma 9.4**: `lemma_9_4_of` with Proposition E.1 supplied (`propositionE1_holds`). -/
theorem lemma_9_4 : lemma_9_4_statement :=
  lemma_9_4_of propositionE1_holds

/-- **Lemma 9.7**: `lemma_9_7_of` with b16, Proposition E.1 and Lemma 9.3 (`lemma_9_3`)
supplied. -/
theorem lemma_9_7 : lemma_9_7_statement :=
  lemma_9_7_of semigroupSolution_regular_ge propositionE1_holds lemma_9_3

/-- **Lemma 9.8**: `lemma_9_8_of` with Proposition E.1 and b16 supplied. -/
theorem lemma_9_8 : lemma_9_8_statement :=
  lemma_9_8_of propositionE1_holds (semigroupSolution_regular_of propositionE1_holds)

/-- **Lemma 9.5 from Lemma 9.6** (named input): `lemma_9_5_of` with b16, Proposition E.1 and
Lemma 9.2 (`lemma_9_2`) supplied. -/
theorem lemma_9_5_of_inputs (h96 : lemma_9_6_statement) : lemma_9_5_statement :=
  lemma_9_5_of semigroupSolution_regular_ge (fun d _ Λ _ => propositionE1_holds d Λ) lemma_9_2 h96

/-- **c62: homogenization data with continuous potentials**, from
`homogenizationDataExists_continuous` (the continuity conjunct of `HasContinuousPotentials`). -/
theorem homogenizationDataContinuous : homogenizationDataContinuous_statement :=
  fun d hd Λ hΛ P hP =>
    (homogenizationDataExists_continuous d hd Λ hΛ P hP).imp fun _ hH e => (hH e).2

/-- **Lemma 9.6 from Theorem 8.20** (named input): `lemma_9_6_of` with Proposition E.1, c62
(`homogenizationDataContinuous`) and the case `Λ = 1` (`heatKernelIsGreen`) supplied. -/
theorem lemma_9_6_of_inputs (h820 : theorem_8_20_statement) : lemma_9_6_statement :=
  lemma_9_6_of h820 propositionE1_holds homogenizationDataContinuous fun _ => heatKernelIsGreen

/-- **Lemma 9.10 from Lemma 9.9** (named input): `lemma_9_10_of` with Proposition E.1, Lemmas 9.3
and 9.4 (`lemma_9_3`, `lemma_9_4`) and the quenched bound
(`quenchedGreenGradient_9_10 propositionE1_holds`) supplied. -/
theorem lemma_9_10_of_inputs (h99 : lemma_9_9_statement) : lemma_9_10_statement :=
  lemma_9_10_of propositionE1_holds lemma_9_3 lemma_9_4 h99
    (quenchedGreenGradient_9_10 propositionE1_holds)

/-- **Theorem 9.1 from Lemmas 9.6 and 9.9** (named inputs): `theorem_9_1_of` with b16 and
Lemmas 9.2, 9.7, 9.8 (`lemma_9_2`, `lemma_9_7`, `lemma_9_8`) supplied, Lemma 9.5 by
`lemma_9_5_of_inputs` and Lemma 9.10 by `lemma_9_10_of_inputs`. -/
theorem theorem_9_1_of_inputs (h96 : lemma_9_6_statement) (h99 : lemma_9_9_statement) :
    theorem_9_1_statement :=
  theorem_9_1_of semigroupSolution_regular_ge lemma_9_2 (lemma_9_5_of_inputs h96) lemma_9_7
    lemma_9_8 (lemma_9_10_of_inputs h99)

end QSH
