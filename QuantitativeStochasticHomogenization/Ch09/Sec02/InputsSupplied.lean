import QuantitativeStochasticHomogenization.Ch09.Sec02.MeasurableCorrectorsProof
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimate966Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Corollary913Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Corollary913Two
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenScale876Of
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds

/-!
# Section 9.2 with Proposition E.1 supplied

Compositions only, no step of the book. Proposition E.1 is proved (`propositionE1_holds`); the
`_of` theorems below take it as a hypothesis, and this module supplies it.
* `theorem_9_12_of_open_inputs`: Theorem 9.12 from `theorem_9_12_of_inputs`, with (9.66) and
  (9.70) from Lemma 9.14 (`estimate_9_66_of_lemma_9_14`, `estimate_9_70_of_lemma_9_14`); proved
  from (9.73), Lemma 9.15 and Lemma 9.14 (named inputs).
* `corollary_9_13_three_le_of_inputs`: Corollary 9.13 for `d > 2` from Theorem 9.12 (named
  input).
* `corollary_9_13_of_inputs`: Corollary 9.13 (`d = 2` and `d > 2`) from Theorem 9.12 (named
  input).
* `lemma_9_18_of_inputs`: Lemma 9.18 from Theorem 8.20, Lemma 9.15 and (9.70) (named inputs).

Lemma 9.14 and Lemma 9.19 with Proposition E.1 supplied are in `Ch09/Sec02/Lemma914Inputs.lean`.
-/

namespace QSH

/-- **Theorem 9.12 from (9.73), Lemma 9.15 and Lemma 9.14** (named inputs):
`theorem_9_12_of_inputs` with (9.66) and (9.70) from Lemma 9.14 and Proposition E.1 supplied. -/
theorem theorem_9_12_of_open_inputs (h973 : induction_9_73_statement)
    (h915 : lemma_9_15_statement) (h914 : lemma_9_14_statement) : theorem_9_12_statement :=
  theorem_9_12_of_inputs h973 h915 (estimate_9_66_of_lemma_9_14 h914)
    (estimate_9_70_of_lemma_9_14 h914) fun d _ Λ _ => propositionE1_holds d Λ

/-- **Corollary 9.13 for `d > 2` from Theorem 9.12** (named input): `corollary_9_13_of_three_le`
with Proposition E.1 supplied. -/
theorem corollary_9_13_three_le_of_inputs (h912 : theorem_9_12_statement) :
    corollary_9_13_three_le_statement :=
  corollary_9_13_of_three_le h912 fun d _ Λ _ => propositionE1_holds d Λ

/-- **Corollary 9.13 from Theorem 9.12** (named input): `corollary_9_13_of` (both `d = 2` and
`d > 2`) with Proposition E.1 supplied. -/
theorem corollary_9_13_of_inputs (h912 : theorem_9_12_statement) : corollary_9_13_statement :=
  corollary_9_13_of h912 fun d _ Λ _ => propositionE1_holds d Λ

/-- **Lemma 9.18 from Theorem 8.20, Lemma 9.15 and (9.70)** (named inputs): `lemma_9_18_of_8_20`
with Proposition E.1 supplied. -/
theorem lemma_9_18_of_inputs (h820 : theorem_8_20_statement) (h915 : lemma_9_15_statement)
    (h970 : estimate_9_70_statement) : lemma_9_18_statement :=
  lemma_9_18_of_8_20 h820 (fun d _ Λ _ => propositionE1_holds d Λ) h915 h970

end QSH
