import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Final
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma822GradientBound
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GreenScale
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820LipschitzScale

/-!
# Section 8.6: Lemma 8.25, and Theorem 8.20 from Theorem 8.7

* `lemma_8_25`: Lemma 8.25 from Lemma 8.24 (`lemma_8_25_of_lemma_8_24`, `Lemma825Final.lean`, and
  `lemma_8_24`, `Lemma824.lean`).
* `theorem_8_20_of_theorem_8_7`: Theorem 8.20 from Theorem 8.7, Proposition E.1 and the gradient
  input of Step 3 (`Theorem820GradientInput`). The input `Theorem820LipschitzScaleInput` (V2) is
  `exists_lattice_parabolicLipschitzEstimateAbove` (`Theorem820LipschitzScale.lean`); the Green
  inputs (V4) are `theorem_8_20_of_lipschitzScale_E1` (`Theorem820GreenScale.lean`); Lemmas 8.22
  and 8.25 are proved.
-/

namespace QSH

/-- **Lemma 8.25**, from Lemma 8.24. -/
theorem lemma_8_25 : lemma_8_25_statement :=
  lemma_8_25_of_lemma_8_24 lemma_8_24

/-- **Theorem 8.20** from Theorem 8.7, Proposition E.1 and the gradient input of Step 3, with
Lemmas 8.22 and 8.25. -/
theorem theorem_8_20_of_theorem_8_7 (h87 : theorem_8_7_statement)
    (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) (hG : Theorem820GradientInput) :
    theorem_8_20_statement :=
  theorem_8_20_of_lipschitzScale_E1 lemma_8_22 lemma_8_25
    (fun _ _ hd hΛ _ hs hsd => exists_lattice_parabolicLipschitzEstimateAbove h87 hd hΛ hs hsd)
    hE1 hG

end QSH
