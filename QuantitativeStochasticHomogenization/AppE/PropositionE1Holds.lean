import QuantitativeStochasticHomogenization.AppE.PropositionE1Of
import QuantitativeStochasticHomogenization.AppE.LemmaE8Holds

/-!
# Proposition E.1 holds

The composition of the proof of Proposition E.1 from Lemma E.8 (`propositionE1_of`,
AKM.txt 30754-30810) with Lemma E.8 (`lemma_E_8_holds`). No hypothesis remains.
-/

namespace QSH

/-- **Proposition E.1** (AKM.txt 30204-30258), for every `d` and `Λ`: `propositionE1_of`
applied to `lemma_E_8_holds`. -/
theorem propositionE1_holds (d : ℕ) (Λ : ℝ) : propositionE1_statement d Λ :=
  propositionE1_of (d := d) (Λ := Λ) lemma_E_8_holds

end QSH
