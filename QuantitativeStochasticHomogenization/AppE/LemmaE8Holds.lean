import QuantitativeStochasticHomogenization.AppE.LemmaE8Pole
import QuantitativeStochasticHomogenization.AppE.PropositionE3Holds

/-!
# Lemma E.8 and the ball case of Proposition E.3, unconditionally

Composition only. Proposition E.3 is proved (`propositionE3_holds`); its ball case
(`propositionE3_balls_statement`) follows by `E3Balls.propositionE3_balls_of_propositionE3`, and
Lemma E.8 (AKM.txt 30603-30750) follows by `E8.lemma_E_8_of_E3`. No new step: route audits
ra-E8 (Lemma E.8 from the ball case), ra-E3a and ra-E3b (Proposition E.3).
-/

namespace QSH

/-- The ball case of Proposition E.3, from `propositionE3_holds`. -/
theorem propositionE3_balls_holds (d : ℕ) (Λ : ℝ) : propositionE3_balls_statement d Λ :=
  E3Balls.propositionE3_balls_of_propositionE3 (propositionE3_holds d Λ)

/-- **Lemma E.8** (AKM.txt 30603-30750), from `E8.lemma_E_8_of_E3` and the ball case of
Proposition E.3 (`propositionE3_balls_holds`). -/
theorem lemma_E_8_holds (d : ℕ) (Λ : ℝ) : lemmaE8_statement d Λ :=
  E8.lemma_E_8_of_E3 (propositionE3_balls_holds d Λ)

end QSH
