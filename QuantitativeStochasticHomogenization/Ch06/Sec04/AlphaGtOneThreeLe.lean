import QuantitativeStochasticHomogenization.Ch06.Sec03.AlphaGtOne
import QuantitativeStochasticHomogenization.Ch06.Sec04.Section63InputThreeLe
import QuantitativeStochasticHomogenization.Ch06.Sec04.Section64InputThreeLe
import QuantitativeStochasticHomogenization.Ch06.Sec04.AlphaGtOneSolution

/-!
# Theorem 6.11, Lemma 6.13 and Proposition 6.19 for `α > 1` and `d ≥ 3`

Armstrong-Kuusi-Mourrat, Sections 6.3 and 6.4. The random forms `lemma613RandomGtOneAt`,
`theorem611RandomGtOneAt` and `proposition619RandomGtOneAt` (`α > 1`) for `d ≥ 3` and `Λ ≥ 1`,
from the `α ≤ 1` forms for `d ≥ 3` (`lemma613RandomAt_of_three_le`,
`theorem611RandomAt_of_three_le`, `proposition619RandomAt_of_three_le`). α > 1 by the reduction
to α = 1 (the print's own reduction in Theorem 6.11, p. 264).
-/

namespace QSH

variable {d : ℕ}

/-- **Lemma 6.13, the random form, for `α > 1` and `d ≥ 3`**. α > 1 by the reduction to α = 1
(the print's own reduction in Theorem 6.11, p. 264). -/
theorem lemma613RandomGtOneAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    lemma613RandomGtOneAt d Λ :=
  lemma613RandomGtOneAt_of_lemma613RandomAt (lemma613RandomAt_of_three_le hd hΛ)

/-- **Theorem 6.11, the random form, for `α > 1` and `d ≥ 3`**. α > 1 by the reduction to
α = 1 (the print's own reduction in Theorem 6.11, p. 264). -/
theorem theorem611RandomGtOneAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    theorem611RandomGtOneAt d Λ :=
  theorem611RandomGtOneAt_of_theorem611RandomAt (theorem611RandomAt_of_three_le hd hΛ)

/-- **Proposition 6.19, the random form, for `α > 1` and `d ≥ 3`**. α > 1 by the reduction to
α = 1 (the print's own reduction in Theorem 6.11, p. 264). -/
theorem proposition619RandomGtOneAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    proposition619RandomGtOneAt d Λ :=
  proposition619RandomGtOneAt_of_proposition619RandomAt
    (proposition619RandomAt_of_three_le hd hΛ)

end QSH
