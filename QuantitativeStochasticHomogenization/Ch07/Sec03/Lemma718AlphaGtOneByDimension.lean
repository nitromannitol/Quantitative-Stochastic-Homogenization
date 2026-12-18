import QuantitativeStochasticHomogenization.Ch07.Sec03.Lemma718AlphaGtOne
import QuantitativeStochasticHomogenization.Ch07.Sec03.Section73InputThreeLe
import QuantitativeStochasticHomogenization.Ch07.Sec03.Section73InputTwo

/-!
# The random form of Lemma 7.18 for `α > 1` in each dimension

Armstrong–Kuusi–Mourrat, Section 7.3, (7.46)–(7.48). The reduction to `α = 1`
applies to the dimensional forms of the stochastic input. In dimension two
the sharp planar estimates (4.7) and (6.16) are supplied as hypotheses.
-/

namespace QSH

/-- **Lemma 7.18, the random form, for `α > 1` and `d ≥ 3`**. α > 1 by the reduction to α = 1
(the print's own reduction in Theorem 6.11, p. 264). -/
theorem lemma718RandomGtOneAt_of_three_le {d : ℕ} {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    lemma718RandomGtOneAt d Λ :=
  lemma718RandomGtOneAt_of_lemma718RandomAt (lemma718RandomAt_of_three_le hd hΛ)

/-- **Lemma 7.18, the random form, for `α > 1` and `d = 2`**, from (4.7) with `log^{1/2}`
(p. 124) and (6.16) (p. 250). α > 1 by the reduction to α = 1 (the print's own
reduction in Theorem 6.11, p. 264). -/
theorem lemma718RandomGtOneAt_two_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    lemma718RandomGtOneAt 2 Λ :=
  lemma718RandomGtOneAt_of_lemma718RandomAt (lemma_7_18_random_d2_of h47 h616 hΛ)

end QSH
