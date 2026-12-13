import QuantitativeStochasticHomogenization.AppD.PropositionD1Full
import QuantitativeStochasticHomogenization.AppD.PropositionD1IntegerUpper
import QuantitativeStochasticHomogenization.AppD.PropositionD1FractionalUpper

/-!
# Appendix D: Proposition D.1 from (D.25)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.1 (AKM.txt 29087-29106).

`propositionD1_of_besselLift`: `propositionD1_statement` from the named input
`besselLift_statement` ((D.25) in the corrected form of ERRATUM E-D.25), the only input of the
second inequality of (D.2) (`propositionD1_fractional_upper_of_besselLift`); the other three
conjuncts are proved on main.
-/

namespace QSH

/-- **Proposition D.1 from (D.25)** (AKM.txt 29087-29106): given `besselLift_statement`
((D.25) in the corrected form of ERRATUM E-D.25), all four inequalities of (D.1) and (D.2) hold:
`propositionD1_integer_lower`, `propositionD1_integer_upper`, `propositionD1_distribution` and
`propositionD1_fractional_upper_of_besselLift`. -/
theorem propositionD1_of_besselLift {d : ℕ} (hB : besselLift_statement d) :
    propositionD1_statement d :=
  ⟨propositionD1_integer_lower, propositionD1_integer_upper,
    fun m _ hβ hβ1 _ hp => propositionD1_distribution m hβ hβ1 hp,
    propositionD1_fractional_upper_of_besselLift hB⟩

end QSH
