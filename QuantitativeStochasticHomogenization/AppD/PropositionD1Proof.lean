import QuantitativeStochasticHomogenization.AppD.PropositionD1FullOf
import QuantitativeStochasticHomogenization.AppD.BesselLift

/-!
# Appendix D: Proposition D.1

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.1 (AKM.txt 29087-29106).

`propositionD1 : propositionD1_statement d` for every `d`: `propositionD1_of_besselLift` applied to
`besselLift` (the corrected (D.25), ERRATUM E-D.25).
-/

namespace QSH

/-- **Proposition D.1** (AKM.txt 29087-29106): the inequalities (D.1) and (D.2), for every `d`;
`propositionD1_of_besselLift` applied to `besselLift` (the corrected (D.25), ERRATUM E-D.25). -/
theorem propositionD1 (d : ℕ) : propositionD1_statement d :=
  propositionD1_of_besselLift (besselLift d)

end QSH
