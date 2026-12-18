import QuantitativeStochasticHomogenization.Ch06.Sec04.Theorem41OscillationSqrtLog
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427

/-!
# Theorem 4.1, (4.7), from Proposition 4.27

`theorem_4_1_oscillation_sqrtLog_of_estimate_4_147` at `proposition_4_27_h427` (the form (4.147)
of Proposition 4.27). The `_of_` theorem treats `Λ = 1` itself (the difference vanishes a.s.) and
uses `h427` only for `Λ > 1`.
-/

namespace QSH

/-- **Theorem 4.1, (4.7)** (`d = 2`): `theorem_4_1_oscillation_sqrtLog_statement`. -/
theorem theorem_4_1_oscillation_sqrtLog : theorem_4_1_oscillation_sqrtLog_statement :=
  theorem_4_1_oscillation_sqrtLog_of_estimate_4_147 proposition_4_27_h427

end QSH
