import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderTheorem218
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331BoundaryMeyers

/-!
# Lemma 3.31

Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (3.134)-(3.136) (pp. 111–112): the frozen
statement `lemma_3_31_statement`, from Theorem 2.18 on the class `G_η`
(`theorem218ClassStatement_holds`) and the boundary Meyers estimate uniform in the scale
(`boundaryMeyers_holds`) by `lemma_3_31_of_class`.
-/

namespace QSH

/-- **Lemma 3.31** (3.134)-(3.136).

Filled gap (L331-unif): the two displays of the printed proof (p. 112) with constants
uniform in the scale `εR ≤ T(U)` (`boundaryMeyers_holds`: the chart extension of the boundary
data, the cut-off solution in `H¹₀(B_t ∩ U)`, Theorem C.7 on `B_t ∩ U` with constants depending
only on `(d, Λ)`, and the Caccioppoli inequality), and Theorem 2.18 on the class `G_η`
(`theorem218ClassStatement_holds`) on the sandwich domains of `lemma_3_31_of_class`.

Departure from the printed proof (erratum E-3.31-bc): the hypothesis `u = g on B_{εR} ∩ ∂U` is added.
Departure from the printed proof (erratum E3-31-large): the conclusion is stated for `εR ≤ T(U)`. -/
theorem lemma_3_31 : lemma_3_31_statement :=
  lemma_3_31_of_class theorem218ClassStatement_holds boundaryMeyers_holds

end QSH
