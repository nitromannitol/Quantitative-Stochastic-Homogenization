import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Final

/-!
# Lemma 3.32 and Theorem 3.26 (pp. 112–114)

The frozen statements `lemma_3_32_statement` and `theorem_3_26_statement`, from the proofs of
Lemma 3.29 (`Lemma329.lemma_3_29`), Lemma 3.31 (`lemma_3_31`) and the library fact L-H01
(`LipschitzDirichlet.H01_of_vanishesOnFrontierWithin`). The routes, fills and errata are those of
`Lemma332.lemma_3_32_of` and `theorem_3_26_of_lemma_3_29_3_31`.
-/

namespace QSH

/-- **Lemma 3.32** (pp. 112–114), from Lemma 3.29 and L-H01 (`Lemma332.lemma_3_32_of`).
Departure from the printed proof (errata E-3.29-gnorm and E3-32-ball): as in `Lemma332.lemma_3_32_of`. -/
theorem lemma_3_32 : lemma_3_32_statement :=
  Lemma332.lemma_3_32_of Lemma329.lemma_3_29 fun _ _ hU hUb V _ _ hV hUV hu hv =>
    LipschitzDirichlet.H01_of_vanishesOnFrontierWithin hU hUb hV hUV
      (by rwa [Set.inter_eq_right.2 (subset_closure.trans hUV)]) hv

/-- **Theorem 3.26** (p. 114: "a consequence of Lemmas 3.31 and 3.32"), from the proofs of
Lemmas 3.29 and 3.31 (`theorem_3_26_of_lemma_3_29_3_31`).
Departure from the printed proof (erratum E-3.26-bounded): as in `theorem_3_26_of_lemma_3_29_3_31`. -/
theorem theorem_3_26 : theorem_3_26_statement :=
  theorem_3_26_of_lemma_3_29_3_31 Lemma329.lemma_3_29 lemma_3_31

end QSH
