import QuantitativeStochasticHomogenization.Ch06.Sec02.Theorem64
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69

/-!
# Theorem 6.4: quantitative two-scale expansion without boundaries

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, Theorem 6.4, (6.24).

The deterministic form `theorem_6_4_statement`, with the right side `C ε^α (1 + X_{ε,p}) ‖u‖_{W^{1+α,p}}`
(see CORRESPONDENCE.md), follows from Lemmas 6.7, 6.8 (first bound) and 6.9 (`theorem_6_4_of_lemma_6_9`).
For a law satisfying the assumptions of the book, almost every coefficient field has corrector data for
the homogenized matrix, which is symmetric with ellipticity `[1, Λ]` (`homogenizedMatrix_hypotheses_and_ae_correctorData`).
-/

namespace QSH

/-- **Theorem 6.4** (quantitative two-scale expansion), in the deterministic form `theorem_6_4_statement`. -/
theorem theorem_6_4 : theorem_6_4_statement :=
  theorem_6_4_of_lemma_6_9 lemma_6_9

end QSH
