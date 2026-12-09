import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613Final
import QuantitativeStochasticHomogenization.Ch06.Sec03.Theorem611

/-!
# Theorem 6.11 and the estimate (6.52)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3: the estimate (6.52) of the boundary layer solution `v^ε` (Step 1 of the
proof of Theorem 6.11) and Theorem 6.11, the quantitative two-scale expansion for the Dirichlet
problem, in the deterministic forms `estimate_6_52_statement` and `theorem_6_11_statement`, from
Lemma 6.13 (`estimate_6_52_of_lemma_6_13`, `theorem_6_11_of_lemma_6_13`, `lemma_6_13`).
-/

namespace QSH

/-- **(6.52)**, Step 1 of the proof of Theorem 6.11, in the form `estimate_6_52_statement`. -/
theorem estimate_6_52 : estimate_6_52_statement :=
  estimate_6_52_of_lemma_6_13 lemma_6_13

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): Step 1, (6.53), the variational formulation `‖∇v‖² ≤ ∫∇v·a∇v ≤ ∫∇T·a∇T ≤ Λ‖∇T‖²` (AKM 16549-16557) replaced by the orthogonality of the pairing and Young's inequality with absorption (`Estimate652.lean`); the printed step is correct.

**Theorem 6.11** (quantitative two-scale expansion for the Dirichlet problem), in the
deterministic form `theorem_6_11_statement`. -/
theorem theorem_6_11 : theorem_6_11_statement :=
  theorem_6_11_of_lemma_6_13 lemma_6_13

end QSH
