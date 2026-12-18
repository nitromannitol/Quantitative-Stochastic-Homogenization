import Mathlib
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 7.1

Armstrong–Kuusi–Mourrat, Theorem 7.1, as stated in the library by `QSH.theorem_7_1`. The statement
is copied from the library. The definitions it uses are copied into the vocabulary files imported
above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the same
statement from the library, and the comparator checks that the two statements agree, definitions
included.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Departure from the printed proof (erratum E-f): p. 276 prints `p ∈ [2, ∞)`; (7.4) at `p = 2` does not hold
with a constant independent of `ε` (CORRESPONDENCE.md, Section 7.1), and Lemma 7.6 needs `p > 2`.
Here `p ∈ (2, ∞)`.

Departure from the printed proof (erratum E-g): (7.5) (pp. 276, 287) is printed with `C` on
`‖∇u^ε‖²_{L̲²(B_1)}` and `Y_{ε,s} = O_s(C)` on the second term. The Hölder display puts the factor
`‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` on both terms, and `X ≤ O_{sd/2}(C)` gives `X^d ≤ O_{s/2}(C)` (Lemma A.4
keeps the exponent), not `O_s(C)`. Here `Y_ε ≤ O_{s/2}(C)` multiplies both terms.

**Theorem 7.1** (7.4)-(7.5), the printed form (`theorem_7_1_statement`): the deterministic
forms `theorem_7_1_maximal`, `theorem_7_1_mollified` applied to `a(·/ε)` with the scale
`ε X(·/ε)`, and `Y_ε = C ‖X(·/ε)^d‖_{L̲^m(B_{1/2})} ≤ O_{s/2}(C')`. -/
theorem _root_.QSHAudit.Theorem7_1.theorem_7_1 : theorem_7_1_statement :=
  sorry

end QSH
end
