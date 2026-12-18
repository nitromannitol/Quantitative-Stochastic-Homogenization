import Mathlib
import QSHAudit.Vocabulary.EllipticRegularity.Parabolic.ParabolicDef
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Probability.RandomField
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppE.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 9.1

Armstrong–Kuusi–Mourrat, Theorem 9.1, as stated in the library by `QSH.theorem_9_1`. The statement
is copied from the library. The definitions it uses are copied into the vocabulary files imported
above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the same
statement from the library, and the comparator checks that the two statements agree, definitions
included.
-/

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

namespace QSH

/-- **Theorem 9.1**: `theorem_9_1_of_inputs` with Lemmas 9.6 and 9.9 supplied (`lemma_9_6`,
`lemma_9_9`). -/
theorem _root_.QSHAudit.Theorem9_1.theorem_9_1 : theorem_9_1_statement :=
  sorry

end QSH
end
