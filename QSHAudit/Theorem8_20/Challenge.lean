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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 8.20

Armstrong–Kuusi–Mourrat, Theorem 8.20, as stated in the library by `QSH.theorem_8_20`. The statement
is copied from the library. The definitions it uses are copied into the vocabulary files imported
above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the same
statement from the library, and the comparator checks that the two statements agree, definitions
included.
-/

namespace QSH

/-- **Theorem 8.20** (homogenization of the parabolic Green function): `theorem_8_20_of_E1` with
Proposition E.1 (`propositionE1_holds`). (3.85) from the printed Lemma 3.17, (6.13) by the
printed route of Proposition 6.2; known inputs still on the high-contrast route: see
CORRESPONDENCE.md, section
'Lemma 3.17, Lemma 6.1 and Proposition 6.2: sublinearity of the correctors'. -/
theorem _root_.QSHAudit.Theorem8_20.theorem_8_20 : theorem_8_20_statement :=
  sorry

end QSH
