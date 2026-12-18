import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma22
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 2.4

Armstrong–Kuusi–Mourrat, Theorem 2.4, as stated in the library by `QSH.theorem_2_4`. The statement
is copied from the library. The definitions it uses are copied into the vocabulary files imported
above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the same
statement from the library, and the comparator checks that the two statements agree, definitions
included.
-/

open MeasureTheory Filter Set

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 2.4**, (2.21): for `d ≥ 2` and `Λ > 1` there is `α(d, Λ) ∈ (0, ½]` such that for every
`s ∈ (0, d)` there is `C(s, d, Λ) < ∞` with, for every law satisfying (0.10)–(0.11) and every
`n ∈ ℕ`, `|a(□_n) - ā| + |a*(□_n) - ā| ≤ C 3^{-nα(d-s)} + O₁(C 3^{-ns})`, for the Frobenius norm.
The proof is the printed one (pp. 61–62), `theorem_2_4_printed`. -/
theorem _root_.QSHAudit.Theorem2_4.theorem_2_4 (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        OsBound P (fun a =>
          frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
  sorry

end QSH
end
