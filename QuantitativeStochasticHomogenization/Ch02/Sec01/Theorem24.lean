import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24Prelim
import QuantitativeStochasticHomogenization.Ch02.Sec02.Theorem24Printed2

/-!
# Theorem 2.4: the quantitative convergence of `a(□_n)` and `a*(□_n)` to `ā`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.1, Theorem 2.4, (2.21): for `d ≥ 2` there is `α(d, Λ) ∈ (0, ½]` such that for every
`s ∈ (0, d)` there is `C(s, d, Λ) < ∞` with, for every law satisfying (0.10)–(0.11) and every `n`,
`|a(□_n) - ā| + |a*(□_n) - ā| ≤ C 3^{-nα(d-s)} + O₁(C 3^{-ns})` (`theorem_2_4`), for the Frobenius
norm. The statement `X ≤ A + O₁(θ)` is `OsBound P (X - A) 1 θ`, as in (0.42).

The proof is the printed one (AKM 4795-4819, Section 2.2), from Proposition 2.11, Lemma A.7,
Lemma 2.7, (2.64)-(2.65) and the choice of `m`: it is `theorem_2_4_printed`
(`Ch02/Sec02/Theorem24Printed.lean`, `Ch02/Sec02/Theorem24Printed2.lean`). The lemmas used by
Proposition 2.11 and by the printed proof are in `Ch02/Sec01/Theorem24Prelim.lean`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Theorem 2.4 -/

/-- **Theorem 2.4**, (2.21): for `d ≥ 2` and `Λ > 1` there is `α(d, Λ) ∈ (0, ½]` such that for every
`s ∈ (0, d)` there is `C(s, d, Λ) < ∞` with, for every law satisfying (0.10)–(0.11) and every
`n ∈ ℕ`, `|a(□_n) - ā| + |a*(□_n) - ā| ≤ C 3^{-nα(d-s)} + O₁(C 3^{-ns})`, for the Frobenius norm.
The proof is the printed one (AKM 4795-4819), `theorem_2_4_printed`. -/
theorem theorem_2_4 (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        OsBound P (fun a =>
          frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
  theorem_2_4_printed hd hΛ

end QSH
