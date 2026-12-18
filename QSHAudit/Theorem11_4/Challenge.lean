import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 11.4

Armstrong–Kuusi–Mourrat, Theorem 11.4, as stated in the library by `QSH.theorem_11_4`. The statement
is copied from the library. The definitions it uses are copied into the vocabulary files imported
above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the same
statement from the library, and the comparator checks that the two statements agree, definitions
included.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Theorem 11.4**, (11.41): there is `α(d, Λ) ∈ (0, ½]` and, for each `s ∈ (0, d)`, a constant
`C(s, d, Λ) < ∞` such that, for every `K ∈ [1, ∞)`, every law `P` on `Ω` satisfying the standing
assumptions, every `M ∈ [1, ∞)` and `n ∈ ℕ`,
`sup_{p ∈ B_M} |μ(□_n, p) - L̄(p)| + sup_{q ∈ B_M} |μ*(□_n, q) - L̄*(q)|
  ≤ C 3^{-nα(d-s)} (K+M)² + O₁(C (K+M)² 3^{-ns})`.
As in `theorem_2_4`, `X ≤ A + O₁(θ)` is `OsBound P (X - A) 1 θ` (so measurability of the random
supremum is part of the conclusion).  The suprema are real `⨆` over `B_M = originBall d M`; they
are finite (quadratic bounds), so there is no junk value.

Departures: `[NeZero d]` (the book's standing assumption is `d ≥ 2`; its proof here does not use
it, so the statement is given for every `d ≥ 1`); `1 ≤ K`
is (11.4); no hypothesis on `Λ` (for `Λ < 1` the set `Ω` is empty, so `LagrangianLawHypotheses`
fails and the statement holds trivially; the Chapter 2 analogue has `1 < Λ`). -/
theorem _root_.QSHAudit.Theorem11_4.theorem_11_4 {Λ : ℝ} [NeZero d] :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ,
        OsBound P (fun L =>
          (⨆ p : originBall d M, |L.mu (triadicCube d n) p - effLagrangian P p|) +
            (⨆ q : originBall d M, |L.muStar (triadicCube d n) q - effLagrangianDual P q|) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) * (K + M) ^ 2) 1
          (C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
  sorry

end QSH
end
