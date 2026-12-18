import QuantitativeStochasticHomogenization.Ch11.Sec03.Theorem114

/-!
# Theorem 11.4: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_11_4`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

theorem _root_.QSHAudit.Theorem11_4.theorem_11_4 {Λ : ℝ} [NeZero d] :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ n : ℕ,
        OsBound P (fun L =>
          (⨆ p : originBall d M, |L.mu (triadicCube d n) p - effLagrangian P p|) +
            (⨆ q : originBall d M, |L.muStar (triadicCube d n) q - effLagrangianDual P q|) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s))) * (K + M) ^ 2) 1
          (C * (K + M) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
  QSH.theorem_11_4

end QSH
end
