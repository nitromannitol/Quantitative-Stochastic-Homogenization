import QuantitativeStochasticHomogenization.AppD.PropositionD1Distribution

/-!
# Appendix D: Proposition D.1 (`α ∉ ℕ`), the second inequality of (D.2)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D. Statement only (batch st-d2u), no proof.

`propositionD1_fractional_upper_statement`: the second inequality of (D.2) (AKM.txt 29099-29106),
for `p ∈ (1, ∞)` and `α = m + β ∉ ℕ`,
`(∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p} ≤ C ‖u‖_{W^{-α,p}(ℝ^d)}`, on the class
of `propositionD1_distribution` (the first inequality of (D.2)): `u = ∑_{l ∈ S} ∂^l f_l`,
`f_l ∈ L^p(ℝ^d)`. The estimate (D.25) used by the printed proof is in
AppD/LaplacianLiftStatement.lean.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

/-- **Proposition D.1, the second inequality of (D.2)** (AKM.txt 29086-29106; proof, Step 2,
AKM.txt 29967-29991): for `p ∈ (1, ∞)` and `α = m + β` with `m ∈ ℕ` and `β ∈ (0, 1)`, there is
`C(α, p, d)` such that, for every `u = ∑_{l ∈ S} ∂^l f_l ∈ W^{-α,p}(ℝ^d)` with `f_l ∈ L^p(ℝ^d)`
(Remark B.6),
`(∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(ℝ^d)})^p dt/t)^{1/p} ≤ C ‖u‖_{W^{-α,p}(ℝ^d)}`.
Both sides depend only on the distribution `u`; for `‖u‖_{W^{-α,p}} = ∞` the inequality is
trivially true. The left-hand side is the right-hand side of `propositionD1_distribution`. -/
def propositionD1_fractional_upper_statement (d : ℕ) : Prop :=
  ∀ p : ℝ, 1 < p → ∀ m : ℕ, ∀ β : ℝ, 0 < β → β < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
            ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal C * negativeFractionalSobolevNormDistrib m β p S f

end QSH
