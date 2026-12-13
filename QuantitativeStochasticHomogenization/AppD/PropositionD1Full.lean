import QuantitativeStochasticHomogenization.AppD.PropositionD1Integer
import QuantitativeStochasticHomogenization.AppD.PropositionD1FractionalUpperStatement

/-!
# Appendix D: Proposition D.1 as one statement

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.1 (AKM.txt 29087-29106): `propositionD1_statement`, the conjunction of
the four printed inequalities, in the book's order, built from the statements on main:
the first and second inequalities of (D.1) (`propositionD1_integer_lower_statement`,
`propositionD1_integer_upper_statement`), the first inequality of (D.2) (the type of
`propositionD1_distribution`) and the second inequality of (D.2)
(`propositionD1_fractional_upper_statement`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Proposition D.1** (AKM.txt 29087-29106), verbatim:
"Let p ∈ (1, ∞) and α ∈ (0, ∞). There exists C(α, p, d) < ∞ such that for every
u ∈ W^{−α,p}(R^d), we have the following:
• If α ∈ N, then
  (1/C) ‖u‖_{W^{−α,p}(R^d)} ⩽ (∫_{R^d} (∫_0^1 (t^{α/2} |(u ∗ Φ(t, ·))(x)|)^2 dt/t)^{p/2} dx)^{1/p}
    ⩽ C ‖u‖_{W^{−α,p}(R^d)}.   (D.1)
• If α ∉ N, then
  (1/C) ‖u‖_{W^{−α,p}(R^d)} ⩽ (∫_0^1 (t^{α/2} ‖u ∗ Φ(t, ·)‖_{L^p(R^d)})^p dt/t)^{1/p}
    ⩽ C ‖u‖_{W^{−α,p}(R^d)}.   (D.2)"

Reading choices:
* The four inequalities are four conjuncts in the printed order: (D.1) left, (D.1) right,
  (D.2) left, (D.2) right; each conjunct quantifies `p`, `α` and its own constant `C(α, p, d)`
  before `u` (one common `C` is the maximum of the two; `C ≥ 0` in place of `C < ∞`, and
  `(1/C)‖u‖ ≤ X` is written `‖u‖ ≤ C X`).
* `u ∈ W^{−α,p}(R^d)` is read on the class of Remark B.6: `u = ∑_{l ∈ S} ∂^l f_l`, `S` finite,
  `f_l ∈ L^p(R^d)` (the class of every D.1 statement on main); `‖u‖_{W^{−α,p}}` is the norm
  (B.4) (`negativeIntegerSobolevNormDistrib`, `α ∈ N`) or (B.6)
  (`negativeFractionalSobolevNormDistrib`, `α = m + β ∉ N`), in `[0, ∞]`.
* `α ∈ N ∩ (0, ∞)` is `α : ℕ`, `1 ≤ α`; `α ∈ (0, ∞) \ N` is `α = m + β`, `m : ℕ`, `β ∈ (0, 1)`.
* The second inequality of (D.2) is the frozen `propositionD1_fractional_upper_statement`; its
  printed proof uses (D.25), read in the corrected form of ERRATUM E-D.25 (`besselLift_statement`).
* The third conjunct is stated with the exact type of `propositionD1_distribution` (no
  `_statement` def on main for the first inequality of (D.2)). -/
def propositionD1_statement (d : ℕ) : Prop :=
  propositionD1_integer_lower_statement d ∧
  propositionD1_integer_upper_statement d ∧
  (∀ (m : ℕ) (β : ℝ), 0 < β → β < 1 → ∀ p : ℝ, 1 < p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        negativeFractionalSobolevNormDistrib m β p S f ≤ ENNReal.ofReal C *
          (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * (m + β) / 2) / t) *
            ∫⁻ x, ‖distribHeatFlow S f t x‖ₑ ^ p) ^ (1 / p)) ∧
  propositionD1_fractional_upper_statement d

end QSH
