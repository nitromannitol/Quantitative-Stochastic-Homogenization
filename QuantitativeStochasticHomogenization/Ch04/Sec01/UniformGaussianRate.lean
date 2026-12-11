import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRatePrelim
import QuantitativeStochasticHomogenization.Ch03.Sec04.Proposition321Printed3

/-!
# Proposition 3.21 with constants chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 3.21, for `d ≥ 2` and `Λ > 1`: there are `C(τ)`, `μ(τ) > 0`, `0 < τ < d`, such that
every law satisfying (P1)–(P2) has homogenization data `S` with `GaussianCorrectorRate P S τ C(τ)
μ(τ)` (`uniformGaussianCorrectorRate`).

The proof is the printed one (`proposition_3_21_printed`, Ch03/Sec04/Proposition321Printed3.lean):
Lemma 3.17 (3.85) at `s = τ` fed into Lemma 3.22 with `β = 2d`, `k = 1` and the Gaussian
`ψ(x) = exp(−|x|²/4)`, with rate `μ(τ) = β(d − τ)`; the bounds at a centre `z` come from the lattice
point nearest to `z` by stationarity.
-/

open MeasureTheory

namespace QSH

/-- **Proposition 3.21 with constants chosen before the law**, by the printed proof
(`proposition_3_21_printed`). -/
theorem uniformGaussianCorrectorRate (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ C μ : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ) :=
  proposition_3_21_printed d hd Λ hΛ

end QSH
