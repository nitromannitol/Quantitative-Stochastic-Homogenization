import QuantitativeStochasticHomogenization.AppD.PropositionD1FractionalUpperStatement
import QuantitativeStochasticHomogenization.AppD.PropositionD5Fractional

/-!
# Appendix D: the corrected estimate (D.25) of the proof of Proposition D.1 (`α ∉ ℕ`)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D. Statement only (batch st-d2u, re-batch (a)), no proof.

* `besselLift_statement`: the estimate (D.25) of the printed proof, Step 2 (AKM.txt 29967-29973),
  in the form corrected by ERRATUM E-D.25 (lc-chk2): the inhomogeneous lift `(1 − Δ)^M F = u`
  with the full norm `‖F‖_{W^{2M−α,p}(ℝ^d)}`. A named input.

The printed (D.25) (`Δ^m f = u`, `f ∈ W^{2m−α,p}_loc`, the seminorm `[f]_{W^{2m−α,p}}` on the left)
is false (ERRATUM E-D.25: dilation, the seminorm is homogeneous and the norm (B.4) is not).
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

/-- Open input (ERRATUM E-D.25, lc-chk2): the corrected (D.25); the lifting property of
`W^{s,p} = B^s_{p,p}`, `s ∉ ℕ` (e.g. [128]).

**(D.25), corrected** (AKM.txt 29967-29973, Proof of Proposition D.1 for `α ∉ ℕ`, Step 2): for
`p ∈ (1, ∞)`, `α = m + β ∈ (0, ∞) \ ℕ` (`m ∈ ℕ`, `β ∈ (0, 1)`), `k ∈ ℕ` with `k > α` and `M ∈ ℕ`
(the book's `m`) with `k ≤ 2M < k + 2`, there is `C` such that every `u ∈ W^{-α,p}(ℝ^d)`, given as
`u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p(ℝ^d)` and `‖u‖_{W^{-α,p}(ℝ^d)} < ∞`, is `(1 − Δ)^M F` for
some `F ∈ W^{2M−α,p}(ℝ^d)` with `‖F‖_{W^{2M−α,p}(ℝ^d)} ≤ C ‖u‖_{W^{-α,p}(ℝ^d)}`. Here
`2M − α = n + γ` with `n = 2M − m − 1 ∈ ℕ` and `γ = 1 − β ∈ (0, 1)`: `F` is given with its weak
derivatives `G` up to the order `n` (`IsSobolevFamilyLp`), `(1 − Δ)^M F = u` is tested against
`g ∈ C_c^∞(ℝ^d)` (`∫ F (1 − Δ)^M g = ⟨u, g⟩`, `(1 − Δ)^M = ∑_{j ≤ M} (M choose j) (−1)^j Δ^j`), and
`‖F‖_{W^{n+γ,p}}` is the norm (B.3) (`fractionalSobolevFamilyNorm`). `α < k` is written `m < k`;
`d ≥ 1`. -/
def besselLift_statement (d : ℕ) : Prop :=
  0 < d → ∀ p : ℝ, 1 < p → ∀ m : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∀ k : ℕ, m < k →
    ∀ M : ℕ, k ≤ 2 * M → 2 * M < k + 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
        (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) →
        negativeFractionalSobolevNormDistrib m β p S f < ⊤ →
          ∃ (F : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
            IsSobolevFamilyLp p (2 * M - m - 1) F G ∧
            (∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
              ∫ x, F x * ∑ j ∈ Finset.range (M + 1),
                  (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g x =
                distribPairing S f g) ∧
            fractionalSobolevFamilyNorm (2 * M - m - 1) (1 - β) p G ≤
              ENNReal.ofReal C * negativeFractionalSobolevNormDistrib m β p S f

end QSH
