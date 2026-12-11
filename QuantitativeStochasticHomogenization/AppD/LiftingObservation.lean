import QuantitativeStochasticHomogenization.AppD.PropositionD5Fractional
import QuantitativeStochasticHomogenization.AppD.PropositionD1Integer

/-!
# Appendix D: the observation of the proof of Proposition D.5 (named input)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D. The proof of Proposition D.5 (AKM.txt 30018-30020) begins: "We simply observe that
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C ‖u‖_{L^q(ℝ^d)} + ‖∇^k u‖_{W^{α−k,q}(ℝ^d)}`." The book does not prove
it; it is part of the heat kernel characterization of Sobolev spaces which the book cites from
Triebel [127] (Theorems 1.8.1, 1.8.3; AKM.txt 29108-29109, 29115-29118), of which Proposition
D.5 is the reverse half (AKM.txt 29993-29996). Ruling D5-obs (lc-coord2, 2026-12-11): the
observation is a named input, `liftingObservation_statement`, with exactly the content of the
hypotheses of the `α ∈ ℕ` and `α ∉ ℕ` cases of Proposition D.5 (`propositionD5_integer_of_lifting`,
`propositionD5_fractional_of_lifting`), no stronger, except in the class of `u` (ruling
R-st-lift-class, lc-coord2, 2026-12-11; reading 3).

Statement only, no proof.

* `integerSobolevFamilyNorm m q G`: the norm (B.1) of `W^{m,q}(ℝ^d)` of `u` given with its weak
  derivatives `G` (`IsSobolevFamilyLp q m u G`, `G [] = u`), along lists of coordinates:
  `∑_{j ≤ m} ∑_{|w| = j} ‖G w‖_{L^q(ℝ^d)}`. It is the first summand of
  `fractionalSobolevFamilyNorm` (AppD/PropositionD5Fractional.lean), the norm (B.3).
* `liftingObservation_statement d`: the observation, integer form (`α ∈ ℕ`) and fractional form
  (`α = m + β`, `β ∈ (0, 1)`), as one conjunction.

Reading choices:
1. `‖∇^k u‖_{W^{α−k,q}(ℝ^d)}`, the norm of the tensor `∇^k u`, is read as the sum over the `d^k`
   words `w` of length `k` of the norms of the distributions `∂_w u` in `W^{α−k,q}(ℝ^d)`, the norm
   (B.4): for `α ∈ ℕ`, `negativeIntegerSobolevNormDistrib (k − α) q {w} (fun _ => u)` (the
   distribution `∂_w u` in the class of Remark B.6, `S = {w}`, `f_w = u`, as in
   `propositionD1_integer_lower`); for `α = m + β ∉ ℕ`,
   `negativeFractionalSobolevNormDeriv (k − m − 1) (1 − β) q w u`
   (`α − k = −((k − m − 1) + (1 − β))`).
2. The printed `C` multiplies only `‖u‖_{L^q}`; here one `C₀` multiplies the whole right-hand side.
   This is weaker than the printed form (take `C₀ = max C 1`), as in the hypothesis `hlift` of
   `propositionD5_fractional_of_lifting`.
3. "For every `u ∈ W^{α,q}(ℝ^d)`" (AKM.txt 29998): `u ∈ W^{⌊α⌋,q}(ℝ^d)` given with its weak
   derivatives (`IsSobolevFamilyLp q ⌊α⌋ u G`), and the left-hand side the norm (B.1)/(B.3) of
   the family, `∞` allowed: for `u ∉ W^{α,q}(ℝ^d)` the inequality says that the right-hand side
   is infinite. This is the class of `propositionD5_fractional_of_lifting`. Mark (ruling
   R-st-lift-class): stronger than printed in the class (fractional case: u ranges over
   W^{⌊α⌋,q}; the printed sentence assumes u ∈ W^{α,q}); the constant's dependence C₀(k, α, q, d)
   is as printed (one C₀ on the whole right side, weaker than printed: reading 2).
4. Binders as in Proposition D.5 (AKM.txt 29997-29998): `q ∈ (1, ∞)`, `k ∈ ℕ`, `α ∈ (0, ∞)` with
   `α < k`, then the constant `C₀(k, α, q, d)`, then `u`. `α ∈ (0, ∞) ∩ ℕ`: `α : ℕ`, `1 ≤ α`.
   `α ∈ (0, ∞) \ ℕ`: `α = m + β`, `m : ℕ`, `β ∈ (0, 1)`; `α < k` is written `m < k`, which is
   equivalent for `β ∈ (0, 1)` and `k ∈ ℕ`.
5. One definition, a conjunction of the two forms: the observation is one sentence of the book,
   for both cases of Proposition D.5; each `_of_lifting` theorem uses one conjunct.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The norm (B.1) of `W^{m,q}(ℝ^d)` of `u` given with its weak derivatives `G` (`G [] = u`):
`∑_{j ≤ m} ∑_{|w| = j} ‖G w‖_{L^q(ℝ^d)}`, with the derivatives along lists of coordinates (the
first summand of `fractionalSobolevFamilyNorm`). -/
def integerSobolevFamilyNorm (m : ℕ) (q : ℝ) (G : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin d,
    eLpNorm (G (List.ofFn w)) (ENNReal.ofReal q) volume

/-- Open input: the observation cited from Triebel [127] (Theorems 1.8.1, 1.8.3; AKM 29115-29118,
29994-29996).

**The observation of the proof of Proposition D.5** (AKM.txt 30018-30020): for `q ∈ (1, ∞)`,
`k ∈ ℕ` and `α ∈ (0, ∞)` with `α < k`, there is `C₀(k, α, q, d)` such that for every `u`,
`‖u‖_{W^{α,q}(ℝ^d)} ⩽ C₀ (‖u‖_{L^q(ℝ^d)} + ∑_{|w| = k} ‖∂_w u‖_{W^{α−k,q}(ℝ^d)})`.
First conjunct `α ∈ ℕ` (the norm (B.1), `integerSobolevFamilyNorm`; `∂_w u` in `W^{−(k−α),q}`,
`negativeIntegerSobolevNormDistrib`); second conjunct `α = m + β`, `β ∈ (0, 1)` (the norm (B.3),
`fractionalSobolevFamilyNorm`; `∂_w u` in `W^{−((k−m−1)+(1−β)),q}`,
`negativeFractionalSobolevNormDeriv`). `u` ranges over `W^{⌊α⌋,q}(ℝ^d)` with its weak derivatives
`G`; for `u ∉ W^{α,q}(ℝ^d)` the inequality says that the right-hand side is infinite: stronger than
printed in the class (fractional case: u ranges over W^{⌊α⌋,q}; the printed sentence assumes u ∈
W^{α,q}); the constant's dependence C₀(k, α, q, d) is as printed (one C₀ on the whole right side,
weaker than printed: reading 2) (ruling R-st-lift-class). The second
conjunct at `(q, k, m, β)` is the hypothesis `hlift` of `propositionD5_fractional_of_lifting`; the
first at `(q, k, α)` is that of `propositionD5_integer_of_lifting`. -/
def liftingObservation_statement (d : ℕ) : Prop :=
  (∀ q : ℝ, 1 < q → ∀ k : ℕ, ∀ α : ℕ, 1 ≤ α → α < k →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q α u G →
      integerSobolevFamilyNorm α q G ≤ ENNReal.ofReal C₀ *
        (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d,
            negativeIntegerSobolevNormDistrib (k - α) q {List.ofFn w} (fun _ => u))) ∧
  (∀ q : ℝ, 1 < q → ∀ k : ℕ, ∀ m : ℕ, ∀ β : ℝ, 0 < β → β < 1 → m < k →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u G →
      fractionalSobolevFamilyNorm m β q G ≤ ENNReal.ofReal C₀ *
        (eLpNorm u (ENNReal.ofReal q) volume +
          ∑ w : Fin k → Fin d, negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q
            (List.ofFn w) u))

end QSH
