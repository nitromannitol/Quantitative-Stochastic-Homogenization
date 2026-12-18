import QuantitativeStochasticHomogenization.AppB.PropositionB13

/-!
# Proposition B.13 on `ℝ^d` with the norm, `q > p` (statement)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.13 (p. 469). No printed proof (citation [1]); standard
argument, reconstructed. This is part of the corrected statement
`proposition_B_13_statement` (bounded `U`, erratum E-B.13-bdd): the case `q > p` on `ℝ^d`, with
the norm `‖u‖_{L^p} + [u]_{W^{α,p}}` of (B.3) (`k = 0`) on the right. Nothing is proved here.

Reading choices.

* `[·]` is `fractionalSeminormOn · · univ` (Definition B.3, (B.2)), the function of
  `proposition_B_13_statement`, so that the bounded case compares seminorms on `U` and on `ℝ^d`
  with one definition.
* `u` measurable, as in `proposition_B_13_statement` (if `u ∉ L^p` the right side is `∞`).
* `1 < p < q < ∞`, `0 < β < α < 1`, `β ≤ α − d(1/p − 1/q)`; `C = C(α, β, p, q, d)`, chosen
  before `u`. The norm, not the seminorm, is on the right: on `ℝ^d` the seminorm bound fails off
  the critical line (the dilation of E-B.13-bdd).
* `q = ∞` is not in this statement (the fractional Morrey embedding).
-/

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace QSH

/-- **Proposition B.13 on `ℝ^d` with the norm, `q > p`.** For `0 < β < α < 1`,
`1 < p < q < ∞` and `β ≤ α − d(1/p − 1/q)` there is `C(α, β, p, q, d)` with
`[u]_{W^{β,q}(ℝ^d)} ≤ C (‖u‖_{L^p(ℝ^d)} + [u]_{W^{α,p}(ℝ^d)})` for every measurable `u`. -/
def proposition_B_13_whole_space_of_lt_statement : Prop :=
  ∀ {d : ℕ} {α β p q : ℝ} (_hβ0 : 0 < β) (_hβα : β < α) (_hα1 : α < 1) (_hp1 : 1 < p)
    (_hpq : p < q) (_hβ : β ≤ α - d * (1 / p - 1 / q)),
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      fractionalSeminormOn β (ENNReal.ofReal q) (univ : Set (Vec d)) u ≤
        ENNReal.ofReal C * (eLpNorm u (ENNReal.ofReal p) volume +
          fractionalSeminormOn α (ENNReal.ofReal p) (univ : Set (Vec d)) u)

end QSH
