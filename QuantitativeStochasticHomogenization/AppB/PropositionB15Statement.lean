import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.AppB.BesovBoundary

/-!
# Proposition B.15, (B.10) with the Besov norm (statements)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem). The print (AKM.txt 28510-28532; the overbar
of `C^∞(Ū)` is lost in AKM.txt):

> **Proposition B.15** (Sobolev trace theorem) Let `U ⊆ ℝ^d` be a bounded Lipschitz domain,
> `α ∈ (0, ∞)` and `p ∈ (1, ∞)` be such that `α > 1/p`. The linear operator
> `C^∞(Ū) → Lip(∂U)` that restricts a smooth function on `U` to `∂U` has an extension to a
> bounded linear mapping `W^{α,p}(U) → B^{p,p}_{α−1/p}(∂U)`. That is, there exists
> `C(α, p, U, d) < ∞` and a linear operator `Tr : W^{α,p}(U) → B^{p,p}_{α−1/p}(∂U)` such that,
> for every `u ∈ W^{α,p}(U)`,
> `‖Tr(u)‖_{B^{p,p}_{α−1/p}(∂U)} ⩽ C ‖u‖_{W^{α,p}(U)}`   (B.10)
> and, for every `u ∈ C^∞(Ū)`, `Tr(u) = u on ∂U`.

Statements (as `Prop`s; nothing is proved here):

* `proposition_B_15_statement`: (B.10) with the norm on `U` (the printed form; the target);
* `proposition_B_15_rd_statement`: (B.10) with the norm on `ℝ^d` on the right (a library lemma,
  as in `proposition_B_15_lp_statement`; it follows from `proposition_B_15_statement`).

Reading choices.

* Erratum E-B15-range: the printed range `α ∈ (0, ∞)`, `α > 1/p` is corrected to
  `α ∈ (1/p, 1 + 1/p)`: for `α ≥ 1 + 1/p` the target index `α − 1/p` is `≥ 1`, outside
  Definition B.7 (`α ∈ (0, 1)`).
* `α ∈ (1/p, 1]`: the printed range is corrected by erratum E-B15-range to `α < 1 + 1/p`, and
  `α ∈ (1, 1 + 1/p)` is not stated (statement restriction, DEVIATIONS row; every use in the book
  has `α ≤ 1`). The restriction is S-B15-α≤1.
* Reason for `α ≤ 1`: the library has no `W^{1+θ,p}(U)` norm (survey item B3-1); not forced.
* `α ≤ 1` is an explicit hypothesis: for a Besov index `α − 1/p ≥ 1`, `besovSeminorm` is `0`
  (`ofReal (1 − β) = 0`), so a statement over all `α > 1/p` would silently be the `L^p` bound.
* With `α ≤ 1` and `p > 1`, the Besov index `α − 1/p` lies in `(0, 1)`, the range of
  Definition B.7.
* Difference of form: the estimate (B.10) for continuous functions, whose trace is their
  restriction; the operator Tr by density is not formalized.
* Continuous `f` on `ℝ^d` replaces `u ∈ C^∞(Ū)`; continuous functions on `Ū` extend (Tietze).
* `u ∈ W^{α,p}(U)` is not assumed: the bound is trivial when the right side is `∞`.
* For `α = 1` a weak gradient `Df` of `f` on `U` is assumed (`HasWeakGradient U f Df`).
* `‖u‖_{W^{α,p}(U)}` is read as `‖f‖_{L^p(U)} + sobolevSeminorm α p U f Df`.
* Difference of form at `α = 1`: `‖f‖_{L^p(U)} + ‖|∇f|‖_{L^p(U)}` instead of
  `∑_{|β| ≤ 1} ‖∂^β f‖_{L^p(U)}` of (B.1); `|∇f| ≤ ∑_i |∂_i f| ≤ √d |∇f|`, so the two norms are
  within `C(d)`, absorbed by the existential `C`.
* `‖Tr u‖_{B^{p,p}_{α−1/p}(∂U)}` is `besovNorm (α - 1/p) p (frontier U) f` (Definition B.7).
* The measure on `∂U` is `μH[d - 1]` of `Vec d` (supremum distance), as in the `L^p(∂V)` part;
  on every set it is within `d^{s/2}` of the Euclidean one (`AppB/BesovBoundary.lean`).
* `p ∈ (1, ∞)` as printed: `1 < p`, `p ≠ ⊤`; `C(α, p, U, d)` is chosen after `U`, `α`, `p`.

The `L^p(∂U)` part of `besovNorm` is the proved `proposition_B_15_lp` (second form, `L^p` part).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Proposition B.15 (Sobolev trace theorem), (B.10) with the Besov norm, restricted form.**
For a bounded Lipschitz domain `U`, `p ∈ (1, ∞)` and `α ∈ (1/p, 1]` there is `C(α, p, U, d)` such
that for every continuous `f` (with weak gradient `Df` on `U` if `α = 1`), whose trace on `∂U` is
its restriction,
`‖f‖_{B^{p,p}_{α−1/p}(∂U)} ≤ C (‖f‖_{L^p(U)} + [f]_{W^{α,p}(U)})`.

Differences with the print:
* `α ∈ (1/p, 1]`: the printed range is corrected by erratum E-B15-range to `α < 1 + 1/p`, and
  `α ∈ (1, 1 + 1/p)` is not stated (statement restriction, DEVIATIONS row; every use in the book
  has `α ≤ 1`) (S-B15-α≤1);
* difference of form: the estimate (B.10) for continuous functions, whose trace is their
  restriction; the operator Tr by density is not formalized;
* difference of form: at `α = 1` the norm is `‖f‖_{L^p(U)} + ‖|∇f|‖_{L^p(U)}` instead of the
  sum over derivatives of (B.1) (within `C(d)`);
* the measure on `∂U` is `μH[d - 1]` of the supremum distance. -/
def proposition_B_15_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∀ (α : ℝ) (p : ℝ≥0∞), α ≤ 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
    (α = 1 → HasWeakGradient U f Df) →
      besovNorm (α - 1 / p.toReal) p (frontier U) f ≤
        ENNReal.ofReal C * (eLpNorm f p (volume.restrict U) + sobolevSeminorm α p U f Df)

/-- **Proposition B.15, (B.10) with the Besov norm, restricted form with the norm on `ℝ^d`**, as
in `proposition_B_15_lp_statement`: for every continuous `f ∈ W^{α,p}(ℝ^d)` (with weak gradient
`Df` if `α = 1`), `‖f‖_{B^{p,p}_{α−1/p}(∂U)} ≤ C (‖f‖_{L^p(ℝ^d)} + [f]_{W^{α,p}(ℝ^d)})`.
A library lemma, not the printed form.

Differences with the print: those of `proposition_B_15_statement` (`α ∈ (1/p, 1]`: the printed
range is corrected by erratum E-B15-range to `α < 1 + 1/p`, and `α ∈ (1, 1 + 1/p)` is not stated
(statement restriction, DEVIATIONS row; every use in the book has `α ≤ 1`); difference of form:
the estimate (B.10) for continuous functions, whose trace is their restriction; the operator Tr
by density is not formalized), and the norm of `f` on `ℝ^d` on the right (at least the norm on
`U`; this form follows from `proposition_B_15_statement`). -/
def proposition_B_15_rd_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∀ (α : ℝ) (p : ℝ≥0∞), α ≤ 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
    (α = 1 → HasWeakGradient Set.univ f Df) →
      besovNorm (α - 1 / p.toReal) p (frontier U) f ≤
        ENNReal.ofReal C * (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df)

end QSH
