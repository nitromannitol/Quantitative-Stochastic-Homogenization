import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Definition B.7: the Besov space `B^{p,p}_α(∂U)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Definition B.7. The print (AKM.txt 28380-28403):

> We also need to define the Besov space `B^{p,p}_α(∂U)`, where `∂U` is the boundary of a
> Lipschitz domain `U`. This is because we need a relatively sharp version of the Sobolev trace
> theorem for some results in Sect. 6.4. We denote the `(d − 1)`-dimensional Hausdorff measure on
> `∂U` by `σ`.
>
> **Definition B.7** (Besov space `B^{p,p}_α(∂U)`) Let `U ⊆ ℝ^d` be a Lipschitz domain,
> `α ∈ (0, 1)` and `p ∈ [1, ∞]`. The Besov `B^{p,p}_α(∂U)` seminorm is defined as
> `[v]^p_{B^{p,p}_α(∂U)} := (1 − α) ∫_{∂U} ∫_{∂U} |v(x) − v(y)|^p / |x − y|^{d−1+αp} dσ(x) dσ(y)`,
> and the Besov space `B^{p,p}_α(∂U)` by
> `B^{p,p}_α(∂U) := {v ∈ L^p(∂U) : [v]_{B^{p,p}_α(∂U)} < ∞}`.
> This is a Banach space under the `B^{p,p}_α(∂U)` norm, which is defined by
> `‖v‖_{B^{p,p}_α(∂U)} := ‖v‖_{L^p(∂U)} + [v]_{B^{p,p}_α(∂U)}`.

Defined here, for a set `Γ ⊆ ℝ^d` (to be applied to `Γ = ∂U = frontier U`):

* `besovSeminorm α p Γ v`: the seminorm `[v]_{B^{p,p}_α(Γ)}`;
* `besovNorm α p Γ v`: the norm `‖v‖_{L^p(Γ)} + [v]_{B^{p,p}_α(Γ)}`;
* `IsBesov α p Γ v`: `v ∈ L^p(Γ)` and `[v]_{B^{p,p}_α(Γ)} < ∞`;
* `besovSeminorm_const`: the seminorm of a constant is zero (`p ∈ (0, ∞)`).

Reading choices (questions for the statement review):

* The measure `σ` is `μH[d - 1]` of `Vec d`, the measure of `proposition_B_15_lp_uniform_statement`
  (`AppB/TraceStatements.lean`). It is the Hausdorff measure of the supremum distance of `Vec d`;
  the print's `σ` is the Euclidean one. On a Lipschitz graph the two are comparable with constants
  depending only on `d`, so `[v]_{B^{p,p}_α(∂U)}` changes by a factor `C(d, p)` at most; they are
  not equal. QUESTION: keep `μH[d - 1]` of `Vec d` (as the `L^p(∂V)` part of B.15 does) or define
  the Euclidean surface measure.
* The distance `|x − y|` in the kernel is the Euclidean norm `euclideanNorm (x - y)`, as in the
  seminorm (B.2), `fractionalSeminormOn`.
* `p = ∞`: the print says `p ∈ [1, ∞]` (AKM.txt 28387), but its formula has a meaning only for
  `p < ∞`, and no supremum form is printed. Only `p < ∞` is meant here: the definitions take
  `p : ℝ≥0∞` (as `eLpNorm` and `fractionalSeminormOn` do) and the formula with `p.toReal`; at
  `p = ⊤` the value is not the print's and is not to be used (every statement assumes `p ≠ ⊤`).
  QUESTION: whether `p = ∞` (an essential supremum of `|v(x) − v(y)| / |x − y|^α`, as
  `fractionalSeminormOn` does for (B.2)) is wanted.
* `α ∈ (0, 1)` and `p ≥ 1` are not built into the definitions; the statements that use them
  assume them.
* `U` is not an argument: the definitions are for any set `Γ`, and "`U` Lipschitz domain" is an
  assumption of the statements that use them with `Γ = frontier U`. Functions on `∂U` are
  functions `v : Vec d → ℝ` read on `Γ` (as the restriction of a continuous `f` in
  `proposition_B_15_lp_uniform_statement`).
* The sentence "This is a Banach space" is not formalized.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The Besov seminorm** `[v]_{B^{p,p}_α(Γ)}` of Definition B.7 (AKM.txt 28385-28394):
`[v]^p := (1 − α) ∫_Γ ∫_Γ |v(x) − v(y)|^p / |x − y|^{d−1+αp} dσ(x) dσ(y)`, with
`σ = μH[d - 1]` and `|x − y|` the Euclidean norm. Meant for `α ∈ (0, 1)`, `p ∈ [1, ∞)` and
`Γ = ∂U` with `U` a Lipschitz domain; at `p = ⊤` the value is not the print's (see the module
docstring). -/
def besovSeminorm (α : ℝ) (p : ℝ≥0∞) (Γ : Set (Vec d)) (v : Vec d → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - α) * ∫⁻ x in Γ, ∫⁻ y in Γ,
      ENNReal.ofReal (|v x - v y| ^ p.toReal /
        euclideanNorm (x - y) ^ ((d : ℝ) - 1 + α * p.toReal)) ∂μH[(d : ℝ) - 1]
    ∂μH[(d : ℝ) - 1]) ^ (1 / p.toReal)

/-- **The Besov norm** `‖v‖_{B^{p,p}_α(Γ)} := ‖v‖_{L^p(Γ)} + [v]_{B^{p,p}_α(Γ)}` of
Definition B.7 (AKM.txt 28401-28403), with `L^p(Γ)` for `σ = μH[d - 1]` restricted to `Γ`. -/
def besovNorm (α : ℝ) (p : ℝ≥0∞) (Γ : Set (Vec d)) (v : Vec d → ℝ) : ℝ≥0∞ :=
  eLpNorm v p ((μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ) + besovSeminorm α p Γ v

/-- **The Besov space** `B^{p,p}_α(Γ) := {v ∈ L^p(Γ) : [v]_{B^{p,p}_α(Γ)} < ∞}` of
Definition B.7 (AKM.txt 28397-28399), as a predicate on `v`. -/
def IsBesov (α : ℝ) (p : ℝ≥0∞) (Γ : Set (Vec d)) (v : Vec d → ℝ) : Prop :=
  MemLp v p ((μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ) ∧ besovSeminorm α p Γ v < ⊤

/-- The Besov seminorm of a constant function is zero, for `p ∈ (0, ∞)`. -/
theorem besovSeminorm_const (α : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (Γ : Set (Vec d))
    (c : ℝ) : besovSeminorm α p Γ (fun _ => c) = 0 := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp only [besovSeminorm, sub_self, abs_zero, Real.zero_rpow hpos.ne', zero_div,
    ENNReal.ofReal_zero, lintegral_zero, mul_zero]
  exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)

end QSH
