import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian

/-!
# The effective flux and the Hölder seminorm

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4.

* `effFlux P p = D L̄(p)`: the derivative of the effective Lagrangian `L̄` of (11.39) at `p`.
* `holderSeminorm β U g`: the Hölder seminorm `[g]_{C^{0,β}(U)}` of a vector field, valued in
  `[0, ∞]`.
-/

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- **The effective flux `D L̄(p)`**, the derivative of the effective Lagrangian `L̄` of (11.39) at
`p`.  The book asserts that `L̄` is `C^{1,1}` and uniformly convex (below (11.39)), so that
`gradient (effLagrangian P)` is the genuine derivative. -/
def effFlux (P : MeasureTheory.Measure (Lagrangian d Λ K)) (p : Vec d) : Vec d :=
  gradient (effLagrangian P) p

/-- **The Hölder seminorm `[g]_{C^{0,β}(U)}`** of a vector field: the supremum over `x ≠ y` in `U`
of `|g(x) - g(y)| / |x - y|^β`, a pointwise supremum valued in `[0, ∞]` (so no finiteness is
needed; `∞` means that `g` is not Hölder on `U`). -/
def holderSeminorm (β : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ (x ∈ U) (y ∈ U) (_ : x ≠ y),
    ENNReal.ofReal (euclideanNorm (g x - g y) / euclideanNorm (x - y) ^ β)

end QSH
