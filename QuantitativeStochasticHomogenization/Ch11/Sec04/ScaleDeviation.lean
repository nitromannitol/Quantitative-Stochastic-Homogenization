import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation

/-!
# The deviation of `μ` from `L̄` at a scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Lemma 11.11.

* `muDeviation P R U L = sup_{q ∈ B_R} |μ(U, q) - L̄(q)|`, the quantity estimated by (11.71).
* `muScaleDeviation P R m n L`: the average of `muDeviation P R (z + □ₙ) L` over the subcubes
  `z + □ₙ ⊆ □ₘ`, plus `muDeviation P R □ₘ L`.  It controls the contribution of the scale `3ⁿ`
  to the multiscale Poincaré inequality applied to the minimizers of `μ(□ₘ, p)`.
-/

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- **The deviation of `μ(U, ·)` from `L̄` on the ball `B_R`**: `sup_{q ∈ B_R} |μ(U, q) - L̄(q)|`,
the quantity estimated in (11.71). -/
def muDeviation (P : MeasureTheory.Measure (Lagrangian d Λ K)) (R : ℝ) (U : Set (Vec d))
    (L : Lagrangian d Λ K) : ℝ :=
  ⨆ q : originBall d R, |L.mu U q - effLagrangian P q|

/-- **The deviation at the scale `3ⁿ` in `□ₘ`**: the average of `muDeviation P R (z + □ₙ) L` over
the `3^{d(m-n)}` subcubes `z + □ₙ` of `□ₘ`, plus `muDeviation P R □ₘ L`. -/
def muScaleDeviation (P : MeasureTheory.Measure (Lagrangian d Λ K)) (R : ℝ) (m n : ℕ)
    (L : Lagrangian d Λ K) : ℝ :=
  (((3 : ℝ) ^ (m - n)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (m - n)),
      muDeviation P R (partitionCube n (m - n) z) L +
    muDeviation P R (triadicCube d m) L

end QSH
