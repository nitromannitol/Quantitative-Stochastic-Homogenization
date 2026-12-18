import Mathlib
import Homogenization.Ambient.Basic
import Homogenization.Probability.RandomField
import Homogenization.Sobolev.H1.OriginCubeSymmetry
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.H1.GradientProjection
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Sec01EnergyQuantityJ1
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Steps`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Steps`
that the challenge statements use, copied from the library source with their context. This file
imports Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other
files of this folder.
-/

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The vector `(p, q) ∈ ℝ^{2d}`. -/
def pairVec (p q : Vec d) : Fin (d + d) → ℝ := Fin.append p q

/-- The quadratic form `Q(p, q) = ½ (p, q)·Q(p, q)` of a `2d × 2d` matrix (5.75). -/
def quadFormValue (M : Fin (d + d) → Fin (d + d) → ℝ) (p q : Vec d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, pairVec p q i * M i j * pairVec p q j

/-- **A Gaussian quadratic form on `ℝ^d × ℝ^d`**, given by the law `μ` of its random symmetric
`2d × 2d` matrix: the entries form a centred Gaussian vector and the matrix is almost surely
symmetric (Section 5.4, before Proposition 5.25). -/
def IsGaussianQuadraticForm (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)) : Prop :=
  IsGaussian (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) ∧
    (∀ i j, ∫ M, M i j ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) = 0) ∧
    ∀ᵐ M ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)), ∀ i j, M i j = M j i

variable {Λ : ℝ}

/-- The left side of (5.72): `r^{d/2} ⨍_{□_r(z)} (J₁(Φ_{x,r^η}, p, q) - E[J₁(Φ_{x,r^η}, p, q)]) dx`. -/
def j1CubeFluctuation (P : Measure (CoefficientField d Λ)) (η r : ℝ) (z p q : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ⨍ x in cube z r,
    (J1Heat a x (r ^ η) p q - ∫ a', J1Heat a' x (r ^ η) p q ∂P) ∂volume

/-- (5.72) jointly over finitely many `(p, q)`: for every `η ∈ [η₁, 1)`, `z ∈ ℝ^d` and
`(p_k, q_k)_{k < n}`, the vector of the left sides of (5.72) converges in law, as `r → ∞`, to
`(Q(p_k, q_k))_k` with `Q` of law `μ`. -/
def IsJ1QuadraticLimit (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P] (η₁ : ℝ)
    (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)) : Prop :=
  ∀ η : ℝ, η₁ ≤ η → η < 1 → ∀ (z : Vec d) (n : ℕ) (p q : Fin n → Vec d),
    TendstoInDistribution
      (fun (r : ℝ) (a : CoefficientField d Λ) (k : Fin n) =>
        j1CubeFluctuation P η r z (p k) (q k) a)
      atTop (fun M k => quadFormValue M (p k) (q k)) (fun _ => P)
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))

end QSH
