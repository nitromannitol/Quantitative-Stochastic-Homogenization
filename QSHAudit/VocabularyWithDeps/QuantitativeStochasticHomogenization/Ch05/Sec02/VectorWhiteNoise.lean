import Mathlib

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise`
that the challenge statements use, copied from the library source with their context. This file
imports Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other
files of this folder.
-/

open MeasureTheory ProbabilityTheory Matrix

open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

/-- A vector white noise on `ℝᵈ` with values in `ℝⁿ` and covariance matrix `Q` (Definition 5.5):
a family of real random variables `W f`, `f ∈ L²(ℝᵈ; ℝⁿ)`, which is linear almost surely, the
exceptional set depending on the scalar and the functions, and such that `W f` is a centered
Gaussian of variance `∫ f · Q f`. As in `IsScalarWhiteNoise`, each `W f` is measurable. For
a nonnegative matrix `Q` the integral is nonnegative, so the variance is its value. -/
def IsVectorWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (Q : Matrix (Fin n) (Fin n) ℝ)
    (W : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ) : Prop :=
  (∀ f, Measurable (W f)) ∧
  (∀ (a : ℝ) f g, W (a • f + g) =ᵐ[P] a • W f + W g) ∧
  (∀ f, P.map (W f) =
    gaussianReal 0 (∫ x, inner ℝ (f x) (Matrix.toEuclideanLin Q (f x))).toNNReal)

end QSH.WhiteNoise
