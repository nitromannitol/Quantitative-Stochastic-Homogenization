import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise

/-!
# The gradient Gaussian free field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.1, equations (5.9)–(5.12) and Definition 5.8.

For `f ∈ L²(ℝᵈ; ℝᵈ)` and a matrix `ā`, the function `u` with `∇u ∈ L²(ℝᵈ)` solving
`-∇·ā∇u = -∇·f` in `ℝᵈ` (5.11) gives `P_ā f = ∇u`. This is stated as a relation,
`IsHelmholtzProjection ā f G`, which says that `G ∈ L²` is the weak gradient of a locally
integrable `u` with `∇·(ā∇u - f) = 0` in the sense of distributions. The space of (5.11) is the
homogeneous one: `u` itself need not be in `L²(ℝᵈ)`, and for some `f ∈ L²` no solution is. A gradient Gaussian free field associated with `ā` and `Q` is a family of real
random variables `∇(f)`, `f ∈ L²(ℝᵈ; ℝᵈ)`, linear almost surely, with `∇(f)` a centered Gaussian of
variance `∫ (P_ā f) · Q (P_ā f)` (`IsGradientGFF`).
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- `G = P_ā f` (equations (5.9)–(5.11)): `G ∈ L²(ℝᵈ)` is the weak gradient of a locally
integrable `u` which solves `-∇·ā∇u = -∇·f` in `ℝᵈ`, that is, `∇·(ā∇u - f) = 0` in the sense of
distributions. The function `u` is in the homogeneous space `Ḣ¹(ℝᵈ)`, not necessarily in
`L²(ℝᵈ)`. -/
def IsHelmholtzProjection (a : Mat d) (f G : Vec d → Vec d) : Prop :=
  ∃ u : Vec d → ℝ, HasWeakGradient Set.univ u G ∧ MemLp G 2 volume ∧
    HasWeakDivergence Set.univ (fun x => a.mulVec (G x) - f x) (fun _ => 0)

/-- A `d`-dimensional gradient Gaussian free field on `ℝᵈ` associated with `ā` and `Q`
(Definition 5.8): a family of real random variables `W f`, `f ∈ L²(ℝᵈ; ℝᵈ)`, which is linear
almost surely, the exceptional set depending on the scalar and the functions, and such that `W f`
is a centered Gaussian of variance `∫ (P_ā f) · Q (P_ā f)`, where `P_ā f` is the field `G` with
`IsHelmholtzProjection ā f G`. As in `IsVectorWhiteNoise`, each `W f` is measurable, and the
variance is the value of the integral, which is nonnegative for nonnegative `Q`. The book takes `ā`
symmetric positive definite and `Q` symmetric nonnegative; these are hypotheses on `ā` and `Q`, not
part of the predicate. -/
def IsGradientGFF {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (a Q : Mat d)
    (W : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ) : Prop :=
  (∀ f, Measurable (W f)) ∧
  (∀ (c : ℝ) f g, W (c • f + g) =ᵐ[P] c • W f + W g) ∧
  (∀ f, ∃ G : Vec d → Vec d, IsHelmholtzProjection a (fun x => (f x).ofLp) G ∧
    P.map (W f) = gaussianReal 0 (∫ x, dot (G x) (Q.mulVec (G x))).toNNReal)

end QSH.WhiteNoise
