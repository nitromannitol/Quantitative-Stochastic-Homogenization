import Mathlib
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFF`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFF` that
the challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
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

end QSH.WhiteNoise
