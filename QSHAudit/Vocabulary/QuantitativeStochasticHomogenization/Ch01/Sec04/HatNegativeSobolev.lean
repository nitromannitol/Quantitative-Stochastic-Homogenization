import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev`

The declarations of the module `QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `u ∈ H¹(U)` with weak gradient `g`: `u` and `g` are in `L²(U)` and `∇u = g` weakly in `U`. -/
def H1 (U : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d) : Prop :=
  MemLp u 2 (volume.restrict U) ∧ MemLp g 2 (volume.restrict U) ∧ HasWeakGradient U u g

/-- The normalized `H¹(U)` norm `|U|^{-1/d} ‖u‖_{L̲²(U)} + ‖∇u‖_{L̲²(U)}`, (0.26). -/
def h1Norm (U : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d) : ℝ :=
  (volume U).toReal ^ ((-1 : ℝ) / d) * scalarRms volume U u + vectorRms volume U g

/-- **The normalized `Ĥ⁻¹(U)` norm** of (0.31): the norm of `v ↦ ⨍_U f v` on the unit ball of
`H¹(U)` for the normalized norm (0.26). -/
def hatNegativeSobolevNorm (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ v : {v : (Vec d → ℝ) × (Vec d → Vec d) // H1 U v.1 v.2 ∧ h1Norm U v.1 v.2 ≤ 1},
    ENNReal.ofReal |⨍ x in U, f x * v.1.1 x ∂volume|

/-- The sum of the `Ĥ⁻¹(U)` norms of the components of a vector field. -/
def vectorHatNegativeSobolevNorm (U : Set (Vec d)) (F : Vec d → Vec d) : ℝ≥0∞ :=
  ∑ j : Fin d, hatNegativeSobolevNorm U (fun x => F x j)

end QSH
