import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities`

The declarations of the module `QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-- **The subadditive quantity `μ(U, p)`**, (11.16): the infimum of `⨍_U L(∇u, ·)` over
`u ∈ ℓ_p + H¹₀(U)`, written `u = ℓ_p + u₀` with `u₀ ∈ H¹₀(U)` of weak gradient `g`. -/
def mu (L : Lagrangian d Λ K) (U : Set (Vec d)) (p : Vec d) : ℝ :=
  sInf {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
    E = ⨍ x in U, L.toFun (p + g x) x ∂volume}

/-- **The dual subadditive quantity `μ*(U, q)`**, (11.17): the supremum of
`⨍_U (-L(∇u, ·) + q·∇u)` over `u ∈ H¹(U)`. -/
def muStar (L : Lagrangian d Λ K) (U : Set (Vec d)) (q : Vec d) : ℝ :=
  sSup {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
    E = ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume}

end Lagrangian

end QSH
