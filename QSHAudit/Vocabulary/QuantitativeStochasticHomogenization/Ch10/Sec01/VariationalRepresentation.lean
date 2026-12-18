import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch10.Sec01.VariationalRepresentation`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch10.Sec01.VariationalRepresentation` that the challenge
statements use, copied from the library source with their context. This file imports only Mathlib
and other vocabulary files.
-/

open Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Definition 10.2**: `F : ℝ^d × ℝ^d → ℝ` variationally represents `φ : ℝ^d → ℝ^d` if `F` is
convex and `F(p, q) ≥ p·q` for all `p, q ∈ ℝ^d`, with equality if and only if `q = φ(p)`. -/
def VariationallyRepresents (F : Vec d → Vec d → ℝ) (φ : Vec d → Vec d) : Prop :=
  ConvexOn ℝ Set.univ (fun z : Vec d × Vec d => F z.1 z.2) ∧ (∀ p q, dot p q ≤ F p q) ∧
    ∀ p q, F p q = dot p q ↔ q = φ p

/-- The symmetric part `(a + aᵀ)/2` of a matrix. -/
def symmetricPart (a : Mat d) : Mat d := (1 / 2 : ℝ) • (a + a.transpose)

/-- The antisymmetric part `(a - aᵀ)/2` of a matrix. -/
def antisymmetricPart (a : Mat d) : Mat d := (1 / 2 : ℝ) • (a - a.transpose)

/-- **The quadratic form (10.7)**: `A(p, q) = ½ p·s p + ½ (q - m p)·s⁻¹(q - m p)`, with `s` and `m`
the symmetric and antisymmetric parts of `a`. -/
def linearRepresentative (a : Mat d) (p q : Vec d) : ℝ :=
  (1 / 2) * dot p ((symmetricPart a).mulVec p) +
    (1 / 2) * dot (q - (antisymmetricPart a).mulVec p)
      ((symmetricPart a)⁻¹.mulVec (q - (antisymmetricPart a).mulVec p))

end QSH
