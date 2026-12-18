import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Proposition B.14 (extension theorem) at integer orders: the statement

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (pp. 469–470) at integer orders
`α = k ∈ ℕ`, `p ∈ (1, ∞)`, on bounded Lipschitz domains, as printed:
`proposition_B_14_k_statement`. See `proposition_B_14_k` in `SteinLipschitzExtension.lean`.
The book cites Stein's extension theorem [124, VI.5]. The case `k = 2`, `p = 2` on bounded convex or `C^{1,1}` domains is
`proposition_B_14_H2` (`AppB/H2Statements.lean` and its proofs).

Readings: `k = 0` is included (the print has `α ∈ [0, ∞)`); `d ≥ 2` is the standing assumption
(p. xvii), as in `proposition_B_14_H2_statement`; `Ext` is linear on all functions `Vec d → ℝ`;
`wkpNorm` sums over lists of coordinates, equivalent to (B.1) up to a factor `k!`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Proposition B.14 (extension theorem) at integer orders `α = k ∈ ℕ`** (pp. 469–470).
Let `U ⊆ ℝ^d` be a bounded Lipschitz domain, `k ∈ ℕ` and `p ∈ (1, ∞)`. There exist `C(U, k, p, d)`
and a linear operator `Ext` such that for every `u ∈ W^{k,p}(U)` (weak derivatives `g`),
`Ext u ∈ W^{k,p}(ℝ^d)` (weak derivatives `G`), `Ext u = u` a.e. in `U`, and
`‖Ext u‖_{W^{k,p}(ℝ^d)} ≤ C ‖u‖_{W^{k,p}(U)}`.

Print: "Let U ⊆ Rd be a bounded Lipschitz domain, α ∈ [0, ∞) and p ∈ (1, ∞). The restriction
operator W α, p (Rd ) → W α, p (U ) has a bounded linear right inverse. That is, there exists
C(U, α, p, d) < ∞ and a linear operator Ext : W α, p (U ) → W α, p (Rd ) such that, for every
u ∈ W α, p (U ), Ext(u) = u a.e. in U and ‖Ext(u)‖_{W α, p (Rd )} ⩽ C ‖u‖_{W α, p (U )}."

Differences with the print: only integer `α = k`; `d ≥ 2` (standing assumption); `Ext` linear on
all functions `Vec d → ℝ`, not on a.e.-classes; the norm `wkpNorm` sums over lists of coordinates
(equivalent to (B.1) up to `C(k, d)`). Reading choices and questions: the module header. -/
def proposition_B_14_k_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (k : ℕ) (p : ℝ≥0∞), 1 < p → p ≠ ⊤ →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsLipschitzDomain U →
  ∃ (C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
    ∀ (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWkp U p k u g →
    ∃ G : List (Fin d) → Vec d → ℝ, IsWkp Set.univ p k (Ext u) G ∧
      (∀ᵐ x ∂(volume.restrict U), Ext u x = u x) ∧
      wkpNorm Set.univ p k G ≤ ENNReal.ofReal C * wkpNorm U p k g

end QSH
