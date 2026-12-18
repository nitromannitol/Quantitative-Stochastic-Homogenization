import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppB.DefinitionB1`

The declarations of the module `QuantitativeStochasticHomogenization.AppB.DefinitionB1` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open Set Filter

open scoped NNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The `d - 1` coordinates `(y_j)_{j ≠ i}` of `y ∈ ℝ^d`. -/
def coordsExcept (i : Fin d) (y : Vec d) : {j : Fin d // j ≠ i} → ℝ := fun j => y j

/-- `C^{k,α}` regularity on a set, using the ordinary derivatives of the ambient function.
On an open set these derivatives depend only on the restriction of the function to the set. -/
def IsCkAlphaOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (α : ℝ≥0)
    (γ : E → ℝ) (s : Set E) : Prop :=
  ContDiffOn ℝ k γ s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k γ) s

/-- **Definition B.1 (`C^{k,α}` domain).** Every boundary point has a one-sided orthogonal
chart with a `C^{k,α}` graph on an open set of horizontal coordinates. -/
def IsCkAlphaDomain (k : ℕ) (α : ℝ≥0) (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsConnected U ∧
    ∀ x ∈ frontier U, ∃ N : Set (Vec d), IsOpen N ∧ x ∈ N ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
        (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (W : Set ({j : Fin d // j ≠ i} → ℝ)),
        IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
        IsCkAlphaOn k α γ W ∧
        U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- **Definition B.1 (Lipschitz domain).** A `C^{0,1}` domain. -/
def IsLipschitzDomain (U : Set (Vec d)) : Prop :=
  IsCkAlphaDomain 0 1 U

end QSH
