import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis

/-!
# Restated from `PDEFoundation.Sobolev.ClassicalLaplacian`

The declarations of the module `PDEFoundation.Sobolev.ClassicalLaplacian` that the challenge
statements use, copied from the EllipticRegularityLean source with their context. This file imports
only Mathlib and other vocabulary files.
-/

section
namespace PDE

noncomputable section

def euclideanCoordDeriv {d : ℕ} (i : Fin d) (u : Vec d → ℝ) : Vec d → ℝ :=
  fun x => fderiv ℝ u x (basisVec i)

def euclideanCoordSecondDeriv {d : ℕ} (i j : Fin d) (u : Vec d → ℝ) : Vec d → ℝ :=
  fun x => fderiv ℝ (euclideanCoordDeriv i u) x (basisVec j)

end

end PDE
