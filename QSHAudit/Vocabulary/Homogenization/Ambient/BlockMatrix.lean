import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic

/-!
# Restated from `Homogenization.Ambient.BlockMatrix`

The declarations of the module `Homogenization.Ambient.BlockMatrix` that the challenge statements
use, copied from the CoarseGraining source with their context. This file imports only Mathlib and
other vocabulary files.
-/

section
namespace Homogenization

abbrev BlockCoord (d : ℕ) := Sum (Fin d) (Fin d)

abbrev FullBlockVec (d : ℕ) := BlockCoord d → ℝ

abbrev FullBlockMat (d : ℕ) := Matrix (BlockCoord d) (BlockCoord d) ℝ

def toFullBlockVec {d : ℕ} (X : BlockVec d) : FullBlockVec d
  | Sum.inl i => X.1 i
  | Sum.inr i => X.2 i

def toFullBlockMat {d : ℕ} (A : BlockMat d) : FullBlockMat d
  | Sum.inl i, Sum.inl j => A.upperLeft i j
  | Sum.inl i, Sum.inr j => A.upperRight i j
  | Sum.inr i, Sum.inl j => A.lowerLeft i j
  | Sum.inr i, Sum.inr j => A.lowerRight i j

def ofFullBlockMat {d : ℕ} (M : FullBlockMat d) : BlockMat d :=
  { upperLeft := fun i j => M (Sum.inl i) (Sum.inl j)
    upperRight := fun i j => M (Sum.inl i) (Sum.inr j)
    lowerLeft := fun i j => M (Sum.inr i) (Sum.inl j)
    lowerRight := fun i j => M (Sum.inr i) (Sum.inr j) }

def blockMatEntry {d : ℕ} (A : BlockMat d) : BlockCoord d → BlockCoord d → ℝ
  | Sum.inl i, Sum.inl j => A.upperLeft i j
  | Sum.inl i, Sum.inr j => A.upperRight i j
  | Sum.inr i, Sum.inl j => A.lowerLeft i j
  | Sum.inr i, Sum.inr j => A.lowerRight i j

def blockBasis {d : ℕ} : BlockCoord d → BlockVec d
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr i => (0, Pi.single i 1)

end Homogenization
