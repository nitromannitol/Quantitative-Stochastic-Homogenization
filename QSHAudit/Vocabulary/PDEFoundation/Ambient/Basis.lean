import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic

/-!
# Restated from `PDEFoundation.Ambient.Basis`

The declarations of the module `PDEFoundation.Ambient.Basis` that the challenge statements use,
copied from the EllipticRegularityLean source with their context. This file imports only Mathlib and
other vocabulary files.
-/

section
namespace PDE

/-- The `i`th coordinate basis vector in the native ambient space. -/
def basisVec {d : ℕ} (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)

end PDE
