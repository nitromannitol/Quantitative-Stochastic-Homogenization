import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Restated from `PDEFoundation.Ambient.Basic`

The declarations of the module `PDEFoundation.Ambient.Basic` that the challenge statements use,
copied from the EllipticRegularityLean source with their context. This file imports only Mathlib and
other vocabulary files.
-/

section
namespace PDE

/-- The native coordinate model of `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

end PDE
