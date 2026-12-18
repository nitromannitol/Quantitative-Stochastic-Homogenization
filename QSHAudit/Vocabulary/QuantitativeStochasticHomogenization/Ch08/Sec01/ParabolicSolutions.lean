import Mathlib
import QSHAudit.Vocabulary.EllipticRegularity.Parabolic.ParabolicDef
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.ClassicalLaplacian
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions`

The declarations of the module `QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The parabolic cylinder** `Q_r = I_r × B_r` with `I_r = (-r², 0]`, written `B_r × I_r`. -/
def parabolicCylinder (d : ℕ) (r : ℝ) : Set (Vec d × ℝ) :=
  ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0

/-- `∂ₜu = ∇·G` weakly in `I × U`: `∫ (-u ∂ₜφ + G · ∇φ) = 0` for every `C¹` test function `φ`
with compact support in `U × (I₋, I₊)`. -/
def IsParabolicFluxSolution (U : Set (Vec d)) (I : Set ℝ) (u : PDE.ParH1Function U I)
    (G : Vec d × ℝ → Vec d) : Prop :=
  ∀ φ : PDE.ParTestFunction U (interior I),
    IntegrableOn (fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ I) ∧
    ∫ z in U ×ˢ I, (-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z)) = 0

/-- **Weak solutions of (8.6)** `∂ₜu - ∇·(a∇u) = ∇·F` in `I × U`: the flux `a∇u + F` satisfies
`∂ₜu = ∇·(a∇u + F)` weakly. -/
def IsParabolicSolution {Λ : ℝ} (a : CoefficientField d Λ) (U : Set (Vec d)) (I : Set ℝ)
    (u : PDE.ParH1Function U I) (F : Vec d × ℝ → Vec d) : Prop :=
  IsParabolicFluxSolution U I u (fun z => (a z.1).mulVec (u.grad z) + F z)

end QSH
