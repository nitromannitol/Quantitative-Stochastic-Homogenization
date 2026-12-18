import Mathlib
import QSHAudit.Vocabulary.EllipticRegularity.Parabolic.ParabolicDef
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Ambient.BlockMatrix
import QSHAudit.Vocabulary.Homogenization.Book.Ch01.FieldSpaces
import QSHAudit.Vocabulary.Homogenization.Book.Ch02.Block
import QSHAudit.Vocabulary.Homogenization.Book.Ch02.Setup
import QSHAudit.Vocabulary.Homogenization.Geometry.ConvexDomain
import QSHAudit.Vocabulary.Homogenization.Geometry.Domain
import QSHAudit.Vocabulary.Homogenization.Probability.RandomField
import QSHAudit.Vocabulary.Homogenization.Sobolev.H1.Definitions
import QSHAudit.Vocabulary.Homogenization.Sobolev.L2Ambient
import QSHAudit.Vocabulary.Homogenization.Sobolev.WeakDerivatives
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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition18
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec05.CorrectorScaling
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma22
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24Prelim
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomials
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch08.Sec04.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch08.Sec04.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

section CaloricSpaces

variable {Λ : ℝ}

/-- **`u ∈ A(Q_R)`**, p. 319: "Define, for every r ∈ (0, ∞],
A(Q_r) := { w ∈ H¹_par(Q_r) : ∂_t w − ∇ · (a∇w) = 0 in Q_r }".

Here, for `R ∈ (0, ∞)`: `u` agrees almost everywhere on `Q_R` with a weak solution
`w ∈ H¹_par(Q_R)` of `∂ₜw - ∇·(a∇w) = 0` in `Q_R` (Section 8.1 convention, `F = 0`). -/
def IsCaloricCylinder (a : CoefficientField d Λ) (R : ℝ) (u : Vec d × ℝ → ℝ) : Prop :=
  ∃ w : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0),
    IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) w (fun _ => 0) ∧
    ∀ᵐ z ∂(volume.restrict (parabolicCylinder d R)), w.toFun z = u z

/-- **The space `A_k(Q_∞)`** of Section 8.4, p. 319: "and, for every k ∈ N,
A_k(Q_∞) := { w ∈ A(Q_∞) : lim sup_{r→∞} r^{−(k+1)} ‖w‖_{L̲²(Q_r)} = 0 }".

Here: `u ∈ H¹_par,loc(Q_∞)` solves `∂ₜu - ∇·(a∇u) = 0` in `Q_∞` (that is, `u ∈ A(Q_R)` for every
`R > 0`) and `r^{-(k+1)} ‖u‖_{L̲²(Q_r)} → 0` (the `lim sup` of a nonnegative quantity is `0`).

Print slip (p. 319): Section 8.4 defines `A(Q_r)` with `w ∈ H¹_par(Q_r)` for every
`r ∈ (0, ∞]`. For `r = ∞` that would require `w ∈ L²(Q_∞)`. A caloric `w` on `Q_∞` has
`t ↦ ‖w(t, ·)‖_{L²}` nonincreasing, so `w ∈ L²(Q_∞)` forces `w = 0`, and `A_k(Q_∞) = {0}`
contradicts (8.39). The intended space is `H¹_par,loc(Q_∞)`, as in the definition of Section 8.3, which is the one used here. -/
def caloricGrowthSpace (a : CoefficientField d Λ) (k : ℕ) : Set (Vec d × ℝ → ℝ) :=
  {u | (∀ R : ℝ, 0 < R → IsCaloricCylinder a R u) ∧
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) u) atTop
      (𝓝 0)}

end CaloricSpaces

section Statements

/-- **Theorem 8.12 `(i)_k`**, (8.37), for one `k`, above a random scale. pp. 319–320:
"Theorem 8.12 (Parabolic higher regularity theory) Fix s ∈ (0, d). There exist an exponent
δ(s, d, Λ) ∈ (0, ½] and a random variable X_s satisfying the estimate X_s ⩽ O_s(C(s, d, Λ)) (8.36)
such that the following statements hold, for every k ∈ N: (i)_k There exists C(k, d, Λ) < ∞ such
that, for every u ∈ A_k(Q_∞), there exists p ∈ Ā_k(Q_∞) such that, for every R ⩾ X_s,
‖u − p‖_{L̲²(Q_R)} ⩽ C R^{−δ} ‖p‖_{L̲²(Q_R)}. (8.37)"

For `d ≥ 2`, `Λ > 1`, `s ∈ (0, d)`: there are `δ ∈ (0, ½]`, `C` and `C_X` such that for every law `P`
satisfying the standing assumptions there is a random scale `X ≥ 1` with `X ≤ O_s(C_X)` such that,
almost surely, every `u ∈ A_k(Q_∞)` has a `p ∈ Ā_k(Q_∞)` (the `ā`-caloric polynomials,
`ā = homogenizedMatrix P`) with `‖u - p‖_{L̲²(Q_R)} ≤ C R^{-δ} ‖p‖_{L̲²(Q_R)}` for every `R ≥ X`.

Differences with the print: `δ`, `C` and `X` depend on `k` (the print: one `δ(s, d, Λ)` and one
`X_s` for every `k`, the printed form being `theorem_8_12_statement`); `Λ > 1` and `X` real valued,
as the library's `theorem_3_8`; the constant `C` depends on `s` (erratum E-T38c-enlarge, as in
`theorem_8_12_statement`). -/
def parabolicStatementI (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p

/-- **Theorem 8.12, (i)–(iii) as printed** (pp. 319–320; the sentences are quoted in
`parabolicStatementI`–`III`): for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)` there are one exponent
`δ(s, d, Λ) ∈ (0, ½]`, constants `C(k, s, d, Λ)` for every `k` and `C_X`, such that for every law `P`
satisfying the standing assumptions there is one random scale `X_s ≥ 1`, `X_s ≤ O_s(C_X)`, for
which, almost surely, `(i)_k`, `(ii)_k` and `(iii)_k` hold for every `k`.

Erratum E-T38c-enlarge (the constants depend on `s`): the print has `C(k, d, Λ)` in `(i)_k` and `(iii)_k`.
The printed proof of Theorem 8.12 is that of Theorem 3.8, p. 320: "The proof of
Theorem 8.12 is almost the same as that of Theorem 3.8. With Lemma 8.11 in hand, we just needs to
replace balls by parabolic cylinders in the argument." That proof fixes `r₀ := H ∨ X_s` (3.43) and
enlarges the constants by the prefactor `H^{d/2}`, with `H` depending on `s, k, d, Λ`
(p. 83: "if X_s ⩽ H, we may simply enlarge the constant in each statement by the
prefactor H^{d/2} to obtain the result. ... in the end it can be chosen to depend only on
s, k, d, Λ"). The constants come from the same place here, so they depend on `s`, and `C` is
chosen after `s`.

Other differences with the print: `Λ > 1`; `X_s` real valued. For one `k` this implies
`parabolicStatementI`–`III` (take the same `δ`, `C k` and `X_s`). The one-scale form is proved
for Theorem 3.8 (`theorem_3_8_uniform`) and for Theorem 8.12 (`theorem_8_12`, module
`Ch08/Sec04/Theorem812UniformScale.lean`). -/
def theorem_8_12_statement (d : ℕ) (Λ s : ℝ) : Prop :=
  2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C k * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) ∧
      (∀ p ∈ caloricPolys (homogenizedMatrix P) k, ∃ u ∈ caloricGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C k * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            C k * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u)

end Statements

end QSH
