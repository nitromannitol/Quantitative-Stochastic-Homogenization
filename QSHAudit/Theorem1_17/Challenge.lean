import Mathlib
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec05.CorrectorScaling
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 1.17

Armstrong–Kuusi–Mourrat, Theorem 1.17, as stated in the library by
`QSH.TwoScale.theorem_1_17_of_isLipschitzDomain`. The statement is copied from the library. The
definitions it uses are copied into the vocabulary files imported above, which import only Mathlib.
The proof is left as `sorry`. `Solution.lean` proves the same statement from the library, and the
comparator checks that the two statements agree, definitions included.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 1.17** for `d ≥ 2` and a Lipschitz domain `U ⊆ □_0`: for every `δ > 0` there are
`β > 0` and `C < ∞` such that, for every coefficient field `a`, every constant symmetric
matrix `ā` with `Id ≤ ā ≤ Λ Id`, `ε ∈ (0, 1]`, finite-volume correctors `φ_k` of (1.55) on
`□_{m(ε)}`, `f ∈ W^{1,2+δ}(U)` of gradient `∇f`, solutions `u^ε, u ∈ f + H¹₀(U)` of
`-∇·(a(·/ε)∇u^ε) = 0` and `-∇·(ā∇u) = 0` in `U` and `r ∈ (0, 1)`, (1.59) holds,
`‖u^ε - u‖_{L̲²(U)} + ‖∇u^ε - ∇u‖_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖_{Ĥ̲⁻¹(U)} ≤
C ‖∇f‖_{L̲^{2+δ}(U)} (r^β + r^{-2-d/2} E'(ε)^{1/2})`, and
`‖½∇u^ε·a(·/ε)∇u^ε - ½∇u·ā∇u‖_{W̲^{-2,1}(U)} ≤
C ‖∇f‖²_{L̲^{2+δ}(U)} (r^β + r^{-2-d/2} E'(ε)^{1/2})`.

Departure from the printed proof (erratum E-1.62-delta0): (1.62) (p. 31)
prints the Meyers exponent `δ₀(d, Λ)` citing Theorem C.7, which gives `δ(U, d, Λ)` (p. 479);
so `δ₀ = δ₀(U, d, Λ)` and `β(δ, U, d, Λ)` is chosen after `U` (the print: `β(δ, d, Λ)`,
p. 30). A `U`-independent exponent for constant coefficients is a standard result outside the
book, not formalized; on the class `G_η` the printed order is used for Lemma 3.31. -/
theorem _root_.QSHAudit.Theorem1_17.theorem_1_17_of_isLipschitzDomain (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
      ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) → (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, IsDirichletMinimizer a (triadicCube d (triadicScale ε)) (unitVector k) (φ k) (Dφ k)) →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) +
          vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
          vectorHatNegativeSobolevNorm U
            (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (g x)) ≤
        ENNReal.ofReal C *
          PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) *
          (ENNReal.ofReal (r ^ β) + ENNReal.ofReal (r ^ (-(2 + (d : ℝ) / 2))) *
            twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)) ∧
      negativeSobolevTwoNorm (ENNReal.ofReal 1) U (fun x =>
          (1 / 2 : ℝ) * dot (gε x) ((a (ε⁻¹ • x)).mulVec (gε x)) -
            (1 / 2 : ℝ) * dot (g x) (A.mulVec (g x))) ≤
        ENNReal.ofReal C *
          PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
          (ENNReal.ofReal (r ^ β) + ENNReal.ofReal (r ^ (-(2 + (d : ℝ) / 2))) *
            twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)) :=
  sorry

end TwoScale
end QSH
end
