import QuantitativeStochasticHomogenization.Ch01.Sec05.LipschitzTheorem117

/-!
# Theorem 1.17: the proof

Proves the statement of `Challenge.lean` by the library theorem
`QSH.TwoScale.theorem_1_17_of_isLipschitzDomain`.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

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
  QSH.TwoScale.theorem_1_17_of_isLipschitzDomain hd hΛ hUL hU hδ

end TwoScale
end QSH
end
