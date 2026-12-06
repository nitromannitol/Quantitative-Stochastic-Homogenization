import QuantitativeStochasticHomogenization.Ch10.Sec04.Theorem117General
import QuantitativeStochasticHomogenization.Ch01.Sec05.LipschitzMeyers
import QuantitativeStochasticHomogenization.Ch01.Sec05.LipschitzMultipliers

/-!
# The two-scale estimate of Theorem 1.17 on bounded Lipschitz domains, for a general field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, the estimates of the proof of Theorem 1.17 for a Lipschitz domain `U ⊆ □_0` and a
general (nonsymmetric) coefficient field, as needed in Section 10.4
(`exists_twoScale_estimate_general_of_isLipschitzDomain`): the statement of
`exists_twoScale_estimate_general_of_meyers` with the Meyers estimate (1.62) and the multipliers
supplied by `meyers_constantCoefficient_of_isLipschitzDomain` and
`exists_multipliers_of_isLipschitzDomain`, which are about symmetric constant matrices with the
ellipticity constant `Λ`; the matrix `A` enters through its symmetric part.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- **The estimates of the proof of Theorem 1.17** in real form on a Lipschitz domain
`U ⊆ □_0`, for a general coefficient field and correctors given as data: with
`F_δ = ‖∇f‖_{L̲^{2+δ}(U)}` and `Y = F_δ (r^β + r^{-2-d/2} E'(ε)^{1/2})`, the three terms of (1.59)
are at most `C Y`, `E'(ε)` and `F_δ` are finite, `u^ε, u ∈ H¹(U)` and
`‖∇u^ε‖_{L̲²(U)} + ‖∇u‖_{L̲²(U)} ≤ 2 C_e F_δ`. -/
theorem exists_twoScale_estimate_general_of_isLipschitzDomain (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ β C Ce : ℝ, 0 < β ∧ 0 ≤ C ∧ 0 ≤ Ce ∧
      ∀ (a : GeneralCoefficientField d Λ) (A : Mat d),
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, H1 (triadicCube d (triadicScale ε)) (φ k) (Dφ k)) →
      (∀ k, HasWeakDivergence (triadicCube d (triadicScale ε))
        (fun x => (a x).mulVec (unitVector k + Dφ k x)) (fun _ => 0)) →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 →
      generalTwoScaleDeviation a A ε φ Dφ ≠ ⊤ ∧
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≠ ⊤ ∧
      H1 U uε gε ∧ H1 U u g ∧
      scalarRms volume U (fun x => uε x - u x) ≤
        C * ((PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal *
          (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
            (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal)) ∧
      vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ≤
        ENNReal.ofReal (C *
          ((PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal *
          (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
            (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal))) ∧
      vectorHatNegativeSobolevNorm U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (g x)) ≤
        ENNReal.ofReal (C *
          ((PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal *
          (r ^ β + r ^ (-(2 + (d : ℝ) / 2)) *
            (generalTwoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)).toReal))) ∧
      vectorRms volume U gε ≤
        Ce * (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x))).toReal ∧
      vectorRms volume U g ≤
        Ce * (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (F x))).toReal := by
  have hd0 : 0 < d := by omega
  have hUR := subset_ball_of_subset_triadicCube_zero hd0 hU
  have hUb := isBounded_of_subset_ball hUR
  refine exists_twoScale_estimate_general_of_meyers hd hΛ hUL.1 hUL.2.1.nonempty hU hδ
    (meyers_constantCoefficient_of_isLipschitzDomain hd hΛ hUL (Nat.cast_pos.2 hd0) hUR) ?_
  obtain ⟨K, hK, hmult⟩ := exists_multipliers_of_isLipschitzDomain hd0 hΛ hUL hUb
  exact ⟨K, K, hK, hK, hmult⟩

end TwoScale

end QSH
