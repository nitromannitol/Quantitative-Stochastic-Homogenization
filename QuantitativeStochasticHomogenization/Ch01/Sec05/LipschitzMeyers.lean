import QuantitativeStochasticHomogenization.AppC.LipschitzMeyers
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers

/-!
# The Meyers estimate (1.62) on bounded Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, the estimate (1.62) of the proof of Theorem 1.17, for a bounded Lipschitz domain `U`
(`meyers_constantCoefficient_of_isLipschitzDomain`): there are `δ(U, d, Λ) > 0` and `C(U, d, Λ)`
such that every solution `u ∈ w + H¹₀(U)` of `-∇·(A∇u) = 0`, `A` a constant matrix with
`Id ≤ A ≤ Λ Id`, satisfies `‖∇u‖_{L̲^{(2+δ)∧p}(U)} ≤ C ‖∇w‖_{L̲^{(2+δ)∧p}(U)}`. It is
Theorem C.7 for Lipschitz domains (`theorem_C_7_of_isLipschitzDomain`) for the constant field
`x ↦ A` (`constantCoefficientField`) and vanishing data `f = 0`, `F = 0`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **(1.62) on bounded Lipschitz domains**: for `d ≥ 2` and a Lipschitz domain `U ⊆ B_R`, there
are `δ > 0` and `C` such that, for `p > 2`, every constant symmetric matrix `A` with
`Id ≤ A ≤ Λ Id`, `w ∈ W^{1,p}(U)` of gradient `G` and every solution `u` of `-∇·(A∇u) = 0` in `U`
with `u - w ∈ H¹₀(U)`, of gradient `g`,
`‖∇u‖_{L̲^{(2+δ)∧p}(U)} ≤ C ‖∇w‖_{L̲^{(2+δ)∧p}(U)}`. -/
theorem meyers_constantCoefficient_of_isLipschitzDomain (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) {R : ℝ} (hR : 0 < R) (hUR : U ⊆ ball 0 R) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 2 < p → ∀ A : Mat d, A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (u w : Vec d → ℝ) (g G : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal p) w G →
      H01 U (fun x => u x - w x) (fun x => g x - G x) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal C * PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p))
          (fun x => euclideanNorm (G x)) := by
  obtain ⟨δ, C, hδ, hC, h⟩ := theorem_C_7_of_isLipschitzDomain hd hΛ hU hR hUR
  refine ⟨δ, C, hδ, hC, fun p hp A hA hA0 hA1 u w g G hw hu hdiv => ?_⟩
  have hUt : volume U ≠ ⊤ :=
    measure_ne_top_of_subset hUR (volume_ball_ne_top' 0 R)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have key := h p hp (constantCoefficientField A hA hA0 hA1) u w g G (fun _ => 0) (fun _ => 0)
    hw hu (memLp_const 0) (fun _ => memLp_const 0)
    (by rw [negativeSobolevOneNorm_zero_zero]; exact ENNReal.zero_ne_top)
    (by
      convert hdiv using 1
      · funext x
        simp [constantCoefficientField]
      · funext x
        simp)
  rwa [negativeSobolevOneNorm_zero_zero, add_zero] at key

end QSH
