import QuantitativeStochasticHomogenization.AppC.GlobalMeyers
import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity

/-!
# Global Meyers estimate on bounded Lipschitz domains

The gradient estimate in Theorem C.7 of Armstrong–Kuusi–Mourrat for represented data
`h = f + div F`, with finite normalized negative Sobolev norm.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The global Meyers gradient estimate for represented forcing on a bounded Lipschitz domain. -/
theorem theorem_C_7_of_isLipschitzDomain (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) {R : ℝ} (hR : 0 < R)
    (hUR : U ⊆ ball 0 R) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 2 < p → ∀ (a : CoefficientField d Λ)
      (u w : Vec d → ℝ) (g G : Vec d → Vec d) (f : Vec d → ℝ) (F : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal p) w G →
      H01 U (fun x => u x - w x) (fun x => g x - G x) →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      negativeSobolevOneNorm p U f F ≠ ⊤ →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal C * (PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (G x)) +
          negativeSobolevOneNorm (min (2 + δ) p) U f F) := by
  have hUb : Bornology.IsBounded U := (isBounded_ball 0 R).subset hUR
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  obtain ⟨c, hc, hc1, hden⟩ := hasBoundaryDensity_of_isLipschitzDomain hU hUb (2 * R)
  exact theorem_C_7_of_boundaryDensity hd hΛ hU.1 hU0 hR hUR hc hc1 hden

end QSH
