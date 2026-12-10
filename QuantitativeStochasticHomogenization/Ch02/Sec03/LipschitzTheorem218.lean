import QuantitativeStochasticHomogenization.Ch01.Sec05.LipschitzTheorem117
import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem218

/-!
# Theorem 2.18 on bounded Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.3, Theorem 2.18 for a Lipschitz domain `U ⊆ □_0` (`theorem_2_18_of_isLipschitzDomain`):
the statement of `theorem_2_18` with the convexity and openness of `U` replaced by
`IsLipschitzDomain U`. The proof is `theorem_2_18_of_theorem_1_17` applied to
`theorem_1_17_of_isLipschitzDomain`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 2.18**, (2.72), for `d ≥ 2`, `Λ > 1` and a Lipschitz domain `U ⊆ □_0`:
for every `δ > 0` there is `β > 0` such that for every `s ∈ (0, d)` there is `C < ∞` with, for
every law satisfying (0.10)–(0.11), a random variable `0 ≤ X ≤ O₁(C)` (so `X = O₁(C)`, (2.70))
such that, for almost every coefficient field `a`, every `ε ∈ (0, 1]`, every
`f ∈ W^{1,2+δ}(U)` of gradient `∇f` and the solutions `u^ε, u ∈ f + H¹₀(U)` of (2.71),
`‖u^ε - u‖²_{L̲²(U)} + ‖∇u^ε - ∇u‖²_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖²_{Ĥ̲⁻¹(U)}
+ ‖½∇u^ε·a(·/ε)∇u^ε - ½∇u·ā∇u‖_{W̲^{-2,1}(U)} ≤ C ‖∇f‖²_{L̲^{2+δ}(U)} (ε^{β(d-s)} + X ε^s)`.

ROUTE DEVIATION (erratum E-1.62-delta0, approved 2026-12-10T03:54Z): (1.62) (AKM 3083-3086)
prints the Meyers exponent `δ₀(d, Λ)` citing Theorem C.7, which gives `δ(U, d, Λ)` (AKM 29007);
so `δ₀ = δ₀(U, d, Λ)` and `β(δ, U, d, Λ)` is chosen after `U` (the print: `β(δ, d, Λ)`,
AKM 4944). A `U`-independent exponent for constant coefficients is a standard result outside the
book, not formalized; on the class `G_η` the printed order is used for Lemma 3.31. -/
theorem theorem_2_18_of_isLipschitzDomain (hd : 2 ≤ d) (hΛ : 1 < Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
        ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => (homogenizedMatrix P).mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
            vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
            vectorHatNegativeSobolevNorm U
              (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (g x)) ^ 2 +
            negativeSobolevTwoNorm (ENNReal.ofReal 1) U (fun x =>
              (1 / 2 : ℝ) * dot (gε x) ((a (ε⁻¹ • x)).mulVec (gε x)) -
                (1 / 2 : ℝ) * dot (g x) ((homogenizedMatrix P).mulVec (g x))) ≤
          ENNReal.ofReal C *
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s) := by
  exact theorem_2_18_of_theorem_1_17 hd hΛ
    (TwoScale.theorem_1_17_of_isLipschitzDomain hd hΛ.le hUL hU hδ)

end QSH
