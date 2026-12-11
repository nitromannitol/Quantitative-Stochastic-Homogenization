import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinder
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements

/-!
# Lemma 3.31: the two uniform inputs, as statements

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688). The proof
of Lemma 3.31 (`Lemma331.lean`, `lemma_3_31_of_class`) takes two inputs as named hypotheses:
* `Theorem218ClassStatement`: Theorem 2.18 on the class `G_η` of rotated graph cylinders
  (`InGraphClass`), `0 ≤ η ≤ 1/8`, with `β(δ, d, Λ)` and `X` chosen before the domain;
* `BoundaryMeyersStatement`: the boundary Meyers estimate (Theorem C.7) and the Caccioppoli
  estimate with data `g`, uniform in the scale `t ≤ T(U)`.
-/

open MeasureTheory Set
open scoped Matrix
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **Theorem 2.18 on the class `G_η`** (F2f of qa-321 §5): the exponent `β(δ, d, Λ)` and the
random variable `X` are chosen before the domain `W ∈ G_η`, `W ⊆ □_0`; `0 ≤ η ≤ 1/8`. -/
def Theorem218ClassStatement : Prop :=
  ∀ (d : ℕ) (Λ η a₀ δ : ℝ), 2 ≤ d → 1 < Λ → 0 ≤ η → η ≤ 1 / 8 → 0 < a₀ → 0 < δ →
  ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ W : Set (Vec d), InGraphClass η a₀ W → W ⊆ triadicCube d 0 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p W (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 W (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence W (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
      H01 W (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence W (fun x => (homogenizedMatrix P).mulVec (g x)) (fun _ => 0) →
      ENNReal.ofReal (scalarRms volume W (fun x => uε x - u x)) ^ 2 +
          vectorHatNegativeSobolevNorm W (fun x => gε x - g x) ^ 2 +
          vectorHatNegativeSobolevNorm W
            (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (g x)) ^ 2 +
          negativeSobolevTwoNorm (ENNReal.ofReal 1) W (fun x =>
            (1 / 2 : ℝ) * dot (gε x) ((a (ε⁻¹ • x)).mulVec (gε x)) -
              (1 / 2 : ℝ) * dot (g x) ((homogenizedMatrix P).mulVec (g x))) ≤
        ENNReal.ofReal C *
          PDE.eLpMeanNormOn W (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
          ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s)

/-- **The boundary Meyers and Caccioppoli estimates, uniform in the scale** (the two displays of
the printed proof of Lemma 3.31, AKM 7679-7687): an exponent `δ(d, Λ) > 0`, and for a bounded
`C^{1,γ}` domain `U` with `0 ∈ ∂U` constants `C, T`, such that every solution `u ∈ H¹(B_t ∩ U)`,
`t ≤ T`, of `-∇·(a(·/ε)∇u) = 0` with `u = g` on `B_t ∩ ∂U` is in `W^{1,2+δ}(B_{7t/8} ∩ U)` with
`‖∇u‖_{L̲^{2+δ}(B_{7t/8} ∩ U)} ≤ C (t⁻¹ ‖u - g(0)‖_{L̲²(B_t ∩ U)} + ‖∇g‖_{L^∞(B_t ∩ ∂U)})`. -/
def BoundaryMeyersStatement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (γ : ℝ≥0) (U : Set (Vec d)), 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (a : CoefficientField d Λ) (ε t : ℝ), 0 < ε → 0 < t → t ≤ T →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 t ∩ U) u G →
      HasWeakDivergence (ball 0 t ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      IsW1p (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ)) u G ∧
      PDE.eLpMeanNormOn (ball 0 (7 / 8 * t) ∩ U) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (G x)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (t⁻¹ * scalarRms volume (ball 0 t ∩ U) (fun x => u x - g 0)) +
            ⨆ x ∈ ball (0 : Vec d) t ∩ frontier U, ENNReal.ofReal (euclideanNorm (gradient g x)))

end QSH
