import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements

/-!
# (8.60) of Lemma 8.19 for the data of Section 9.2 (open input, batch b25)

Armstrong–Kuusi–Mourrat, Lemma 8.19, AKM.txt 20338-20375 (statement (8.60)), with the scale `X_σ`
of Remark 8.14, AKM.txt 19935-19955. Used in the proof of Lemma 9.19: (9.91) (AKM.txt 23831),
(9.98) (AKM.txt 23950-23965) and (9.100) (AKM.txt 24000-24016): "Each term appearing in (9.87) is a
convolution with the parabolic Green function P(t + s − t′, x, ·), or its gradient, and can thus
be estimated using Lemma 8.19" (AKM.txt 23792-23794).

`greenConvolution_8_19` is the form (8.60) takes for the data of Section 9.2 (`IsGreenFunctionData`),
as `greenScale_8_76` (`Lemma918Of.lean`) is for (8.76). Open input (b25): a hypothesis of the
Lemma 9.19 files, to be derived from `lemma_8_19_statement` later. No proof here.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **(8.60) of Lemma 8.19 for the data of Section 9.2** (AKM.txt 20338-20375, with the scale `X_σ` of Remark 8.14,
AKM.txt 19935-19955): for every `σ ∈ (0, d)` there is, for every law with Green function data, a random 1-Lipschitz scale
`X ≥ 1` with `X(y) ≤ O_σ(C₀)` such that, almost surely, for every `x, y`, `t > 0`, `s ≥ X(y)²` and measurable `g`,
`(Φ(s/β, ·) ∗ (|g| (|P(t, x, ·)| + t^{1/2}|∇_yP(t, x, ·)|)))(y) ≤ C (t + s)^{−d/2} exp(−α|x − y|²/(4(t + s))) Γ_p[g]`.
To be derived from `lemma_8_19_statement` with Theorem 8.7 and Remark 8.14 (the scale), Proposition E.1 (the Nash–Aronson
bound and (E.8), with `α₁ ∈ (β, Λ⁻¹)`), the interior regularity of the Green function (`IsParabolicGreenRegular`) and the
uniqueness of the parabolic Green function; for `Λ = 1` (`a = Id`), `X ≡ 1`. Not a named input. Open input (b25). -/
def greenConvolution_8_19 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) d, ∃ C₀ : ℝ, 0 < C₀ ∧
    ∃ C : ℝ≥0∞ → ℝ → ℝ → ℝ, (∀ p α β, 0 < C p α β) ∧
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∃ X : Vec d → CoefficientField d Λ → ℝ,
        Measurable (fun q : Vec d × CoefficientField d Λ => X q.1 q.2) ∧
        (∀ a x, 1 ≤ X x a) ∧ (∀ a x z, |X x a - X z a| ≤ euclideanNorm (x - z)) ∧
        (∀ y, OsBound P (X y) σ C₀) ∧
        ∀ (p : ℝ≥0∞) (α β : ℝ), 2 ≤ p → 0 < α → α < β → β < Λ⁻¹ →
          ∀ᵐ a ∂P, ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y a ^ 2 ≤ s →
            ∀ g : Vec d → ℝ, Measurable g →
              ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
                  (|G a t x z| + Real.sqrt t * euclideanNorm (DyG a t x z))) ≤
                ENNReal.ofReal (C p α β * (t + s) ^ (-(d : ℝ) / 2) *
                    Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
                  lemma819Gamma p α β t s x y g

end QSH
