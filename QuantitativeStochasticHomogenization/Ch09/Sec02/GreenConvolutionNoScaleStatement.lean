import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionStatement

/-!
# (8.60) of Lemma 8.19 without the scale (FILL c95f; batch b26)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23792-23794: "Each term appearing in
(9.87) is a convolution with the parabolic Green function P(t + s − t′, x, ·), or its gradient, and
can thus be estimated using Lemma 8.19." Lemma 8.19 (8.60), AKM.txt 20338-20375, needs the weight
time `s ≥ X_σ(y)²`; in Step 1 the weight time is `t′ ∈ [t, t + s − 1]`, and `t′ < X_σ(y)²` has
positive probability; the print is silent on this regime (FILLED GAP, c95f).

`lemma_8_19_noScale_statement` is (8.60) for every `t, s > 0`, with no scale and `(t ∧ s)^{1/2}` in
place of `t^{1/2}`, by the printed proof of Lemma 8.19 with Lemma 8.2 and (E.8) in place of (8.52)
(as in (8.67), Remark 8.18, (9.9)). `greenConvolution_8_19_noScale` is its form for the data of
Section 9.2, an open input (b26) like `greenConvolution_8_19` (b25). Step 1 of Lemma 9.19 uses b25
on `{t′ ≥ X_σ(y)²}` (Lemma 8.19 as printed) and b26 on `{t′ < X_σ(y)²}` only. No proof here.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **(8.60) of Lemma 8.19 without the scale, with `(t ∧ s)^{1/2}`.** FILL (c95f) of Lemma 9.19,
Step 1 (AKM.txt 23792-23794), for the weight times `t′ < X_σ(y)²` only; source: the proof of
Lemma 8.19 (AKM.txt 20338-20603), Steps 3-4, with two replacements: in Step 3, for `R = r√s < √t/4`,
the bound (8.52) (scale needed) is replaced by Lemma 8.2 (time slices) and (E.8) at radius
`2R ≤ √t/2`, as in (8.67), Remark 8.18, (9.9); in Step 4, for `s < t`, the balls `B_{√t/4}(z)` are
replaced by `B_{√s/4}(z)`. The hypotheses of `lemma_8_19_statement` without the scale `X` and the
estimate (8.24) above it. For `d ≥ 2`, `Λ ≥ 1`, `p ∈ [2, ∞]`, `0 < α < β < α₁`, `K > 0` there is `C`
such that, for every coefficient field `a`, Green function data `P` with the Nash–Aronson bound
(8.47) and the gradient bound (E.8) (both with `α₁`, `K`), every `x, y`, every `t > 0`, `s > 0` and
every measurable `g`,
`(Φ(s/β, ·) ∗ (|g| (|P(t, x, ·)| + (t ∧ s)^{1/2} |∇_y P(t, x, ·)|)))(y)
  ≤ C Γ_p[g] (t + s)^{-d/2} exp(-α|x - y|²/(4(t + s)))`.
For `s ≥ t` it is (8.60) without the hypothesis `s ≥ X(y)²`; for `s < t` it is weaker than (8.60)
by `(s/t)^{1/2}` on the gradient term. -/
def lemma_8_19_noScale_statement : Prop :=
  ∀ (d : ℕ) (Λ α β α₁ K : ℝ) (p : ℝ≥0∞), 2 ≤ d → 1 ≤ Λ → 2 ≤ p →
    0 < α → α < β → β < α₁ → 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
    NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
    ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          lemma819Gamma p α β t s x y g

/-- **The same for the data of Section 9.2** (the form in which Step 1 of Lemma 9.19 uses it, on
`{t′ < X_σ(y)²}` only, beside `greenConvolution_8_19`, b25, on `{t′ ≥ X_σ(y)²}`):
`greenConvolution_8_19` with the scale removed (`s > 0` instead of `s ≥ X(y)²`, no `σ`, no `X`) and
`(t ∧ s)^{1/2}` in place of `t^{1/2}`. To be derived from `lemma_8_19_noScale_statement` with
Proposition E.1, `IsParabolicGreenRegular` and the uniqueness of the parabolic Green function, as
b25 is from `lemma_8_19_statement`. Open input (b26). -/
def greenConvolution_8_19_noScale : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ C : ℝ≥0∞ → ℝ → ℝ → ℝ, (∀ p α β, 0 < C p α β) ∧
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
        ∀ (p : ℝ≥0∞) (α β : ℝ), 2 ≤ p → 0 < α → α < β → β < Λ⁻¹ →
          ∀ᵐ a ∂P, ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s →
            ∀ g : Vec d → ℝ, Measurable g →
              ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
                  (|G a t x z| + Real.sqrt (min t s) * euclideanNorm (DyG a t x z))) ≤
                ENNReal.ofReal (C p α β * (t + s) ^ (-(d : ℝ) / 2) *
                    Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
                  lemma819Gamma p α β t s x y g

end QSH
