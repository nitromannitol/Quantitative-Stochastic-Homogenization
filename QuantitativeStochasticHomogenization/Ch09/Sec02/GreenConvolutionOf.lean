import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionStatement
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleOf
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionScale

/-!
# (8.60) of Lemma 8.19 for the data of Section 9.2: the proof of b25 from Proposition E.1

Armstrong–Kuusi–Mourrat, Lemma 8.19 (AKM.txt 20338-20603), with the scale `X_σ` of Remark 8.14
(AKM.txt 19935-20010), for the data of Section 9.2. It is used in Lemma 9.19, Step 1
(AKM.txt 23792-23794): "Each term appearing in (9.87) is a convolution with the parabolic Green
function ... can thus be estimated using Lemma 8.19".

`greenConvolution_8_19_of` is the instantiation named in the docstring of `lemma_8_19_statement`:
`α₁ = ½(β + Λ⁻¹)`, `K` of Proposition E.1, `X = X_σ`. The ingredients are:
* the printed proof of Lemma 8.19 (`lemma_8_19_of_grad`, `Ch08/Sec05/Lemma819.lean`; route audits
  ra119, ra129), in the form that takes only the weak gradients of the time slices of `P`, the
  first two clauses of `IsParabolicGreenRegular` (the third is not used by the proof);
* the scale `X_σ` of Remark 8.14, with (8.24) above it almost surely (`exists_scale_8_19`,
  `GreenConvolutionScale.lean`; filled gaps: `max 1`, and `Λ = 1` by widening);
* (E.7) and (E.8) for every Green function `G a`, at `α₁ = ½(β + Λ⁻¹) ∈ (β, Λ⁻¹)`, from
  Proposition E.1 and the uniqueness of the parabolic Green function (`green_bounds_E1_ns`);
* the slice gradients of `G a` from `IsGreenFamily` (`sliceGradX`, `sliceGradY`).

The only input left open is Proposition E.1.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- **(8.60) of Lemma 8.19 for the data of Section 9.2, from Proposition E.1** (b25; AKM.txt
20338-20603, with `X = X_σ` of Remark 8.14, AKM.txt 19935-20010; used in Lemma 9.19, Step 1,
AKM.txt 23792-23794). Lemma 8.19 (`lemma_8_19_of_grad`, the printed proof) is applied at
`α₁ = ½(β + Λ⁻¹)` with `K` of Proposition E.1. (E.7) and (E.8) for every `G a` come from
Proposition E.1 with uniqueness (`green_bounds_E1_ns`), and the slice gradients from
`IsGreenFamily`. The scale is `X_σ` of `exists_scale_8_19`: 1-Lipschitz, `≥ 1`,
`X(y) ≤ O_σ(C₀)`, with (8.24) above it almost surely. Filled gaps (in `exists_scale_8_19`):
(i) `X = max 1 (latticeSupScale Y ·)`; (ii) `Λ = 1` by widening to `Λ = 2`, in place of the remark
`X ≡ 1` in the statement's docstring. Of `IsParabolicGreenRegular` (in the statement's docstring),
only the slice gradients enter. Input open: Proposition E.1. -/
theorem greenConvolution_8_19_of
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    greenConvolution_8_19 := by
  intro d hd Λ hΛ σ hσ
  obtain ⟨CL, C₀, hCL, hC₀, hX⟩ := exists_scale_8_19 hd hΛ hσ.1 hσ.2
  obtain ⟨KK, hKK, hKb⟩ := green_bounds_E1_ns (hE1 d hd Λ hΛ)
  have hΛ0 : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  let ok : ℝ≥0∞ → ℝ → ℝ → Prop := fun p α β => 2 ≤ p ∧ 0 < α ∧ α < β ∧ β < Λ⁻¹
  have hex : ∀ p α β, ok p α β → ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ)
      (P : ℝ → Vec d → Vec d → ℝ) (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P ((β + Λ⁻¹) / 2) (KK ((β + Λ⁻¹) / 2)) →
      GreenGradientEnergyBound DxP DyP ((β + Λ⁻¹) / 2) (KK ((β + Λ⁻¹) / 2)) →
      (∀ x, 1 ≤ X x) → (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) →
      ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            lemma819Gamma p α β t s x y g := fun p α β h =>
    lemma_8_19_of_grad d Λ α β ((β + Λ⁻¹) / 2) (KK ((β + Λ⁻¹) / 2)) CL p hd hΛ h.1 h.2.1
      h.2.2.1 (by linarith [h.2.2.2]) (hKK _) hCL
  classical
  refine ⟨C₀, hC₀, fun p α β => if h : ok p α β then (hex p α β h).choose else 1,
    fun p α β => by
      by_cases h : ok p α β
      · simp only [ok, h]; exact (hex p α β h).choose_spec.1
      · simp only [ok, h, ↓reduceDIte]; exact one_pos,
    fun P G DxG DyG hdata => ?_⟩
  obtain ⟨X, hXm, hX1, hXL, hXos, hXae⟩ := hX P hdata.law
  refine ⟨X, hXm, hX1, hXL, hXos, fun p α β hp hα hαβ hβΛ => ?_⟩
  filter_upwards [hXae] with a ha x y t s ht hs g hg
  have h : ok p α β := ⟨hp, hα, hαβ, hβΛ⟩
  have hα₁0 : 0 < (β + Λ⁻¹) / 2 := by linarith
  have hα₁Λ : (β + Λ⁻¹) / 2 < Λ⁻¹ := by linarith
  obtain ⟨hNA, hE8⟩ := hKb a (G a) (DxG a) (DyG a) (hdata.family.green a) _ hα₁0 hα₁Λ
  simp only [ok, h]
  exact (hex p α β h).choose_spec.2 a (G a) (DxG a) (DyG a) (fun x => X x a)
    (hdata.family.green a) (fun t y ht => hdata.family.sliceGradX a t ht y)
    (fun t x ht => hdata.family.sliceGradY a t ht x) hNA hE8 (fun x => hX1 a x)
    (fun x z => hXL a x z) ha x y t s ht hs g hg

end QSH
