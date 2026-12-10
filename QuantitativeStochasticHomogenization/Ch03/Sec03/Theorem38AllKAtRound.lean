import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllK
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII

/-!
# Theorem 3.8 for every `k`: one scale `X_s` at the origin

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 with Remark 3.13, for every `k`. Remark 3.13 starts from one scale `X_s`
for which the statements `(i)_k`–`(iii)_k` of Theorem 3.8 hold at the origin. The statements of
`theorem_3_8` come with one scale each; `theorem_3_8_origin_scale` gives the single scale
`X_s = 2 max(X_{(i)}, X_{(ii)}, X_{(iii)}, c₀)`, `C_{(i)} c₀^{-δ} ≤ 1/2`, which is `O_s` and
dominates twice each of the three scales (the factor `2` and the constant `c₀` are used in the
comparison of centres for `(iii)_k`, `scalarRms_iii_two_ball`). Its stationary extension
(`stationaryScale`, erratum E-3.13-lattice) is the scale of `Theorem38AllKAt.lean`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **One scale `X_s` for Theorem 3.8 `(i)_k`–`(iii)_k` at the origin** (the scale `X_s` of
Remark 3.13): `X₀ = 2 max(X₁, X₂, X₃, c₀)` with `X₁`, `X₂`, `X₃` the scales of `(i)_k`, `(ii)_k`,
`(iii)_k` in `theorem_3_8`, and `C₁ c₀^{-δ₁} ≤ 1/2`. -/
theorem theorem_3_8_origin_scale (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ 0 < δ₂ ∧ δ₂ ≤ 1 / 2 ∧
      ∃ C₁ C₂ C₃ c₀ CX₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < c₀ ∧ C₁ * c₀ ^ (-δ₁) ≤ 1 / 2 ∧
      0 < CX₀ ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X₁ X₂ X₃ X₀ : CoefficientField d Λ → ℝ, OsBound P X₀ s CX₀ ∧
        (∀ a, 2 * X₁ a ≤ X₀ a) ∧ (∀ a, 2 * X₂ a ≤ X₀ a) ∧ (∀ a, 2 * X₃ a ≤ X₀ a) ∧
        (∀ a, 2 * c₀ ≤ X₀ a) ∧
        (∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
          ∀ R : ℝ, X₁ a ≤ R → scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₁ * R ^ (-δ₁) * scalarRms volume (ball 0 R) p) ∧
        (∀ᵐ a ∂P, ∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
          ∀ R : ℝ, X₂ a ≤ R → scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₂ * R ^ (-δ₂) * scalarRms volume (ball 0 R) p) ∧
        (∀ᵐ a ∂P, ∀ R : ℝ, X₃ a ≤ R → ∀ u, IsSolutionBall a R u →
          ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, X₃ a ≤ r → r ≤ R →
            scalarRms volume (ball 0 r) (fun y => u y - φ y) ≤
              C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u) := by
  obtain ⟨⟨δ₁, hδ₁0, hδ₁1, C₁, CX₁, hC₁, hCX₁, hi⟩, ⟨δ₂, hδ₂0, hδ₂1, C₂, CX₂, hC₂, hCX₂, hii⟩,
    ⟨C₃, CX₃, hC₃, hCX₃, hiii⟩⟩ := theorem_3_8 hd hΛ hs hsd k
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max 1 ((2 * C₁) ^ δ₁⁻¹) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ lt_max_of_lt_left one_pos
  have hc₀s : C₁ * c₀ ^ (-δ₁) ≤ 1 / 2 :=
    mul_rpow_neg_le_half_of_le hC₁ hδ₁0 (hc₀ ▸ le_max_right _ _) hc₀0
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hM : 0 < max (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max CX₁ CX₂) CX₃) (c₀ / Real.log 2 ^ s⁻¹) :=
    lt_max_of_lt_right (div_pos hc₀0 hl)
  refine ⟨δ₁, δ₂, hδ₁0, hδ₁1, hδ₂0, hδ₂1, C₁, C₂, C₃, c₀,
    2 * (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max CX₁ CX₂) CX₃) (c₀ / Real.log 2 ^ s⁻¹)),
    hC₁, hC₂, hC₃, hc₀0, hc₀s, by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, -, hae₁⟩ := hi P hP
  obtain ⟨X₂, hX₂, -, hae₂⟩ := hii P hP
  obtain ⟨X₃, hX₃, -, hae₃⟩ := hiii P hP
  have hc : OsBound P (fun _ : CoefficientField d Λ => c₀) s (c₀ / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hc₀0 (Filter.Eventually.of_forall fun _ => le_rfl)
  refine ⟨X₁, X₂, X₃, fun a => 2 * max (max (max (X₁ a) (X₂ a)) (X₃ a)) c₀,
    (osBound_max (osBound_max (osBound_max hX₁ hX₂) hX₃) hc).const_mul two_pos,
    fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_, hae₁, hae₂, hae₃⟩
  · have := (le_max_left (X₁ a) (X₂ a)).trans ((le_max_left _ (X₃ a)).trans (le_max_left _ c₀))
    linarith
  · have := (le_max_right (X₁ a) (X₂ a)).trans ((le_max_left _ (X₃ a)).trans (le_max_left _ c₀))
    linarith
  · have := (le_max_right (max (X₁ a) (X₂ a)) (X₃ a)).trans (le_max_left _ c₀)
    linarith
  · have := le_max_right (max (max (X₁ a) (X₂ a)) (X₃ a)) c₀
    linarith

end QSH
