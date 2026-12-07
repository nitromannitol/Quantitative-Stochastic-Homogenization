import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Interpolation

/-!
# Theorem 4.24: the per-point bounds (4.142), with the Meyers bound in place of (4.143)

Armstrong–Kuusi–Mourrat, Section 4.6, proof of Theorem 4.24. The book estimates
`|(f_ε ∗ Φ(t, ·))(x)|` for `t ≥ ε²` by Theorem 4.1, (4.142), and uses the bound
`O_{2+δ}(C)` of (4.143) with Lemma A.3 (ii) to keep an exponent above `2` below the critical
weight. Without the mollifier `ζ_ε`, the Meyers estimate gives (4.143) at the scales `√t ≥ ε`.
Here both inputs are stated in unrescaled form, at a centre `z` and a radius `ρ ≥ 1` (that is
`ρ = √t/ε`), for the components `X_j = |∫ Φ_{z,ρ} ∂ⱼφ_e|` and
`X'_j = |∫ Φ_{z,ρ} (a(e + ∇φ_e) − āe)_j|`, the components of `rescaledGradient` and
`rescaledFlux`.

* `heatKernel_component_critical`: (4.2)–(4.3) for the components, `X_j, X'_j ≤ O_s(C ρ^{-d/2})`
  for every `s ∈ (0, 2)`.
* `heatKernel_component_meyers`: the Meyers bound `X_j, X'_j ≤ Z = O_{2+δ}(C)`, the case `ε = 1`
  of `heatSmooth_rescaled_osBound` (Jensen and Lemma A.4 on unit balls).
* `heatKernel_component_below`: for `λ ∈ (0, 1)`, `X_j, X'_j ≤ O_σ(C ρ^{-λd/2})` with
  `σ = 4(2 + δ)/(4 + δ(1 + λ)) > 2` (`two_lt_pointwiseExponent`), by Lemma A.3 (ii) between
  (4.2) at `s₁ = 4λ(2 + δ)/(4λ + δ(1 + λ)) < 2` and the Meyers bound.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Interpolation against an almost sure majorant -/

section Interpolation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.3 (ii) against a majorant**: if `0 ≤ X`, `X ≤ O_{s₁}(θ₁)` and `X ≤ Z` almost
surely with `Z ≤ O_{s₂}(θ₂)`, then `X ≤ O_σ(θ₁^t θ₂^{1-t})`, `1/σ = t/s₁ + (1-t)/s₂`. -/
theorem AEOsBound.interpolate_of_le {X Z : Ω → ℝ} {s₁ s₂ θ₁ θ₂ t : ℝ}
    (h₁ : AEOsBound P X s₁ θ₁) (h₂ : OsBound P Z s₂ θ₂) (hXZ : ∀ᵐ ω ∂P, X ω ≤ Z ω)
    (hX0 : ∀ ω, 0 ≤ X ω) (ht0 : 0 < t) (ht1 : t < 1) :
    AEOsBound P X (s₁ / t * (s₂ / (1 - t)) / (s₁ / t + s₂ / (1 - t)))
      (θ₁ ^ t * θ₂ ^ (1 - t)) := by
  obtain ⟨Y, hXY, hY⟩ := h₁.exists_osBound
  have hm : Measurable fun ω => |Y ω| := continuous_abs.measurable.comp hY.1
  have hXa : X =ᵐ[P] fun ω => |Y ω| := hXY.mono fun ω h => by
    show X ω = |Y ω|
    rw [← h, abs_of_nonneg (hX0 ω)]
  have hY₁ : OsBound P (fun ω => |Y ω|) s₁ θ₁ :=
    hY.of_le_ae hm (hXY.mono fun ω h => by rw [← h, abs_of_nonneg (hX0 ω)])
  have hY₂ : OsBound P (fun ω => |Y ω|) s₂ θ₂ :=
    h₂.of_le_ae hm ((hXa.and hXZ).mono fun ω h => by
      have h1 : X ω = |Y ω| := h.1
      rw [← h1]
      exact h.2)
  exact (OsBound.interpolate hY₁ hY₂ (fun ω => abs_nonneg _) ht0 ht1).aeOsBound_of_ae_eq hXa

/-- **The exponent of (4.142) below the critical weight**: `σ = 4(2 + δ)/(4 + δ(1 + λ)) > 2`
for every `δ > 0` and `λ ∈ (0, 1)`. -/
theorem two_lt_pointwiseExponent {δ l : ℝ} (hδ : 0 < δ) (hl0 : 0 < l) (hl1 : l < 1) :
    2 < 4 * (2 + δ) / (4 + δ * (1 + l)) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end Interpolation

/-! ## The components at a centre `z` and a radius `ρ` -/

section Components

variable {P : Measure (CoefficientField d Λ)}

theorem rescaledGradient_one (S : HomogenizationData P) (e : Vec d) (j : Fin d)
    (a : CoefficientField d Λ) :
    rescaledGradient S e 1 j a = fun y => (S.corrector e).grad a y j := by
  funext y
  simp only [rescaledGradient, inv_one, one_smul]

theorem rescaledFlux_one (S : HomogenizationData P) (e : Vec d) (j : Fin d)
    (a : CoefficientField d Λ) :
    rescaledFlux S e 1 j a = fun y =>
      ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j := by
  funext y
  simp only [rescaledFlux, inv_one, one_smul]

/-- `∫ Φ_{z,ρ} F = (Φ(ρ²) ∗ F)(z)`. -/
theorem integral_heatKernel_mul_eq_heatSmooth (z : Vec d) (ρ : ℝ) (F : Vec d → ℝ) :
    ∫ y, heatKernel z ρ y * F y = heatSmooth (ρ ^ 2) F z := by
  rw [heatSmooth_eq_integral_kernel_sub]
  rfl

theorem measurable_integral_heatKernel_grad_apply (S : HomogenizationData P) (e z : Vec d)
    (ρ : ℝ) (j : Fin d) :
    Measurable fun a => |∫ y, heatKernel z ρ y * (S.corrector e).grad a y j| := by
  have h := continuous_abs.measurable.comp ((measurable_heatSmooth_rescaledGradient S e 1 j).comp
    (measurable_prodMk_right (y := ((ρ ^ 2, z) : ℝ × Vec d))))
  simp only [Function.comp_def, rescaledGradient_one, ← integral_heatKernel_mul_eq_heatSmooth] at h
  exact h

theorem measurable_integral_heatKernel_flux_apply (S : HomogenizationData P) (e z : Vec d)
    (ρ : ℝ) (j : Fin d) :
    Measurable fun a : CoefficientField d Λ => |∫ y, heatKernel z ρ y *
      ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j| := by
  have h := continuous_abs.measurable.comp ((measurable_heatSmooth_rescaledFlux S e one_pos j).comp
    (measurable_prodMk_right (y := ((ρ ^ 2, z) : ℝ × Vec d))))
  simp only [Function.comp_def, rescaledFlux_one, ← integral_heatKernel_mul_eq_heatSmooth] at h
  exact h

/-- A component of `∫ Φ_{z,ρ} F` is bounded by its norm. -/
theorem abs_integral_heatKernel_mul_apply_le {z : Vec d} {ρ : ℝ} {F : Vec d → Vec d}
    (hF : Integrable (fun y => heatKernel z ρ y • F y)) (j : Fin d) :
    |∫ y, heatKernel z ρ y * F y j| ≤ euclideanNorm (∫ y, heatKernel z ρ y • F y) := by
  have h := eval_integral (fun i => hF.eval i) j
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact abs_apply_le_euclideanNorm _ j

end Components

/-! ## (4.2)–(4.3) for the components -/

/-- **(4.142) at the critical shape: Theorem 4.1, (4.2)–(4.3), for the components**: for every
`s ∈ (0, 2)`, `|∫ Φ_{z,ρ} ∂ⱼφ_e|` and `|∫ Φ_{z,ρ} (a(e + ∇φ_e) − āe)_j|` are
`O_s(C ρ^{-d/2})` for `e ∈ B₁`, every centre `z` and `ρ ≥ 1`. -/
theorem heatKernel_component_critical (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ → ∀ j : Fin d,
        AEOsBound P (fun a => |∫ y, heatKernel z ρ y * (S.corrector e).grad a y j|)
          s (C * ρ ^ (-(d : ℝ) / 2)) ∧
        AEOsBound P (fun a => |∫ y, heatKernel z ρ y *
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j|)
          s (C * ρ ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hG⟩ := theorem_4_1_gradient hd hΛ hs0 hs2
  obtain ⟨C₂, hC₂, hF⟩ := theorem_4_1_flux hd hΛ hs0 hs2
  refine ⟨C₁ + C₂, by positivity, fun P hP S e he z ρ hρ j => ?_⟩
  have hρ0 : 0 < ρ ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hGi, hGb⟩ := hG P hP S e he z ρ hρ
  obtain ⟨hFi, hFb⟩ := hF P hP S e he z ρ hρ
  refine ⟨(hGb.mono_scale ?_).of_le_ae
      (measurable_integral_heatKernel_grad_apply S e z ρ j).aemeasurable
      (hGi.mono fun a ha => abs_integral_heatKernel_mul_apply_le ha j),
    (hFb.mono_scale ?_).of_le_ae
      (measurable_integral_heatKernel_flux_apply S e z ρ j).aemeasurable
      (hFi.mono fun a ha => abs_integral_heatKernel_mul_apply_le ha j)⟩
  · nlinarith
  · nlinarith

/-! ## The Meyers bound, unrescaled -/

/-- **(4.143) without the mollifier, at the scales `ρ ≥ 1`** (the case `ε = 1` of
`heatSmooth_rescaled_osBound`): a majorant `Z = O_{2+δ}(C)` of `|∫ Φ_{z,ρ} ∂ⱼφ_e|` and
`|∫ Φ_{z,ρ} (a(e + ∇φ_e) − āe)_j|` for every `j`, by Jensen's inequality and Lemma A.4 on unit
balls; `δ` and `C` depend only on `d` and `Λ`. -/
theorem heatKernel_component_meyers (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ →
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z (2 + δ) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P, ∀ j : Fin d,
            |∫ y, heatKernel z ρ y * (S.corrector e).grad a y j| ≤ Z a ∧
            |∫ y, heatKernel z ρ y *
              ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j| ≤
              Z a := by
  obtain ⟨δ, C, hδ, hC, h⟩ := heatSmooth_rescaled_osBound hd hΛ
  refine ⟨δ, C, hδ, hC, fun P hP S e he z ρ hρ => ?_⟩
  obtain ⟨Z, hZ, hZ0, hZae⟩ := h P hP S e he 1 one_pos (ρ ^ 2) (by nlinarith) z
  refine ⟨Z, hZ, hZ0, hZae.mono fun a ha j => ?_⟩
  simpa only [integral_heatKernel_mul_eq_heatSmooth, rescaledGradient_one, rescaledFlux_one]
    using ha j

/-! ## Below the critical shape -/

/-- **(4.142) below the critical shape, with the Meyers bound** (Lemma A.3 (ii) between (4.2)
and (4.143)): there is `δ(d, Λ) > 0` such that for every `λ ∈ (0, 1)`,
`|∫ Φ_{z,ρ} ∂ⱼφ_e|, |∫ Φ_{z,ρ} (a(e + ∇φ_e) − āe)_j| ≤ O_σ(C ρ^{-λd/2})` with
`σ = 4(2 + δ)/(4 + δ(1 + λ)) > 2`, for `e ∈ B₁`, every centre `z` and `ρ ≥ 1`, with `C`
chosen before the law. -/
theorem heatKernel_component_below (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ → ∀ j : Fin d,
        AEOsBound P (fun a => |∫ y, heatKernel z ρ y * (S.corrector e).grad a y j|)
          (4 * (2 + δ) / (4 + δ * (1 + l))) (C * ρ ^ (-(l * d) / 2)) ∧
        AEOsBound P (fun a => |∫ y, heatKernel z ρ y *
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j|)
          (4 * (2 + δ) / (4 + δ * (1 + l))) (C * ρ ^ (-(l * d) / 2)) := by
  obtain ⟨δ, C₀, hδ, hC₀, hM⟩ := heatKernel_component_meyers hd hΛ
  refine ⟨δ, hδ, fun l hl0 hl1 => ?_⟩
  set s₁ : ℝ := 4 * l * (2 + δ) / (4 * l + δ * (1 + l)) with hs₁
  have hD : 0 < 4 * l + δ * (1 + l) := by positivity
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁2 : s₁ < 2 := by
    rw [hs₁, div_lt_iff₀ hD]
    nlinarith [mul_pos hδ (sub_pos.2 hl1)]
  obtain ⟨C₁, hC₁, hA⟩ := heatKernel_component_critical hd hΛ hs₁0 hs₁2
  refine ⟨C₁ ^ l * C₀ ^ (1 - l), by positivity, fun P hP S e he z ρ hρ j => ?_⟩
  have := hP.1
  obtain ⟨Z, hZ, -, hZae⟩ := hM P hP S e he z ρ hρ
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hσ : s₁ / l * ((2 + δ) / (1 - l)) / (s₁ / l + (2 + δ) / (1 - l)) =
      4 * (2 + δ) / (4 + δ * (1 + l)) := by
    rw [hs₁]
    field_simp
    ring
  have hθ : (C₁ * ρ ^ (-(d : ℝ) / 2)) ^ l * C₀ ^ (1 - l) =
      C₁ ^ l * C₀ ^ (1 - l) * ρ ^ (-(l * d) / 2) := by
    rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
    ring_nf
  obtain ⟨hA₁, hA₂⟩ := hA P hP S e he z ρ hρ j
  have h₁ := hA₁.interpolate_of_le hZ (hZae.mono fun a ha => (ha j).1)
    (fun a => abs_nonneg _) hl0 hl1
  have h₂ := hA₂.interpolate_of_le hZ (hZae.mono fun a ha => (ha j).2)
    (fun a => abs_nonneg _) hl0 hl1
  rw [hσ, hθ] at h₁ h₂
  exact ⟨h₁, h₂⟩

end QSH

end
