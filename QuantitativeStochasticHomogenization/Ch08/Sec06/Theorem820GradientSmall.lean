import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GradientExpansion

/-!
# Theorem 8.20, (8.71), Step 3: the small radii

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM.txt 21266-21420), for one realization:
the slope step (`green_slope_le`, at `r₀ = ½ t^{(1-θ)/2}`) and the comparison with `∇ₓH`
(`green_gradient_sub_expansion_le`) combined, for every radius `r ∈ [X, ρ]` with a parameter
`ρ ≤ √t/8`. The bound is
`‖∇ₓP(t, ·, y) - ∇ₓH(t, ·, y)‖_{L̲²(B_r(x))} ≤
  (K₁ ρ/√t + K₂ r₀/√t + K₃ (t/2)^{-δ'(d-σ)} √t/r₀ + K₄ r₀^{-γ} + K₅ (√t)^{-γ'}) t^{-1/2} c G`,
with `G = t^{-d/2} e^{-α|x-y|²/(4t)}` and `c = c(d, α, ε)`. With `r₀ = ½ t^{(1-θ)/2}` the
terms are `t^{-1/2} c G` times `ρ/√t`, `t^{-θ/2}`, `t^{θ/2-δ'(d-σ)}`, `t^{-γ(1-θ)/2}` and
`t^{-γ'/2}`; the print's restriction `r ⩽ t^{1/2-δ(d-σ)/2}` (AKM 21420) is the choice
`ρ = t^{1/2-δ(d-σ)/2}` of the parameter.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `c(d, α, ε) ≥ 1`. -/
theorem one_le_envelopeConst {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    1 ≤ envelopeConst d α ε := by
  unfold envelopeConst
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
    (Real.one_le_exp (by positivity))

/-- **(8.71) for the small radii** (AKM 21266-21420), for one realization: under the hypotheses
of `green_slope_le` (with `r₀ = ½ t^{(1-θ)/2}`) and of `green_gradient_sub_expansion_le` (the
Hessian bound of `P̄` with exponent `α₂`, (3.94) at `y` above `X_y ≤ √t`, and the corrector
gradients `‖∇φ_{e_k}‖_{L̲²(B_r(x))} ≤ L` for `r ∈ [X, ρ]`), for every `r ∈ [X, ρ]`, `ρ ≤ √t/8`:
`∇ₓP - ∇ₓH ∈ L²(B_r(x))` and
`‖∇ₓP - ∇ₓH‖_{L̲²(B_r(x))} ≤ (K₁ ρ/√t + K₂ r₀/√t + K₃ (t/2)^{-δ'(d-σ)} √t/r₀ + K₄ r₀^{-γ}
  + K₅ (√t)^{-γ'}) (√t)⁻¹ c G` with
`K₁ = 32 C₈₂ C₈₁ C₁ C_A + (1 + √d) d² C_H (1 + dL)`, `K₂ = (1 + dL) 2^{d+2} (4 C₁ C_A + C_T)`,
`K₃ = (1 + dL) 2^{d+2} c_B`, `K₄ = (1 + dL) 2^{d+2} d K C_g` and
`K₅ = d · 2|K'|(1 + C_d) C_H (1 + 1/(4ε'))`. -/
theorem green_gradient_small_radius_le {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ} {Y : Vec d → CoefficientField d Λ → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA : ℝ → ℝ}
    {C₁ C81 C82 X α α₁ ε t δ θ γ K δ' σ cB CT Cg : ℝ} {x y : Vec d}
    {ρ L CH α₂ ε' Xy γ' K' : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁)
    (hP : IsParabolicGreenFunction a (Pg a) DxP DyP)
    (hDx : ∀ τ : ℝ, 0 < τ → HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ (Pg a) CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hC11 : CaloricC11At S a X C₁ x) (hα : 0 ≤ α) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (ht : 0 < t) (hX : 0 < X) (hδ : 0 < δ) (hδt : δ ≤ ε * t)
    (hδX : δ ≤ X ^ 2) (hK : 0 ≤ K)
    (hosc : CorrectorL2Above (fun e => (S.corrector e).potential a) x X γ K)
    (hCT0 : 0 ≤ CT)
    (hCT : ∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
      r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
        |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
            dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
            homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
          CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2)
    (hCg0 : 0 ≤ Cg)
    (hCg : Real.sqrt t *
        euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) ≤
      Cg * gaussianDecay α₁ t (x - y))
    (h870 : Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hY : Y y a ≤ Real.sqrt (t / 2))
    (hXr : X ≤ t ^ ((1 - θ) / 2) / 2) (hr8 : t ^ ((1 - θ) / 2) / 2 ≤ Real.sqrt t / 8)
    (habs : 2 * 2 ^ d * (d : ℝ) * K * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ 1 / 2)
    (hρ : ρ ≤ Real.sqrt t / 8) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH) (hε' : 0 < ε')
    (hεα₂ : α * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hH : ∀ p : Vec d, t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) p ≤
      CH * gaussianDecay α₂ t p)
    (hoscy : CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y Xy γ' K')
    (hγ' : 0 ≤ γ') (hXy : Xy ≤ Real.sqrt t)
    (hDφm : ∀ r : ℝ, X ≤ r → r ≤ ρ → ∀ (k i : Fin d),
      MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r)))
    (hDφ : ∀ r : ℝ, X ≤ r → r ≤ ρ → ∀ k : Fin d,
      vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L) :
    ∀ r : ℝ, X ≤ r → r ≤ ρ →
      MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
          (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
        (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
          (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
          (fun e => (S.corrector e).grad a) t z y) ≤
        ((32 * C82 * C81 * C₁ * CA α₁ + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * (1 + d * L)) *
              (ρ / Real.sqrt t) +
            (1 + d * L) * (4 * 2 ^ d) * (4 * C₁ * CA α₁ + CT) *
              (t ^ ((1 - θ) / 2) / 2 / Real.sqrt t) +
            (1 + d * L) * (4 * 2 ^ d) * cB * (t / 2) ^ (-δ' * ((d : ℝ) - σ)) *
              (Real.sqrt t / (t ^ ((1 - θ) / 2) / 2)) +
            (1 + d * L) * (4 * 2 ^ d) * (d * K * Cg) * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) +
            d * (2 * |K'| * (1 + correctorHeatAverageConst d)) * CH * (1 + 1 / (4 * ε')) *
              Real.sqrt t ^ (-γ')) *
          ((Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
  obtain ⟨ξ, h94all, hslope⟩ := green_slope_le S h81 h82 hC81 hC82 hC₁ hP hDx hNA hCA hφc hφg
    hC11 hα hα₁ hα₁Λ hε hεα ht hX hδ hδt hδX hK hosc hCT0 hCT hCg h870 hcB hκ hY hXr hr8 habs
  intro r hr1 hr2
  have hr0 : 0 < r := hX.trans_le hr1
  have hrt : r ≤ Real.sqrt t := by
    have := Real.sqrt_nonneg t; linarith
  obtain ⟨h94m, h94⟩ := h94all r hr1 (hr2.trans hρ)
  obtain ⟨hm, hb⟩ := green_gradient_sub_expansion_le S ht hr0 hrt hCH0 hα hε hε' hεα₂ hH hφc
    (hDφm r hr1 hr2) (hDφ r hr1 hr2) hoscy hγ' hXy h94m h94 hslope
  refine ⟨hm, hb.trans (le_of_eq_of_le rfl ?_)⟩
  -- the algebra
  set s := Real.sqrt t with hs
  set E := envelopeConst d α ε with hE
  set G := gaussianDecay α t (x - y) with hG
  set r₀ := t ^ ((1 - θ) / 2) / 2 with hr₀
  set P1 := r₀ ^ (-γ) with hP1
  set P2 := (t / 2) ^ (-δ' * ((d : ℝ) - σ)) with hP2
  set P3 := s ^ (-γ') with hP3
  set C8 := 2 * |K'| * (1 + correctorHeatAverageConst d) with hC8
  set ℓ := 1 + (d : ℝ) * L with hℓ
  set u := s⁻¹ * (E * G) with hu
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hts : t = s ^ 2 := (Real.sq_sqrt ht.le).symm
  have hr00 : 0 < r₀ := hX.trans_le hXr
  have hG0 : 0 ≤ G := gaussianDecay_nonneg ht _
  have hE1 : 1 ≤ E := one_le_envelopeConst hα hε
  have hu0 : 0 ≤ u := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hP10 : 0 ≤ P1 := Real.rpow_nonneg hr00.le _
  have hP30 : 0 ≤ P3 := Real.rpow_nonneg hs0.le _
  have hs3 : s ^ (1 - γ') = s * P3 := by
    rw [hP3, show (1 : ℝ) - γ' = 1 + -γ' by ring, Real.rpow_add hs0, Real.rpow_one]
  have hti : t⁻¹ = s⁻¹ * s⁻¹ := by rw [hts]; ring
  have e1 : C82 * (C81 * (2 * r)⁻¹ * (C₁ * (2 * (2 * r) / (s / 2)) ^ 2 * (CA α₁ * E * G))) =
      32 * C82 * C81 * C₁ * CA α₁ * (r / s) * u := by
    rw [hu]; field_simp; ring
  have eB : 4 * 2 ^ d * ((C₁ * (r₀ / (s / 2)) ^ 2 * (CA α₁ * E * G) +
        (CT * E * t⁻¹ * G * r₀ ^ 2 + cB * P2 * (E * G))) / r₀ +
        (d : ℝ) * K * P1 * (Cg * s⁻¹ * G)) =
      4 * 2 ^ d * ((4 * C₁ * CA α₁ + CT) * (r₀ / s) * u + cB * P2 * (s / r₀) * u +
        (d : ℝ) * K * P1 * (Cg * (s⁻¹ * G))) := by
    rw [hu, hti]; field_simp; ring
  have e3 : (1 + Real.sqrt d) * ((d : ℝ) ^ 2 * CH * t⁻¹ * E * G) * r =
      (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * (r / s) * u := by
    rw [hu, hti]; field_simp
  have e4 : (d : ℝ) * (C8 * s ^ (1 - γ') * (CH * t⁻¹ * ((1 + 1 / (4 * ε')) * (E * G)))) =
      (d : ℝ) * C8 * CH * (1 + 1 / (4 * ε')) * P3 * u := by
    rw [hs3, hu, hti]; field_simp
  rw [e1, eB, e3, e4]
  have hrρ : r / s ≤ ρ / s := div_le_div_of_nonneg_right hr2 hs0.le
  have hGu : Cg * (s⁻¹ * G) ≤ Cg * u := by
    refine mul_le_mul_of_nonneg_left ?_ hCg0
    rw [hu]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG0 hE1) (inv_nonneg.2 hs0.le)
  have hA : 0 ≤ 32 * C82 * C81 * C₁ * CA α₁ + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * ℓ := by
    positivity
  have hB : 0 ≤ ℓ * (4 * 2 ^ d) * ((d : ℝ) * K * P1) := by positivity
  have key := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrρ hu0) hA)
    (mul_le_mul_of_nonneg_left hGu hB)
  linarith [key]

end QSH
