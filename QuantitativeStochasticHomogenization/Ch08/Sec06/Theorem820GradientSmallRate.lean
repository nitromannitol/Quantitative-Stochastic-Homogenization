import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GradientSmall

/-!
# Theorem 8.20, (8.71), Step 3: the small radii with the rate `t^{-κ}`

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM.txt 21266-21420), for one realization:
the bookkeeping of the five terms of `green_gradient_small_radius_le` with the print's radius
`ρ = t^{1/2-κ₀}` (the print: `r ⩽ t^{1/2-δ(d-σ)/2}`, AKM 21420), the choice of the exponents
("after shrinking δ"), and the bounded times.

* `small_radius_rates_le`: with `ρ = t^{1/2-κ₀}`, `r₀ = ½ t^{(1-θ)/2}` and `t ≥ 1`, the five terms
  are at most `C t^{-κ}` when `κ` is at most `κ₀`, `θ/2`, `δ'(d-σ) - θ/2`, `γ(1-θ)/2` and `γ'/2`.
* `green_gradient_crude_le`: Filled gap (the print is silent on the times where the conditions of
  Step 3 fail): `‖∇ₓP - ∇ₓH‖_{L̲²(B_r(x))} ≤ C t^{-1/2} c G` for `r ∈ [X(x), √t]`, from (8.52)
  above the scale (`GreenGradientDecayAbove`), the bounds of `∇P̄` and `∇²P̄` and (8.82); on a
  bounded range of times this is absorbed into the constant.
* `homogenizedMatrix_kernel_bounds`: the Taylor, gradient and Hessian bounds of `P̄_{ā}` for the
  homogenized matrix of a law.
* `green_gradient_small_radius_rate`: for one realization with the scale `X` (`X ≥ 1`) of the
  corrector bounds, a constant `C` chosen before `t, x, y` such that for `t ≥ 1`,
  `Y(y) ≤ √(t/2)`, `X(y) ≤ √t` and `r ∈ [X(x)^p, t^{1/2-κ₀}]` (`p(1 - θ) ≥ 1`),
  `‖∇ₓP - ∇ₓH‖_{L̲²(B_r(x))} ≤ C t^{-κ} t^{-1/2} c G`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The rates -/

private theorem rpow_neg_le_g10 {t a κ : ℝ} (ht : 1 ≤ t) (h : κ ≤ a) : t ^ (-a) ≤ t ^ (-κ) :=
  Real.rpow_le_rpow_of_exponent_le ht (by linarith)

/-- **The five rates of Step 3** (AKM 21364-21420): for `t ≥ 1`, `ρ = t^{1/2-κ₀}`,
`r₀ = ½ t^{(1-θ)/2}` and `κ ≤ κ₀, θ/2, δ'D - θ/2, γ(1-θ)/2, γ'/2`,
`K₁ ρ/√t + K₂ r₀/√t + K₃ (t/2)^{-δ'D} √t/r₀ + K₄ r₀^{-γ} + K₅ (√t)^{-γ'}
  ≤ (K₁ + K₂ + 2^{1+δ'D} K₃ + 2^γ K₄ + K₅) t^{-κ}`. -/
theorem small_radius_rates_le {t θ γ γ' δ' D κ κ₀ K₁ K₂ K₃ K₄ K₅ : ℝ} (ht : 1 ≤ t)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hK₅ : 0 ≤ K₅)
    (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2) (h2 : κ ≤ δ' * D - θ / 2) (h3 : κ ≤ γ * (1 - θ) / 2)
    (h4 : κ ≤ γ' / 2) :
    K₁ * (t ^ (1 / 2 - κ₀) / Real.sqrt t) + K₂ * (t ^ ((1 - θ) / 2) / 2 / Real.sqrt t) +
        K₃ * (t / 2) ^ (-δ' * D) * (Real.sqrt t / (t ^ ((1 - θ) / 2) / 2)) +
        K₄ * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) + K₅ * Real.sqrt t ^ (-γ') ≤
      (K₁ + K₂ + 2 ^ (1 + δ' * D) * K₃ + 2 ^ γ * K₄ + K₅) * t ^ (-κ) := by
  have ht0 : 0 < t := by linarith
  have hs : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
  have hpθ : 0 < t ^ ((1 - θ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hpκ : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht0.le _
  have t1 : K₁ * (t ^ (1 / 2 - κ₀) / Real.sqrt t) ≤ K₁ * t ^ (-κ) := by
    rw [hs, ← Real.rpow_sub ht0, show (1 : ℝ) / 2 - κ₀ - 1 / 2 = -κ₀ by ring]
    exact mul_le_mul_of_nonneg_left (rpow_neg_le_g10 ht h0) hK₁
  have t2 : K₂ * (t ^ ((1 - θ) / 2) / 2 / Real.sqrt t) ≤ K₂ * t ^ (-κ) := by
    rw [hs, div_right_comm, ← Real.rpow_sub ht0,
      show (1 - θ) / 2 - (1 : ℝ) / 2 = -(θ / 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    have := rpow_neg_le_g10 ht h1
    have h0' : 0 ≤ t ^ (-(θ / 2)) := Real.rpow_nonneg ht0.le _
    linarith
  have t3 : K₃ * (t / 2) ^ (-δ' * D) * (Real.sqrt t / (t ^ ((1 - θ) / 2) / 2)) ≤
      2 ^ (1 + δ' * D) * K₃ * t ^ (-κ) := by
    have e1 : (t / 2) ^ (-δ' * D) = 2 ^ (δ' * D) * t ^ (-δ' * D) := by
      rw [Real.div_rpow ht0.le (by norm_num), show -δ' * D = -(δ' * D) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have e2 : Real.sqrt t = t ^ (θ / 2) * t ^ ((1 - θ) / 2) := by
      rw [hs, ← Real.rpow_add ht0]; congr 1; ring
    have e3 : t ^ (-δ' * D) * t ^ (θ / 2) = t ^ (-(δ' * D - θ / 2)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e4 : (2 : ℝ) ^ (1 + δ' * D) = 2 * 2 ^ (δ' * D) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2' := rpow_neg_le_g10 ht h2
    have h2p : 0 ≤ (2 : ℝ) ^ (δ' * D) := Real.rpow_nonneg (by norm_num) _
    calc K₃ * (t / 2) ^ (-δ' * D) * (Real.sqrt t / (t ^ ((1 - θ) / 2) / 2))
        = 2 ^ (1 + δ' * D) * K₃ * (t ^ (-δ' * D) * t ^ (θ / 2)) := by
          rw [e1, e2, e4]; field_simp
      _ = 2 ^ (1 + δ' * D) * K₃ * t ^ (-(δ' * D - θ / 2)) := by rw [e3]
      _ ≤ 2 ^ (1 + δ' * D) * K₃ * t ^ (-κ) :=
          mul_le_mul_of_nonneg_left h2' (by rw [e4]; positivity)
  have t4 : K₄ * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ 2 ^ γ * K₄ * t ^ (-κ) := by
    have e1 : (t ^ ((1 - θ) / 2) / 2) ^ (-γ) = 2 ^ γ * t ^ (-(γ * (1 - θ) / 2)) := by
      rw [Real.div_rpow hpθ.le (by norm_num), ← Real.rpow_mul ht0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show (1 - θ) / 2 * -γ = -(γ * (1 - θ) / 2) by ring]
      field_simp
    rw [e1]
    have h3' := rpow_neg_le_g10 ht h3
    have h2p : 0 ≤ (2 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) _
    calc K₄ * (2 ^ γ * t ^ (-(γ * (1 - θ) / 2))) = 2 ^ γ * K₄ * t ^ (-(γ * (1 - θ) / 2)) := by
          ring
      _ ≤ 2 ^ γ * K₄ * t ^ (-κ) := mul_le_mul_of_nonneg_left h3' (by positivity)
  have t5 : K₅ * Real.sqrt t ^ (-γ') ≤ K₅ * t ^ (-κ) := by
    rw [hs, ← Real.rpow_mul ht0.le, show (1 : ℝ) / 2 * -γ' = -(γ' / 2) by ring]
    exact mul_le_mul_of_nonneg_left (rpow_neg_le_g10 ht h4) hK₅
  have : (K₁ + K₂ + 2 ^ (1 + δ' * D) * K₃ + 2 ^ γ * K₄ + K₅) * t ^ (-κ) =
      K₁ * t ^ (-κ) + K₂ * t ^ (-κ) + 2 ^ (1 + δ' * D) * K₃ * t ^ (-κ) +
        2 ^ γ * K₄ * t ^ (-κ) + K₅ * t ^ (-κ) := by ring
  rw [this]
  linarith

/-! ## The bounded times -/

/-- **The crude bound** (Filled gap: the print does not treat the times where the conditions of
Step 3 fail; its constants absorb them): for `t ≥ 1` and `r ∈ (0, √t]`, from
`‖∇ₓP(t, ·, y)‖_{L̲²(B_r(x))} ≤ C_G t^{-1/2} G` ((8.52) above the scale), the gradient and Hessian
bounds of `P̄`, the corrector gradients and (8.82) at `y` (the comparison
`green_gradient_sub_expansion_le` with `ξ = 0`):
`‖∇ₓP - ∇ₓH‖_{L̲²(B_r(x))} ≤ (C_G + (C_g + (1 + √d) d² C_H)(1 + dL) + K₅) t^{-1/2} c G`. -/
theorem green_gradient_crude_le {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {DxP : ℝ → Vec d → Vec d → Vec d} {x y : Vec d}
    {t r L CH α α₁ α₂ ε ε' Xy γ' K' CG Cg : ℝ} (ht : 1 ≤ t) (hr : 0 < r)
    (hrt : r ≤ Real.sqrt t) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH) (hα : 0 ≤ α) (hε : 0 < ε)
    (hε' : 0 < ε') (hεα₂ : α * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hH : ∀ p : Vec d, t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) p ≤
      CH * gaussianDecay α₂ t p)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hDφm : ∀ (k i : Fin d), MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2
      (volume.restrict (ball x r)))
    (hDφ : ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L)
    (hoscy : CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y Xy γ' K')
    (hγ' : 0 ≤ γ') (hXy : Xy ≤ Real.sqrt t) (hαα₁ : α ≤ α₁) (hCg0 : 0 ≤ Cg)
    (hCg : Real.sqrt t *
        euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) ≤
      Cg * gaussianDecay α₁ t (x - y))
    (hCG0 : 0 ≤ CG) (hGDm : MemLp (fun w => DxP t w y) 2 (volume.restrict (ball x r)))
    (hGD : vectorRms volume (ball x r) (fun w => DxP t w y) ≤
      CG * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) :
    MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
      (volume.restrict (ball x r)) ∧
    vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
        (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
        (fun e => (S.corrector e).grad a) t z y) ≤
      (CG + (Cg + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH) * (1 + d * L) +
          d * (2 * |K'| * (1 + correctorHeatAverageConst d)) * CH * (1 + 1 / (4 * ε'))) *
        ((Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
  have ht0 : 0 < t := by linarith
  have hz0 : ∀ z, correctedAffineGrad S a 0 z = 0 := fun z => by
    simp [correctedAffineGrad]
  have hfun : (fun z => DxP t z y - correctedAffineGrad S a 0 z) = fun z => DxP t z y := by
    funext z; rw [hz0, sub_zero]
  have h94m : ∀ i, MemLp (fun z => (DxP t z y - correctedAffineGrad S a 0 z) i) 2
      (volume.restrict (ball x r)) := by
    intro i
    simp only [hz0, sub_zero]
    exact hGDm.eval i
  have h94 : vectorRms volume (ball x r) (fun z => DxP t z y - correctedAffineGrad S a 0 z) ≤
      CG * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y) := by
    rw [hfun]; exact hGD
  have hslope : euclideanNorm
      (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y) - 0) ≤
      euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) := by
    rw [sub_zero]
  obtain ⟨hm, hb⟩ := green_gradient_sub_expansion_le S ht0 hr hrt hCH0 hα hε hε' hεα₂ hH hφc
    hDφm hDφ hoscy hγ' hXy h94m h94 hslope
  refine ⟨hm, hb.trans ?_⟩
  set s := Real.sqrt t with hs
  set E := envelopeConst d α ε with hE
  set G := gaussianDecay α t (x - y) with hG
  set C8 := 2 * |K'| * (1 + correctorHeatAverageConst d) with hC8
  set ℓ := 1 + (d : ℝ) * L with hℓ
  set u := s⁻¹ * (E * G) with hu
  have hs0 : 0 < s := Real.sqrt_pos.2 ht0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 ht
  have hts : t = s ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hti : t⁻¹ = s⁻¹ * s⁻¹ := by rw [hts]; ring
  have hG0 : 0 ≤ G := gaussianDecay_nonneg ht0 _
  have hE1 : 1 ≤ E := one_le_envelopeConst hα hε
  have hu0 : 0 ≤ u := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs0.le
  have hGu : s⁻¹ * G ≤ u := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG0 hE1) hsi
  -- the four terms
  have b1 : CG * t ^ (-(1 : ℝ) / 2) * G ≤ CG * u := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, ← hs,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hGu hCG0
  have b2 : euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) ≤
      Cg * u := by
    have h1 : euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) ≤
        s⁻¹ * (Cg * gaussianDecay α₁ t (x - y)) := by
      rw [← div_eq_inv_mul, le_div_iff₀' hs0]; exact hCg
    refine h1.trans ?_
    have h2 : gaussianDecay α₁ t (x - y) ≤ G := gaussianDecay_anti_exponent hαα₁ ht0 _
    calc s⁻¹ * (Cg * gaussianDecay α₁ t (x - y)) ≤ s⁻¹ * (Cg * G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCg0) hsi
      _ = Cg * (s⁻¹ * G) := by ring
      _ ≤ Cg * u := mul_le_mul_of_nonneg_left hGu hCg0
  have b3 : (1 + Real.sqrt d) * ((d : ℝ) ^ 2 * CH * t⁻¹ * E * G) * r ≤
      (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * u := by
    have e : (1 + Real.sqrt d) * ((d : ℝ) ^ 2 * CH * t⁻¹ * E * G) * r =
        (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * u * (r / s) := by
      rw [hu, hti]; field_simp
    rw [e]
    have hrs : r / s ≤ 1 := (div_le_one hs0).2 hrt
    have h0 : 0 ≤ (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * u := by positivity
    exact (mul_le_mul_of_nonneg_left hrs h0).trans (le_of_eq (mul_one _))
  have b4 : (d : ℝ) * (C8 * s ^ (1 - γ') * (CH * t⁻¹ * ((1 + 1 / (4 * ε')) * (E * G)))) ≤
      (d : ℝ) * C8 * CH * (1 + 1 / (4 * ε')) * u := by
    have hP3 : s ^ (1 - γ') = s * s ^ (-γ') := by
      rw [show (1 : ℝ) - γ' = 1 + -γ' by ring, Real.rpow_add hs0, Real.rpow_one]
    have e : (d : ℝ) * (C8 * s ^ (1 - γ') * (CH * t⁻¹ * ((1 + 1 / (4 * ε')) * (E * G)))) =
        (d : ℝ) * C8 * CH * (1 + 1 / (4 * ε')) * u * s ^ (-γ') := by
      rw [hP3, hu, hti]; field_simp
    rw [e]
    have hP : s ^ (-γ') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
    have hC80 : 0 ≤ C8 := by
      rw [hC8]; have := correctorHeatAverageConst_nonneg (d := d); positivity
    have h0 : 0 ≤ (d : ℝ) * C8 * CH * (1 + 1 / (4 * ε')) * u := by positivity
    exact (mul_le_mul_of_nonneg_left hP h0).trans (le_of_eq (mul_one _))
  have key : (euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y))
        + (1 + Real.sqrt d) * ((d : ℝ) ^ 2 * CH * t⁻¹ * E * G) * r) * ℓ ≤
      (Cg * u + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * u) * ℓ := by
    exact mul_le_mul_of_nonneg_right (add_le_add b2 b3) hℓ0
  have fin : CG * u + (Cg * u + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * u) * ℓ +
      (d : ℝ) * C8 * CH * (1 + 1 / (4 * ε')) * u =
      (CG + (Cg + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH) * ℓ +
        (d : ℝ) * C8 * CH * (1 + 1 / (4 * ε'))) * u := by ring
  rw [← fin]
  exact add_le_add (add_le_add b1 key) b4

/-! ## The bounds of `P̄_{ā}` -/

/-- **The Taylor, gradient and Hessian bounds of `P̄_{ā}`** for the homogenized matrix `ā` of a
law (`exists_homogenizedHeatKernel_taylor_le`,
`exists_gradient_homogenizedHeatKernel_le_gaussianDecay`,
`exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay`; `ā` is symmetric with
`|ξ|² ⩽ ξ·āξ ⩽ Λ|ξ|²`). -/
theorem homogenizedMatrix_kernel_bounds {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) (hP : LawHypotheses Pr) (hΛ : 0 ≤ Λ) {α α₁ α₂ ε : ℝ}
    (hα₁ : α₁ ∈ Ioo (0 : ℝ) Λ⁻¹) (hα₂ : α₂ ∈ Ioo (0 : ℝ) Λ⁻¹) (hα : 0 ≤ α) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) :
    ∃ CT Cg CH : ℝ, 0 ≤ CT ∧ 0 ≤ Cg ∧ 0 ≤ CH ∧
      (∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
        r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
          |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
              dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y))
                (z.1 - x) -
              homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
            CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2) ∧
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
          ≤ Cg * gaussianDecay α₁ t w) ∧
      (∀ t : ℝ, 0 < t → ∀ w : Vec d,
        t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
          CH * gaussianDecay α₂ t w) := by
  have : IsProbabilityMeasure Pr := hP.1
  have hsymm := homogenizedMatrix_transpose hP hΛ
  have hA : HomogenizedMatrixBounds (homogenizedMatrix Pr) Λ := by
    rw [← S.homogenized_eq_homogenizedMatrix hP hΛ]
    exact S.homogenizedMatrixBounds hΛ
  obtain ⟨CT, hCT0, hCT⟩ := exists_homogenizedHeatKernel_taylor_le (d := d) hα₁ hα hε hεα
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gradient_homogenizedHeatKernel_le_gaussianDecay (d := d) hα₁
  obtain ⟨CH, hCH0, hCH⟩ := exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay (d := d) hα₂
  exact ⟨CT, Cg, CH, hCT0, hCg0, hCH0, hCT _ hsymm hA, hCg _ hsymm hA, hCH _ hsymm hA⟩

/-! ## The assembly for the small radii -/

/-- `c ≤ t^a` for `t ≥ c^{1/a}`, `c, a > 0`. -/
private theorem le_rpow_of_threshold_g10 {c a t : ℝ} (hc : 0 < c) (ha : 0 < a)
    (ht : c ^ a⁻¹ ≤ t) : c ≤ t ^ a := by
  calc c = (c ^ a⁻¹) ^ a := (Real.rpow_inv_rpow hc.le ha.ne').symm
    _ ≤ t ^ a := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) ht ha.le

/-- **(8.71) for the small radii, with the rate** (AKM 21266-21420), for one realization: with
the scale `X ≥ 1` of the corrector bounds ((3.85) at `x` with exponent `γ`, (3.94) at `y` with
exponent `γ'`), of the `C^{1,1}` estimate (Theorem 8.12, `CaloricC11At`), of (8.52)
(`GreenGradientDecayAbove`) and of the corrector gradients (`‖∇φ_{e_k}‖_{L̲²(B_r(x))} ≤ L` for
`r ≥ X(x)`; Caccioppoli and (3.85), e.g. `vectorRms_corrector_grad_le` of the elliptic Step 3),
with (8.70) above `Y`, the bounds of `P̄_{ā}` (`homogenizedMatrix_kernel_bounds`), the radius
exponent `θ ∈ (0, 1)` (chosen at the assembly, erratum 8.20-E1: `theorem820RadiusExponent`) with
`p(1 - θ) ≥ 1` (`p` the power of the scale, erratum 8.20-s), the exponent `κ₀ ∈ (0, ½]` of the
radius `t^{1/2-κ₀}` and a rate `κ ≥ 0` at most `κ₀`, `θ/2`, `δ'(d-σ) - θ/2`, `γ(1-θ)/2` and
`γ'/2` ("after shrinking δ"): there is `C`, chosen before `t, x, y`, such that for `t ≥ 1`,
`Y(y) ≤ √(t/2)`, `X(y) ≤ √t` and `r ∈ [X(x)^p, t^{1/2-κ₀}]`,
`‖∇ₓP(t, ·, y) - ∇ₓH(t, ·, y)‖_{L̲²(B_r(x))} ≤ C t^{-κ} t^{-1/2} c(d,α,ε) G`.
For `t` above an explicit threshold `T₀` (where `X(x) ≤ ½ t^{(1-θ)/2} ≤ √t/8`, `ρ ≤ √t/8` and
the absorption of `|ξ|` hold) this is `green_gradient_small_radius_le` and
`small_radius_rates_le`; below `T₀` it is `green_gradient_crude_le` (Filled gap).
Filled gap (lead-approved, ra194 Note 2): (8.70) is used on `Q_r(t, x)` at times below `t`
(AKM 21324), so the hypothesis is `Y(y) ≤ √(t/2)`; the scale of (8.71) is `√2 Y` (with the
envelope scale, `theorem820GradientAbove_of_envelope`), so that `√t ⩾` the scale gives it. -/
theorem green_gradient_small_radius_rate {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ} {Y : Vec d → CoefficientField d Λ → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA CGf : ℝ → ℝ} {X : Vec d → ℝ}
    {C₁ C81 C82 α α₁ α₂ ε ε' θ γ γ' K K' δ' σ cB CT Cg CH L p κ κ₀ : ℝ}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁)
    (hP : IsParabolicGreenFunction a (Pg a) DxP DyP)
    (hDx : ∀ y : Vec d, ∀ τ : ℝ, 0 < τ →
      HasWeakGradient univ (fun w => Pg a τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ (Pg a) CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hX1 : ∀ x, 1 ≤ X x) (hC11 : ∀ x, CaloricC11At S a (X x) C₁ x)
    (hosc : ∀ x, CorrectorL2Above (fun e => (S.corrector e).potential a) x (X x) γ K)
    (hoscy : ∀ y, CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y (X y) γ' K')
    (hDφ : ∀ x r, X x ≤ r → (∀ (k i : Fin d),
      MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2 (volume.restrict (ball x r))) ∧
      ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L)
    (hGD : GreenGradientDecayAbove Λ DxP X CGf) (hCG0 : 0 ≤ CGf α)
    (hα : 0 < α) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hK : 0 ≤ K) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (t δ r : ℝ) (x y : Vec d), 0 < t → 0 ≤ δ → δ ≤ ε * t → δ ≤ r ^ 2 → 0 < r →
      r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
        |homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) +
            dot (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y)) (z.1 - x) -
            homogenizedHeatKernel (homogenizedMatrix Pr) z.2 (z.1 - y)| ≤
          CT * envelopeConst d α ε * t⁻¹ * gaussianDecay α t (x - y) * r ^ 2)
    (hCg0 : 0 ≤ Cg)
    (hCg : ∀ t : ℝ, 0 < t → ∀ w : Vec d,
      Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) w)
        ≤ Cg * gaussianDecay α₁ t w)
    (h870 : Theorem820PointwiseAbove S Pg Y δ' σ cB α₁ a) (hcB : 0 ≤ cB)
    (hκ : 0 ≤ δ' * ((d : ℝ) - σ)) (hL : 0 ≤ L) (hCH0 : 0 ≤ CH) (hε' : 0 < ε')
    (hεα₂ : α * (1 + ε) ^ 2 ≤ α₂ - 4 * ε')
    (hH : ∀ t : ℝ, 0 < t → ∀ w : Vec d,
      t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) w ≤
        CH * gaussianDecay α₂ t w)
    (hγ : 0 < γ) (hγ' : 0 ≤ γ') (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 1 ≤ p * (1 - θ))
    (hκ₀ : 0 < κ₀) (hκ₀' : κ₀ ≤ 1 / 2) (hκ0 : 0 ≤ κ)
    (h0 : κ ≤ κ₀) (h1 : κ ≤ θ / 2) (h2 : κ ≤ δ' * ((d : ℝ) - σ) - θ / 2)
    (h3 : κ ≤ γ * (1 - θ) / 2) (h4 : κ ≤ γ' / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x y : Vec d), 1 ≤ t → Y y a ≤ Real.sqrt (t / 2) →
      X y ≤ Real.sqrt t → ∀ r : ℝ, X x ^ p ≤ r → r ≤ t ^ (1 / 2 - κ₀) →
        MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
            (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
          (volume.restrict (ball x r)) ∧
        vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
            (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
            (fun e => (S.corrector e).grad a) t z y) ≤
          C * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
            (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
  -- the constants
  set K₁ := 32 * C82 * C81 * C₁ * CA α₁ + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH * (1 + d * L)
    with hK₁
  set K₂ := (1 + d * L) * (4 * 2 ^ d) * (4 * C₁ * CA α₁ + CT) with hK₂
  set K₃ := (1 + d * L) * (4 * 2 ^ d) * cB with hK₃
  set K₄ := (1 + d * L) * (4 * 2 ^ d) * (d * K * Cg) with hK₄
  set K₅ := d * (2 * |K'| * (1 + correctorHeatAverageConst d)) * CH * (1 + 1 / (4 * ε'))
    with hK₅
  set Cm := K₁ + K₂ + 2 ^ (1 + δ' * ((d : ℝ) - σ)) * K₃ + 2 ^ γ * K₄ + K₅ with hCm
  set Cc := CGf α + (Cg + (1 + Real.sqrt d) * (d : ℝ) ^ 2 * CH) * (1 + d * L) + K₅ with hCc
  set Ra := (4 * 2 ^ d * (d : ℝ) * K + 1) ^ γ⁻¹ with hRa
  set T₀ := max (max (max ((2 : ℝ) ^ (κ₀ * (1 - θ))⁻¹) ((4 : ℝ) ^ (θ / 2)⁻¹))
    ((8 : ℝ) ^ κ₀⁻¹)) (max ((2 * Ra) ^ ((1 - θ) / 2)⁻¹) 1) with hT₀
  have hℓ : 0 ≤ 1 + (d : ℝ) * L := by positivity
  have hC80 : 0 ≤ 2 * |K'| * (1 + correctorHeatAverageConst d) := by
    have := correctorHeatAverageConst_nonneg (d := d); positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄]; positivity
  have hK₅0 : 0 ≤ K₅ := by rw [hK₅]; positivity
  have hCm0 : 0 ≤ Cm := by
    rw [hCm]
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 + δ' * ((d : ℝ) - σ))
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) γ
    positivity
  have hCc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have hT₀1 : 1 ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT₀κ : 0 ≤ T₀ ^ κ := Real.rpow_nonneg (by linarith) _
  refine ⟨Cm + Cc * T₀ ^ κ, by positivity, fun t x y ht hY hXy r hr1 hr2 => ?_⟩
  have ht0 : 0 < t := by linarith
  have hXx := hX1 x
  have hp1 : 1 ≤ p := by
    have hp0 : 0 < p := by
      by_contra h
      rw [not_lt] at h
      have : p * (1 - θ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
      linarith
    have : p * (1 - θ) ≤ p := mul_le_of_le_one_right hp0.le (by linarith)
    linarith
  have hXr : X x ≤ r := (Real.self_le_rpow_of_one_le hXx hp1).trans hr1
  have hr0 : 0 < r := by linarith
  have hu0 : 0 ≤ (Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y)) := by
    have := gaussianDecay_nonneg (α := α) ht0 (x - y)
    have := one_le_envelopeConst (d := d) hα.le hε
    have := Real.sqrt_nonneg t
    positivity
  have htκ : 0 ≤ t ^ (-κ) := Real.rpow_nonneg ht0.le _
  have hrt : r ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact hr2.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  by_cases hbig : T₀ ≤ t
  · -- the conditions of Step 3
    have hTa : (2 : ℝ) ^ (κ₀ * (1 - θ))⁻¹ ≤ t :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hbig)
    have hTb : (4 : ℝ) ^ (θ / 2)⁻¹ ≤ t :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hbig)
    have hTc : (8 : ℝ) ^ κ₀⁻¹ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbig)
    have hTd : (2 * Ra) ^ ((1 - θ) / 2)⁻¹ ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbig)
    have hθ' : 0 < 1 - θ := by linarith
    have ha := le_rpow_of_threshold_g10 (by norm_num) (by positivity) hTa
    have hb := le_rpow_of_threshold_g10 (by norm_num) (by positivity) hTb
    have hc := le_rpow_of_threshold_g10 (by norm_num) hκ₀ hTc
    have hRa0 : 0 < Ra := Real.rpow_pos_of_pos (by positivity) _
    have hd := le_rpow_of_threshold_g10 (by positivity) (by positivity) hTd
    have hs : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
    have hpθ : 0 < t ^ ((1 - θ) / 2) := Real.rpow_pos_of_pos ht0 _
    -- `X(x) ≤ r₀`
    have hXr0 : X x ≤ t ^ ((1 - θ) / 2) / 2 := by
      have hXp0 : 0 ≤ X x ^ p := Real.rpow_nonneg (by linarith) _
      have hp0 : 0 < p := by linarith
      have e1 : X x = (X x ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (by linarith) hp0.ne').symm
      have h1 : X x ≤ t ^ ((1 / 2 - κ₀) * p⁻¹) := by
        rw [e1, Real.rpow_mul ht0.le]
        exact Real.rpow_le_rpow hXp0 (hr1.trans hr2) (inv_nonneg.2 hp0.le)
      have hpi : p⁻¹ ≤ 1 - θ := by
        rw [inv_le_iff_one_le_mul₀ hp0]; linarith
      have h2 : t ^ ((1 / 2 - κ₀) * p⁻¹) ≤ t ^ ((1 - θ) / 2 - κ₀ * (1 - θ)) :=
        Real.rpow_le_rpow_of_exponent_le ht (by
          have := mul_le_mul_of_nonneg_left hpi (show (0 : ℝ) ≤ 1 / 2 - κ₀ by linarith)
          linarith)
      have h3 : t ^ ((1 - θ) / 2 - κ₀ * (1 - θ)) * t ^ (κ₀ * (1 - θ)) = t ^ ((1 - θ) / 2) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have h4 : 0 ≤ t ^ ((1 - θ) / 2 - κ₀ * (1 - θ)) := Real.rpow_nonneg ht0.le _
      have h5 : t ^ ((1 - θ) / 2 - κ₀ * (1 - θ)) * 2 ≤ t ^ ((1 - θ) / 2) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left ha h4
      linarith
    -- `r₀ ≤ √t/8`
    have hr8 : t ^ ((1 - θ) / 2) / 2 ≤ Real.sqrt t / 8 := by
      have e : Real.sqrt t = t ^ ((1 - θ) / 2) * t ^ (θ / 2) := by
        rw [hs, ← Real.rpow_add ht0]; congr 1; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hb hpθ.le
      linarith
    -- `ρ ≤ √t/8`
    have hρ : t ^ (1 / 2 - κ₀) ≤ Real.sqrt t / 8 := by
      have e : Real.sqrt t = t ^ (1 / 2 - κ₀) * t ^ κ₀ := by
        rw [hs, ← Real.rpow_add ht0]; congr 1; ring
      have h0 : 0 ≤ t ^ (1 / 2 - κ₀) := Real.rpow_nonneg ht0.le _
      rw [e]
      have := mul_le_mul_of_nonneg_left hc h0
      linarith
    -- the absorption
    have habs : 2 * 2 ^ d * (d : ℝ) * K * (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ 1 / 2 := by
      have hr0' : Ra ≤ t ^ ((1 - θ) / 2) / 2 := by linarith
      have h1 : (t ^ ((1 - θ) / 2) / 2) ^ (-γ) ≤ Ra ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hRa0 hr0' (by linarith)
      have h2 : Ra ^ (-γ) = (4 * 2 ^ d * (d : ℝ) * K + 1)⁻¹ := by
        rw [Real.rpow_neg hRa0.le, hRa, Real.rpow_inv_rpow (by positivity) hγ.ne']
      rw [h2] at h1
      have hM0 : 0 ≤ 2 * 2 ^ d * (d : ℝ) * K := by positivity
      have h3 : 2 * 2 ^ d * (d : ℝ) * K * (4 * 2 ^ d * (d : ℝ) * K + 1)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hM0).trans h3
    -- Step 3
    set δ := min (ε * t) 1 with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) one_pos
    have hδt : δ ≤ ε * t := min_le_left _ _
    have hδX : δ ≤ X x ^ 2 := (min_le_right _ _).trans (one_le_pow₀ hXx)
    have hYy : Y y a ≤ Real.sqrt (t / 2) := hY
    obtain hsm := green_gradient_small_radius_le (ρ := t ^ (1 / 2 - κ₀)) S h81 h82 hC81 hC82 hC₁
      hP (hDx y) hNA hCA hφc hφg (hC11 x) hα.le hα₁ hα₁Λ hε hεα ht0 (by linarith) hδ0 hδt hδX hK
      (hosc x) hCT0 hCT hCg0 (hCg t ht0 (x - y)) h870 hcB hκ hYy hXr0 hr8 habs hρ hL hCH0 hε'
      hεα₂ (hH t ht0) (hoscy y) hγ' hXy (fun r h1 _ => (hDφ x r h1).1)
      (fun r h1 _ => (hDφ x r h1).2) r hXr hr2
    refine ⟨hsm.1, hsm.2.trans ?_⟩
    have hrate := small_radius_rates_le (t := t) (θ := θ) (γ := γ) (γ' := γ') (δ' := δ')
      (D := (d : ℝ) - σ) (κ := κ) (κ₀ := κ₀) ht hK₁0 hK₂0 hK₃0 hK₄0 hK₅0 h0 h1 h2 h3 h4
    calc _ ≤ Cm * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) :=
          mul_le_mul_of_nonneg_right hrate hu0
      _ ≤ (Cm + Cc * T₀ ^ κ) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ htκ) hu0
          have := mul_nonneg hCc0 hT₀κ
          linarith
  · -- the bounded times
    rw [not_le] at hbig
    have hαΛ : α < Λ⁻¹ := by
      have : α ≤ α * (1 + ε) ^ 2 := le_mul_of_one_le_right hα.le (one_le_pow₀ (by linarith))
      linarith
    have hαα₁ : α ≤ α₁ := by
      have : α ≤ α * (1 + ε) ^ 2 := le_mul_of_one_le_right hα.le (one_le_pow₀ (by linarith))
      linarith
    obtain ⟨hGDm, hGDb⟩ := hGD α hα hαΛ t ht0 y x r hXr hrt
    have hcr := green_gradient_crude_le S ht hr0 hrt hL hCH0 hα.le hε hε' hεα₂ (hH t ht0) hφc
      ((hDφ x r hXr).1) ((hDφ x r hXr).2) (hoscy y) hγ' hXy hαα₁ hCg0 (hCg t ht0 (x - y)) hCG0
      hGDm hGDb
    refine ⟨hcr.1, hcr.2.trans ?_⟩
    have hT : 1 ≤ T₀ ^ κ * t ^ (-κ) := by
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos ht0 _), one_mul]
      exact Real.rpow_le_rpow ht0.le hbig.le hκ0
    have hcc : Cc ≤ Cc * T₀ ^ κ * t ^ (-κ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right hCc0 hT
    calc _ ≤ Cc * ((Real.sqrt t)⁻¹ * (envelopeConst d α ε * gaussianDecay α t (x - y))) :=
          le_rfl
      _ ≤ (Cm + Cc * T₀ ^ κ) * t ^ (-κ) * ((Real.sqrt t)⁻¹ *
          (envelopeConst d α ε * gaussianDecay α t (x - y))) := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          have := mul_nonneg hCm0 htκ
          rw [add_mul]
          linarith

end QSH
