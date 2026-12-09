import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllKAtRound

/-!
# Theorem 3.8 `(i)_k`–`(iii)_k` at every centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 with Remark 3.13, for every `k`.

The scale is the stationary extension `X̃_s` (`stationaryScale`; erratum E-3.13-lattice, see
`Theorem38Round.lean`) of the single scale `X_s` of `theorem_3_8_origin_scale`, for which
`(i)_k`–`(iii)_k` hold at the origin. As in Remark 3.13: `X̃_s` is jointly measurable in `(a, x)`
and `O_s(C)` at every centre; for each centre `x` one chooses `y ∈ ℤ^d` with
`2|x - y| + X_s(T_y a) < X̃_s(x)`, the statements at the origin for the translated field `T_y a`
(the law is invariant under `T_y`) are the statements on the balls centred at `y`, and the
comparison of centres (`ae_i_at_stationaryScale`, `ae_ii_at_stationaryScale`,
`ae_iii_at_stationaryScale`) passes from `y` to `x`. `theorem_3_8_at` carries the three
statements on the one scale `X̃_s`. The exponent, the constants and the scale depend on `k`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Theorem 3.8 `(i)_k` at every centre `x ∈ ℝ^d`** (Remark 3.13): the scale `X a x` is jointly
measurable, it is `O_s(C_X)` at every centre `x`, and, almost surely, for every centre `x`, every
`u ∈ A_k` is close to an `Ā_k` element on all the balls `B_R(x)` with `R ≥ X a x`. The scale is the
stationary extension `X̃_s` of the scale `X_s` of `theorem_3_8_origin_scale`. -/
theorem theorem_3_8_i_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨δ₁, δ₂, hδ₁0, hδ₁1, hδ₂0, hδ₂1, C₁, C₂, C₃, c₀, CX₀, hC₁, hC₂, hC₃, hc₀0, hc₀s, hCX₀,
    h⟩ := theorem_3_8_origin_scale hd hΛ hs hsd k
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
  obtain ⟨K, hK, hat⟩ := ae_i_at_stationaryScale (d := d) (Λ := Λ) k
  refine ⟨δ₁, hδ₁0, hδ₁1, K * C₁,
    2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)),
    mul_nonneg hK hC₁,
    by positivity, fun P hP => ?_⟩
  obtain ⟨X₁, X₂, X₃, X₀, hX₀, h1, h2, h3, hc, hae₁, hae₂, hae₃⟩ :=
    h P hP
  have h0 : ∀ a, 0 ≤ X₀ a := fun a => by linarith [hc a]
  exact ⟨stationaryScale X₀, measurable_stationaryScale hX₀.1,
    osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x),
    hat hP hδ₁0.le hC₁ (fun a => by linarith [h1 a, h0 a]) h0 hae₁⟩

/-- **Theorem 3.8 `(ii)_k` at every centre `x ∈ ℝ^d`** (Remark 3.13), with the stationary extension
`X̃_s` of the scale `X_s` of `theorem_3_8_origin_scale`. -/
theorem theorem_3_8_ii_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨δ₁, δ₂, hδ₁0, hδ₁1, hδ₂0, hδ₂1, C₁, C₂, C₃, c₀, CX₀, hC₁, hC₂, hC₃, hc₀0, hc₀s, hCX₀,
    h⟩ := theorem_3_8_origin_scale hd hΛ hs hsd k
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
  obtain ⟨K, hK, hat⟩ := ae_ii_at_stationaryScale (d := d) (Λ := Λ) k
  refine ⟨δ₂, hδ₂0, hδ₂1, K * C₂,
    2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)),
    mul_nonneg hK hC₂,
    by positivity, fun P hP => ?_⟩
  obtain ⟨X₁, X₂, X₃, X₀, hX₀, h1, h2, h3, hc, hae₁, hae₂, hae₃⟩ :=
    h P hP
  have h0 : ∀ a, 0 ≤ X₀ a := fun a => by linarith [hc a]
  exact ⟨stationaryScale X₀, measurable_stationaryScale hX₀.1,
    osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x),
    hat hP hδ₂0.le hC₂ (fun a => by linarith [h2 a, h0 a]) h0 hae₂⟩

/-- **Theorem 3.8 `(iii)_k` at every centre `x ∈ ℝ^d`** (Remark 3.13): the scale `X a x` is jointly
measurable, it is `O_s(C_X)` at every centre `x`, and, almost surely, for every centre `x`, every
solution `u` in a ball `B_R(x)` with `R ≥ X a x` is approximated by an element of `A_k` on the
balls `B_r(x)`, `X a x ≤ r ≤ R`. The scale is the stationary extension `X̃_s` of the scale `X_s` of
`theorem_3_8_origin_scale`. -/
theorem theorem_3_8_iii_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (k : ℕ) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ R : ℝ, X a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
          ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, X a x ≤ r → r ≤ R →
            scalarRms volume (ball x r) (fun y => u y - φ y) ≤
              C * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  obtain ⟨δ₁, δ₂, hδ₁0, hδ₁1, hδ₂0, hδ₂1, C₁, C₂, C₃, c₀, CX₀, hC₁, hC₂, hC₃, hc₀0, hc₀s, hCX₀,
    h⟩ := theorem_3_8_origin_scale hd hΛ hs hsd k
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
  obtain ⟨K, hK, hat⟩ := ae_iii_at_stationaryScale (d := d) (Λ := Λ) k
  refine ⟨K * (1 + C₃),
    2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)),
    mul_nonneg hK (by linarith),
    by positivity, fun P hP => ?_⟩
  obtain ⟨X₁, X₂, X₃, X₀, hX₀, h1, h2, h3, hc, hae₁, hae₂, hae₃⟩ :=
    h P hP
  have h0 : ∀ a, 0 ≤ X₀ a := fun a => by linarith [hc a]
  exact ⟨stationaryScale X₀, measurable_stationaryScale hX₀.1,
    osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x),
    hat hP hδ₁0.le hC₁ hC₃ hc₀0 hc₀s h1 h3 hc hae₁ hae₃⟩

/-- Enlarging the constant and lowering the exponent in `C R^{-δ} N`, for `R ≥ 1`. -/
private theorem mul_rpow_neg_mul_le_of_le {C₁ C δ₁ δ R N : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C)
    (hδ : δ ≤ δ₁) (hR : 1 ≤ R) (hN : 0 ≤ N) : C₁ * R ^ (-δ₁) * N ≤ C * R ^ (-δ) * N := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul hC
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity) (hC₁.trans hC)) hN

/-- **Theorem 3.8 at every centre, for every `k`** (Remark 3.13): for each `k` there is one scale
field `X a x`, jointly measurable in `(a, x)` and `O_s(C_X)` at every centre `x`, such that, almost
surely, for every centre `x`, the statements `(i)_k`, `(ii)_k` and `(iii)_k` of Theorem 3.8 hold on
the balls centred at `x` with radii above `X a x`. It is the stationary extension `X̃_s` of the one
scale `X_s` of `theorem_3_8_origin_scale`, as in Remark 3.13. -/
theorem theorem_3_8_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p) ∧
        (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
          ∀ R : ℝ, X a x ≤ R → scalarRms volume (ball x R) (fun y => u y - p y) ≤
            C * R ^ (-δ) * scalarRms volume (ball x R) p) ∧
        (∀ R : ℝ, X a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
          ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, X a x ≤ r → r ≤ R →
            scalarRms volume (ball x r) (fun y => u y - φ y) ≤
              C * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u) := by
  obtain ⟨δ₁, δ₂, hδ₁0, hδ₁1, hδ₂0, hδ₂1, C₁, C₂, C₃, c₀, CX₀, hC₁, hC₂, hC₃, hc₀0, hc₀s, hCX₀,
    h⟩ := theorem_3_8_origin_scale hd hΛ hs hsd k
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀
  obtain ⟨K₁, hK₁, hat₁⟩ := ae_i_at_stationaryScale (d := d) (Λ := Λ) k
  obtain ⟨K₂, hK₂, hat₂⟩ := ae_ii_at_stationaryScale (d := d) (Λ := Λ) k
  obtain ⟨K₃, hK₃, hat₃⟩ := ae_iii_at_stationaryScale (d := d) (Λ := Λ) k
  have hC₁C : K₁ * C₁ ≤ max (max (K₁ * C₁) (K₂ * C₂)) (K₃ * (1 + C₃)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC₂C : K₂ * C₂ ≤ max (max (K₁ * C₁) (K₂ * C₂)) (K₃ * (1 + C₃)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC₃C : K₃ * (1 + C₃) ≤ max (max (K₁ * C₁) (K₂ * C₂)) (K₃ * (1 + C₃)) := le_max_right _ _
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, (min_le_left _ _).trans hδ₁1,
    max (max (K₁ * C₁) (K₂ * C₂)) (K₃ * (1 + C₃)),
    2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)),
    (mul_nonneg hK₁ hC₁).trans hC₁C, by positivity, fun P hP => ?_⟩
  obtain ⟨X₁, X₂, X₃, X₀, hX₀, h1, h2, h3, hc, hae₁, hae₂, hae₃⟩ :=
    h P hP
  have h0 : ∀ a, 0 ≤ X₀ a := fun a => by linarith [hc a]
  refine ⟨stationaryScale X₀, measurable_stationaryScale hX₀.1,
    osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x), ?_⟩
  filter_upwards [hat₁ hP hδ₁0.le hC₁ (fun a => by linarith [h1 a, h0 a]) h0 hae₁,
    hat₂ hP hδ₂0.le hC₂ (fun a => by linarith [h2 a, h0 a]) h0 hae₂,
    hat₃ hP hδ₁0.le hC₁ hC₃ hc₀0 hc₀s h1 h3 hc hae₁ hae₃] with a ha₁ ha₂ ha₃ x
  have h1x : 1 ≤ stationaryScale X₀ a x := one_le_two.trans (two_le_stationaryScale h0 a x)
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR u hu => ?_⟩
  · obtain ⟨p, hp, hb⟩ := ha₁ x u hu
    exact ⟨p, hp, fun R hR => (hb R hR).trans (mul_rpow_neg_mul_le_of_le (mul_nonneg hK₁ hC₁)
      hC₁C (min_le_left _ _) (h1x.trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨u, hu, hb⟩ := ha₂ x p hp
    exact ⟨u, hu, fun R hR => (hb R hR).trans (mul_rpow_neg_mul_le_of_le (mul_nonneg hK₂ hC₂)
      hC₂C (min_le_right _ _) (h1x.trans hR) (scalarRms_nonneg _ _))⟩
  · obtain ⟨φ, hφ, hb⟩ := ha₃ x R hR u hu
    refine ⟨φ, hφ, fun r hr hrR => (hb r hr hrR).trans ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le one_pos (h1x.trans hr)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃C
      (pow_nonneg (div_nonneg hr0.le (hr0.le.trans hrR)) _)) (scalarRms_nonneg _ _)

end QSH
