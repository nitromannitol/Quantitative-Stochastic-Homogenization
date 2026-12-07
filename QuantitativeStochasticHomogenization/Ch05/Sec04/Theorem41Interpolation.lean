import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Theorem 4.1, Step 2: the interpolation behind (4.132)

In dimensions `d > 2` the proof of Theorem 4.1 interpolates, by Lemma A.3, between the uniform
bound `|∫ Φ_{x,r} ∇φ_e| ≤ O_{s̄}(C)` coming from (3.87) and the decay (4.2),
`|∫ Φ_{x,r} ∇φ_e| ≤ O_{s₁}(C r^{-d/2})` for `s₁ < 2`. This file records that step for an
arbitrary nonnegative random variable.

* `OsBound.interpolate`: Lemma A.3 (ii) applied to `X = X^t X^{1-t}`.
* `OsBound.interpolate_rpow_neg_div`: the form used for (4.132). The decay `r^{-d/s̄}` of the
  printed (4.132) is reached for every `s < s̄² / (2 (s̄ - 1))`, a number in `(2, s̄)`; with
  `t = 2/s̄`, Lemma A.3 (ii) gives the exponent `(t/s₁ + (1 - t)/s̄)⁻¹`, which stays below
  `s̄² / (2 (s̄ - 1))` for `s₁ < 2`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.3 (ii) as an interpolation**: if `0 ≤ X`, `X ≤ O_{s₁}(θ₁)` and `X ≤ O_{s₂}(θ₂)`,
then for every `t ∈ (0, 1)`, writing `X = X^t X^{1-t}`,
`X ≤ O_σ(θ₁^t θ₂^{1-t})` with `σ = (s₁/t)(s₂/(1-t)) / (s₁/t + s₂/(1-t))`, that is
`1/σ = t/s₁ + (1-t)/s₂`. -/
theorem OsBound.interpolate {X : Ω → ℝ} {s₁ s₂ θ₁ θ₂ t : ℝ} (h₁ : OsBound P X s₁ θ₁)
    (h₂ : OsBound P X s₂ θ₂) (hX0 : ∀ ω, 0 ≤ X ω) (ht0 : 0 < t) (ht1 : t < 1) :
    OsBound P X (s₁ / t * (s₂ / (1 - t)) / (s₁ / t + s₂ / (1 - t)))
      (θ₁ ^ t * θ₂ ^ (1 - t)) := by
  have h := (h₁.rpow hX0 ht0).mul (h₂.rpow hX0 (sub_pos.2 ht1))
    (fun ω => Real.rpow_nonneg (hX0 ω) _) (fun ω => Real.rpow_nonneg (hX0 ω) _)
  refine h.of_le h₁.1 fun ω => le_of_eq ?_
  rw [← Real.rpow_add' (hX0 ω) (by norm_num), add_sub_cancel, Real.rpow_one]

/-- **The interpolation of (4.132)** (Theorem 4.1, Step 2, `d > 2`): for `s̄ > 2` and
`0 < s < s̄² / (2 (s̄ - 1))` there is `s₁ ∈ (0, 2)` such that, for every nonnegative `X`, every
`r ≥ 1` and every real `d`, `X ≤ O_{s₁}(C₁ r^{-d/2})` (the form of (4.2)) and `X ≤ O_{s̄}(C₀)`
(the form of the uniform bound from (3.87)) give, by Lemma A.3 (ii) with `t = 2/s̄`,
`X ≤ O_s(C r^{-d/s̄})` with `C = (2e - 1)^{1/s} C₁^{2/s̄} C₀^{1 - 2/s̄}`, the decay of (4.132). -/
theorem OsBound.interpolate_rpow_neg_div {sbar s : ℝ} (hsbar : 2 < sbar) (hs : 0 < s)
    (hss : s < sbar ^ 2 / (2 * (sbar - 1))) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 2 ∧ ∀ [IsProbabilityMeasure P] {X : Ω → ℝ} {d r C₀ C₁ : ℝ},
      (∀ ω, 0 ≤ X ω) → 1 ≤ r →
      OsBound P X s₁ (C₁ * r ^ (-d / 2)) → OsBound P X sbar C₀ →
      OsBound P X s ((2 * Real.exp 1 - 1) ^ s⁻¹ * C₁ ^ (2 / sbar) * C₀ ^ (1 - 2 / sbar) *
        r ^ (-d / sbar)) := by
  have hsb0 : 0 < sbar := by linarith
  set t : ℝ := 2 / sbar with ht
  have ht0 : 0 < t := div_pos two_pos hsb0
  have ht1 : t < 1 := (div_lt_one hsb0).2 hsbar
  set m : ℝ := 1 / s - (1 - t) / sbar with hm
  -- `t / 2 < m` is the condition `s < s̄² / (2 (s̄ - 1))`.
  have hmt : t / 2 < m := by
    have h1 : 0 < 2 * (sbar - 1) := by linarith
    rw [lt_div_iff₀ h1] at hss
    rw [hm, ht, lt_sub_iff_add_lt, lt_div_iff₀ hs]
    field_simp
    nlinarith
  have hm0 : 0 < m := lt_trans (by positivity) hmt
  set s₁ : ℝ := (t / m + 2) / 2 with hs₁
  have htm : t / m < 2 := by
    rw [div_lt_iff₀ hm0]
    linarith
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁2 : s₁ < 2 := by rw [hs₁]; linarith
  refine ⟨s₁, hs₁0, hs₁2, ?_⟩
  intro _ X d r C₀ C₁ hX0 hr h₁ h₂
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hC₁ : 0 < C₁ := by
    have := h₁.scale_pos
    exact pos_of_mul_pos_left this (Real.rpow_pos_of_pos hr0 _).le
  have hC₀ : 0 < C₀ := h₂.scale_pos
  have hI := h₁.interpolate h₂ hX0 ht0 ht1
  -- The exponent of the interpolation is at least `s`.
  have hσ : s ≤ s₁ / t * (sbar / (1 - t)) / (s₁ / t + sbar / (1 - t)) := by
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have hA : 0 < s₁ / t := div_pos hs₁0 ht0
    have hB : 0 < sbar / (1 - t) := div_pos hsb0 h1t
    have heq : s₁ / t * (sbar / (1 - t)) / (s₁ / t + sbar / (1 - t)) =
        (t / s₁ + (1 - t) / sbar)⁻¹ := by
      field_simp
      ring
    have hsum : t / s₁ + (1 - t) / sbar ≤ 1 / s := by
      have hts : t / s₁ ≤ m := by
        rw [div_le_iff₀ hs₁0, hs₁]
        have : t = t / m * m := by field_simp
        nlinarith
      rw [hm] at hts
      linarith
    have hpos : 0 < t / s₁ + (1 - t) / sbar := by positivity
    rw [heq, ← one_div, le_div_iff₀ hpos]
    rw [le_div_iff₀ hs] at hsum
    linarith
  have hJ := hI.mono_exponent hs hσ
  refine hJ.mono_scale (le_of_eq ?_)
  rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
    show -d / 2 * t = -d / sbar by rw [ht]; field_simp]
  ring

end QSH
