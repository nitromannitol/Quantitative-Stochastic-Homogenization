import QuantitativeStochasticHomogenization.AppC.GlobalMeyers
import QuantitativeStochasticHomogenization.AppC.BallIntegralContinuity

/-!
# Theorem C.7 with the constants before the domain: boundary density at a larger scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Theorem C.7. Filled gap (L331-unif): the proof of Lemma 3.31 applies Theorem C.7 on a
family of domains with constants that must not depend on the domain. The uniform forms
`theorem_C_7_zero_uniform` and `theorem_C_7_of_boundaryDensity_uniform` (`GlobalMeyers`) choose
`δ(d, Λ, c)` first and `C(d, Λ, c, R, v)` before the domain `U ⊆ B_R` with `|U| ≥ v` and boundary
density `c` up to `2R`. This file supplies the change of scale of the boundary density:

* `HasBoundaryDensity.of_le_scale`: boundary density `c` up to `R₀` gives boundary density
  `c (R₀/R₁)^d` up to `R₁ ≥ R₀`.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Boundary density at a larger scale**: if `U` has boundary density `c` up to the scale `R₀`,
it has boundary density `c (R₀/R₁)^d` up to every scale `R₁ ≥ R₀` (for `r ∈ (R₀, R₁]` compare
`B_r(z)` with `B_{R₀}(z)`). -/
theorem HasBoundaryDensity.of_le_scale {U : Set (Vec d)} {c R₀ R₁ : ℝ}
    (h : HasBoundaryDensity U c R₀) (hc : 0 ≤ c) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    HasBoundaryDensity U (c * (R₀ / R₁) ^ d) R₁ := by
  have hR₁ : 0 < R₁ := hR₀.trans_le hR
  have hq1 : (R₀ / R₁) ^ d ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hR₁).2 hR)
  intro z hz r hr hrR
  rcases le_or_gt r R₀ with hr0 | hr0
  · obtain ⟨h1, h2⟩ := h z hz r hr hr0
    have hle : c * (R₀ / R₁) ^ d * volume.real (ball z r) ≤ c * volume.real (ball z r) := by
      have hb : 0 ≤ volume.real (ball z r) := measureReal_nonneg
      have := mul_le_mul_of_nonneg_left hq1 hc
      nlinarith
    exact ⟨hle.trans h1, hle.trans h2⟩
  · obtain ⟨h1, h2⟩ := h z hz R₀ hR₀ le_rfl
    have hsub : ball z R₀ ⊆ ball z r := fun y hy =>
      (show euclideanNorm (y - z) < R₀ from hy).trans hr0
    have hω : 0 ≤ volume.real (ball (0 : Vec d) 1) := measureReal_nonneg
    have hpow : (R₀ / R₁) ^ d * r ^ d ≤ R₀ ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [div_mul_eq_mul_div, div_le_iff₀ hR₁]
      exact mul_le_mul_of_nonneg_left hrR hR₀.le
    have hle : c * (R₀ / R₁) ^ d * volume.real (ball z r) ≤ c * volume.real (ball z R₀) := by
      rw [volume_real_ball_eq_pow_mul z hr, volume_real_ball_eq_pow_mul z hR₀]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hω) hc
      linarith
    have hfin : volume (ball z r) ≠ ⊤ := volume_ball_ne_top' z r
    refine ⟨hle.trans (h1.trans ?_), hle.trans (h2.trans ?_)⟩
    · exact measureReal_mono (inter_subset_inter_left _ hsub)
        (measure_ne_top_of_subset inter_subset_left hfin)
    · exact measureReal_mono (sdiff_subset_sdiff_left hsub)
        (measure_ne_top_of_subset sdiff_subset hfin)

end QSH
