import QuantitativeStochasticHomogenization.AppC.LipschitzBoundaryDensity
import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolder

/-!
# The geometric constant of bounded Lipschitz domains

Boundary density controls both volume ratios in (C.13) at bounded radii.
At large radii the denominator of the interior ratio has a fixed positive
lower bound, and the complement occupies a fixed fraction of each boundary ball.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

private theorem interior_ball_volume_lower {d : ℕ} {U : Set (Vec d)}
    (hUo : IsOpen U) {c : ℝ} (hc : c ≤ 1) (hden : HasBoundaryDensity U c 1)
    {z : Vec d} (hz : z ∈ U) {r s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hsr : 2 * s ≤ r / 2) :
    c * volume.real (ball z s) ≤ volume.real (ball z (r / 2) ∩ U) := by
  have hfin : volume (ball z (r / 2) ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono inter_subset_left)
  by_cases hsub : ball z s ⊆ U
  · have hsmall : ball z s ⊆ ball z (r / 2) :=
      ball_subset_ball_of_norm (by
        have hzero : euclideanNorm (z - z) = 0 := by simp [euclideanNorm, euclideanSq, dot]
        linarith)
    exact (mul_le_of_le_one_left measureReal_nonneg hc).trans
      (measureReal_mono (subset_inter hsmall hsub) hfin)
  · obtain ⟨y, hy, hyz⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball z hs)
      ⟨z, QSH.mem_ball_self z hs, hz⟩ hsub
    have hyz' : euclideanNorm (y - z) < s := hyz
    have hsmall : ball y s ⊆ ball z (r / 2) := ball_subset_ball_of_norm (by linarith)
    have hvol : volume.real (ball z s) = volume.real (ball y s) := by
      rw [volume_real_ball_eq_unit z hs, volume_real_ball_eq_unit y hs]
    rw [hvol]
    exact ((hden y hy s hs hs₁).1).trans
      (measureReal_mono (inter_subset_inter_left U hsmall) hfin)

/-- The interior supremum in the definition of `kappaConstant` is finite.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `interior_kappa_lt_top`. -/
theorem interior_kappa_lt_top_of_isLipschitzOpenSet {d : ℕ} {U : Set (Vec d)}
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) :
    (⨆ (z : Vec d) (_ : z ∈ U) (r : ℝ) (_ : 0 < r),
      volume (ball z r ∩ U) / volume (ball z (r / 2) ∩ U)) < ⊤ := by
  obtain ⟨c, hc, hc₁, hden⟩ := hasBoundaryDensity_of_isLipschitzOpenSet hU hUb 1
  let ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  let C : ℝ := max ((4 : ℝ) ^ d / c) (volume.real U / (c * ω))
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun z => iSup_le fun hz => iSup_le fun r => iSup_le fun hr => ?_
  let s := min (r / 4) 1
  have hs : 0 < s := lt_min (by positivity) one_pos
  have hs₁ : s ≤ 1 := min_le_right _ _
  have hsr : 2 * s ≤ r / 2 := by
    have h := min_le_left (r / 4) (1 : ℝ)
    linarith
  have hlow := interior_ball_volume_lower hU.1 hc₁ hden hz hs hs₁ hsr
  have hBr : 0 < volume.real (ball z s) := by
    rw [volume_real_ball_eq_unit z hs]
    exact mul_pos (pow_pos hs _) hω
  have hD : 0 < volume.real (ball z (r / 2) ∩ U) := (mul_pos hc hBr).trans_le hlow
  have hNt : volume (ball z r ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono inter_subset_left)
  have hDt : volume (ball z (r / 2) ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' z _) (measure_mono inter_subset_left)
  have hbound : volume.real (ball z r ∩ U) ≤ C * volume.real (ball z (r / 2) ∩ U) := by
    by_cases hsmall : r / 4 ≤ 1
    · have hs_eq : s = r / 4 := min_eq_left hsmall
      have hC₀ : 0 ≤ (4 : ℝ) ^ d / c := by positivity
      have hvol : volume.real (ball z r) = (4 : ℝ) ^ d * volume.real (ball z s) := by
        rw [volume_real_ball_eq_unit z hr, volume_real_ball_eq_unit z hs]
        change r ^ d * ω = (4 : ℝ) ^ d * (s ^ d * ω)
        rw [← mul_assoc, ← mul_pow, hs_eq, show 4 * (r / 4) = r by ring]
      calc
        volume.real (ball z r ∩ U) ≤ volume.real (ball z r) :=
          measureReal_mono inter_subset_left (volume_ball_ne_top' z r)
        _ = (4 : ℝ) ^ d / c * (c * volume.real (ball z s)) := by
          rw [hvol]
          field_simp [hc.ne']
        _ ≤ (4 : ℝ) ^ d / c * volume.real (ball z (r / 2) ∩ U) :=
          mul_le_mul_of_nonneg_left hlow hC₀
        _ ≤ C * volume.real (ball z (r / 2) ∩ U) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
    · have hs_eq : s = 1 := min_eq_right (le_of_not_ge hsmall)
      rw [volume_real_ball_eq_unit z hs, hs_eq, one_pow, one_mul] at hlow
      have hC₀ : 0 ≤ volume.real U / (c * ω) := by positivity
      calc
        volume.real (ball z r ∩ U) ≤ volume.real U :=
          measureReal_mono inter_subset_right hUb.measure_lt_top.ne
        _ = volume.real U / (c * ω) * (c * ω) := by
          field_simp [hc.ne', hω.ne']
        _ ≤ volume.real U / (c * ω) * volume.real (ball z (r / 2) ∩ U) :=
          mul_le_mul_of_nonneg_left hlow hC₀
        _ ≤ C * volume.real (ball z (r / 2) ∩ U) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le
  have he := ENNReal.ofReal_le_ofReal ((div_le_iff₀ hD).2 hbound)
  rw [ENNReal.ofReal_div_of_pos hD, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal hNt, ENNReal.ofReal_toReal hDt] at he
  exact he

/-- `interior_kappa_lt_top_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem interior_kappa_lt_top {d : ℕ} {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    (⨆ (z : Vec d) (_ : z ∈ U) (r : ℝ) (_ : 0 < r),
      volume (ball z r ∩ U) / volume (ball z (r / 2) ∩ U)) < ⊤ :=
  interior_kappa_lt_top_of_isLipschitzOpenSet (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb

/-- The boundary supremum in the definition of `kappaConstant` is finite.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `exterior_kappa_lt_top`. -/
theorem exterior_kappa_lt_top_of_isLipschitzOpenSet {d : ℕ} {U : Set (Vec d)} (hd : 0 < d)
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) :
    (⨆ (z : Vec d) (_ : z ∈ frontier U) (r : ℝ) (_ : 0 < r),
      volume (ball z r) / volume (ball z r \ U)) < ⊤ := by
  let ω := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 < ω := PDE.volume_euclideanBall_toReal_pos 0 one_pos
  let R : ℝ := max 1 (2 * volume.real U / ω)
  obtain ⟨c, hc, _, hden⟩ := hasBoundaryDensity_of_isLipschitzOpenSet hU hUb R
  let a := min c (1 / 2 : ℝ)
  have ha : 0 < a := lt_min hc (by norm_num)
  have hac : a ≤ c := min_le_left _ _
  have ha2 : a ≤ 1 / 2 := min_le_right _ _
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hbound : ∀ (z : Vec d), z ∈ frontier U → ∀ r : ℝ, 0 < r →
      a * volume.real (ball z r) ≤ volume.real (ball z r \ U) := by
    intro z hz r hr
    by_cases hrR : r ≤ R
    · exact (mul_le_mul_of_nonneg_right hac measureReal_nonneg).trans
        (hden z hz r hr hrR).2
    · have hr1 : 1 ≤ r := (le_max_left _ _).trans (le_of_not_ge hrR)
      have hpow : r ≤ r ^ d := le_self_pow₀ hr1 hd.ne'
      have hvol : 2 * volume.real U ≤ volume.real (ball z r) := by
        have hvol' : 2 * volume.real U ≤ r * ω := by
          have h := (le_max_right (1 : ℝ) (2 * volume.real U / ω)).trans (le_of_not_ge hrR)
          exact (div_le_iff₀ hω).mp h
        rw [volume_real_ball_eq_unit z hr]
        exact hvol'.trans (mul_le_mul_of_nonneg_right hpow hω.le)
      have hdiff := le_measureReal_sdiff (μ := volume) (s₁ := ball z r) (s₂ := U) hUt
      have hfac := mul_le_mul_of_nonneg_right ha2 (measureReal_nonneg (μ := volume) (s := ball z r))
      linarith
  refine lt_of_le_of_lt (b := ENNReal.ofReal a⁻¹) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun z => iSup_le fun hz => iSup_le fun r => iSup_le fun hr => ?_
  have hrt : volume (ball z r) ≠ ⊤ := volume_ball_ne_top' z r
  have hdt : volume (ball z r \ U) ≠ ⊤ :=
    ne_top_of_le_ne_top hrt (measure_mono sdiff_subset)
  have hB : 0 < volume.real (ball z r) := ENNReal.toReal_pos (volume_ball_ne_zero' z hr) hrt
  have hD : 0 < volume.real (ball z r \ U) := lt_of_lt_of_le (mul_pos ha hB) (hbound z hz r hr)
  have hreal : volume.real (ball z r) / volume.real (ball z r \ U) ≤ a⁻¹ := by
    apply (div_le_iff₀ hD).2
    have h := hbound z hz r hr
    exact (le_inv_mul_iff₀ ha).2 h
  have he := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_div_of_pos hD] at he
  rw [measureReal_def, measureReal_def, ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hdt] at he
  exact he


/-- `exterior_kappa_lt_top_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem exterior_kappa_lt_top {d : ℕ} {U : Set (Vec d)} (hd : 0 < d)
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    (⨆ (z : Vec d) (_ : z ∈ frontier U) (r : ℝ) (_ : 0 < r),
      volume (ball z r) / volume (ball z r \ U)) < ⊤ :=
  exterior_kappa_lt_top_of_isLipschitzOpenSet hd (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb

/-- The geometric constant (C.13) is finite on a bounded Lipschitz domain.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `kappaConstant_lt_top_of_isLipschitzDomain`. -/
theorem kappaConstant_lt_top_of_isLipschitzOpenSet {d : ℕ} {U : Set (Vec d)} (hd : 0 < d)
    (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) : kappaConstant U < ⊤ := by
  unfold kappaConstant
  exact ENNReal.add_lt_top.mpr ⟨interior_kappa_lt_top_of_isLipschitzOpenSet hU hUb,
      exterior_kappa_lt_top_of_isLipschitzOpenSet hd hU hUb⟩

/-- `kappaConstant_lt_top_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem kappaConstant_lt_top_of_isLipschitzDomain {d : ℕ} {U : Set (Vec d)} (hd : 0 < d)
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) : kappaConstant U < ⊤ :=
  kappaConstant_lt_top_of_isLipschitzOpenSet hd (IsCkAlphaDomain.isCkAlphaOpenSet hU) hUb

end QSH
