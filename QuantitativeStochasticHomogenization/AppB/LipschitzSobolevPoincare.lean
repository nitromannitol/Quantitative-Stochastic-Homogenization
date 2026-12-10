import QuantitativeStochasticHomogenization.AppB.LipschitzStarShapedCover
import QuantitativeStochasticHomogenization.AppB.PropositionB11
import QuantitativeStochasticHomogenization.AppB.SobolevPoincareGluing
import QuantitativeStochasticHomogenization.AppB.StarShapedSobolevPoincare
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec03.MinimizerOscillation

/-!
# The Sobolev–Poincaré inequality on bounded Lipschitz domains

A step of Proposition B.11 (Sobolev–Poincaré–Wirtinger inequality) on bounded Lipschitz domains.
For a bounded Lipschitz domain `U`, `1 ≤ s < 2` with `s < d`, and `u ∈ H¹(U)` with weak
gradient `G`,
`‖u - (u)_U‖_{L̲^{s*}(U)} ≤ C ‖G‖_{L̲²(U)}`, `s* = d s / (d - s)`,
with `C = C(U, s, d)` (`exists_sobolevPoincare_H1_of_isLipschitzDomain`).

A bounded Lipschitz domain is a finite chained union of open pieces which are star-shaped with
respect to a ball. On each piece the Sobolev–Poincaré inequality holds for every exponent
`t ≥ 2` below `2d/(d-2)`; the exponent `max s* 2` is admissible because `s < 2`. The bounds on the
pieces are glued along the chain, and the exponent is lowered from `max s* 2` to `s*` by Hölder's
inequality for the normalized measure on `U`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem eLpNorm_ofReal_eq {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f μ) {t : ℝ} (ht : 0 < t) :
    eLpNorm f (ENNReal.ofReal t) μ = (∫⁻ x, ENNReal.ofReal |f x| ^ t ∂μ) ^ (1 / t) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using ht) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal ht.le]
  simp_rw [Real.enorm_eq_ofReal_abs]

private theorem one_div_max_sobolevConjugate {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (hsd : s < d) :
    0 < max (PDE.sobolevConjugate d s) 2 ∧
      1 / 2 - 1 / (d : ℝ) < 1 / max (PDE.sobolevConjugate d s) 2 := by
  have hs0 : 0 < s := by linarith
  have hd0 : (0 : ℝ) < d := hs0.trans hsd
  have ht0 : 0 < PDE.sobolevConjugate d s := PDE.sobolevConjugate_pos hs0 hsd
  refine ⟨lt_max_of_lt_right two_pos, ?_⟩
  rcases le_total (PDE.sobolevConjugate d s) 2 with h | h
  · rw [max_eq_right h]
    have : 0 < 1 / (d : ℝ) := by positivity
    linarith
  · have h1 : 1 / PDE.sobolevConjugate d s = s⁻¹ - (d : ℝ)⁻¹ := by
      rw [one_div, PDE.inv_sobolevConjugate hs0 hsd]
    rw [max_eq_left h, h1]
    simp only [one_div]
    have : (2 : ℝ)⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 hs2
    linarith

/-- **The Sobolev–Poincaré inequality on bounded Lipschitz domains.** For a bounded Lipschitz
domain `U`, `1 ≤ s < 2` with `s < d` there is `C > 0`, depending on `U`, `s` and `d`, such that
every `u ∈ H¹(U)` with weak gradient `G` satisfies
`‖u - (u)_U‖_{L̲^{s*}(U)} ≤ C ‖G‖_{L̲²(U)}`, `s* = d s / (d - s)`. -/
theorem exists_sobolevPoincare_H1_of_isLipschitzDomain (hd : 2 ≤ d) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2) (hsd : s < d) {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ) (G : Vec d → Vec d), H1 U u G →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d s))
          (fun x => u x - PDE.integralAverage U u) ≤
        ENNReal.ofReal C * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x)) := by
  have hUfin : volume U < ⊤ := hUb.measure_lt_top
  by_cases hU0 : volume U = 0
  · refine ⟨1, one_pos, fun u G _ => ?_⟩
    have h0 : PDE.normalizedVolumeOn U = 0 := by
      rw [PDE.normalizedVolumeOn, PDE.volumeOn, Measure.restrict_eq_zero.2 hU0, smul_zero]
    unfold PDE.eLpMeanNormOn
    rw [h0, eLpNorm_measure_zero]
    exact zero_le
  have hUpos : 0 < volume U := pos_iff_ne_zero.2 hU0
  have hd0 : 0 < d := by omega
  set t' : ℝ := max (PDE.sobolevConjugate d s) 2 with ht'
  obtain ⟨ht'0, htd⟩ := one_div_max_sobolevConjugate hs1 hs2 hsd
  have ht'2 : 2 ≤ t' := le_max_right _ _
  have ht't : PDE.sobolevConjugate d s ≤ t' := le_max_left _ _
  obtain ⟨ι, _, V, S, hpc, hcov, hchain⟩ := exists_finite_starShaped_cover hU hUb
  obtain ⟨D, hD0, hDU⟩ := exists_hasEuclideanDiameterLE hUb
  obtain ⟨Cp, hCp0, hCp⟩ := exists_lintegral_sub_integralAverage_rpow_le_of_starShaped hd0 ht'2
    htd hD0.le
  obtain ⟨C5, hC5⟩ := exists_eLpNorm_sub_integralAverage_le_of_chain hUb (fun j => (hpc j).1)
    (fun j => (hpc j).2.1) hcov hchain (p := ENNReal.ofReal t')
    (ENNReal.one_le_ofReal.2 (by linarith))
  set A : ℝ≥0∞ := ∑ j, ENNReal.ofReal (Cp / (volume (S j)).toReal) with hA
  have hAtop : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.ofReal_ne_top
  set a₁ : ℝ≥0∞ := (volume U)⁻¹ ^ (1 / ENNReal.ofReal t').toReal with ha₁
  set b : ℝ≥0∞ := (volume U)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal with hb
  have ha₁top : a₁ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hU0)
  have hbpos : b ≠ 0 := (ENNReal.rpow_pos (ENNReal.inv_pos.2 hUfin.ne)
    (ENNReal.inv_ne_top.2 hU0)).ne'
  have hbtop : b ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hU0)
  set K : ℝ≥0∞ := a₁ * (C5 * A) * b⁻¹ with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ha₁top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hAtop)) (ENNReal.inv_ne_top.2 hbpos)
  refine ⟨K.toReal + 1, by positivity, fun u G hu => ?_⟩
  have hprob := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hUpos hUfin
  have hscale : ∀ (q : ℝ≥0∞) (f : Vec d → ℝ), PDE.eLpMeanNormOn U q f =
      (volume U)⁻¹ ^ (1 / q).toReal * eLpNorm f q (volume.restrict U) := fun q f =>
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUfin q f
  set Γ : ℝ≥0∞ := (∫⁻ y in U, ENNReal.ofReal (euclideanNorm (G y)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    with hΓ
  have hGmeas : AEStronglyMeasurable (fun x => euclideanNorm (G x)) (volume.restrict U) :=
    PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hu.2.1.aestronglyMeasurable
  have hGnorm : eLpNorm (fun x => euclideanNorm (G x)) 2 (volume.restrict U) = Γ := by
    have h := eLpNorm_ofReal_eq hGmeas (t := 2) two_pos
    rw [ENNReal.ofReal_ofNat] at h
    rw [h, hΓ]
    have hnn : ∀ y, |euclideanNorm (G y)| = euclideanNorm (G y) := fun y =>
      abs_of_nonneg (Real.sqrt_nonneg _)
    simp only [hnn]
  have hu0 : AEStronglyMeasurable u (volume.restrict U) := hu.1.aestronglyMeasurable
  have hpiece : ∀ j, eLpNorm (fun x => u x - PDE.integralAverage (S j) u) (ENNReal.ofReal t')
      (volume.restrict (V j)) ≤ A * Γ := by
    intro j
    have hVj : AEStronglyMeasurable (fun x => u x - PDE.integralAverage (S j) u)
        (volume.restrict (V j)) :=
      (hu0.mono_measure (Measure.restrict_mono (hpc j).2.1 le_rfl)).sub aestronglyMeasurable_const
    rw [eLpNorm_ofReal_eq hVj ht'0]
    obtain ⟨hVo, hVU, hSo, hSc, hSne, -, hstar⟩ := hpc j
    have h := hCp hVo (hUb.subset hVU) (fun x hx y hy => hDU (hVU hx) (hVU hy)) hSo hSc hSne hstar
      u G (hu.mono hVU)
    calc _ ≤ ENNReal.ofReal (Cp / (volume (S j)).toReal) *
          (∫⁻ y in V j, ENNReal.ofReal (euclideanNorm (G y)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := h
      _ ≤ ENNReal.ofReal (Cp / (volume (S j)).toReal) * Γ := by
          exact mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (lintegral_mono_set hVU) (by norm_num))
      _ ≤ A * Γ := by
          gcongr
          exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (Cp / (volume (S j)).toReal))
            (fun _ _ => zero_le) (Finset.mem_univ j)
  have h5 := hC5 u (fun j => PDE.integralAverage (S j) u) (A * Γ) hu0 hpiece
  have hle : PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d s))
      (fun x => u x - PDE.integralAverage U u) ≤
      eLpNorm (fun x => u x - PDE.integralAverage U u) (ENNReal.ofReal t')
        (PDE.normalizedVolumeOn U) :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal ht't)
  have hle' : eLpNorm (fun x => u x - PDE.integralAverage U u) (ENNReal.ofReal t')
      (PDE.normalizedVolumeOn U) ≤ a₁ * (C5 * (A * Γ)) := by
    rw [show eLpNorm (fun x => u x - PDE.integralAverage U u) (ENNReal.ofReal t')
      (PDE.normalizedVolumeOn U) = PDE.eLpMeanNormOn U (ENNReal.ofReal t')
        (fun x => u x - PDE.integralAverage U u) from rfl, hscale]
    exact mul_le_mul' le_rfl h5
  rw [hscale 2, hGnorm]
  calc _ ≤ a₁ * (C5 * (A * Γ)) := hle.trans hle'
    _ = K * (b * Γ) := by
        calc a₁ * (C5 * (A * Γ)) = a₁ * (C5 * A) * (b⁻¹ * b) * Γ := by
              rw [ENNReal.inv_mul_cancel hbpos hbtop, mul_one]
              ring
          _ = K * (b * Γ) := by
              rw [hK]
              ring
    _ ≤ ENNReal.ofReal (K.toReal + 1) * (b * Γ) := by
        gcongr
        calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKtop).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end QSH
