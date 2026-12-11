import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationTest

/-!
# The representation (9.3) of the corrector: tails (library, piece P3 of card c80)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595).
Removing the cutoff `χ_R` from the tested identities needs integrable majorants of `φ_e ∇_zP`,
where `φ_e` only has `∫ e^{-|z|} φ_e² < ∞`. This file proves the matching weighted bound for the
Green gradient, uniform on compact time intervals:

* `lintegral_expWeight_le_of_ball`: if `∫_{B_ρ(y')} q ≤ B(y')` for every `y'`, then
  `|B_ρ| ∫ e^{|z|} q(z) dz ≤ ∫ e^{|y'| + ρ} B(y') dy'` (averaging over the centres).
* `exists_lintegral_expWeight_gradY_le`: for `0 < t₁ ≤ t ≤ t₂`,
  `∫ e^{|z|} |∇_zP(t, y, z)|² dz ≤ M` (from (9.9), `exists_greenGradient_ball_bound`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ}

/-- `e^{|y'|} e^{-c|y - y'|²} ≤ e^{|y| + 1/(2c)} e^{-(c/2)|y - y'|²}`. -/
theorem exp_norm_mul_gauss_le {c : ℝ} (hc : 0 < c) (y y' : Vec d) :
    Real.exp (euclideanNorm y') * Real.exp (-c * euclideanSq (y - y')) ≤
      Real.exp (euclideanNorm y + 1 / (2 * c)) * Real.exp (-(c / 2) * euclideanSq (y - y')) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : euclideanNorm y' ≤ euclideanNorm (y' - y) + euclideanNorm y := by
    have h := euclideanNorm_add_le_add (y' - y) y
    rwa [sub_add_cancel] at h
  have h2 : euclideanNorm (y' - y) = euclideanNorm (y - y') := euclideanNorm_sub_comm _ _
  have h3 : euclideanNorm (y - y') ^ 2 = euclideanSq (y - y') := euclideanNorm_sq_cr _
  have h4 : euclideanNorm (y - y') ≤ c / 2 * euclideanNorm (y - y') ^ 2 + 1 / (2 * c) := by
    have h5 : 0 ≤ (c * euclideanNorm (y - y') - 1) ^ 2 / (2 * c) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have e : (c * euclideanNorm (y - y') - 1) ^ 2 / (2 * c) =
        c / 2 * euclideanNorm (y - y') ^ 2 - euclideanNorm (y - y') + 1 / (2 * c) := by
      field_simp
      ring
    linarith
  rw [← h3]
  nlinarith

/-- The Gaussian `y' ↦ e^{-c|y - y'|²}` is integrable. -/
theorem integrable_exp_neg_mul_euclideanSq_sub {c : ℝ} (hc : 0 < c) (y : Vec d) :
    Integrable (fun y' : Vec d => Real.exp (-c * euclideanSq (y - y'))) := by
  obtain ⟨C, hC, hb⟩ := exists_gaussBound_of_le (k := fun y' : Vec d =>
    Real.exp (-c * euclideanSq (y - y'))) zero_le_one hc y fun y' => by
      rw [abs_of_pos (Real.exp_pos _), one_mul]
  have hcont : Continuous (fun y' : Vec d => Real.exp (-c * euclideanSq (y - y'))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_euclideanSq.comp
      (continuous_const.sub continuous_id)))
  exact ((integrable_exp_neg_euclideanSq_div_gt (d := d) hC).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y' => by
      rw [Real.norm_eq_abs]; exact hb y')

/-- **Averaging over the centres with an exponential weight**: if `∫_{B_ρ(y')} q ≤ B(y')` for every
`y'`, then `|B_ρ| ∫ e^{|z|} q ≤ ∫ e^{|y'| + ρ} B(y') dy'`. -/
theorem lintegral_expWeight_le_of_ball {q : Vec d → ℝ} (hq : Measurable q) {ρ : ℝ} (hρ : 0 < ρ)
    {B : Vec d → ℝ≥0∞}
    (hb : ∀ y', ∫⁻ z in ball y' ρ, ENNReal.ofReal (q z) ≤ B y') :
    volume (ball (0 : Vec d) ρ) * ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) * q z) ≤
      ∫⁻ y', ENNReal.ofReal (Real.exp (euclideanNorm y' + ρ)) * B y' := by
  have hm : Measurable (fun z : Vec d => ENNReal.ofReal (Real.exp (euclideanNorm z) * q z)) :=
    ((Real.continuous_exp.comp euclideanNorm_continuous).measurable.mul hq).ennreal_ofReal
  rw [← lintegral_lintegral_ball _ hm hρ]
  refine lintegral_mono fun y' => ?_
  calc ∫⁻ z in ball y' ρ, ENNReal.ofReal (Real.exp (euclideanNorm z) * q z)
      ≤ ∫⁻ z in ball y' ρ, ENNReal.ofReal (Real.exp (euclideanNorm y' + ρ)) *
          ENNReal.ofReal (q z) := by
        refine setLIntegral_mono' (measurableSet_ball y' ρ) fun z hz => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rcases le_or_gt 0 (q z) with hq0 | hq0
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hq0)
          apply Real.exp_le_exp.2
          have h1 := euclideanNorm_add_le_add (z - y') y'
          rw [sub_add_cancel] at h1
          have h2 : euclideanNorm (z - y') < ρ := hz
          linarith
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            hq0.le)]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp (euclideanNorm y' + ρ)) *
          ∫⁻ z in ball y' ρ, ENNReal.ofReal (q z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (euclideanNorm y' + ρ)) * B y' := by
        gcongr
        exact hb y'

section Green

variable {Λ : ℝ}

/-- **The exponentially weighted `L²` bound of the Green gradient** (from (9.9),
AKM.txt 21667–21675): for `0 < t₁ ≤ t ≤ t₂`, `∫ e^{|z|} |∇_zP(t, y, z)|² dz ≤ M`, `M` depending
on `y, t₁, t₂` (and `d, Λ`). -/
theorem exists_lintegral_expWeight_gradY_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (y : Vec d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ∃ M : ℝ, ∀ t ∈ Icc t₁ t₂,
      ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) * euclideanSq (D t y z)) ≤
        ENNReal.ofReal M := by
  obtain ⟨K, hK, hb⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set β : ℝ := (2 * Λ)⁻¹ with hβ
  have hβ0 : 0 < β := by positivity
  set c : ℝ := β / (4 * t₂) with hc
  -- the majorant, independent of `t`
  set F : Vec d → ℝ := fun y' => Real.exp (euclideanNorm y' + Real.sqrt t₂ / 4) *
    (K * t₁ ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (y - y')) / Real.sqrt t₁) ^ 2
    with hF
  refine ⟨∫ y', F y', fun t ht => ?_⟩
  have ht0 : 0 < t := ht₁.trans_le ht.1
  have ht2 : 0 < t₂ := ht0.trans_le ht.2
  have hc0 : 0 < c := by positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hst₁ : 0 < Real.sqrt t₁ := Real.sqrt_pos.2 ht₁
  set ρ := Real.sqrt t / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set V := volume.real (ball (0 : Vec d) ρ) with hV
  have hV0 : 0 < V := volume_real_ball_pos 0 hρ0
  have hVe : volume (ball (0 : Vec d) ρ) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  have hDm : Measurable (fun z => euclideanSq (D t y z)) :=
    continuous_euclideanSq.measurable.comp (hm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hball := lintegral_expWeight_le_of_ball hDm hρ0 (fun y' => hb a G DxG D hG hm hY t ht0 y y')
  -- the pointwise comparison with the majorant
  have hpt : ∀ y', ENNReal.ofReal (Real.exp (euclideanNorm y' + ρ)) *
      ENNReal.ofReal (V * (K * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t)) / Real.sqrt t) ^ 2) ≤
      ENNReal.ofReal V * ENNReal.ofReal (F y') := by
    intro y'
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hV0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hS := euclideanSq_nonneg_cr (y - y')
    have hexp1 : Real.exp (euclideanNorm y' + ρ) ≤
        Real.exp (euclideanNorm y' + Real.sqrt t₂ / 4) := by
      apply Real.exp_le_exp.2
      have := Real.sqrt_le_sqrt ht.2
      linarith
    have hpow : t ^ (-(d : ℝ) / 2) ≤ t₁ ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht₁ ht.1 (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have hexp2 : Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t)) ≤
        Real.exp (-c * euclideanSq (y - y')) := by
      apply Real.exp_le_exp.2
      have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ β * euclideanSq (y - y'))
        (by positivity : 0 < 4 * t) (by linarith [ht.2] : 4 * t ≤ 4 * t₂)
      calc -(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t) =
            -(β * euclideanSq (y - y') / (4 * t)) := by rw [hβ]; ring
        _ ≤ -(β * euclideanSq (y - y') / (4 * t₂)) := neg_le_neg h
        _ = -c * euclideanSq (y - y') := by rw [hc]; ring
    have hsq : 1 / Real.sqrt t ≤ 1 / Real.sqrt t₁ :=
      one_div_le_one_div_of_le hst₁ (Real.sqrt_le_sqrt ht.1)
    have hinner : K * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t)) / Real.sqrt t ≤
        K * t₁ ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (y - y')) / Real.sqrt t₁ := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (K * t₁ ^ _ * _)]
      have h0 : 0 ≤ t ^ (-(d : ℝ) / 2) := (Real.rpow_pos_of_pos ht0 _).le
      gcongr
    have hinner0 : 0 ≤ K * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t)) / Real.sqrt t := by positivity
    have hsq2 := pow_le_pow_left₀ hinner0 hinner 2
    calc Real.exp (euclideanNorm y' + ρ) * (V * (K * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t)) / Real.sqrt t) ^ 2)
        = V * (Real.exp (euclideanNorm y' + ρ) * (K * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - y') / (4 * t)) / Real.sqrt t) ^ 2) := by ring
      _ ≤ V * F y' := by
        refine mul_le_mul_of_nonneg_left ?_ hV0.le
        rw [hF]
        exact mul_le_mul hexp1 hsq2 (sq_nonneg _) (Real.exp_pos _).le
  -- integrability of the majorant
  have hFint : Integrable F := by
    have hg := (integrable_exp_neg_mul_euclideanSq_sub (half_pos hc0) y).const_mul
      (Real.exp (euclideanNorm y + 1 / (2 * c)) * Real.exp (Real.sqrt t₂ / 4) *
        (K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2)
    have hFc : Continuous F := by
      rw [hF]
      refine (Real.continuous_exp.comp (euclideanNorm_continuous.add continuous_const)).mul
        (Continuous.pow (Continuous.div_const (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_euclideanSq.comp
            (continuous_const.sub continuous_id))))) _) 2)
    refine hg.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun y' => ?_)
    have hE1' := exp_norm_mul_gauss_le hc0 y y'
    have hE2 : Real.exp (-c * euclideanSq (y - y')) ^ 2 ≤ Real.exp (-c * euclideanSq (y - y')) := by
      rw [sq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by
        have := euclideanSq_nonneg_cr (y - y')
        nlinarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hF]; positivity), hF]
    simp only
    have hA : 0 ≤ (K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 := sq_nonneg _
    have e1 : (K * t₁ ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (y - y')) / Real.sqrt t₁) ^ 2
        = (K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 *
          Real.exp (-c * euclideanSq (y - y')) ^ 2 := by ring
    rw [e1, Real.exp_add]
    calc Real.exp (euclideanNorm y') * Real.exp (Real.sqrt t₂ / 4) *
          ((K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 *
            Real.exp (-c * euclideanSq (y - y')) ^ 2)
        ≤ Real.exp (euclideanNorm y') * Real.exp (Real.sqrt t₂ / 4) *
          ((K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 *
            Real.exp (-c * euclideanSq (y - y'))) := by gcongr
      _ = Real.exp (Real.sqrt t₂ / 4) * (K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 *
          (Real.exp (euclideanNorm y') * Real.exp (-c * euclideanSq (y - y'))) := by ring
      _ ≤ Real.exp (Real.sqrt t₂ / 4) * (K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 *
          (Real.exp (euclideanNorm y + 1 / (2 * c)) *
            Real.exp (-(c / 2) * euclideanSq (y - y'))) := by gcongr
      _ = Real.exp (euclideanNorm y + 1 / (2 * c)) * Real.exp (Real.sqrt t₂ / 4) *
          (K * t₁ ^ (-(d : ℝ) / 2) / Real.sqrt t₁) ^ 2 *
            Real.exp (-(c / 2) * euclideanSq (y - y')) := by ring
  have hFnn : ∀ y', 0 ≤ F y' := fun y' => by rw [hF]; positivity
  -- conclusion
  have hJ : ∫⁻ y', ENNReal.ofReal (F y') = ENNReal.ofReal (∫ y', F y') :=
    (ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall hFnn)).symm
  have h1 : ENNReal.ofReal V * ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) *
      euclideanSq (D t y z)) ≤ ENNReal.ofReal V * ENNReal.ofReal (∫ y', F y') := by
    calc ENNReal.ofReal V * ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) *
          euclideanSq (D t y z))
        = volume (ball (0 : Vec d) ρ) * ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) *
          euclideanSq (D t y z)) := by rw [hVe]
      _ ≤ _ := hball
      _ ≤ ∫⁻ y', ENNReal.ofReal V * ENNReal.ofReal (F y') := lintegral_mono hpt
      _ = ENNReal.ofReal V * ∫⁻ y', ENNReal.ofReal (F y') :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal V * ENNReal.ofReal (∫ y', F y') := by rw [hJ]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hV0).ne' ENNReal.ofReal_ne_top).1 h1

end Green

end CorrectorRepresentation

end QSH
