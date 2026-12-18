import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevPointwise
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41EnergyDensity
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion

/-!
# Theorem 4.24, (4.125): the inputs for the energy density

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24 (pp. 177–180) for the energy density
`E = ½(e + ∇φ_e)·a(e + ∇φ_e) − ½ e·āe` (erratum E-4.125-energy: the energy term is
`O_{1+δ}(C ε^α)` below `d/2` and `O_s` with `s < 1` at and above `d/2`). The inputs, at the level
of the Gaussian averages `∫ Φ_{z,ρ} E`, `ρ ≥ 1`:

* `energyVersion`: the jointly measurable version `½(e + ∇φ_e)·ã(e + ∇φ_e) − ½ e·āe`, with
  `ã = coefficientVersion` (`measurable_energyVersion`, joint measurability in the coefficients
  and the point; `ae_energyVersion_eq`, `ae_energyVersion_rescaled_eq`), as `fluxVersion`;
* `ae_abs_energyVersion_le`: almost surely and almost everywhere, `|E| ≤ Λ(1 + U)` with the energy
  `U = ∑ᵢ |eᵢ + ∇φ_{eᵢ}|²` of the corrected coordinates (`columnEnergy`);
* `heatKernel_energy_decay`: (4.4) (`theorem_4_1_energy`, `s < 1`, erratum E-4.4-s) for the
  version, in the hypothesis form of `osBound_abs_heatAverage_mollifierConv_decay` with
  `b = d/2`: `|∫ Φ_{z,r} E| ≤ O_s(C r^{-d/2})` for `r ≥ 1`;
* `heatKernel_energy_meyers`: a majorant `|∫ Φ_{z,ρ} E| ≤ Z ≤ O_{(2+δ)/2}(C)` at `ρ ≥ 1`, from
  `|E| ≤ Λ(1 + U)` and Lemma A.4 on the unit-ball energies (3.87);
* `heatKernel_energy_below`: the extra `δ` below `d/2`, Lemma A.3 (ii) between (4.4) at
  `s₁ < 1` and the majorant: `|∫ Φ_{z,ρ} E| ≤ O_σ(C ρ^{-λd/2})` with
  `1/σ = λ/s₁ + (1 − λ)/((2 + δ)/2)`, and `σ > 1` when `s₁ > λ(1 + δ/2)/(λ + δ/2)`
  (`one_lt_energyBelowExponent`); `λ`, `s₁` and `δ` do not depend on `p`.

Filled gap: the extra δ below d/2 (pp. 179–180: 'α < d/2, (4.143) and
Lemma A.3(ii)') needs a pointwise bound without decay, and (4.143) bounds only the L^p(Ψ) norm.
Here Lemma A.3(ii) interpolates the Gaussian average at radius √t/ε ⩾ 1 between (4.2) [energy:
(4.4) at s < 1, E-4.4-s] and its unit-scale bound from (3.87) and Lemma A.4 (the ingredients of
(4.143)), before the average over ζ (Lemma A.4), as in (4.126) Stage B.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The jointly measurable version of the energy density -/

section Version

variable {P : Measure (CoefficientField d Λ)}

/-- The jointly measurable version `½(e + ∇φ_e)·ã(e + ∇φ_e) − ½ e·āe` of the energy density, with
the jointly measurable version `ã = coefficientVersion` of the coefficient field. -/
def energyVersion (S : HomogenizationData P) (e : Vec d) (a : CoefficientField d Λ)
    (y : Vec d) : ℝ :=
  (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
      ((coefficientVersion a y).mulVec (e + (S.corrector e).grad a y)) -
    (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)

/-- **Joint measurability of the energy version** in the coefficients and the point. -/
theorem measurable_energyVersion (S : HomogenizationData P) (e : Vec d) :
    Measurable (fun p : CoefficientField d Λ × Vec d => energyVersion S e p.1 p.2) := by
  have hG : Measurable (fun p : CoefficientField d Λ × Vec d => e + (S.corrector e).grad p.1 p.2) :=
    measurable_const.add (S.corrector e).measurable_grad
  refine (measurable_const.mul ?_).sub measurable_const
  simp only [dot, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ((measurable_pi_apply i).comp hG) ?_
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ((measurable_pi_apply j).comp hG)
  exact measurable_coefficientVersionEntry i j

/-- For every coefficient field `a`, the energy version agrees almost everywhere with
`½(e + ∇φ_e)·a(e + ∇φ_e) − ½ e·āe`. -/
theorem ae_energyVersion_eq (S : HomogenizationData P) (e : Vec d) (a : CoefficientField d Λ) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), energyVersion S e a y =
      (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
          ((a y).mulVec (e + (S.corrector e).grad a y)) -
        (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e) := by
  filter_upwards [ae_coefficientVersion_eq a] with y hy
  simp only [energyVersion, hy]

/-- The rescaled energy version agrees almost everywhere with the rescaled energy density. -/
theorem ae_energyVersion_rescaled_eq (S : HomogenizationData P) (e : Vec d)
    (a : CoefficientField d Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), energyVersion S e a (ε⁻¹ • x) =
      (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a (ε⁻¹ • x))
          ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x))) -
        (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e) :=
  (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure (Vec d)))
    (inv_ne_zero hε.ne')).ae (ae_energyVersion_eq S e a)

/-- **The pointwise bound** `|E| ≤ Λ(1 + U)`: almost surely, for almost every `y`, the energy
version is bounded by `Λ(1 + U(y))`, `U = ∑ᵢ |eᵢ + ∇φ_{eᵢ}|²` (`columnEnergy`), for `|e| < 1`. -/
theorem ae_abs_energyVersion_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) {e : Vec d} (he : euclideanNorm e < 1) :
    ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      |energyVersion S e a y| ≤ Λ * (1 + columnEnergy S a y) := by
  have := hP.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have he1 := euclideanSq_le_one_of_euclideanNorm_lt_one he
  have he0 := euclideanSq_nonneg e
  have hAe := (S.homogenizedMatrixBounds hΛ0) e
  filter_upwards [Corrector.ae_grad_eq hd hΛ hP (S.corrector e) (S.linearize.corrector e)]
    with a ha
  filter_upwards [ha, ae_energyVersion_eq S e a] with y hy hv
  have hcf : e + (S.corrector e).grad a y = correctedField S a e y := by
    rw [hy, S.add_linearize_grad]
  have hU0 := columnEnergy_nonneg S a y
  have hcfU : euclideanSq (correctedField S a e y) ≤ columnEnergy S a y := by
    have h := euclideanSq_correctedField_le S a e y
    change _ ≤ euclideanSq e * columnEnergy S a y at h
    nlinarith
  have hbd := a.elliptic y (correctedField S a e y)
  have hξ0 := euclideanSq_nonneg (correctedField S a e y)
  rw [hv, hcf, abs_le]
  constructor <;> nlinarith [hbd.1, hbd.2, hAe.1, hAe.2]

end Version

/-! ## (4.4) for the version, and the Meyers majorant -/

/-- **(4.4) for the energy version, in the form of the decay hypothesis of (4.142)**
(`osBound_abs_heatAverage_mollifierConv_decay` with `b = d/2`): for `s ∈ (0, 1)` there is `C`
such that, for `|e| < 1`, every centre `z` and `r ≥ 1`, `Φ_{z,r} E` is almost surely integrable
and `|∫ Φ_{z,r} E| ≤ O_s(C r^{-d/2})` (`theorem_4_1_energy`; STATEMENT ERRATUM E-4.4-s). -/
theorem heatKernel_energy_decay (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y * energyVersion S e a y)) ∧
        AEOsBound P (fun a => |∫ y, heatKernel z r y * energyVersion S e a y|) s
          (C * r ^ (-((d : ℝ) / 2))) := by
  obtain ⟨C, hC, h⟩ := theorem_4_1_energy hd hΛ hs0 hs1
  refine ⟨C, hC, fun P hP S e he z r hr => ?_⟩
  obtain ⟨hint, hos⟩ := h P hP S e he z r hr
  have heq : ∀ a : CoefficientField d Λ,
      (fun y => heatKernel z r y * energyVersion S e a y) =ᵐ[volume]
      fun y => heatKernel z r y * ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
          ((a y).mulVec (e + (S.corrector e).grad a y)) -
        (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)) := fun a => by
    filter_upwards [ae_energyVersion_eq S e a] with y hy
    rw [hy]
  have hK : Integrable (heatKernel (d := d) z r) := by
    have h := (integrable_euclideanHeatKernel (d := d)
      (by nlinarith : (0 : ℝ) < r ^ 2)).comp_sub_right z
    exact h
  refine ⟨?_, ?_⟩
  · filter_upwards [hint] with a ha
    refine Integrable.congr ?_ (heq a).symm
    have h1 := (ha.const_mul (1 / 2 : ℝ)).sub
      (hK.mul_const ((1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)))
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  · have hfun : (fun a => |∫ y, heatKernel z r y * energyVersion S e a y|) =
        fun a => |∫ y, heatKernel z r y * ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y)) -
          (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))| := by
      funext a
      rw [integral_congr_ae (heq a)]
    rw [hfun, ← neg_div]
    exact hos

/-- **The Meyers majorant of the Gaussian averages of the energy** (the energy analogue of
`heatKernel_component_meyers`): there are `δ(d, Λ) > 0` and `C(d, Λ)` such that for `|e| < 1`,
every centre `z` and `ρ ≥ 1` there is `Z = O_{(2+δ)/2}(C)` with `|∫ Φ_{z,ρ} E| ≤ Z` almost surely:
`|E| ≤ Λ(1 + U)` and Lemma A.4 on the unit-ball energies of the corrected coordinates (3.87). -/
theorem heatKernel_energy_meyers (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ →
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z ((2 + δ) / 2) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P, |∫ y, heatKernel z ρ y * energyVersion S e a y| ≤ Z a := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound hd hΛ
  have hσ : 1 ≤ (2 + δ) / 2 := by linarith
  have hσ0 : 0 < (2 + δ) / 2 := by linarith
  set B : ℝ := volume.real (ball (0 : Vec d) 1) with hBdef
  have hB : 0 < B := ball_volume_pos_finite d 1 one_pos
  have hΛ0 : 0 < Λ := by linarith
  set κ : ℝ := Real.exp (1 / 4) * 2 ^ ((d : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hl : 0 < Real.log 2 ^ ((2 + δ) / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨δ, Λ * (1 / Real.log 2 ^ ((2 + δ) / 2)⁻¹ + CE * κ / B), hδ, by positivity,
    fun P hP S e he z ρ hρ => ?_⟩
  have := hP.1
  have ht0 : 0 < ρ ^ 2 := by nlinarith
  have ht : (1 : ℝ) ^ 2 ≤ ρ ^ 2 := by nlinarith
  obtain ⟨hEo, hEae⟩ := hE P hP S
  let w : Vec d → ℝ := fun y => (1 : ℝ) ^ d * euclideanHeatKernel (ρ ^ 2) ((1 : ℝ) • y - z)
  let W : Vec d → ℝ := fun y => (1 : ℝ) ^ d * κ * euclideanHeatKernel (2 * ρ ^ 2) ((1 : ℝ) • y - z)
  have hWm : Measurable W := measurable_const.mul
    ((contDiff_euclideanHeatKernel (2 * ρ ^ 2)).continuous.measurable.comp
      ((measurable_id.const_smul (1 : ℝ)).sub_const z))
  have hW0 : ∀ y, 0 < W y := fun y =>
    mul_pos (mul_pos (pow_pos one_pos d) hκ0) (euclideanHeatKernel_pos (by positivity) _)
  have hWi : Integrable W := by
    have h := (((integrable_euclideanHeatKernel (d := d)
      (by positivity : 0 < 2 * ρ ^ 2)).comp_sub_right z).comp_smul one_ne_zero).const_mul
      ((1 : ℝ) ^ d * κ)
    exact h
  have hWint : ∫ y, W y = κ := by
    change ∫ y, (1 : ℝ) ^ d * κ * euclideanHeatKernel (2 * ρ ^ 2) ((1 : ℝ) • y - z) = _
    simp only [one_pow, one_mul, one_smul]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun y => euclideanHeatKernel (2 * ρ ^ 2) y) z,
      integral_euclideanHeatKernel (by positivity), mul_one]
  have hwW : ∀ y y', euclideanNorm (y - y') < 1 → w y ≤ W y' := by
    intro y y' hyy
    have hyy' : euclideanNorm ((1 : ℝ) • y - (1 : ℝ) • y') < 1 := by simpa using hyy
    have h := euclideanHeatKernel_le_of_lt ht0 ht z ((1 : ℝ) • y) ((1 : ℝ) • y') hyy'
    change (1 : ℝ) ^ d * euclideanHeatKernel (ρ ^ 2) ((1 : ℝ) • y - z) ≤
      (1 : ℝ) ^ d * κ * euclideanHeatKernel (2 * ρ ^ 2) ((1 : ℝ) • y' - z)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_one d)
  obtain ⟨Z₀, hZ₀, hZ₀0, hZ₀ae⟩ := osBound_lintegral_weight_of_unitBall (P := P)
    (U := columnEnergy S) (measurable_columnEnergy_apply S)
    hσ (measurable_unitBallColumnEnergy S) (unitBallColumnEnergy_nonneg S) hEo
    (hEae.mono fun a ha z => (ha z).le) hWm hW0 hWi hwW
  rw [hWint] at hZ₀
  have hconst : OsBound P (fun _ => (1 : ℝ)) ((2 + δ) / 2) (1 / Real.log 2 ^ ((2 + δ) / 2)⁻¹) :=
    osBound_of_le_const measurable_const hσ0 one_pos (Filter.Eventually.of_forall fun _ => le_rfl)
  have hY0 : ∀ a, 0 ≤ Λ * (1 + Z₀ a) := fun a =>
    mul_nonneg hΛ0.le (add_nonneg zero_le_one (hZ₀0 a))
  refine ⟨fun a => Λ * (1 + Z₀ a), (osBound_add hconst hZ₀ hσ).const_mul hΛ0, hY0, ?_⟩
  filter_upwards [hZ₀ae, ae_abs_energyVersion_le hd hΛ.le hP S he] with a h1 h2
  have hgm : Measurable fun y : Vec d => euclideanHeatKernel (ρ ^ 2) (y - z) :=
    (contDiff_euclideanHeatKernel (ρ ^ 2)).continuous.measurable.comp (measurable_id.sub_const z)
  have hrw := lintegral_weight_rescaled_eq hgm one_pos (columnEnergy_nonneg S a) hΛ0.le
  simp only [inv_one, one_smul, one_pow, one_mul] at hrw
  have h1' : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (ρ ^ 2) (y - z)) *
      ENNReal.ofReal (columnEnergy S a y) ≤ ENNReal.ofReal (Z₀ a) := by
    simpa only [w, one_pow, one_mul, one_smul] using h1
  have hkey : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (ρ ^ 2) (y - z)) *
      ENNReal.ofReal (Λ * (1 + columnEnergy S a y)) ≤ ENNReal.ofReal (Λ * (1 + Z₀ a)) := by
    rw [hrw, lintegral_euclideanHeatKernel_sub ht0 z, ENNReal.ofReal_mul hΛ0.le,
      ENNReal.ofReal_add zero_le_one (hZ₀0 a), ENNReal.ofReal_one]
    exact mul_le_mul_right (add_le_add_right h1' _) _
  have hle : ∫⁻ y, ENNReal.ofReal ‖heatKernel z ρ y * energyVersion S e a y‖ ≤
      ENNReal.ofReal (Λ * (1 + Z₀ a)) := by
    refine le_trans (lintegral_mono_ae ?_) hkey
    filter_upwards [h2] with y hy
    have hK0 := euclideanHeatKernel_nonneg ht0.le (y - z)
    rw [Real.norm_eq_abs, abs_mul, heatKernel, abs_of_nonneg hK0, ENNReal.ofReal_mul hK0]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _
  calc |∫ y, heatKernel z ρ y * energyVersion S e a y|
      = ‖∫ y, heatKernel z ρ y * energyVersion S e a y‖ := (Real.norm_eq_abs _).symm
    _ ≤ (∫⁻ y, ENNReal.ofReal ‖heatKernel z ρ y * energyVersion S e a y‖).toReal :=
      norm_integral_le_lintegral_norm _
    _ ≤ Λ * (1 + Z₀ a) := ENNReal.toReal_le_of_le_ofReal (hY0 a) hle

/-! ## Below the critical shape -/

/-- The exponent `σ` of Lemma A.3 (ii) between `O_{s₁}` and `O_{(2+δ)/2}` at the weight `λ`:
`1/σ = λ/s₁ + (1 − λ)/((2 + δ)/2)`. -/
def energyBelowExponent (δ l s₁ : ℝ) : ℝ :=
  (l / s₁ + (1 - l) / ((2 + δ) / 2))⁻¹

/-- **`σ > 1`** when `λ ∈ (0, 1)`, `δ > 0` and `s₁ > λ(1 + δ/2)/(λ + δ/2)`. -/
theorem one_lt_energyBelowExponent {δ l s₁ : ℝ} (hδ : 0 < δ) (hl0 : 0 < l) (hl1 : l < 1)
    (hs₁ : l * (1 + δ / 2) / (l + δ / 2) < s₁) : 1 < energyBelowExponent δ l s₁ := by
  have hD : 0 < l + δ / 2 := by linarith
  have hs₁0 : 0 < s₁ := lt_of_le_of_lt (by positivity) hs₁
  rw [div_lt_iff₀ hD] at hs₁
  have hsum : l / s₁ + (1 - l) / ((2 + δ) / 2) < 1 := by
    rw [div_add_div _ _ hs₁0.ne' (by positivity), div_lt_one (by positivity)]
    nlinarith
  have hpos : 0 < l / s₁ + (1 - l) / ((2 + δ) / 2) := by
    have : 0 < 1 - l := by linarith
    positivity
  rw [energyBelowExponent]
  exact one_lt_inv₀ hpos |>.mpr hsum

/-- **The energy below the critical shape, with the Meyers majorant** (Lemma A.3 (ii) between
(4.4) at `s₁ < 1` and `heatKernel_energy_meyers`): there is `δ(d, Λ) > 0` such that for every
`λ ∈ (0, 1)` and `s₁ ∈ (0, 1)`, `|∫ Φ_{z,ρ} E| ≤ O_σ(C ρ^{-λd/2})` with
`σ = energyBelowExponent δ λ s₁` (`σ > 1` for `s₁ > λ(1 + δ/2)/(λ + δ/2)`,
`one_lt_energyBelowExponent`), for `|e| < 1`, every centre `z` and `ρ ≥ 1`, with `C` chosen
before the law. Filled gap (the extra δ below d/2): see the module docstring. -/
theorem heatKernel_energy_below (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l s₁ : ℝ, 0 < l → l < 1 → 0 < s₁ → s₁ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ →
        AEOsBound P (fun a => |∫ y, heatKernel z ρ y * energyVersion S e a y|)
          (energyBelowExponent δ l s₁) (C * ρ ^ (-(l * d) / 2)) := by
  obtain ⟨δ, C₀, hδ, hC₀, hM⟩ := heatKernel_energy_meyers hd hΛ
  refine ⟨δ, hδ, fun l s₁ hl0 hl1 hs₁0 hs₁1 => ?_⟩
  obtain ⟨C₁, hC₁, hA⟩ := heatKernel_energy_decay hd hΛ hs₁0 hs₁1
  refine ⟨C₁ ^ l * C₀ ^ (1 - l), by positivity, fun P hP S e he z ρ hρ => ?_⟩
  have := hP.1
  obtain ⟨Z, hZ, -, hZae⟩ := hM P hP S e he z ρ hρ
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hσ : s₁ / l * ((2 + δ) / 2 / (1 - l)) / (s₁ / l + (2 + δ) / 2 / (1 - l)) =
      energyBelowExponent δ l s₁ := by
    rw [energyBelowExponent]
    field_simp
    ring
  have hθ : (C₁ * ρ ^ (-((d : ℝ) / 2))) ^ l * C₀ ^ (1 - l) =
      C₁ ^ l * C₀ ^ (1 - l) * ρ ^ (-(l * d) / 2) := by
    rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
    ring_nf
  have h := (hA P hP S e he z ρ hρ).2.interpolate_of_le hZ hZae (fun a => abs_nonneg _) hl0 hl1
  rwa [hσ, hθ] at h

end QSH

end
