import QuantitativeStochasticHomogenization.Ch05.Sec04.MollifiedGradFluxBound
import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedEnergyLp
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Theorem 4.24, (4.125): the energy term, per regime

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24 (pp. 177–180), the third term of (4.125)
(`mollifiedCorrectorEnergy`): the norm (B.4) on `B₁` of
`f^E_ε = E(·/ε) ∗ ζ_ε − ½ e·āe`, `E = ½(e + ∇φ_e)·a(e + ∇φ_e)`, with the exponents of erratum
E-4.125-energy: `O_{1+δ}(C ε^α)` for `α < d/2` and every `s ∈ (0, 1)` for `α ≥ d/2`.

* `integrableOn_energyVersion_ball`, `ae_mollifierConv_energy_sub_eq`: `½ e·āe` inside the
  convolution (`mollifierConv_sub_const`, the energy density is integrable on unit balls by
  `|E| ≤ Λ(1 + U)` and (3.87)) and the transfer to `energyVersion`.
* `exists_energyBound`: the energy term from a decay input for `|∫ Φ_{z,r} (E − ½ e·āe)|`
  (`energyVersion`) at `r ≥ 1` and (4.143) `O_{(2+δ)/2}` (`mollifiedEnergy_expWeight_Lp_osBound`),
  through the Remark D.6 core `exists_osBound_negativeSobolevNormBall_mollifierConv`.
* The regimes `energyBound_below` (`heatKernel_energy_below`, `σ = 1 + δ' > 1`),
  `energyBound_critical` and `energyBound_above` (`heatKernel_energy_decay`, `s < 1`).

Filled gap: the extra δ below d/2 (pp. 179–180: 'α < d/2, (4.143) and
Lemma A.3(ii)') needs a pointwise bound without decay, and (4.143) bounds only the L^p(Ψ) norm.
Here Lemma A.3(ii) interpolates the Gaussian average at radius √t/ε ⩾ 1 between (4.2) [energy:
(4.4) at s < 1, E-4.4-s] and its unit-scale bound from (3.87) and Lemma A.4 (the ingredients of
(4.143)), before the average over ζ (Lemma A.4), as in (4.126) Stage B.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The constant inside the convolution -/

section Energy

variable {P : Measure (CoefficientField d Λ)}

theorem measurable_energyVersion_apply (S : HomogenizationData P) (e : Vec d)
    (a : CoefficientField d Λ) : Measurable (energyVersion S e a) := by
  have h0 := (measurable_energyVersion S e).comp
    ((measurable_const : Measurable fun _ : Vec d => a).prodMk measurable_id)
  exact h0

/-- Almost surely, the energy version is integrable on every unit ball: `|E| ≤ Λ(1 + U)` and
`∫_{B₁(z)} U < ∞` (3.87). -/
theorem integrableOn_energyVersion_ball (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) {e : Vec d} (he : euclideanNorm e < 1) :
    ∀ᵐ a ∂P, ∀ z : Vec d, IntegrableOn (energyVersion S e a) (ball z 1) := by
  obtain ⟨δ, CE, -, -, hE⟩ := unitBallColumnEnergy_osBound (d := d) (Λ := Λ) hd hΛ
  filter_upwards [(hE P hP S).2, ae_abs_energyVersion_le hd hΛ.le hP S he] with a h1 h2 z
  have hfin : volume (ball z 1) < ⊤ := (isBounded_ball_of_pos z one_pos).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (ball z 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hU : IntegrableOn (columnEnergy S a) (ball z 1) := by
    refine ⟨(measurable_columnEnergy_apply S a).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (columnEnergy_nonneg S a)), h1 z]
    exact ENNReal.ofReal_lt_top
  have hg : Integrable (fun y => Λ * (1 + columnEnergy S a y)) (volume.restrict (ball z 1)) :=
    ((integrable_const (1 : ℝ)).add hU).const_mul Λ
  refine hg.mono' (measurable_energyVersion_apply S e a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae h2] with y hy
  rw [Real.norm_eq_abs]
  exact hy

/-- **The constant inside the convolution and the transfer to the version**: almost surely,
`E(·/ε) ∗ ζ_ε − ½ e·āe = (E − ½ e·āe)(·/ε) ∗ ζ_ε`, the right side with the
jointly measurable `energyVersion` (`mollifierConv_sub_const`, `mollifierConv_congr_ae`). -/
theorem ae_mollifierConv_energy_sub_eq (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) {e : Vec d} (he : euclideanNorm e < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ a ∂P, (fun x => mollifierConv ε (fun y =>
      (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a (ε⁻¹ • y))
        ((a (ε⁻¹ • y)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • y)))) x -
      (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)) =
      mollifierConv ε (fun y => energyVersion S e a (ε⁻¹ • y)) := by
  filter_upwards [integrableOn_energyVersion_ball hd hΛ hP S he] with a ha
  have hc : mollifierConv ε (fun y => energyVersion S e a (ε⁻¹ • y)) =
      mollifierConv ε (fun y => (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a (ε⁻¹ • y))
        ((a (ε⁻¹ • y)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • y))) -
        (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)) := by
    refine mollifierConv_congr_ae ?_
    filter_upwards [ae_energyVersion_rescaled_eq S e a hε] with y hy
    exact hy
  rw [hc]
  funext x
  have hfin : volume (ball (ε⁻¹ • x) 1) < ⊤ :=
    (isBounded_ball_of_pos (ε⁻¹ • x) one_pos).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (ball (ε⁻¹ • x) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have h1 : IntegrableOn (fun y => (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
      ((a y).mulVec (e + (S.corrector e).grad a y))) (ball (ε⁻¹ • x) 1) := by
    refine ((ha (ε⁻¹ • x)).add
      (integrable_const ((1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)))).congr ?_
    filter_upwards [ae_restrict_of_ae (ae_energyVersion_eq S e a)] with y hy
    simp only [Pi.add_apply, hy, sub_add_cancel]
  have h2 := memLp_one_iff_integrable.1
    (MemLp.comp_smul_preimage (inv_pos.2 hε) (memLp_one_iff_integrable.2 h1))
  refine mollifierConv_sub_const hε (IntegrableOn.mono_set h2 fun y hy => ?_) _
  show euclideanNorm (ε⁻¹ • y - ε⁻¹ • x) < 1
  rw [← smul_sub, euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), inv_mul_lt_iff₀ hε, mul_one]
  exact hy

/-- The energy term of (4.125), `O_s(θ)`. -/
abbrev EnergyBound (S : HomogenizationData P) (α p : ℝ) (e : Vec d) (ε s θ : ℝ) : Prop :=
  ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧ OsBound P W s θ ∧ ∀ᵐ a ∂P,
    mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a)

theorem EnergyBound.mono_scale {S : HomogenizationData P} {α p : ℝ} {e : Vec d} {ε s θ θ' : ℝ}
    (h : EnergyBound S α p e ε s θ) (hθ : θ ≤ θ') : EnergyBound S α p e ε s θ' := by
  obtain ⟨W, hWm, hW, hWae⟩ := h
  exact ⟨W, hWm, hW.mono_scale hθ, hWae⟩

end Energy

/-- **The energy term from a decay input and (4.143)**: there is `δ(d, Λ) > 0` (of
`mollifiedEnergy_expWeight_Lp_osBound`) such that for `α > 0`, `p ≥ 2` off the D6-frac exclusion
there are `C₀, B` such that, given `|∫ Φ_{z,r} (E − ½ e·āe)| ≤ O_σ(A r^{-b})` (`energyVersion`)
for `r ≥ 1`, the energy term is `O_{min(σ, (2+δ)/2)}(C₀ mollifiedNormScale)`. -/
theorem exists_energyBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α p : ℝ, 0 < α → 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 →
    ∃ C₀ B : ℝ, 0 < C₀ ∧ 0 < B ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ σ A b ε : ℝ, 0 < σ →
      0 < ε → ε < 1 → (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => |∫ y, heatKernel z r y * energyVersion S e a y|) σ
          (A * r ^ (-b))) →
      EnergyBound S α p e ε (min σ ((2 + δ) / 2))
        (C₀ * mollifiedNormScale d α p σ ((2 + δ) / 2) (lemmaA4Const σ * A) b B ε) := by
  obtain ⟨δ, hδ, hL⟩ := mollifiedEnergy_expWeight_Lp_osBound hd hΛ
  obtain ⟨C₁, -, hI⟩ := heatKernel_energy_decay hd hΛ (s := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨δ, hδ, fun α p hα hp hfrac => ?_⟩
  obtain ⟨B, hB, hLp⟩ := hL p hp
  obtain ⟨C₀, hC₀, hcore⟩ := exists_osBound_negativeSobolevNormBall_mollifierConv (d := d) hα hp
    hfrac
  refine ⟨C₀, B, hC₀, hB, fun P hP S e he σ A b ε hσ hε hε1 hdec => ?_⟩
  have := hP.1
  obtain ⟨Z, hZ, hZ0, hZae⟩ := hLp P hP S e he ε hε
  have hFm : Measurable (Function.uncurry fun a y => energyVersion S e a y) := by
    have h0 := measurable_energyVersion S e
    exact h0
  obtain ⟨W, hWm, hWos, hWae⟩ := hcore P hP.1 (fun a y => energyVersion S e a y) σ
    ((2 + δ) / 2) A b B ε hFm (fun z r hr => (hI P hP S e he z r hr).1) hdec hσ (by linarith)
    hε hε1 Z hZ hZ0 hZae
  refine ⟨W, hWm, hWos, ?_⟩
  filter_upwards [hWae, ae_mollifierConv_energy_sub_eq hd hΛ hP S he hε] with a ha hfa
  unfold mollifiedCorrectorEnergy
  rw [hfa]
  exact ha

/-! ## The three regimes -/

/-- **(4.125), `α < d/2`, the energy term** (erratum E-4.125-energy): `O_{1+δ}(C ε^α)`,
`δ(α, d, Λ)` before `p`, `C(α, p, d, Λ)` before the law: `heatKernel_energy_below` at
`λ = (2α/d + 1)/2`, so `b = λd/2 > α` (the `neg_div` bridge), with `δ₁` before
`s₁ = (λ(1 + δ₁/2)/(λ + δ₁/2) + 1)/2 ∈ (λ(1 + δ₁/2)/(λ + δ₁/2), 1)`, `σ₁ > 1`
(`one_lt_energyBelowExponent`), and `1 + δ = min(σ₁, (2 + δ₂)/2)`. Filled gap (the extra δ
below d/2): see the module docstring. -/
theorem energyBound_below (hd : 2 ≤ d) (hΛ : 1 < Λ) {α : ℝ} (hα : 0 < α)
    (hαd : α < (d : ℝ) / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        EnergyBound S α p e ε (1 + δ) (C * ε ^ α) := by
  obtain ⟨δ₁, hδ₁, hB⟩ := heatKernel_energy_below hd hΛ
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_energyBound hd hΛ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set l : ℝ := (2 * α / d + 1) / 2 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by
    have : 2 * α / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hb : α < l * d / 2 := by
    have : l * d / 2 = (2 * α + d) / 4 := by rw [hl]; field_simp; ring
    linarith
  set q : ℝ := l * (1 + δ₁ / 2) / (l + δ₁ / 2) with hq
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hl1 hδ₁]
  have hq0 : 0 < q := by positivity
  set s₁ : ℝ := (q + 1) / 2 with hs₁
  have hσ₁ : 1 < energyBelowExponent δ₁ l s₁ :=
    one_lt_energyBelowExponent hδ₁ hl0 hl1 (by rw [hs₁]; linarith)
  set σ₁ := energyBelowExponent δ₁ l s₁ with hσ₁def
  have hmin : 1 < min σ₁ ((2 + δ₂) / 2) := lt_min hσ₁ (by linarith)
  refine ⟨min σ₁ ((2 + δ₂) / 2) - 1, by linarith, fun p hp hfrac => ?_⟩
  obtain ⟨C₁, hC₁, hBl⟩ := hB l s₁ hl0 hl1 (by linarith) (by linarith)
  obtain ⟨C₀, B, hC₀, hB0, hc⟩ := hK α p hα hp hfrac
  have hA := one_le_lemmaA4Const (by linarith : 0 < σ₁)
  refine ⟨|C₀ * mollifiedNormConst d α p σ₁ ((2 + δ₂) / 2) (lemmaA4Const σ₁ * C₁) (l * d / 2) B|
    + 1, by positivity, fun P hP S e he ε hε hε2 => ?_⟩
  have h := hc P hP S e he σ₁ C₁ (l * d / 2) ε (by linarith) hε (by linarith) fun z r hr => by
    have h' := hBl P hP S e he z r hr
    rwa [neg_div] at h'
  rw [show 1 + (min σ₁ ((2 + δ₂) / 2) - 1) = min σ₁ ((2 + δ₂) / 2) by ring]
  have hs := mollifiedNormScale_le_of_ne (d := d) (σ := σ₁) (σ' := (2 + δ₂) / 2)
    (K := lemmaA4Const σ₁ * C₁) hα hp hb.ne' hε (by linarith) (by linarith) (by linarith)
    (mul_nonneg (by linarith) hC₁.le) hB0.le
  rw [min_eq_left hb.le] at hs
  exact h.mono_scale (mul_le_abs_add_one_mul hC₀.le (by positivity) hs)

/-- **(4.125), `α = d/2`, the energy term** (erratum E-4.125-energy):
`O_s(C ε^{d/2} |log ε|^{1/2})` for every `s ∈ (0, 1)`, `C(s, p, d, Λ)` before the law:
`heatKernel_energy_decay` at `s`, `b = d/2 = α`, and the critical range. -/
theorem energyBound_critical (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {α : ℝ} (hαd : α = (d : ℝ) / 2) {p : ℝ} (hp : 2 ≤ p)
    (hfrac : (α - ⌊α⌋) * (p / (p - 1)) ≠ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        EnergyBound S α p e ε s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) := by
  subst hαd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hα : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  obtain ⟨C₁, hC₁, hdec⟩ := heatKernel_energy_decay hd hΛ hs0 hs1
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_energyBound hd hΛ
  obtain ⟨C₀, B, hC₀, hB0, hc⟩ := hK _ p hα hp hfrac
  have hA := one_le_lemmaA4Const hs0
  refine ⟨|C₀ * mollifiedNormLogConst d ((d : ℝ) / 2) p s ((2 + δ₂) / 2) (lemmaA4Const s * C₁) B|
    + 1, by positivity, fun P hP S e he ε hε hε2 => ?_⟩
  have h := hc P hP S e he s C₁ ((d : ℝ) / 2) ε hs0 hε (by linarith)
    (fun z r hr => (hdec P hP S e he z r hr).2)
  rw [min_eq_left (by linarith : s ≤ (2 + δ₂) / 2)] at h
  have hs := mollifiedNormScale_le_of_eq (d := d) (σ' := (2 + δ₂) / 2) (K := lemmaA4Const s * C₁)
    hα hp hε hε2 hs0 (by linarith) (mul_nonneg (by linarith) hC₁.le) hB0.le
  rw [mul_assoc] at hs
  exact h.mono_scale ((mul_le_abs_add_one_mul hC₀.le (by positivity) hs).trans_eq (by ring))

/-- **(4.125), `α > d/2`, the energy term** (erratum E-4.125-energy): `O_s(C ε^{d/2})` for every
`s ∈ (0, 1)`, `C(s, α, p, d, Λ)` before the law: `heatKernel_energy_decay` at `s`,
`b = d/2 < α`. -/
theorem energyBound_above (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {α : ℝ} (hαd : (d : ℝ) / 2 < α) {p : ℝ} (hp : 2 ≤ p)
    (hfrac : (α - ⌊α⌋) * (p / (p - 1)) ≠ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        EnergyBound S α p e ε s (C * ε ^ ((d : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hα : 0 < α := hd2.trans hαd
  obtain ⟨C₁, hC₁, hdec⟩ := heatKernel_energy_decay hd hΛ hs0 hs1
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_energyBound hd hΛ
  obtain ⟨C₀, B, hC₀, hB0, hc⟩ := hK α p hα hp hfrac
  have hA := one_le_lemmaA4Const hs0
  refine ⟨|C₀ * mollifiedNormConst d α p s ((2 + δ₂) / 2) (lemmaA4Const s * C₁) ((d : ℝ) / 2) B|
    + 1, by positivity, fun P hP S e he ε hε hε2 => ?_⟩
  have h := hc P hP S e he s C₁ ((d : ℝ) / 2) ε hs0 hε (by linarith)
    (fun z r hr => (hdec P hP S e he z r hr).2)
  rw [min_eq_left (by linarith : s ≤ (2 + δ₂) / 2)] at h
  have hs := mollifiedNormScale_le_of_ne (d := d) (σ' := (2 + δ₂) / 2) (K := lemmaA4Const s * C₁)
    hα hp hαd.ne hε (by linarith) hs0 (by linarith) (mul_nonneg (by linarith) hC₁.le) hB0.le
  rw [min_eq_right hαd.le] at hs
  exact h.mono_scale (mul_le_abs_add_one_mul hC₀.le (by positivity) hs)

end QSH

end
