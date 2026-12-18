import QuantitativeStochasticHomogenization.Ch05.Sec04.MollifiedGradFluxInputs
import QuantitativeStochasticHomogenization.Ch05.Sec04.MollifiedNegativeSobolevCorrector
import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedCorrectorAveragesDecay
import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedCorrectorLp
import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedHeatSquarePower
import QuantitativeStochasticHomogenization.AppD.RemarkD6Local
import QuantitativeStochasticHomogenization.AppD.FractionalHardyGT1
import QuantitativeStochasticHomogenization.AppD.RemarkD6D28
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling

/-!
# Theorem 4.24, (4.125): the gradient and flux terms, per component and per regime

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24 (pp. 177–180), the first two terms of (4.125)
(`mollifiedCorrectorGradFlux`), component by component: the norms (B.4) on `B₁` of
`f_ε = (∂ⱼφ_e)(·/ε) ∗ ζ_ε` and of `(a(·/ε)(e + ∇φ_e(·/ε)))_j ∗ ζ_ε − (āe)_j`.

* `exists_osBound_negativeSobolevNormBall_mollifierConv`: for a jointly measurable scalar `F` with
  (4.142) at `r ≥ 1` and (4.143) for `f_ε = F(·/ε) ∗ ζ_ε`, `‖f_ε‖_{W^{-α,p}(B₁)} ≤ O(C scale)`;
  Remark D.6 by cases: `α ∉ ℕ` (D.27) with P5; `α ∈ ℕ`, `p > 2` (D.26) with P6b; `α ∈ ℕ`,
  `p = 2` (D.28) with P5. F1: (D.26) at `p = 2` is the printed (D.28), whose right side is that
  of (D.26) at `p = 2` by Tonelli.
* `ae_mollifierConv_flux_sub_eq`, `mollifierConv_fluxVersion_eq`: `(āe)_j` inside the convolution
  (`mollifierConv_sub_const`; the flux is locally integrable) and the transfer to `fluxVersion`.
* `exists_gradFluxComponentBound` (P2 and (4.143)), then the regimes
  `gradFluxComponentBound_below`, `_critical`, `_above` (`δ` before `p`, `C` before the law).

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

/-! ## The mollified field -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Joint measurability of a mollified random field** `(a, x) ↦ (g_a ∗ ζ_ε)(x)`. -/
theorem measurable_mollifierConv_uncurry {g : Ω → Vec d → ℝ}
    (hg : Measurable (Function.uncurry g)) (ε : ℝ) :
    Measurable (Function.uncurry fun a => mollifierConv ε (g a)) := by
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  have hg' : Measurable fun q : (Ω × Vec d) × Vec d => g q.1.1 q.2 :=
    hg.comp (measurable_fst.fst.prodMk measurable_snd)
  have h : StronglyMeasurable (fun q : (Ω × Vec d) × Vec d =>
      scaledMollifier ε (q.1.2 - q.2) * g q.1.1 q.2) :=
    ((hζc.measurable.comp (measurable_fst.snd.sub measurable_snd)).mul hg').stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- (4.142) for the mollified field `F(·/ε) ∗ ζ_ε` in the form of P5 and P6b: P1 at `t ≥ ε²`,
with `ε^b t^{-b/2} = (ε²/t)^{b/2}`. -/
theorem osBound_heatAverage_mollifierConv_large [IsProbabilityMeasure P] {σ A b : ℝ}
    {F : Ω → Vec d → ℝ} (hFm : Measurable (Function.uncurry F))
    (hI : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y * F a y))
    (hE : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b)))
    {ε : ℝ} (hε : 0 < ε) (x : Vec d) {t : ℝ} (ht : t ∈ Ioc (ε ^ 2) 1) :
    OsBound P (fun a => |heatAverage t (mollifierConv ε (fun y => F a (ε⁻¹ • y))) x|) σ
      (lemmaA4Const σ * A * (ε ^ 2 / t) ^ (b / 2)) := by
  have ht0 : 0 < t := lt_trans (by positivity) ht.1
  have h1 : (ε ^ 2 / t) ^ (b / 2) = ε ^ b * t ^ (-b / 2) := by
    rw [Real.div_rpow (sq_nonneg ε) ht0.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, neg_div,
      Real.rpow_neg ht0.le, show ((2 : ℕ) : ℝ) * (b / 2) = b by push_cast; ring]
    ring
  refine (osBound_abs_heatAverage_mollifierConv_decay hFm hI hE hε ht.1.le x).mono_scale
    (le_of_eq ?_)
  rw [h1]
  ring

/-- The class of `u` in Remark D.6 from a bound on `∫ Ψ |u|^p`. -/
theorem integrable_expWeight_mul_rpow_of_lintegral_le {u : Vec d → ℝ} {p z : ℝ}
    (hu : AEStronglyMeasurable u volume)
    (h : ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|u x| ^ p) ≤ ENNReal.ofReal z) :
    Integrable (fun x => Real.exp (-euclideanNorm x) * |u x| ^ p) := by
  refine ⟨(measurable_expWeight.aemeasurable.mul ((continuous_abs.measurable.comp_aemeasurable
    hu.aemeasurable).pow_const p)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => ?_)).2 ?_⟩
  · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
  · exact (le_of_eq_of_le (lintegral_congr fun x => ENNReal.ofReal_mul (Real.exp_pos _).le)
      h).trans_lt ENNReal.ofReal_lt_top

end Field

/-! ## The scale and its ranges -/

/-- The scale of `exists_osBound_negativeSobolevNormBall_mollifierConv`: P6b's
(`heatSquarePowerScale`) for `α = m ∈ ℕ`, `p > 2`, and P5's (`heatPowerScale`) otherwise. -/
def mollifiedNormScale (d : ℕ) (α p σ σ' K b B ε : ℝ) : ℝ :=
  if α = ⌊α⌋₊ ∧ 2 < p then
    heatSquarePowerScale d p σ σ'
      (∫ t in Ioc (ε ^ 2) 1, t ^ ⌊α⌋₊ / t * (K * (ε ^ 2 / t) ^ (b / 2)) ^ (2 : ℝ))
      ((ε ^ 2) ^ ⌊α⌋₊ / ⌊α⌋₊) B
  else heatPowerScale d α p σ σ' K b B ε

/-- The constant of `mollifiedNormScale_le_of_ne`. -/
def mollifiedNormConst (d : ℕ) (α p σ σ' K b B : ℝ) : ℝ :=
  if α = ⌊α⌋₊ ∧ 2 < p then heatSquarePowerScale d p σ σ' (K ^ 2 / |b - ⌊α⌋₊|) (1 / ⌊α⌋₊) B
  else heatPowerConst d α p σ σ' K b B

/-- The constant of `mollifiedNormScale_le_of_eq`. -/
def mollifiedNormLogConst (d : ℕ) (α p σ σ' K B : ℝ) : ℝ :=
  if α = ⌊α⌋₊ ∧ 2 < p then heatSquarePowerScale d p σ σ' (2 * K ^ 2) (1 / (⌊α⌋₊ * Real.log 2)) B
  else heatPowerLogConst d α p σ σ' K B

/-- **The ranges `b ≠ α`**: `mollifiedNormScale ≤ C ε^{min(α, b)}` for `ε ∈ (0, 1)`
(`heatSquarePowerScale_le_of_ne`, `heatPowerScale_le_of_ne`). -/
theorem mollifiedNormScale_le_of_ne {α p σ σ' K b B ε : ℝ} (hα : 0 < α) (hp : 2 ≤ p)
    (hb : b ≠ α) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ' : 0 < σ') (hK : 0 ≤ K)
    (hB : 0 ≤ B) :
    mollifiedNormScale d α p σ σ' K b B ε ≤ mollifiedNormConst d α p σ σ' K b B * ε ^ min α b := by
  unfold mollifiedNormScale mollifiedNormConst
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, α = m := ⟨_, h.1⟩
    simp only [Nat.floor_natCast]
    exact heatSquarePowerScale_le_of_ne (Nat.succ_le_of_lt (Nat.cast_pos.1 hα)) (by linarith) hσ
      hσ' hB hb hε hε1
  · exact heatPowerScale_le_of_ne hα (by linarith) hb hε hε1 hσ hσ' hK hB

/-- **The critical range `b = α`** (N5: `b = d/2` is `m`): `mollifiedNormScale ≤
C ε^α |log ε|^{1/2}` for `ε ∈ (0, ½]` (`heatSquarePowerScale_le_of_eq`, `heatPowerScale_le_of_eq`,
with the F4 Filled gap `rpow_abs_log_le_mul_sqrt` on the (D.27) path). -/
theorem mollifiedNormScale_le_of_eq {α p σ σ' K B ε : ℝ} (hα : 0 < α) (hp : 2 ≤ p)
    (hε : 0 < ε) (hε12 : ε ≤ 1 / 2) (hσ : 0 < σ) (hσ' : 0 < σ') (hK : 0 ≤ K) (hB : 0 ≤ B) :
    mollifiedNormScale d α p σ σ' K α B ε ≤
      mollifiedNormLogConst d α p σ σ' K B * ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ) := by
  unfold mollifiedNormScale mollifiedNormLogConst
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, α = m := ⟨_, h.1⟩
    simp only [Nat.floor_natCast, Real.rpow_natCast]
    exact heatSquarePowerScale_le_of_eq (Nat.succ_le_of_lt (Nat.cast_pos.1 hα)) (by linarith) hσ
      hσ' hB hε hε12
  · exact heatPowerScale_le_of_eq hα hp hε hε12 hσ hσ' hK hB

/-! ## Remark D.6 for a mollified random field -/

/-- **The norm (B.4) of a mollified random field** (proof of Theorem 4.24, pp. 178–180): for
`α > 0`, `p ≥ 2` off the D6-frac exclusion there is `C₀` such that, for a jointly measurable `F`
with (4.142) at the scales `r ≥ 1` and (4.143) for `f_ε = F(·/ε) ∗ ζ_ε` with `0 ≤ Z ≤ O_{σ'}(B)`,
`‖f_ε‖_{W^{-α,p}(B₁)} ≤ W ≤ O_{min(σ,σ')}(C₀ mollifiedNormScale)` almost surely, `ε ∈ (0, 1)`:
(D.27), (D.26) or (D.28) (see the module docstring) and P5 or P6b. -/
theorem exists_osBound_negativeSobolevNormBall_mollifierConv {α p : ℝ} (hα : 0 < α)
    (hp : 2 ≤ p) (hfrac : (α - ⌊α⌋) * (p / (p - 1)) ≠ 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
      ∀ (F : Ω → Vec d → ℝ) (σ σ' A b B ε : ℝ), Measurable (Function.uncurry F) →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y * F a y)) →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b))) →
      0 < σ → 0 < σ' → 0 < ε → ε < 1 → ∀ Z : Ω → ℝ, OsBound P Z σ' B → (∀ a, 0 ≤ Z a) →
      (∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ENNReal.ofReal (|mollifierConv ε (fun y => F a (ε⁻¹ • y)) x| ^ p) ≤
          ENNReal.ofReal (Z a ^ p) ∧
        ∀ t : ℝ, 0 < t → t ≤ 1 → ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ENNReal.ofReal (|heatAverage t (mollifierConv ε (fun y => F a (ε⁻¹ • y))) x| ^ p) ≤
          ENNReal.ofReal (Z a ^ p)) →
      ∃ W : Ω → ℝ, Measurable W ∧
        OsBound P W (min σ σ') (C₀ * mollifiedNormScale d α p σ σ' (lemmaA4Const σ * A) b B ε) ∧
        ∀ᵐ a ∂P, negativeSobolevNormBall α p (mollifierConv ε (fun y => F a (ε⁻¹ • y))) ≤
          ENNReal.ofReal (W a) := by
  -- Remark D.6 in the two forms of P6b and P5
  obtain ⟨C₀, hC₀, hD⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u volume →
      Integrable (fun x => Real.exp (-euclideanNorm x) * |u x| ^ p) →
      (α = ⌊α⌋₊ ∧ 2 < p → negativeSobolevNormBall α p u ≤ ENNReal.ofReal C₀ *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * (∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (t ^ ⌊α⌋₊ / t) * ‖heatSmooth t u x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p)) ∧
      (¬(α = ⌊α⌋₊ ∧ 2 < p) → negativeSobolevNormBall α p u ≤ ENNReal.ofReal C₀ *
        (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * α / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t u x‖ₑ ^ p) ^
            (1 / p)) := by
    by_cases h : α = ⌊α⌋₊ ∧ 2 < p
    · have hm1 : 1 ≤ ⌊α⌋₊ := Nat.one_le_iff_ne_zero.2 fun h0 => by
        have := h.1
        rw [h0, Nat.cast_zero] at this
        linarith
      obtain ⟨C, hC, h26⟩ := remarkD6_D26 (d := d) ⌊α⌋₊ hm1 p h.2
      refine ⟨C + 1, by linarith, fun u hu hi => ⟨fun _ => ?_, fun hn => absurd h hn⟩⟩
      rw [show negativeSobolevNormBall α p u = negativeSobolevNormBall (⌊α⌋₊ : ℝ) p u by
        rw [← h.1]]
      exact (h26 u hu hi).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    · by_cases hn : α = ⌊α⌋₊
      · have hp2 : p = 2 := le_antisymm (not_lt.1 fun h2 => h ⟨hn, h2⟩) hp
        subst hp2
        have hfr : α - ⌊α⌋ ≠ 1 / 2 := by
          change Int.fract α ≠ 1 / 2
          rw [hn, Int.fract_natCast]
          norm_num
        obtain ⟨C, hC, h28⟩ := remarkD6_D28 (d := d) α hα hfr
        refine ⟨C + 1, by linarith, fun u hu hi => ⟨fun h' => absurd h' h, fun _ => ?_⟩⟩
        rw [show (2 : ℝ) * α / 2 = α by ring]
        exact (h28 u hu hi).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
      · obtain ⟨C, hC, h27⟩ := remarkD6_D27 (d := d) α hα
          (fun n hn' => hn (by rw [hn', Nat.floor_natCast])) p (by linarith) hfrac
        have hC' := div_nonneg hC (abs_nonneg (α - ⌊α⌋))
        refine ⟨C / |α - ⌊α⌋| + 1, by linarith, fun u hu hi => ⟨fun h' => absurd h' h,
          fun _ => (h27 u hu hi).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
            le_rfl)⟩⟩
  refine ⟨C₀, hC₀, fun P hPr F σ σ' A b B ε hFm hI hE hσ hσ' hε hε1 Z hZ hZ0 hZae => ?_⟩
  have := hPr
  have hg : Measurable (Function.uncurry fun a (y : Vec d) => F a (ε⁻¹ • y)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hfm := measurable_mollifierConv_uncurry hg ε
  have hu : ∀ a, AEStronglyMeasurable (mollifierConv ε (fun y => F a (ε⁻¹ • y))) volume :=
    fun a => by
      have h : Measurable fun y =>
          Function.uncurry (fun a => mollifierConv ε (fun y => F a (ε⁻¹ • y))) (a, y) :=
        hfm.comp measurable_prodMk_left
      exact h.aestronglyMeasurable
  have hlarge : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) 1, OsBound P
      (fun a => |heatAverage t (mollifierConv ε (fun y => F a (ε⁻¹ • y))) x|) σ
      (lemmaA4Const σ * A * (ε ^ 2 / t) ^ (b / 2)) := fun x t ht =>
    osBound_heatAverage_mollifierConv_large hFm hI hE hε x ht
  have hsmall := hZae.mono fun a ha => ha.2
  unfold mollifiedNormScale
  split_ifs with h
  · have hm1 : 1 ≤ ⌊α⌋₊ := Nat.one_le_iff_ne_zero.2 fun h0 => by
      have := h.1
      rw [h0, Nat.cast_zero] at this
      linarith
    obtain ⟨W, hWm, -, hWos, hWae⟩ := exists_osBound_heatSquarePowerFunction hfm hm1 h.2.le hε
      hε1 hσ hσ' hlarge hZ hZ0 hsmall
    refine ⟨fun a => C₀ * W a, measurable_const.mul hWm, hWos.const_mul hC₀, ?_⟩
    filter_upwards [hWae, hZae] with a ha hz
    refine ((hD _ (hu a) (integrable_expWeight_mul_rpow_of_lintegral_le (hu a) hz.1)).1 h).trans ?_
    exact (mul_le_mul' le_rfl ha).trans_eq (ENNReal.ofReal_mul hC₀.le).symm
  · obtain ⟨W, hWm, -, hWos, hWae⟩ := exists_osBound_heatPowerFunction hfm hα (by linarith) hε
      hε1 hσ hσ' hlarge hZ hZ0 hsmall
    refine ⟨fun a => C₀ * W a, measurable_const.mul hWm, hWos.const_mul hC₀, ?_⟩
    filter_upwards [hWae, hZae] with a ha hz
    refine ((hD _ (hu a) (integrable_expWeight_mul_rpow_of_lintegral_le (hu a) hz.1)).2 h).trans ?_
    exact (mul_le_mul' le_rfl ha).trans_eq (ENNReal.ofReal_mul hC₀.le).symm

/-! ## The gradient and the flux -/

section GradFlux

variable {P : Measure (CoefficientField d Λ)}

/-- The mollified rescaled flux version is the mollified rescaled flux. -/
theorem mollifierConv_fluxVersion_eq (S : HomogenizationData P) (e : Vec d)
    (a : CoefficientField d Λ) {ε : ℝ} (hε : 0 < ε) (j : Fin d) :
    mollifierConv ε (fun y => fluxVersion S e a (ε⁻¹ • y) j) =
      mollifierConv ε (rescaledFlux S e ε j a) := by
  refine mollifierConv_congr_ae ?_
  filter_upwards [ae_fluxVersion_rescaled_eq S e a hε] with y hy
  simp only [hy, rescaledFlux]

/-- **The constant inside the convolution** (F3, form): almost surely, for every `x`,
`((a(·/ε)(e + ∇φ_e(·/ε)))_j ∗ ζ_ε)(x) − (āe)_j = ((a(·/ε)(e + ∇φ_e(·/ε)) − āe)_j ∗ ζ_ε)(x)`
(`mollifierConv_sub_const`; the flux is locally integrable by the weak divergence of
`Corrector.harmonic`). -/
theorem ae_mollifierConv_flux_sub_eq (S : HomogenizationData P) (e : Vec d) {ε : ℝ}
    (hε : 0 < ε) (j : Fin d) :
    ∀ᵐ a ∂P, (fun x => mollifierConv ε (fun y =>
        ((a (ε⁻¹ • y)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • y))) j) x -
        (S.homogenized.mulVec e) j) = mollifierConv ε (rescaledFlux S e ε j a) := by
  filter_upwards [(S.corrector e).harmonic] with a ha
  have hloc : LocallyIntegrable
      (fun y => ((a y).mulVec (e + (S.corrector e).grad a y)) j) volume :=
    locallyIntegrableOn_univ.1 (ha.1 j)
  funext x
  have h1 := (hloc.integrableOn_isCompact (isCompact_closedBall (ε⁻¹ • x) 1)).mono_set
    (ball_subset_closedBall (ε⁻¹ • x) 1)
  have h2 := memLp_one_iff_integrable.1
    (MemLp.comp_smul_preimage (inv_pos.2 hε) (memLp_one_iff_integrable.2 h1))
  refine mollifierConv_sub_const hε (IntegrableOn.mono_set h2 fun y hy => ?_) _
  show euclideanNorm (ε⁻¹ • y - ε⁻¹ • x) < 1
  rw [← smul_sub, euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), inv_mul_lt_iff₀ hε, mul_one]
  exact hy

/-- The `j`-th components of the two terms of `mollifiedCorrectorGradFlux`, each `O_s(θ)`. -/
abbrev GradFluxComponentBound (S : HomogenizationData P) (α p : ℝ) (e : Vec d) (ε : ℝ) (j : Fin d)
    (s θ : ℝ) : Prop :=
  (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s θ ∧ ∀ᵐ a ∂P,
    negativeSobolevNormBall α p (mollifierConv ε (fun y => (S.corrector e).grad a (ε⁻¹ • y) j)) ≤
      ENNReal.ofReal (Z a)) ∧
  (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s θ ∧ ∀ᵐ a ∂P,
    negativeSobolevNormBall α p (fun x => mollifierConv ε (fun y =>
      ((a (ε⁻¹ • y)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • y))) j) x -
        (S.homogenized.mulVec e) j) ≤ ENNReal.ofReal (Z a))

theorem GradFluxComponentBound.mono_scale {S : HomogenizationData P} {α p : ℝ} {e : Vec d}
    {ε : ℝ} {j : Fin d} {s θ θ' : ℝ} (h : GradFluxComponentBound S α p e ε j s θ)
    (hθ : θ ≤ θ') : GradFluxComponentBound S α p e ε j s θ' := by
  obtain ⟨⟨Z, hZm, hZ, hZae⟩, ⟨Z', hZm', hZ', hZae'⟩⟩ := h
  exact ⟨⟨Z, hZm, hZ.mono_scale hθ, hZae⟩, ⟨Z', hZm', hZ'.mono_scale hθ, hZae'⟩⟩

end GradFlux

/-- **Both terms, per component, from P2's decay inputs and (4.143)**: there is `δ(d, Λ) > 0`
(of `mollifiedCorrector_expWeight_Lp_osBound`) such that for `α > 0`, `p ≥ 2` off the D6-frac
exclusion there are `C₀, B` such that, given `|∫ Φ_{z,r} (∇φ_e)_j|, |∫ Φ_{z,r} (fluxVersion)_j| ≤
O_σ(A r^{-b})` for `r ≥ 1`, both terms are `O_{min(σ, 2+δ)}(C₀ mollifiedNormScale)`. -/
theorem exists_gradFluxComponentBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α p : ℝ, 0 < α → 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 →
    ∃ C₀ B : ℝ, 0 < C₀ ∧ 0 < B ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ σ A b ε : ℝ, 0 < σ →
      0 < ε → ε < 1 → (∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ j : Fin d,
        AEOsBound P (fun a => |∫ y, heatKernel z r y * (S.corrector e).grad a y j|) σ
          (A * r ^ (-b)) ∧
        AEOsBound P (fun a => |∫ y, heatKernel z r y * fluxVersion S e a y j|) σ
          (A * r ^ (-b))) → ∀ j : Fin d,
      GradFluxComponentBound S α p e ε j (min σ (2 + δ))
        (C₀ * mollifiedNormScale d α p σ (2 + δ) (lemmaA4Const σ * A) b B ε) := by
  obtain ⟨δ, hδ, hL⟩ := mollifiedCorrector_expWeight_Lp_osBound hd hΛ
  refine ⟨δ, hδ, fun α p hα hp hfrac => ?_⟩
  obtain ⟨B, hB, hLp⟩ := hL p hp
  obtain ⟨C₀, hC₀, hcore⟩ := exists_osBound_negativeSobolevNormBall_mollifierConv (d := d) hα hp
    hfrac
  refine ⟨C₀, B, hC₀, hB, fun P hP S e he σ A b ε hσ hε hε1 hdec j => ?_⟩
  have := hP.1
  obtain ⟨Z, hZ, hZ0, hZae⟩ := hLp P hP S e he ε hε
  have hI := fun z r hr => ae_integrable_heatKernel_gradFlux hd hΛ P hP S e he z r hr j
  have hσ' : (0 : ℝ) < 2 + δ := by linarith
  refine ⟨hcore P hP.1 (fun a y => (S.corrector e).grad a y j) σ (2 + δ) A b B ε
    (measurable_grad_apply S e j) (fun z r hr => (hI z r hr).1) (fun z r hr => (hdec z r hr j).1)
    hσ hσ' hε hε1 Z hZ hZ0 (hZae.mono fun a ha => (ha j).1), ?_⟩
  obtain ⟨W, hWm, hWos, hWae⟩ := hcore P hP.1 (fun a y => fluxVersion S e a y j) σ (2 + δ) A b B ε
    (measurable_fluxVersion_apply S e j) (fun z r hr => (hI z r hr).2)
    (fun z r hr => (hdec z r hr j).2) hσ hσ' hε hε1 Z hZ hZ0 (hZae.mono fun a ha => by
      simpa only [mollifierConv_fluxVersion_eq S e a hε j] using (ha j).2)
  refine ⟨W, hWm, hWos, ?_⟩
  filter_upwards [hWae, ae_mollifierConv_flux_sub_eq S e hε j] with a ha hfa
  rw [hfa, ← mollifierConv_fluxVersion_eq S e a hε j]
  exact ha

/-- `c x ≤ (|c c'| + 1) y` from `x ≤ c' y`, `c, y ≥ 0`. -/
theorem mul_le_abs_add_one_mul {c x c' y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h : x ≤ c' * y) : c * x ≤ (|c * c'| + 1) * y :=
  calc c * x ≤ c * (c' * y) := mul_le_mul_of_nonneg_left h hc
    _ = (c * c') * y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (c * c')]) hy

/-! ## The three regimes -/

/-- **(4.125), `α < d/2`, the gradient and flux terms per component**: `O_{2+δ}(C ε^α)`,
`δ(α, d, Λ)` before `p`, `C(α, p, d, Λ)` before the law: P2's `heatKernel_gradFlux_below` at
`λ = (2α/d + 1)/2`, so `b = λd/2 > α`, with `σ = 4(2 + δ₁)/(4 + δ₁(1 + λ)) > 2`, and
`2 + δ = min(σ, 2 + δ₂)`. Filled gap (the extra δ below d/2): see the module docstring. -/
theorem gradFluxComponentBound_below (hd : 2 ≤ d) (hΛ : 1 < Λ) {α : ℝ} (hα : 0 < α)
    (hαd : α < (d : ℝ) / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ j : Fin d,
        GradFluxComponentBound S α p e ε j (2 + δ) (C * ε ^ α) := by
  obtain ⟨δ₁, hδ₁, hB⟩ := heatKernel_gradFlux_below hd hΛ
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_gradFluxComponentBound hd hΛ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set l : ℝ := (2 * α / d + 1) / 2 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by
    have : 2 * α / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hb : α < l * d / 2 := by
    have : l * d / 2 = (2 * α + d) / 4 := by rw [hl]; field_simp; ring
    linarith
  set σ₁ : ℝ := 4 * (2 + δ₁) / (4 + δ₁ * (1 + l)) with hσ₁
  have hσ₁2 : 2 < σ₁ := two_lt_pointwiseExponent hδ₁ hl0 hl1
  have hmin : 2 < min σ₁ (2 + δ₂) := lt_min hσ₁2 (by linarith)
  refine ⟨min σ₁ (2 + δ₂) - 2, by linarith, fun p hp hfrac => ?_⟩
  obtain ⟨C₁, hC₁, hBl⟩ := hB l hl0 hl1
  obtain ⟨C₀, B, hC₀, hB0, hc⟩ := hK α p hα hp hfrac
  have hA := one_le_lemmaA4Const (by linarith : 0 < σ₁)
  refine ⟨|C₀ * mollifiedNormConst d α p σ₁ (2 + δ₂) (lemmaA4Const σ₁ * C₁) (l * d / 2) B| + 1,
    by positivity, fun P hP S e he ε hε hε2 j => ?_⟩
  have h := hc P hP S e he σ₁ C₁ (l * d / 2) ε (by linarith) hε (by linarith)
    (fun z r hr j => hBl P hP S e he z r hr j) j
  rw [show 2 + (min σ₁ (2 + δ₂) - 2) = min σ₁ (2 + δ₂) by ring]
  have hs := mollifiedNormScale_le_of_ne (d := d) (σ := σ₁) (σ' := 2 + δ₂)
    (K := lemmaA4Const σ₁ * C₁) hα hp hb.ne' hε (by linarith) (by linarith) (by linarith)
    (mul_nonneg (by linarith) hC₁.le) hB0.le
  rw [min_eq_left hb.le] at hs
  exact h.mono_scale (mul_le_abs_add_one_mul hC₀.le (by positivity) hs)

/-- **(4.125), `α = d/2`, the gradient and flux terms per component**:
`O_s(C ε^{d/2} |log ε|^{1/2})` for every `s ∈ (0, 2)`, `C(s, p, d, Λ)` before the law: P2's
`heatKernel_gradFlux_decay` at `s`, `b = d/2 = α`, and the critical range. -/
theorem gradFluxComponentBound_critical (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) {α : ℝ} (hαd : α = (d : ℝ) / 2) {p : ℝ} (hp : 2 ≤ p)
    (hfrac : (α - ⌊α⌋) * (p / (p - 1)) ≠ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ j : Fin d,
        GradFluxComponentBound S α p e ε j s
          (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) := by
  subst hαd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hα : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  obtain ⟨C₁, hC₁, hdec⟩ := heatKernel_gradFlux_decay hd hΛ hs0 hs2
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_gradFluxComponentBound hd hΛ
  obtain ⟨C₀, B, hC₀, hB0, hc⟩ := hK _ p hα hp hfrac
  have hA := one_le_lemmaA4Const hs0
  refine ⟨|C₀ * mollifiedNormLogConst d ((d : ℝ) / 2) p s (2 + δ₂) (lemmaA4Const s * C₁) B| + 1,
    by positivity, fun P hP S e he ε hε hε2 j => ?_⟩
  have h := hc P hP S e he s C₁ ((d : ℝ) / 2) ε hs0 hε (by linarith)
    (fun z r hr j => hdec P hP S e he z r hr j) j
  rw [min_eq_left (by linarith : s ≤ 2 + δ₂)] at h
  have hs := mollifiedNormScale_le_of_eq (d := d) (σ' := 2 + δ₂) (K := lemmaA4Const s * C₁) hα hp
    hε hε2 hs0 (by linarith) (mul_nonneg (by linarith) hC₁.le) hB0.le
  rw [mul_assoc] at hs
  exact h.mono_scale ((mul_le_abs_add_one_mul hC₀.le (by positivity) hs).trans_eq (by ring))

/-- **(4.125), `α > d/2`, the gradient and flux terms per component**: `O_s(C ε^{d/2})` for every
`s ∈ (0, 2)`, `C(s, α, p, d, Λ)` before the law: P2's `heatKernel_gradFlux_decay` at `s`,
`b = d/2 < α`. -/
theorem gradFluxComponentBound_above (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) {α : ℝ} (hαd : (d : ℝ) / 2 < α) {p : ℝ} (hp : 2 ≤ p)
    (hfrac : (α - ⌊α⌋) * (p / (p - 1)) ≠ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ j : Fin d,
        GradFluxComponentBound S α p e ε j s (C * ε ^ ((d : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hα : 0 < α := hd2.trans hαd
  obtain ⟨C₁, hC₁, hdec⟩ := heatKernel_gradFlux_decay hd hΛ hs0 hs2
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_gradFluxComponentBound hd hΛ
  obtain ⟨C₀, B, hC₀, hB0, hc⟩ := hK α p hα hp hfrac
  have hA := one_le_lemmaA4Const hs0
  refine ⟨|C₀ * mollifiedNormConst d α p s (2 + δ₂) (lemmaA4Const s * C₁) ((d : ℝ) / 2) B| + 1,
    by positivity, fun P hP S e he ε hε hε2 j => ?_⟩
  have h := hc P hP S e he s C₁ ((d : ℝ) / 2) ε hs0 hε (by linarith)
    (fun z r hr j => hdec P hP S e he z r hr j) j
  rw [min_eq_left (by linarith : s ≤ 2 + δ₂)] at h
  have hs := mollifiedNormScale_le_of_ne (d := d) (σ' := 2 + δ₂) (K := lemmaA4Const s * C₁) hα hp
    hαd.ne hε (by linarith) hs0 (by linarith) (mul_nonneg (by linarith) hC₁.le) hB0.le
  rw [min_eq_right hαd.le] at hs
  exact h.mono_scale (mul_le_abs_add_one_mul hC₀.le (by positivity) hs)

end QSH

end
