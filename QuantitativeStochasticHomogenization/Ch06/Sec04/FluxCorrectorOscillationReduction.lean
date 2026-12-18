import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLogSteps
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62PlanarOscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPotentialTranslation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSkew
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroWeakGradientConstant

/-!
# (6.16) of Proposition 6.2, `d = 2`: the reduction to the dyadic estimate for `S_{e,12}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(6.16) of Proposition 6.2 (p. 250): in `d = 2`, for `s ∈ (0, 2)`, `|e| = 1`,
`1 ≤ r < R/√2` and `x, y ∈ ℝ²`,
`|(S_e ∗ Φ_r)(x) − (S_e ∗ Φ_R)(y)| ≤ O_s(C log^{1/2}(2 + (R + |x − y|)/r))`.
The print proves it "mirroring the proof of (4.7), in particular the analysis in Sect. 4.7",
using (6.9) in place of (4.2). The proof of (4.7) in Sect. 4.7 is the reduction of (4.144) to
(4.147) by (4.146) and (4.148), then Proposition 4.27, (4.147). This file is the reduction for
`S_e`, with (4.147) for the entry `S_{e,12}` at the centre `0` as hypothesis
(`fluxCorrectorEntryDyadic_statement`, the form of (4.147)).

* (4.148) for a jointly measurable family of potentials with the heat calculus data
  (`aeOsBound_abs_heatFamily_step`, `aeOsBound_abs_heatFamily_sub_log`): the proof of
  `aeOsBound_abs_heatAverage_step` and `aeOsBound_abs_heatAverage_sub_log`, with (6.9)
  (`exists_planar_fluxCorrector_inputs`) for the entries of `S_e` in place of (4.2).
* (6.5) in `d = 2` (`FluxCorrector.ae_heatAverage_entries`): `S_{11}`, `S_{22}` and
  `S_{12} + S_{21}` are constant, so the difference matrix has the Frobenius norm
  `√2 |difference of S_{12}|` (`frobeniusNorm_eq_sqrt_two_mul_abs`).
* The centre: (4.147) at `0` gives it at every lattice point by stationarity
  (`FluxCorrector.ae_heatAverage_sub_latticeShift`, the flux corrector potential is stationary up to
  an additive constant, `FluxCorrector.ae_potential_add_latticeShift`), and at every centre by
  (4.133) and (6.9) (filled gap, as for (4.147) in `Lemma915.scale_two`).
* (4.146) and the comparison at `R' = R + |x − y|` (`proposition_6_2_oscillation_sqrtLog_of_entryDyadic`),
  as in `theorem_4_1_oscillation_log`; the radii in `[1, 2)` and the ratios `R/r < 4` take at most
  six steps of (4.148). For `Λ = 1`, `∇S_e = 0` and every difference vanishes.
-/

open MeasureTheory Set Filter
open scoped Matrix

noncomputable section

namespace QSH

/-! ## (4.148) for a family of potentials -/

section Family

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → Vec d → ℝ} {G : Ω → Vec d → Vec d}

private theorem euclideanHeatKernel_pos_family {t : ℝ} (ht : 0 < t) (z : Vec d) :
    0 < euclideanHeatKernel t z :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

omit [IsProbabilityMeasure P] in
/-- **Measurability of the difference of heat averages** for a family with the heat calculus
data: almost surely it is a difference of two `gradHeatIncrement`s. -/
theorem aemeasurable_heatFamily_sub (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hH : ∀ᵐ ω ∂P, HeatCalculusData (F ω) (G ω)) (x y : Vec d) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) :
    AEMeasurable (fun ω => (∫ z, heatKernel x r z * F ω z) - ∫ z, heatKernel y R z * F ω z) P := by
  set t₀ := min (r ^ 2) (R ^ 2) / 2 with ht₀
  have hr2 : 0 < r ^ 2 := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  have hm0 : 0 < min (r ^ 2) (R ^ 2) := lt_min hr2 hR2
  have ht₀0 : 0 < t₀ := by positivity
  have hr' : t₀ < r ^ 2 := by linarith [min_le_left (r ^ 2) (R ^ 2)]
  have hR' : t₀ < R ^ 2 := by linarith [min_le_right (r ^ 2) (R ^ 2)]
  have hM := measurable_gradHeatIncrement hG t₀
  have hx : Measurable fun ω : Ω => (ω, x) := measurable_id.prodMk measurable_const
  have hy : Measurable fun ω : Ω => (ω, y) := measurable_id.prodMk measurable_const
  have h12 := (((hM (r ^ 2)).comp hx).sub ((hM (R ^ 2)).comp hy)).aemeasurable (μ := P)
  refine h12.congr ?_
  filter_upwards [hH] with ω H
  show gradHeatIncrement (G ω) t₀ (r ^ 2) x - gradHeatIncrement (G ω) t₀ (R ^ 2) y = _
  simp only [integral_heatKernel_mul_eq_heatSmooth]
  rw [← H.heatSmooth_sub_heatSmooth_eq ht₀0 hr' x, ← H.heatSmooth_sub_heatSmooth_eq ht₀0 hR' y]
  ring

/-- **(4.148) over one scale, `ρ < ρ'`, for a family** (the proof of
`aeOsBound_abs_heatAverage_step_of_lt`). -/
theorem aeOsBound_abs_heatFamily_step_of_lt (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hH : ∀ᵐ ω ∂P, HeatCalculusData (F ω) (G ω)) {s C₀ ρ ρ' : ℝ} (hs : 1 ≤ s) (hρ : 0 < ρ)
    (hρρ' : ρ < ρ') (hρ'2 : ρ' ^ 2 ≤ 2 * ρ ^ 2)
    (hb : ∀ p : Vec d, OsBound P (fun ω => euclideanNorm (∫ z, heatKernel p ρ z • G ω z))
      s (C₀ * ρ⁻¹)) (x : Vec d) :
    AEOsBound P (fun ω => |(∫ z, heatKernel x ρ' z * F ω z) - ∫ z, heatKernel x ρ z * F ω z|)
      s (2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀) := by
  have hρ' : 0 < ρ' := hρ.trans hρρ'
  set T := ρ' ^ 2 - ρ ^ 2 with hTdef
  have hT : 0 < T := by rw [hTdef]; nlinarith
  have hC₀ : 0 < C₀ * ρ⁻¹ := (hb x).2.2.1
  have hC₀' : 0 < C₀ := by
    have := mul_pos hC₀ hρ
    rwa [mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one] at this
  set E : Vec d → ℝ := fun z => Real.exp (euclideanNorm z / ρ) with hE
  set X : Vec d → Ω → ℝ := fun z ω => euclideanHeatKernel T z * (ρ * E z) *
    ∫ τ in (0 : ℝ)..1, euclideanNorm (∫ w, heatKernel (τ • (x - z) + (1 - τ) • x) ρ w • G ω w)
    with hXdef
  set θ : Vec d → ℝ := fun z => euclideanHeatKernel T z * E z * C₀ with hθdef
  have hcE : Continuous E := (continuous_euclideanNorm_weight.div_const ρ).rexp
  have hcK : Continuous (euclideanHeatKernel (d := d) T) := continuous_euclideanHeatKernel T
  have hXm : Measurable (Function.uncurry X) := by
    have h0 : Continuous (fun z : Vec d => euclideanHeatKernel T z * (ρ * E z)) :=
      hcK.mul (continuous_const.mul hcE)
    have h2 := h0.measurable.comp
      (measurable_fst : Measurable (fun q : Vec d × Ω => q.1))
    have h3 := (measurable_segmentIntegral_family hG ρ x).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd :
        Measurable (fun q : Vec d × Ω => (x - q.1, q.2)))
    exact h2.mul h3
  have hX0 : ∀ z ω, 0 ≤ X z ω := fun z ω =>
    mul_nonneg (mul_nonneg (euclideanHeatKernel_nonneg hT.le z)
      (mul_nonneg hρ.le (Real.exp_pos _).le))
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg _)
  have hX : ∀ z, OsBound P (X z) s (θ z) := by
    intro z
    have hc : 0 < euclideanHeatKernel T z * (ρ * E z) :=
      mul_pos (euclideanHeatKernel_pos_family hT z) (mul_pos hρ (Real.exp_pos _))
    refine ((osBound_segmentIntegral_family hG hs hb x (x - z)).const_mul hc).mono_scale
      (le_of_eq ?_)
    have hρρ : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    simp only [hθdef]
    linear_combination (euclideanHeatKernel T z * E z * C₀) * hρρ
  have hθi : Integrable θ := (integrable_euclideanHeatKernel_mul_exp hT hρ).mul_const C₀
  have hKE : 1 ≤ ∫ z, euclideanHeatKernel T z * E z := by
    calc (1 : ℝ) = ∫ z : Vec d, euclideanHeatKernel T z := (integral_euclideanHeatKernel hT).symm
      _ ≤ ∫ z, euclideanHeatKernel T z * E z :=
          integral_mono (integrable_euclideanHeatKernel hT)
            (integrable_euclideanHeatKernel_mul_exp hT hρ) fun z =>
            le_mul_of_one_le_right (euclideanHeatKernel_nonneg hT.le z)
              (Real.one_le_exp (div_nonneg (euclideanNorm_nonneg' z) hρ.le))
  have hθint : ∫ z, θ z = (∫ z, euclideanHeatKernel T z * E z) * C₀ := integral_mul_const _ _
  have hθpos : 0 < ∫ z, θ z := by rw [hθint]; exact mul_pos (by linarith) hC₀'
  obtain ⟨hae, hY⟩ := osBound_integral hs hXm hX0
    ((hcK.mul hcE).measurable.mul_const C₀) hθi hθpos hX
  have hθle : ∫ z, θ z ≤ 2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀ := by
    rw [hθint]
    refine mul_le_mul_of_nonneg_right ((integral_euclideanHeatKernel_mul_exp_le hT hρ).trans ?_)
      hC₀'.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hD : AEMeasurable (fun ω => |(∫ z, heatKernel x ρ' z * F ω z) -
      ∫ z, heatKernel x ρ z * F ω z|) P :=
    continuous_abs.measurable.comp_aemeasurable (aemeasurable_heatFamily_sub hG hH x x hρ' hρ)
  refine (AEOsBound.of_le_ae ⟨hY.1.aemeasurable, hY.2⟩ hD ?_).mono_scale hθle
  filter_upwards [hH, hae] with ω H hi
  rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth]
  have h := H.abs_heatSmooth_add_sub_le hT hρ x hi
  have hT' : T + ρ ^ 2 = ρ' ^ 2 := by rw [hTdef]; ring
  rwa [hT'] at h

/-- **(4.148) over one scale for a family**: for `0 < ρ ≤ ρ'` with `ρ'² ≤ 2ρ²`. -/
theorem aeOsBound_abs_heatFamily_step (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hH : ∀ᵐ ω ∂P, HeatCalculusData (F ω) (G ω)) {s C₀ ρ ρ' : ℝ} (hs : 1 ≤ s) (hρ : 0 < ρ)
    (hρρ' : ρ ≤ ρ') (hρ'2 : ρ' ^ 2 ≤ 2 * ρ ^ 2)
    (hb : ∀ p : Vec d, OsBound P (fun ω => euclideanNorm (∫ z, heatKernel p ρ z • G ω z))
      s (C₀ * ρ⁻¹)) (x : Vec d) :
    AEOsBound P (fun ω => |(∫ z, heatKernel x ρ' z * F ω z) - ∫ z, heatKernel x ρ z * F ω z|)
      s (2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀) := by
  rcases hρρ'.lt_or_eq with h | h
  · exact aeOsBound_abs_heatFamily_step_of_lt hG hH hs hρ h hρ'2 hb x
  · subst h
    have h4 := aeOsBound_abs_heatFamily_step_of_lt hG hH hs hρ
      (by linarith : ρ < 4 / 3 * ρ) (by nlinarith) hb x
    refine h4.of_le_ae ?_ (Eventually.of_forall fun ω => ?_)
    · exact continuous_abs.measurable.comp_aemeasurable
        (aemeasurable_heatFamily_sub hG hH x x hρ hρ)
    · simp only [sub_self, abs_zero]
      exact abs_nonneg _

/-- **(4.148) for a family** (the proof of `aeOsBound_abs_heatAverage_sub_log`): if
`|∫ Φ_{p,ρ} G| ≤ O_s(C₀ ρ^{-1})` at every centre and radius `ρ ≥ 1`, then for `1 ≤ r ≤ R`,
`|(F ∗ Φ_R)(x) − (F ∗ Φ_r)(x)| ≤ O_s(N 2^{d/2} e² C₀)` with `N = logStepCount r R` steps. -/
theorem aeOsBound_abs_heatFamily_sub_log (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (hH : ∀ᵐ ω ∂P, HeatCalculusData (F ω) (G ω)) {s C₀ : ℝ} (hs : 1 ≤ s)
    (hb : ∀ (p : Vec d) (ρ : ℝ), 1 ≤ ρ → OsBound P
      (fun ω => euclideanNorm (∫ z, heatKernel p ρ z • G ω z)) s (C₀ * ρ⁻¹))
    {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) (x : Vec d) :
    AEOsBound P (fun ω => |(∫ z, heatKernel x R z * F ω z) - ∫ z, heatKernel x r z * F ω z|) s
      (logStepCount r R * (2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀)) := by
  have hr0 : 0 < r := by linarith
  have hN0 : logStepCount r R ≠ 0 := by unfold logStepCount; omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = logStepCount r R := ⟨_, rfl⟩
  rw [← hN] at hN0 ⊢
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hRr : 1 ≤ R / r := (one_le_div hr0).mpr hrR
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (R / r) ^ ((N : ℝ)⁻¹) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow hRr (by positivity)
  have hq2 : q ^ 2 ≤ 2 := by
    have hlog : 2 * Real.log (R / r) ≤ N * Real.log 2 := by
      rw [← div_le_iff₀ (Real.log_pos one_lt_two), hN]
      unfold logStepCount
      push_cast
      linarith [Nat.le_ceil (2 * Real.log (R / r) / Real.log 2)]
    have hq' : q ^ 2 = Real.exp (2 * Real.log (R / r) / N) := by
      rw [hq, Real.rpow_def_of_pos (show 0 < R / r by linarith), ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hq']
    calc Real.exp (2 * Real.log (R / r) / N) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr ((div_le_iff₀ hNpos).mpr (by linarith))
      _ = 2 := Real.exp_log two_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun k => r * q ^ k := ⟨_, rfl⟩
  have hρ1 : ∀ k, 1 ≤ ρ k := fun k => by
    rw [hρ]
    exact one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hq1)
  have hρ0 : ρ 0 = r := by rw [hρ]; simp
  have hρN : ρ N = R := by
    rw [hρ]
    show r * q ^ N = R
    rw [hq, Real.rpow_inv_natCast_pow (by positivity) hN0]
    field_simp
  have hstep : ∀ k, ρ k ≤ ρ (k + 1) ∧ ρ (k + 1) ^ 2 ≤ 2 * ρ k ^ 2 := fun k => by
    have h0 : 0 ≤ r * q ^ k := by positivity
    rw [hρ]
    show r * q ^ k ≤ r * q ^ (k + 1) ∧ (r * q ^ (k + 1)) ^ 2 ≤ 2 * (r * q ^ k) ^ 2
    rw [pow_succ, ← mul_assoc]
    refine ⟨le_mul_of_one_le_right h0 hq1, ?_⟩
    calc (r * q ^ k * q) ^ 2 = (r * q ^ k) ^ 2 * q ^ 2 := by ring
      _ ≤ (r * q ^ k) ^ 2 * 2 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
      _ = 2 * (r * q ^ k) ^ 2 := by ring
  set K := 2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀ with hK
  have hX : ∀ k ∈ Finset.range N, AEOsBound P
      (fun ω => |(∫ z, heatKernel x (ρ (k + 1)) z * F ω z) -
        ∫ z, heatKernel x (ρ k) z * F ω z|) s K := fun k _ =>
    aeOsBound_abs_heatFamily_step hG hH hs (by linarith [hρ1 k]) (hstep k).1 (hstep k).2
      (fun p => hb p (ρ k) (hρ1 k)) x
  have hsum := aeOsBound_finset_sum (Finset.range N) (Finset.nonempty_range_iff.mpr hN0) hs
    (X := fun k ω => |(∫ z, heatKernel x (ρ (k + 1)) z * F ω z) -
        ∫ z, heatKernel x (ρ k) z * F ω z|) (θ := fun _ => K) hX
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD : AEMeasurable (fun ω => |(∫ z, heatKernel x (ρ N) z * F ω z) -
      ∫ z, heatKernel x (ρ 0) z * F ω z|) P :=
    continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_heatFamily_sub hG hH x x (by linarith [hρ1 N]) (by linarith [hρ1 0]))
  have hle : ∀ᵐ ω ∂P, |(∫ z, heatKernel x (ρ N) z * F ω z) -
      ∫ z, heatKernel x (ρ 0) z * F ω z| ≤
      ∑ k ∈ Finset.range N, |(∫ z, heatKernel x (ρ (k + 1)) z * F ω z) -
        ∫ z, heatKernel x (ρ k) z * F ω z| := Eventually.of_forall fun ω => by
    rw [← Finset.sum_range_sub (fun k => ∫ z, heatKernel x (ρ k) z * F ω z)]
    exact Finset.abs_sum_le_sum_abs _ _
  have h := hsum.of_le_ae hD hle
  rwa [hρN, hρ0] at h

/-- `logStepCount ρ ρ' ≤ 6` for `ρ ≤ ρ' ≤ 4ρ`. -/
theorem logStepCount_le_six {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ') (h4 : ρ' ≤ 4 * ρ) :
    (logStepCount ρ ρ' : ℝ) ≤ 6 := by
  have h1 := logStepCount_le hρ hρρ'
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (ρ' / ρ) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos, show ((2 : ℝ) ^ (2 : ℝ)) = 4 by norm_num]
    exact Real.log_le_log (div_pos (hρ.trans_le hρρ') hρ) ((div_le_iff₀ hρ).mpr (by linarith))
  have h2 : 2 * Real.log (ρ' / ρ) / Real.log 2 ≤ 4 := by
    rw [div_le_iff₀ hl]
    linarith
  linarith

end Family

/-! ## Deterministic facts -/

/-- `∫ Φ_{x,r} f = c` for `f = c` almost everywhere. -/
theorem integral_heatKernel_mul_of_ae_eq_const {d : ℕ} {f : Vec d → ℝ} {c : ℝ}
    (hf : f =ᵐ[volume] fun _ => c) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    ∫ z, heatKernel x r z * f z = c := by
  have e1 : ∫ z, heatKernel x r z * f z = ∫ z, heatKernel x r z * c :=
    integral_congr_ae (hf.mono fun z hz => by simp only [hz])
  rw [e1, integral_mul_const, integral_heatKernel x hr, one_mul]

/-- `∫ Φ_{x,r} (c − f) = c − ∫ Φ_{x,r} f` for `f = c − g` almost everywhere. -/
theorem integral_heatKernel_mul_of_ae_eq_const_sub {d : ℕ} {f g : Vec d → ℝ} {c : ℝ}
    (hf : f =ᵐ[volume] fun z => c - g z) (x : Vec d) {r : ℝ} (hr : 0 < r)
    (hg : Integrable fun z => heatKernel x r z * g z) :
    ∫ z, heatKernel x r z * f z = c - ∫ z, heatKernel x r z * g z := by
  have e1 : ∫ z, heatKernel x r z * f z = ∫ z, heatKernel x r z * (c - g z) :=
    integral_congr_ae (hf.mono fun z hz => by simp only [hz])
  rw [e1]
  simp_rw [mul_sub]
  rw [integral_sub ((integrable_heatKernel x hr).mul_const c) hg, integral_mul_const,
    integral_heatKernel x hr, one_mul]

/-- The difference of two heat averages does not see an additive constant. -/
theorem heatAverage_sub_eq_of_ae_eq_add_const {d : ℕ} {f g : Vec d → ℝ} {c : ℝ}
    (hfg : f =ᵐ[volume] fun x => g x + c) {p q : Vec d} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hgr : Integrable (fun z => heatKernel p r z * g z))
    (hgR : Integrable (fun z => heatKernel q R z * g z)) :
    (∫ z, heatKernel p r z * f z) - ∫ z, heatKernel q R z * f z =
      (∫ z, heatKernel p r z * g z) - ∫ z, heatKernel q R z * g z := by
  have key : ∀ (p : Vec d) (r : ℝ), 0 < r → Integrable (fun z => heatKernel p r z * g z) →
      ∫ z, heatKernel p r z * f z = (∫ z, heatKernel p r z * g z) + c := by
    intro p r hr hg
    have e1 : ∫ z, heatKernel p r z * f z = ∫ z, heatKernel p r z * (g z + c) :=
      integral_congr_ae (hfg.mono fun z hz => by simp only [hz])
    rw [e1]
    simp_rw [mul_add]
    rw [integral_add hg ((integrable_heatKernel p hr).mul_const c), integral_mul_const,
      integral_heatKernel p hr, one_mul]
  rw [key p r hr hgr, key q R hR hgR]
  ring

/-- The Frobenius norm of a `2 × 2` matrix with zero diagonal and `D₂₁ = −D₁₂` is `√2 |D₁₂|`. -/
theorem frobeniusNorm_eq_sqrt_two_mul_abs {D : Mat 2} (h00 : D 0 0 = 0) (h11 : D 1 1 = 0)
    (h10 : D 1 0 = -D 0 1) : frobeniusNorm D = Real.sqrt 2 * |D 0 1| := by
  unfold frobeniusNorm frobeniusSq
  simp only [Fin.sum_univ_two, h00, h11, h10]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- The integer part of a point of `ℝ²`, at distance at most `2` from it. -/
def planarFloorIndex (x : Vec 2) : LatticeIndex 2 := fun i => ⌊x i⌋

theorem euclideanNorm_sub_planarFloorIndex_le (x : Vec 2) :
    euclideanNorm (x - latticeShift (planarFloorIndex x)) ≤ 2 := by
  have h : euclideanNorm (x - latticeShift (planarFloorIndex x)) ≤ Real.sqrt 2 := by
    unfold euclideanNorm euclideanSq dot
    apply Real.sqrt_le_sqrt
    calc ∑ i, (x - latticeShift (planarFloorIndex x)) i * (x - latticeShift (planarFloorIndex x)) i
        ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          simp only [Pi.sub_apply, latticeShift, planarFloorIndex]
          have h0 := Int.floor_le (x i)
          have h1 := Int.lt_floor_add_one (x i)
          nlinarith
      _ = 2 := by simp
  refine h.trans ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans (le_of_eq ?_))
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ## The flux corrector in `d = 2` -/

section Flux

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2} {φ : Corrector P e}

/-- **(6.5) for the heat averages** (`d = 2`): almost surely, the difference matrix
`D_{jk} = (S_{jk} ∗ Φ_r)(x) − (S_{jk} ∗ Φ_R)(y)` has `D₁₁ = D₂₂ = 0` and `D₂₁ = −D₁₂`. -/
theorem FluxCorrector.ae_heatAverage_entries (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (S : FluxCorrector φ) (x y : Vec 2) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) :
    ∀ᵐ a ∂P, ∀ D : Mat 2, D = (Matrix.of fun j k => (∫ z, heatKernel x r z * S.potential a z j k) -
        ∫ z, heatKernel y R z * S.potential a z j k) →
      D 0 0 = 0 ∧ D 1 1 = 0 ∧ D 1 0 = -D 0 1 := by
  filter_upwards [S.ae_add_transpose_eq_const, S.ae_heatCalculusData le_rfl hΛ hP he]
    with a hc hH D hD
  subst hD
  simp only [Matrix.of_apply]
  have hdiag : ∀ j : Fin 2, (∫ z, heatKernel x r z * S.potential a z j j) -
      ∫ z, heatKernel y R z * S.potential a z j j = 0 := fun j => by
    obtain ⟨c, hc⟩ := hc j j
    have h2 : (fun z => S.potential a z j j) =ᵐ[volume] fun _ => c / 2 :=
      hc.mono fun z hz => by show S.potential a z j j = c / 2; linarith
    rw [integral_heatKernel_mul_of_ae_eq_const h2 x hr,
      integral_heatKernel_mul_of_ae_eq_const h2 y hR, sub_self]
  obtain ⟨c, hc10⟩ := hc 1 0
  have h10 : (fun z => S.potential a z 1 0) =ᵐ[volume] fun z => c - S.potential a z 0 1 :=
    hc10.mono fun z hz => by show S.potential a z 1 0 = c - S.potential a z 0 1; linarith
  refine ⟨hdiag 0, hdiag 1, ?_⟩
  rw [integral_heatKernel_mul_of_ae_eq_const_sub h10 x hr ((hH 0 1).integrable_heatKernel_mul x hr),
    integral_heatKernel_mul_of_ae_eq_const_sub h10 y hR ((hH 0 1).integrable_heatKernel_mul y hR)]
  ring

/-- **`Λ = 1`**: `∇S_e = 0`, so every entry of `S_e` is almost everywhere constant and the
heat averages of `S_{e,12}` do not depend on the centre and the radius. -/
theorem FluxCorrector.ae_heatAverage_sub_eq_zero_of_unit {P : Measure (CoefficientField 2 1)}
    [IsProbabilityMeasure P] {φ : Corrector P e} (S : FluxCorrector φ) (x y : Vec 2) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    ∀ᵐ a ∂P, (∫ z, heatKernel x r z * S.potential a z 0 1) -
        ∫ z, heatKernel y R z * S.potential a z 0 1 = 0 := by
  filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity le_rfl, S.weak_gradient] with a h0 hw
  have hloc : LocallyIntegrable (fun z => S.potential a z 0 1) volume :=
    locallyIntegrableOn_univ.mp (hw 0 1 0).1
  obtain ⟨c, hc⟩ := ae_eq_const_of_zero_weak_gradient hloc (fun l ψ hψ => by
    have h := (hw 0 1 l).2.2 ψ hψ
    have hzero : ∫ z, S.grad a 0 1 z l * ψ z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with z hz
      simp only [hz 0 1, Pi.zero_apply, zero_mul]
    simpa only [Measure.restrict_univ, hzero, neg_zero] using h)
  rw [integral_heatKernel_mul_of_ae_eq_const hc x hr,
    integral_heatKernel_mul_of_ae_eq_const hc y hR, sub_self]

/-- **The lattice shift** (stationarity of `S_e` up to an additive constant,
`FluxCorrector.ae_potential_add_latticeShift`): almost surely, the difference of the heat averages
of `S_{e,12}` at the centre `k ∈ ℤ²` is the difference at the centre `0` for the field `T_k a`. -/
theorem FluxCorrector.ae_heatAverage_sub_latticeShift (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (S : FluxCorrector φ) (k : LatticeIndex 2) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    ∀ᵐ a ∂P, (∫ w, heatKernel (latticeShift k) r w * S.potential a w 0 1) -
        ∫ w, heatKernel (latticeShift k) R w * S.potential a w 0 1 =
      (∫ w, heatKernel 0 r w * S.potential (translate (latticeShift k) a) w 0 1) -
        ∫ w, heatKernel 0 R w * S.potential (translate (latticeShift k) a) w 0 1 := by
  set v := latticeShift k with hv
  have hT : MeasurePreserving (translate v) P P := ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  filter_upwards [S.ae_potential_add_latticeShift (by norm_num) hP,
    hT.quasiMeasurePreserving.ae (S.ae_heatCalculusData le_rfl hΛ hP he)] with a hst hH
  have hshift : ∀ ρ : ℝ, 0 < ρ →
      ∫ w, heatKernel v ρ w * S.potential a w 0 1 =
        (∫ w, heatKernel 0 ρ w * S.potential (translate v a) w 0 1) +
          S.latticePotentialOffset k 0 1 a := by
    intro ρ hρ
    have hk : ∀ w, heatKernel v ρ (w + v) = heatKernel 0 ρ w := fun w => by
      simp only [heatKernel, add_sub_cancel_right, sub_zero]
    calc ∫ w, heatKernel v ρ w * S.potential a w 0 1
        = ∫ w, heatKernel v ρ (w + v) * S.potential a (w + v) 0 1 :=
          (integral_add_right_eq_self (fun w => heatKernel v ρ w * S.potential a w 0 1) v).symm
      _ = ∫ w, heatKernel 0 ρ w * (S.potential (translate v a) w 0 1 +
            S.latticePotentialOffset k 0 1 a) := by
          refine integral_congr_ae ?_
          filter_upwards [hst k 0 1] with w hw
          rw [hk, hw]
      _ = _ := by
          simp_rw [mul_add]
          rw [integral_add ((hH 0 1).integrable_heatKernel_mul 0 hρ)
            ((integrable_heatKernel 0 hρ).mul_const _), integral_mul_const,
            integral_heatKernel 0 hρ, one_mul]
  rw [hshift r hr, hshift R hR]
  ring

end Flux

/-! ## The reduction -/

/-- **(4.147) for the entry `S_{e,12}` at the centre `0`** (`d = 2`, `Λ > 1`): the form of
(4.147) (Proposition 4.27) for `S_e`. For `s ∈ (0, 2)` there is `C` such that for `2 ≤ r`,
`2r ≤ R`, `|(S_{e,12} ∗ Φ_r)(0) − (S_{e,12} ∗ Φ_R)(0)| ≤ O_s(C log^{1/2}(R/r))`. -/
def fluxCorrectorEntryDyadic_statement (Λ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s < 2 → ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ),
    LawHypotheses P → ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
      (S : FluxCorrector φ) (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
      AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * S.potential a z 0 1) -
          ∫ z, heatKernel 0 R z * S.potential a z 0 1|) s (C * Real.sqrt (Real.log (R / r)))

/-- `|p − q| ≤ |p − p'| + |p' − q'| + |q' − q|`. -/
private theorem abs_sub_le_path (p q p' q' : ℝ) : |p - q| ≤ |p - p'| + |p' - q'| + |q' - q| := by
  have t1 := abs_sub_le p p' q
  have t2 := abs_sub_le p' q' q
  linarith

/-- `|a − b| ≤ |c − a| + |c − d| + |d − b|`. -/
private theorem abs_sub_le_three' (a b c d : ℝ) : |a - b| ≤ |c - a| + |c - d| + |d - b| := by
  have t1 := abs_sub_le a c b
  have t2 := abs_sub_le c d b
  rw [abs_sub_comm a c] at t1
  linarith

/-- **The comparison of scales at one centre** (`Λ > 1`), from (4.147) at the centre `0`: for
`1 ≤ ρ ≤ ρ'`, `|(S_{e,12} ∗ Φ_{ρ'})(x) − (S_{e,12} ∗ Φ_ρ)(x)| ≤ O_s(C (1 + log^{1/2}(ρ'/ρ)))`
at every centre `x`: stationarity from `0` to `⌊x⌋`, (4.133) and (6.9) from `⌊x⌋` to `x`, and at
most six steps of (4.148) for the ratios `ρ'/ρ < 4` and the radii `ρ < 2`. -/
theorem fluxCorrector_entry_scale_comparison {Λ : ℝ} (hΛ : 1 < Λ)
    (h : fluxCorrectorEntryDyadic_statement Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (x : Vec 2) (ρ ρ' : ℝ), 1 ≤ ρ → ρ ≤ ρ' →
        AEOsBound P (fun a => |(∫ z, heatKernel x ρ' z * S.potential a z 0 1) -
            ∫ z, heatKernel x ρ z * S.potential a z 0 1|) s
          (C * (1 + Real.sqrt (Real.log (ρ' / ρ)))) := by
  obtain ⟨C4, hC4, h4⟩ := h s (by linarith) hs2
  obtain ⟨Cg, _, hCg, -, hin⟩ := exists_planar_fluxCorrector_inputs hΛ.le hs1 hs2
  set K := 2 ^ (((2 : ℕ) : ℝ) / 2) * Real.exp 2 * Cg with hK
  have hK0 : 0 < K := by positivity
  refine ⟨12 * K + 4 * Cg + C4, by linarith, fun P hP e he φ S x ρ ρ' hρ hρρ' => ?_⟩
  have := hP.1
  have hH : ∀ᵐ a ∂P, HeatCalculusData (fun z => S.potential a z 0 1) (S.grad a 0 1) :=
    (S.ae_heatCalculusData le_rfl hΛ.le hP he).mono fun a ha => ha 0 1
  have hb : ∀ (p : Vec 2) (τ : ℝ), 1 ≤ τ → OsBound P
      (fun a => euclideanNorm (∫ z, heatKernel p τ z • S.grad a 0 1 z)) s (Cg * τ⁻¹) :=
    (hin P hP e he φ S 0 1).1
  have hG : Measurable fun p : CoefficientField 2 Λ × Vec 2 => S.grad p.1 0 1 p.2 :=
    S.measurable_grad 0 1
  -- (4.148) with at most six steps
  have hsix : ∀ (p : Vec 2) (t t' : ℝ), 1 ≤ t → t ≤ t' → t' ≤ 4 * t →
      AEOsBound P (fun a => |(∫ z, heatKernel p t' z * S.potential a z 0 1) -
          ∫ z, heatKernel p t z * S.potential a z 0 1|) s (6 * K) := by
    intro p t t' ht htt' ht4
    have hl := aeOsBound_abs_heatFamily_sub_log (F := fun a z => S.potential a z 0 1) (G := fun a => S.grad a 0 1) hG hH hs1
      hb ht htt' p
    exact hl.mono_scale (mul_le_mul_of_nonneg_right
      (logStepCount_le_six (by linarith) htt' ht4) hK0.le)
  -- (4.147) at every centre, for `2 ≤ t`, `2t ≤ t'`
  have hdy : ∀ (t t' : ℝ), 2 ≤ t → 2 * t ≤ t' →
      AEOsBound P (fun a => |(∫ z, heatKernel x t' z * S.potential a z 0 1) -
          ∫ z, heatKernel x t z * S.potential a z 0 1|) s
        (C4 * Real.sqrt (Real.log (t' / t)) + 4 * Cg) := by
    intro t t' ht htt'
    have ht0 : 0 < t := by linarith
    have ht'0 : 0 < t' := by linarith
    set k := planarFloorIndex x
    set v := latticeShift k
    have hTm : MeasurePreserving (translate v) P P :=
      ⟨measurable_translateCoefficient _, hP.2.1 k⟩
    have Bk : AEOsBound P (fun a => |(∫ z, heatKernel v t z * S.potential a z 0 1) -
        ∫ z, heatKernel v t' z * S.potential a z 0 1|) s (C4 * Real.sqrt (Real.log (t' / t))) := by
      obtain ⟨Y, hY, hYos⟩ := (h4 P hP e he φ S t t' ht htt').exists_osBound
      refine (hYos.comp_measurePreserving hTm).aeOsBound_of_ae_eq ?_
      filter_upwards [S.ae_heatAverage_sub_latticeShift hΛ.le hP he k ht0 ht'0,
        hTm.quasiMeasurePreserving.ae hY] with a h1 h2
      rw [h1]
      exact h2
    have hxv : euclideanNorm (x - v) ≤ 2 := euclideanNorm_sub_planarFloorIndex_le x
    have Bseg : ∀ τ : ℝ, 2 ≤ τ → OsBound P (fun a => 2 * ∫ u in (0 : ℝ)..1,
        euclideanNorm (∫ z, heatKernel (u • x + (1 - u) • v) τ z • S.grad a 0 1 z)) s (2 * Cg) := by
      intro τ hτ
      have h := (osBound_segmentIntegral_family (G := fun a => S.grad a 0 1) hG hs1 (fun p => hb p τ (by linarith)) v
        x).const_mul two_pos
      refine h.mono_scale (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      have : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith
    have hsum := ((Bseg t ht).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).add
      (Bk.add ((Bseg t' (by linarith)).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl))
        hs1) hs1
    have hD := continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_heatFamily_sub (F := fun a z => S.potential a z 0 1) (G := fun a => S.grad a 0 1) hG hH x x ht'0 ht0)
    refine (hsum.of_le_ae hD ?_).mono_scale (le_of_eq (by ring))
    filter_upwards [hH] with a ha
    have hseg : ∀ τ : ℝ, 0 < τ → |(∫ z, heatKernel x τ z * S.potential a z 0 1) -
        ∫ z, heatKernel v τ z * S.potential a z 0 1| ≤ 2 * ∫ u in (0 : ℝ)..1,
          euclideanNorm (∫ z, heatKernel (u • x + (1 - u) • v) τ z • S.grad a 0 1 z) := by
      intro τ hτ
      refine (ha.abs_heatAverage_sub_le hτ v x).trans
        (mul_le_mul_of_nonneg_right hxv ?_)
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg _
    have h1 := hseg t ht0
    have h2 := hseg t' ht'0
    have h3 := abs_sub_le_path (∫ z, heatKernel x t' z * S.potential a z 0 1)
      (∫ z, heatKernel x t z * S.potential a z 0 1) (∫ z, heatKernel v t' z * S.potential a z 0 1)
      (∫ z, heatKernel v t z * S.potential a z 0 1)
    have c1 := abs_sub_comm (∫ z, heatKernel v t' z * S.potential a z 0 1)
      (∫ z, heatKernel v t z * S.potential a z 0 1)
    have c2 := abs_sub_comm (∫ z, heatKernel v t z * S.potential a z 0 1)
      (∫ z, heatKernel x t z * S.potential a z 0 1)
    simp only [Function.comp_apply]
    linarith
  have hL : 0 ≤ Real.sqrt (Real.log (ρ' / ρ)) := Real.sqrt_nonneg _
  have hfin : ∀ c : ℝ, c ≤ 12 * K + 4 * Cg + C4 * Real.sqrt (Real.log (ρ' / ρ)) →
      c ≤ (12 * K + 4 * Cg + C4) * (1 + Real.sqrt (Real.log (ρ' / ρ))) := fun c hc => by
    have : 0 ≤ (12 * K + 4 * Cg) * Real.sqrt (Real.log (ρ' / ρ)) := by positivity
    nlinarith
  rcases le_or_gt ρ' (4 * ρ) with h4ρ | h4ρ
  · exact (hsix x ρ ρ' hρ hρρ' h4ρ).mono_scale (hfin _ (by nlinarith [mul_nonneg hC4.le hL]))
  rcases le_or_gt 2 ρ with h2ρ | h2ρ
  · have hd := hdy ρ ρ' h2ρ (by linarith)
    exact hd.mono_scale (hfin _ (by linarith))
  · -- `ρ < 2`: from `ρ` to `2` by (4.148), from `2` to `ρ'` by (4.147)
    have hA := hsix x ρ 2 hρ h2ρ.le (by linarith)
    have hB := hdy 2 ρ' le_rfl (by linarith)
    have hsum := hA.add hB hs1
    have hD := continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_heatFamily_sub (F := fun a z => S.potential a z 0 1) (G := fun a => S.grad a 0 1) hG hH x x
        (by linarith : (0 : ℝ) < ρ') (by linarith : (0 : ℝ) < ρ))
    refine (hsum.of_le_ae hD (Eventually.of_forall fun a => ?_)).mono_scale (hfin _ ?_)
    · have := abs_sub_le (∫ z, heatKernel x ρ' z * S.potential a z 0 1)
        (∫ z, heatKernel x 2 z * S.potential a z 0 1)
        (∫ z, heatKernel x ρ z * S.potential a z 0 1)
      simp only [Function.comp_apply]
      linarith
    · have hlog : Real.sqrt (Real.log (ρ' / 2)) ≤ Real.sqrt (Real.log (ρ' / ρ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log (div_pos (by linarith) two_pos)
          (div_le_div_of_nonneg_left (by linarith) (by linarith) h2ρ.le))
      nlinarith [mul_le_mul_of_nonneg_left hlog hC4.le]

/-- **(6.16) of Proposition 6.2** (`d = 2`), from (4.147) for the entry `S_{e,12}` at the centre
`0` (`fluxCorrectorEntryDyadic_statement`, every `Λ > 1`): the reduction of Sect. 4.7 by (4.146)
and (4.148), mirrored for `S_e` with (6.9). For `s ∈ (0, 2)`, `|e| = 1`, `1 ≤ r < R/√2` and
`x, y ∈ ℝ²`, `|(S_e ∗ Φ_r)(x) − (S_e ∗ Φ_R)(y)| ≤ O_s(C log^{1/2}(2 + (R + |x − y|)/r))`, the
body of `proposition_6_2_oscillation_sqrtLog_statement`. For `Λ = 1`, `∇S_e = 0`. -/
theorem proposition_6_2_oscillation_sqrtLog_of_entryDyadic
    (h : ∀ Λ : ℝ, 1 < Λ → fluxCorrectorEntryDyadic_statement Λ) :
    ∀ (Λ s : ℝ), 1 ≤ Λ → 0 < s → s < 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ r R : ℝ, 1 ≤ r → r < R / Real.sqrt 2 → ∀ x y : Vec 2,
        (∀ᵐ a ∂P, ∀ j k : Fin 2,
          Integrable (fun z => heatKernel x r z * S.potential a z j k) volume ∧
            Integrable (fun z => heatKernel y R z * S.potential a z j k) volume) ∧
        AEOsBound P (fun a => frobeniusNorm (Matrix.of fun j k =>
            (∫ z, heatKernel x r z * S.potential a z j k) -
              ∫ z, heatKernel y R z * S.potential a z j k))
          s (C * Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r))) := by
  intro Λ s hΛ hs0 hs2
  set s₁ := max s 1
  have hs₁1 : 1 ≤ s₁ := le_max_right _ _
  have hs₁2 : s₁ < 2 := max_lt hs2 (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsl : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hl
  have hsl1 : Real.sqrt (Real.log 2) ≤ 1 := by
    have h1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  -- the comparison constant, `0` for `Λ = 1`
  obtain ⟨K₁, hK₁, hcmp⟩ : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ P : Measure (CoefficientField 2 Λ),
      LawHypotheses P → ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (S : FluxCorrector φ) (x : Vec 2) (ρ ρ' : ℝ), 1 ≤ ρ → ρ ≤ ρ' →
        AEOsBound P (fun a => |(∫ z, heatKernel x ρ' z * S.potential a z 0 1) -
            ∫ z, heatKernel x ρ z * S.potential a z 0 1|) s₁
          (K₁ * (1 + Real.sqrt (Real.log (ρ' / ρ)))) := by
    rcases hΛ.eq_or_lt with rfl | hΛ1
    · refine ⟨1, one_pos, fun P hP e he φ S x ρ ρ' hρ hρρ' => ?_⟩
      have := hP.1
      have hs₁ne : s₁ ≠ 0 := (zero_lt_one.trans_le hs₁1).ne'
      have hz : AEOsBound P (fun _ => (0 : ℝ)) s₁ (1 * (1 + Real.sqrt (Real.log (ρ' / ρ)))) :=
        ⟨aemeasurable_const, by linarith, by positivity, by
          simp only [max_self, mul_zero, Real.zero_rpow hs₁ne, Real.exp_zero,
            ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
          norm_num⟩
      refine hz.of_le_ae ?_ ?_
      · exact continuous_abs.measurable.comp_aemeasurable
          (aemeasurable_heatFamily_sub (F := fun a z => S.potential a z 0 1) (G := fun a => S.grad a 0 1)
            (S.measurable_grad 0 1)
            ((S.ae_heatCalculusData le_rfl le_rfl hP he).mono fun a ha => ha 0 1) x x
            (by linarith) (by linarith))
      · filter_upwards [S.ae_heatAverage_sub_eq_zero_of_unit x x (by linarith : (0 : ℝ) < ρ')
          (by linarith : (0 : ℝ) < ρ)] with a ha
        rw [ha, abs_zero]
    · exact fluxCorrector_entry_scale_comparison hΛ1 (h Λ hΛ1) hs₁1 hs₁2
  obtain ⟨Cg, _, hCg, -, hin⟩ := exists_planar_fluxCorrector_inputs hΛ hs₁1 hs₁2
  set C₁ := (4 * K₁ + Cg) / Real.sqrt (Real.log 2) with hC₁
  have hC₁0 : 0 < C₁ := div_pos (by linarith) hsl
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨Real.sqrt 2 * ((2 * Real.exp 1 - 1) ^ s⁻¹ * C₁),
    mul_pos (Real.sqrt_pos.mpr two_pos) (mul_pos (Real.rpow_pos_of_pos he1 _) hC₁0),
    fun P hP e he φ S r R hr hrR x y => ?_⟩
  have := hP.1
  have hsq2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by
    have hRs : 0 < R / Real.sqrt 2 := by linarith
    rwa [div_pos_iff_of_pos_right (Real.sqrt_pos.mpr two_pos)] at hRs
  have hrR' : r ≤ R := by
    have h1 : R / Real.sqrt 2 ≤ R := div_le_self hR0.le hsq2
    linarith
  have hHall := S.ae_heatCalculusData le_rfl hΛ hP he
  refine ⟨?_, ?_⟩
  · filter_upwards [hHall] with a ha j k
    exact ⟨(ha j k).integrable_heatKernel_mul x hr0, (ha j k).integrable_heatKernel_mul y hR0⟩
  have hH : ∀ᵐ a ∂P, HeatCalculusData (fun z => S.potential a z 0 1) (S.grad a 0 1) :=
    hHall.mono fun a ha => ha 0 1
  have hG := S.measurable_grad 0 1
  set R' := R + euclideanNorm (x - y)
  have hxy0 := euclideanNorm_nonneg' (x - y)
  have hRR' : R ≤ R' := by linarith
  have hR'0 : 0 < R' := by linarith
  have B1 := hcmp P hP e he φ S x r R' hr (hrR'.trans hRR')
  have B3 := hcmp P hP e he φ S y R R' (by linarith) hRR'
  have B2 : AEOsBound P (fun a => R' * ∫ u in (0 : ℝ)..1, euclideanNorm
      (∫ z, heatKernel (u • y + (1 - u) • x) R' z • S.grad a 0 1 z)) s₁ Cg := by
    have h2 := (osBound_segmentIntegral_family (G := fun a => S.grad a 0 1) hG hs₁1
      (fun p => (hin P hP e he φ S 0 1).1 p R' (by linarith)) x y).const_mul hR'0
    rw [show R' * (Cg * R'⁻¹) = Cg by field_simp [hR'0.ne']] at h2
    exact ⟨h2.1.aemeasurable, h2.2⟩
  have hsum := (B1.add B2 hs₁1).add B3 hs₁1
  have hD := continuous_abs.measurable.comp_aemeasurable
    (aemeasurable_heatFamily_sub (F := fun a z => S.potential a z 0 1) (G := fun a => S.grad a 0 1) hG hH x y hr0 hR0)
  have hle : ∀ᵐ a ∂P, |(∫ z, heatKernel x r z * S.potential a z 0 1) -
      ∫ z, heatKernel y R z * S.potential a z 0 1| ≤
      |(∫ z, heatKernel x R' z * S.potential a z 0 1) -
          ∫ z, heatKernel x r z * S.potential a z 0 1| +
        R' * (∫ u in (0 : ℝ)..1, euclideanNorm
          (∫ z, heatKernel (u • y + (1 - u) • x) R' z • S.grad a 0 1 z)) +
        |(∫ z, heatKernel y R' z * S.potential a z 0 1) -
          ∫ z, heatKernel y R z * S.potential a z 0 1| := by
    filter_upwards [hH] with a ha
    have h2 := ha.abs_heatAverage_sub_le hR'0 x y
    have hyx : euclideanNorm (y - x) ≤ R' := by
      rw [← neg_sub, BaseExponent.euclideanNorm_neg]
      linarith
    have h2' := h2.trans (mul_le_mul_of_nonneg_right hyx
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg _))
    rw [abs_sub_comm] at h2'
    have h3 := abs_sub_le_three' (∫ z, heatKernel x r z * S.potential a z 0 1)
      (∫ z, heatKernel y R z * S.potential a z 0 1) (∫ z, heatKernel x R' z * S.potential a z 0 1)
      (∫ z, heatKernel y R' z * S.potential a z 0 1)
    linarith
  -- the scale
  set L := Real.log (2 + R' / r)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [div_pos hR'0 hr0])
  have hLa : Real.log (R' / r) ≤ L := Real.log_le_log (div_pos hR'0 hr0) (by linarith)
  have hLb : Real.log (R' / R) ≤ Real.log (R' / r) :=
    Real.log_le_log (div_pos hR'0 hR0) (div_le_div_of_nonneg_left hR'0.le hr0 hrR')
  have hsL : Real.sqrt (Real.log 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt hL2
  have hsa : Real.sqrt (Real.log (R' / r)) ≤ Real.sqrt L := Real.sqrt_le_sqrt hLa
  have hsb : Real.sqrt (Real.log (R' / R)) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (hLb.trans hLa)
  have hθ : K₁ * (1 + Real.sqrt (Real.log (R' / r))) + Cg +
      K₁ * (1 + Real.sqrt (Real.log (R' / R))) ≤ C₁ * Real.sqrt L := by
    have hq : 1 ≤ Real.sqrt L / Real.sqrt (Real.log 2) := (one_le_div hsl).mpr hsL
    have hq' : Real.sqrt L ≤ Real.sqrt L / Real.sqrt (Real.log 2) :=
      le_div_self (Real.sqrt_nonneg _) hsl hsl1
    have e1 : C₁ * Real.sqrt L = (4 * K₁ + Cg) * (Real.sqrt L / Real.sqrt (Real.log 2)) := by
      rw [hC₁]
      ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left hsa hK₁.le, mul_le_mul_of_nonneg_left hsb hK₁.le,
      mul_le_mul_of_nonneg_left hq' hK₁.le, mul_le_mul_of_nonneg_left hq hK₁.le,
      mul_le_mul_of_nonneg_left hq hCg.le]
  have hent := ((hsum.of_le_ae hD hle).mono_scale hθ).mono_exponent hs0 (le_max_left s 1)
  have hfro := hent.const_mul (Real.sqrt_pos.mpr two_pos)
  have hFm : AEMeasurable (fun a => frobeniusNorm (Matrix.of fun j k =>
      (∫ z, heatKernel x r z * S.potential a z j k) -
        ∫ z, heatKernel y R z * S.potential a z j k)) P := by
    refine (hfro.1).congr ?_
    filter_upwards [S.ae_heatAverage_entries hΛ hP he x y hr0 hR0] with a ha
    obtain ⟨h00, h11, h10⟩ := ha _ rfl
    rw [frobeniusNorm_eq_sqrt_two_mul_abs h00 h11 h10]
    simp only [Matrix.of_apply, Function.comp_apply]
  refine (hfro.of_le_ae hFm ?_).mono_scale (le_of_eq (by ring))
  filter_upwards [S.ae_heatAverage_entries hΛ hP he x y hr0 hR0] with a ha
  obtain ⟨h00, h11, h10⟩ := ha _ rfl
  rw [frobeniusNorm_eq_sqrt_two_mul_abs h00 h11 h10]
  simp only [Matrix.of_apply, Function.comp_apply, le_refl]

end QSH

end
