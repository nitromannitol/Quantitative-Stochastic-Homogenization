import QuantitativeStochasticHomogenization.Ch08.Sec02.EnergyEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollificationLimit

/-!
# The sign of the flux pairing for `H¹_par,⊔`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the energy argument in the proof of Lemma 8.5. Let `I = (t₀, t₁)`,
`z ∈ H¹_par,⊔(I × U)` (`IsParabolicDirichletZero`) and `∂ₜz = ∇·G` weakly with
`G ∈ L²(U × I; ℝ^d)`. The printed inequality
`∫ ∇z · a∇z ≤ C ∫ z (∂ₜ - ∇·a∇) z` (AKM 19328-19331) uses `∫_I ⟨∂ₜz, z⟩ = ½ ‖z(t₁)‖² ≥ 0`
without proof (filled gap). Its weak form `∫_{U × I} G · ∇z ≤ 0` is proved here by Steklov
averages in time.

* `fluxPairing_shift_nonpos` (the shift inequality): with `G̃`, `∇̃z` the extensions by zero
  outside `U × I`, `∫_0^s ∫ G̃(x, t - r) · ∇̃z(x, t) dx dt dr ≤ 0` for every `s > 0`. At each
  time it is the slice identity from the initial time at `t` and at `t - r`, tested against
  `z(t) ∈ H¹₀(U)` (`integral_slice_mul_eq_neg_integral_flux_of_H01`), with
  `(a - b) a ≥ (a² - b²) / 2`; the integral over `t ∈ I` of `‖z̃(t - s)‖² - ‖z(t)‖²` is
  nonpositive.
* `fluxPairing_sum_nonpos_of_shift` (the limit `s → 0`): the averages over `[0, s)` are compared
  in `L¹` with continuous trapezoidal kernels, for which `∫ (κ ∗ₜ G̃) · W → ∫ G̃ · W`
  (`tendsto_lintegral_timeMollify_sub`) when `W` is supported in a box; the boxes exhaust
  `ℝ^d × ℝ`.
* `parabolicDirichletZero_flux_pairing_nonpos`: `parabolicDirichletZero_flux_pairing_nonpos_statement`.
* `integral_euclideanSq_grad_le_of_flux_pairing_nonpos`: the first lines of the printed proof of
  Lemma 8.5, `∫_{U × I} |∇z|² ≤ -∫_{U × I} F · ∇z` when `|∇z|² ≤ (G - F) · ∇z`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Time shifts and the shifted pairing -/

private theorem fluxPairing_measurePreserving_shift (r : ℝ) :
    MeasurePreserving (Prod.map (id : Vec d → Vec d) (fun t : ℝ => t - r))
      (volume : Measure (Vec d × ℝ)) (volume : Measure (Vec d × ℝ)) :=
  (MeasurePreserving.id (volume : Measure (Vec d))).prod
    (measurePreserving_sub_right (volume : Measure ℝ) r)

private theorem fluxPairing_measurableEmbedding_shift (r : ℝ) :
    MeasurableEmbedding (Prod.map (id : Vec d → Vec d) (fun t : ℝ => t - r)) :=
  ((MeasurableEquiv.refl (Vec d)).prodCongr (MeasurableEquiv.subRight r)).measurableEmbedding

private theorem fluxPairing_quasiMeasurePreserving_timeShift :
    Measure.QuasiMeasurePreserving (fun p : (Vec d × ℝ) × ℝ => (p.1.1, p.1.2 - p.2))
      (volume : Measure ((Vec d × ℝ) × ℝ)) (volume : Measure (Vec d × ℝ)) := by
  have hA := measurePreserving_prodAssoc (volume : Measure (Vec d)) (volume : Measure ℝ)
    (volume : Measure ℝ)
  have hB := (MeasurePreserving.id (volume : Measure (Vec d))).prod
    (measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ))
  have hC := MeasurePreserving.symm _ hA
  have h1 := hC.comp (hB.comp hA)
  exact (Measure.quasiMeasurePreserving_fst).comp h1.quasiMeasurePreserving

private theorem fluxPairing_memLp_shift {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume) (r : ℝ) :
    MemLp (fun w : Vec d × ℝ => f (w.1, w.2 - r)) 2 volume :=
  hf.comp_measurePreserving (fluxPairing_measurePreserving_shift r)

private theorem fluxPairing_integral_sq_shift (f : Vec d × ℝ → ℝ) (r : ℝ) :
    ∫ w : Vec d × ℝ, f (w.1, w.2 - r) ^ 2 = ∫ w, f w ^ 2 :=
  (fluxPairing_measurePreserving_shift r).integral_comp
    (fluxPairing_measurableEmbedding_shift r) (fun w => f w ^ 2)

private theorem fluxPairing_integral_abs_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := abs_integral_mul_le_sqrt_mul_sqrt hf.norm hg.norm
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact (le_abs_self _).trans h

/-- The pairing of `f` shifted by `r` in time with `W`: `∫ f(x, t - r) W(x, t) dx dt`. For
`f, W ∈ L²(ℝ^d × ℝ)` the integrand is integrable (`integrable_shiftPairing_integrand`). -/
def shiftPairing (f W : Vec d × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ w : Vec d × ℝ, f (w.1, w.2 - r) * W w

/-- The integrand of `shiftPairing f W r` is integrable for `f, W ∈ L²`. -/
theorem integrable_shiftPairing_integrand {f W : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hW : MemLp W 2 volume) (r : ℝ) :
    Integrable (fun w : Vec d × ℝ => f (w.1, w.2 - r) * W w) :=
  (fluxPairing_memLp_shift hf r).integrable_mul hW

/-- At `r = 0` the shifted pairing is the pairing. -/
theorem shiftPairing_zero (f W : Vec d × ℝ → ℝ) :
    shiftPairing f W 0 = ∫ w, f w * W w := by
  simp [shiftPairing]

/-- Cauchy–Schwarz for the shifted pairing, the shift preserving the measure. -/
theorem abs_shiftPairing_le {f W : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hW : MemLp W 2 volume) (r : ℝ) :
    |shiftPairing f W r| ≤ Real.sqrt (∫ w, f w ^ 2) * Real.sqrt (∫ w, W w ^ 2) := by
  have h := abs_integral_mul_le_sqrt_mul_sqrt (fluxPairing_memLp_shift hf r) hW
  beta_reduce at h
  rwa [fluxPairing_integral_sq_shift f r] at h

private theorem abs_shiftPairing_sub_le {f W V : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hW : MemLp W 2 volume) (hV : MemLp V 2 volume) (r : ℝ) :
    |shiftPairing f W r - shiftPairing f V r| ≤
      Real.sqrt (∫ w, f w ^ 2) * Real.sqrt (∫ w, (W w - V w) ^ 2) := by
  have e : shiftPairing f W r - shiftPairing f V r =
      shiftPairing f (fun w => W w - V w) r := by
    unfold shiftPairing
    rw [← integral_sub (f := fun w : Vec d × ℝ => f (w.1, w.2 - r) * W w)
      (g := fun w : Vec d × ℝ => f (w.1, w.2 - r) * V w)
      ((fluxPairing_memLp_shift hf r).integrable_mul hW)
      ((fluxPairing_memLp_shift hf r).integrable_mul hV)]
    congr 1; funext w; ring
  rw [e]
  exact abs_shiftPairing_le hf (hW.sub hV) r

private theorem aestronglyMeasurable_shiftPairing {f W : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hW : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (shiftPairing f W) volume := by
  have hm : AEStronglyMeasurable (fun p : (Vec d × ℝ) × ℝ => f (p.1.1, p.1.2 - p.2) * W p.1)
      ((volume : Measure (Vec d × ℝ)).prod (volume : Measure ℝ)) :=
    (hf.comp_quasiMeasurePreserving fluxPairing_quasiMeasurePreserving_timeShift).mul
      (hW.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  exact hm.prod_swap.integral_prod_right'

/-- A kernel times the shifted pairing is integrable: `|⟨f(· - r), W⟩| ≤ ‖f‖ ‖W‖`
(`abs_shiftPairing_le`). -/
theorem integrable_mul_shiftPairing {k : ℝ → ℝ} (hk : Integrable k) {f W : Vec d × ℝ → ℝ}
    (hf : MemLp f 2 volume) (hW : MemLp W 2 volume) :
    Integrable (fun r => k r * shiftPairing f W r) := by
  refine (hk.norm.mul_const (Real.sqrt (∫ w, f w ^ 2) * Real.sqrt (∫ w, W w ^ 2))).mono'
    (hk.aestronglyMeasurable.mul
      (aestronglyMeasurable_shiftPairing hf.aestronglyMeasurable hW.aestronglyMeasurable))
    (Eventually.of_forall fun r => ?_)
  rw [norm_mul, Real.norm_eq_abs (shiftPairing f W r)]
  exact mul_le_mul_of_nonneg_left (abs_shiftPairing_le hf hW r) (norm_nonneg _)

private theorem fluxPairing_aestronglyMeasurable_prod {k : ℝ → ℝ} (hk : AEStronglyMeasurable k volume)
    {f W : Vec d × ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hW : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (fun p : (Vec d × ℝ) × ℝ => k p.2 * f (p.1.1, p.1.2 - p.2) * W p.1)
      ((volume : Measure (Vec d × ℝ)).prod (volume : Measure ℝ)) :=
  ((hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
    (hf.comp_quasiMeasurePreserving fluxPairing_quasiMeasurePreserving_timeShift)).mul
    (hW.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

private theorem fluxPairing_integrable_prod {k : ℝ → ℝ} (hk : Integrable k) {f W : Vec d × ℝ → ℝ}
    (hf : MemLp f 2 volume) (hW : MemLp W 2 volume) :
    Integrable (fun p : (Vec d × ℝ) × ℝ => k p.2 * f (p.1.1, p.1.2 - p.2) * W p.1)
      ((volume : Measure (Vec d × ℝ)).prod (volume : Measure ℝ)) := by
  have hm := fluxPairing_aestronglyMeasurable_prod hk.aestronglyMeasurable
    hf.aestronglyMeasurable hW.aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨Eventually.of_forall fun r => ?_, ?_⟩
  · exact (((fluxPairing_memLp_shift hf r).integrable_mul hW).const_mul (k r)).congr
      (Eventually.of_forall fun w => by simp only [Pi.mul_apply]; ring)
  · refine (hk.norm.mul_const (Real.sqrt (∫ w, f w ^ 2) * Real.sqrt (∫ w, W w ^ 2))).mono'
      hm.norm.prod_swap.integral_prod_right' (Eventually.of_forall fun r => ?_)
    dsimp only
    have hnn : 0 ≤ ∫ w : Vec d × ℝ, ‖k r * f (w.1, w.2 - r) * W w‖ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have e : (fun w : Vec d × ℝ => ‖k r * f (w.1, w.2 - r) * W w‖) =
        fun w => ‖k r‖ * (|f (w.1, w.2 - r)| * |W w|) := by
      funext w; rw [norm_mul, norm_mul, Real.norm_eq_abs (f _), Real.norm_eq_abs (W _)]; ring
    rw [e, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h := fluxPairing_integral_abs_mul_le (fluxPairing_memLp_shift hf r) hW
    beta_reduce at h
    rwa [fluxPairing_integral_sq_shift f r] at h

/-- **Fubini for the time convolution**: `∫ (k ∗ₜ f) W = ∫ k(r) ⟨f(· - r), W⟩ dr` for `k ∈ L¹`,
`f, W ∈ L²`; both integrands are integrable (`fluxPairing_integrable_mollify_mul`,
`integrable_mul_shiftPairing`). -/
theorem fluxPairing_integral_mollify_mul {k : ℝ → ℝ} (hk : Integrable k)
    {f W : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume) (hW : MemLp W 2 volume) :
    ∫ w : Vec d × ℝ, (∫ r, k r * f (w.1, w.2 - r)) * W w = ∫ r, k r * shiftPairing f W r := by
  calc ∫ w : Vec d × ℝ, (∫ r, k r * f (w.1, w.2 - r)) * W w
      = ∫ w : Vec d × ℝ, ∫ r, k r * f (w.1, w.2 - r) * W w :=
        integral_congr_ae (Eventually.of_forall fun w => (integral_mul_const (W w) _).symm)
    _ = ∫ r, ∫ w : Vec d × ℝ, k r * f (w.1, w.2 - r) * W w :=
        integral_integral_swap (fluxPairing_integrable_prod hk hf hW)
    _ = ∫ r, k r * shiftPairing f W r := by
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        dsimp only
        rw [shiftPairing, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)

theorem fluxPairing_integrable_mollify_mul {k : ℝ → ℝ} (hk : Integrable k)
    {f W : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume) (hW : MemLp W 2 volume) :
    Integrable (fun w : Vec d × ℝ => (∫ r, k r * f (w.1, w.2 - r)) * W w) := by
  refine (fluxPairing_integrable_prod hk hf hW).integral_prod_left.congr
    (Eventually.of_forall fun w => ?_)
  dsimp only
  exact integral_mul_const (W w) _

/-! ### Trapezoidal kernels -/

/-- The trapezoid with values in `[0, 1]`, rising on `[0, η]`, equal to one on `[η, h]` and falling
on `[h, h + η]`. -/
private def fluxPairingTrapezoid (h η s : ℝ) : ℝ := max 0 (min 1 (min (s / η) ((h + η - s) / η)))

private theorem continuous_fluxPairingTrapezoid (h η : ℝ) : Continuous (fluxPairingTrapezoid h η) :=
  continuous_const.max (continuous_const.min ((continuous_id.div_const η).min
    ((continuous_const.sub continuous_id).div_const η)))

private theorem fluxPairingTrapezoid_nonneg (h η s : ℝ) : 0 ≤ fluxPairingTrapezoid h η s :=
  le_max_left _ _

private theorem fluxPairingTrapezoid_le_one (h η s : ℝ) : fluxPairingTrapezoid h η s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem fluxPairingTrapezoid_eq_zero {h η s : ℝ} (hη : 0 < η) (hs : s ∉ Icc 0 (h + η)) :
    fluxPairingTrapezoid h η s = 0 := by
  unfold fluxPairingTrapezoid
  refine max_eq_left ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (div_neg_of_neg_of_pos hs hη).le)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_neg_of_neg_of_pos (by linarith) hη).le)

private theorem fluxPairingTrapezoid_eq_one {h η s : ℝ} (hη : 0 < η) (hs : s ∈ Icc η h) :
    fluxPairingTrapezoid h η s = 1 := by
  unfold fluxPairingTrapezoid
  have h1 : 1 ≤ s / η := (one_le_div hη).2 hs.1
  have h2 : 1 ≤ (h + η - s) / η := (one_le_div hη).2 (by linarith [hs.2])
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private theorem integrable_fluxPairingTrapezoid {h η : ℝ} (hη : 0 < η) :
    Integrable (fluxPairingTrapezoid h η) :=
  (continuous_fluxPairingTrapezoid h η).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ hs => fluxPairingTrapezoid_eq_zero hη hs)

private theorem fluxPairing_integrable_indicator_one_Ico (a b : ℝ) : Integrable ((Ico a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (μ := volume) (s := Ico a b) (C := (1 : ℝ))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico

private theorem fluxPairing_integrable_indicator_one_Icc (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (μ := volume) (s := Icc a b) (C := (1 : ℝ))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc

private theorem sub_le_integral_fluxPairingTrapezoid {h η : ℝ} (hη : 0 < η) (hηh : η ≤ h) :
    h - η ≤ ∫ s, fluxPairingTrapezoid h η s := by
  have hle : (Icc η h).indicator (1 : ℝ → ℝ) ≤ fluxPairingTrapezoid h η := fun s => by
    by_cases hs : s ∈ Icc η h
    · rw [indicator_of_mem hs, fluxPairingTrapezoid_eq_one hη hs, Pi.one_apply]
    · rw [indicator_of_notMem hs]; exact fluxPairingTrapezoid_nonneg h η s
  have := integral_mono (fluxPairing_integrable_indicator_one_Icc η h) (integrable_fluxPairingTrapezoid hη) hle
  rwa [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith)] at this

private theorem abs_fluxPairingTrapezoid_sub_le {h η s : ℝ} (hη : 0 < η) (hηh : η ≤ h) :
    |fluxPairingTrapezoid h η s - (Ico 0 h).indicator 1 s| ≤
      (Ico 0 η).indicator 1 s + (Icc h (h + η)).indicator 1 s := by
  have hT0 := fluxPairingTrapezoid_nonneg h η s
  have hT1 := fluxPairingTrapezoid_le_one h η s
  simp only [indicator_apply, Pi.one_apply, mem_Ico, mem_Icc]
  by_cases h1 : 0 ≤ s ∧ s < η
  · have h1' : 0 ≤ s ∧ s < h := ⟨h1.1, lt_of_lt_of_le h1.2 hηh⟩
    rw [ite_eq_left h1', ite_eq_left h1, abs_le]
    split_ifs <;> constructor <;> linarith
  · by_cases h2 : h ≤ s ∧ s ≤ h + η
    · have h2' : ¬ (0 ≤ s ∧ s < h) := fun h' => absurd h2.1 (not_le.2 h'.2)
      rw [ite_eq_right h2', ite_eq_right h1, ite_eq_left h2, abs_le]
      constructor <;> linarith
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      by_cases h3 : 0 ≤ s ∧ s < h
      · have hs : s ∈ Icc η h := ⟨by by_contra hc; exact h1 ⟨h3.1, not_le.1 hc⟩, h3.2.le⟩
        rw [ite_eq_left h3, fluxPairingTrapezoid_eq_one hη hs, sub_self, abs_zero]
      · have hs : s ∉ Icc 0 (h + η) := by
          rintro ⟨hs0, hs1⟩
          by_cases hsh : s < h
          · exact h3 ⟨hs0, hsh⟩
          · exact h2 ⟨not_lt.1 hsh, hs1⟩
        rw [ite_eq_right h3, fluxPairingTrapezoid_eq_zero hη hs, sub_self, abs_zero]

/-- The trapezoid normalized to integral one. -/
private def fluxPairingKernel (h η s : ℝ) : ℝ :=
  (∫ u, fluxPairingTrapezoid h η u)⁻¹ * fluxPairingTrapezoid h η s

private theorem isSupportedTimeKernel_fluxPairingKernel {h η : ℝ} (hη : 0 < η) (hηh : η < h) :
    IsSupportedTimeKernel (fluxPairingKernel h η) (h + η) := by
  have hm : 0 < ∫ u, fluxPairingTrapezoid h η u :=
    lt_of_lt_of_le (by linarith) (sub_le_integral_fluxPairingTrapezoid hη hηh.le)
  refine ⟨continuous_const.mul (continuous_fluxPairingTrapezoid h η),
    fun s => mul_nonneg (inv_nonneg.2 hm.le) (fluxPairingTrapezoid_nonneg h η s), ?_,
    fun s hs => ?_⟩
  · unfold fluxPairingKernel; rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  · unfold fluxPairingKernel; rw [fluxPairingTrapezoid_eq_zero hη hs, mul_zero]

private theorem integrable_fluxPairingKernel {h η : ℝ} (hη : 0 < η) :
    Integrable (fluxPairingKernel h η) :=
  (integrable_fluxPairingTrapezoid hη).const_mul _

/-- **The kernel average of a function with nonpositive averages on `[0, h)`**: if `|c| ≤ A`
and `∫_{[0, h)} c ≤ 0`, then `∫ κ c ≤ 2 η A / (h - η)` for the normalized trapezoid `κ`. -/
private theorem integral_fluxPairingKernel_mul_le {c : ℝ → ℝ} (hc : AEStronglyMeasurable c volume)
    {A : ℝ} (hA : ∀ r, |c r| ≤ A) {h η : ℝ} (hη : 0 < η) (hηh : η < h)
    (hsh : ∫ r in Ico 0 h, c r ≤ 0) :
    ∫ r, fluxPairingKernel h η r * c r ≤ (h - η)⁻¹ * (2 * η * A) := by
  set T := fluxPairingTrapezoid h η with hTdef
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hT := integrable_fluxPairingTrapezoid (h := h) hη
  have hm : h - η ≤ ∫ u, T u := sub_le_integral_fluxPairingTrapezoid hη hηh.le
  have hhη : 0 < h - η := by linarith
  have hTc : Integrable (fun r => T r * c r) := by
    refine (hT.norm.mul_const A).mono' (hT.aestronglyMeasurable.mul hc)
      (Eventually.of_forall fun r => ?_)
    rw [norm_mul, Real.norm_eq_abs (c r)]
    exact mul_le_mul_of_nonneg_left (hA r) (norm_nonneg _)
  have hIc : Integrable ((Ico 0 h).indicator c) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ico
    exact (integrableOn_const (μ := volume) (s := Ico 0 h) (C := A)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mono' hc.restrict
      (Eventually.of_forall fun r => (Real.norm_eq_abs (c r)).le.trans (hA r))
  have hB : Integrable (fun r => ((Ico 0 η).indicator 1 r + (Icc h (h + η)).indicator 1 r) * A) :=
    ((fluxPairing_integrable_indicator_one_Ico 0 η).add (fluxPairing_integrable_indicator_one_Icc h (h + η))).mul_const A
  have hpt : ∀ r, T r * c r ≤
      (Ico 0 h).indicator c r + ((Ico 0 η).indicator 1 r + (Icc h (h + η)).indicator 1 r) * A := by
    intro r
    have hb := abs_fluxPairingTrapezoid_sub_le (s := r) hη hηh.le
    have e : T r * c r = (Ico 0 h).indicator 1 r * c r +
        (T r - (Ico 0 h).indicator 1 r) * c r := by ring
    have e2 : (Ico 0 h).indicator 1 r * c r = (Ico 0 h).indicator c r := by
      by_cases hr : r ∈ Ico 0 h <;> simp [hr]
    rw [e, e2]
    have hn : 0 ≤ (Ico 0 η).indicator (1 : ℝ → ℝ) r + (Icc h (h + η)).indicator 1 r :=
      add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) r)
        (indicator_nonneg (fun _ _ => zero_le_one) r)
    have key : (T r - (Ico 0 h).indicator 1 r) * c r ≤
        ((Ico 0 η).indicator 1 r + (Icc h (h + η)).indicator 1 r) * A :=
      calc (T r - (Ico 0 h).indicator 1 r) * c r
          ≤ |T r - (Ico 0 h).indicator 1 r| * |c r| := (le_abs_self _).trans (abs_mul _ _).le
        _ ≤ ((Ico 0 η).indicator 1 r + (Icc h (h + η)).indicator 1 r) * A :=
          mul_le_mul hb (hA r) (abs_nonneg _) hn
    linarith
  have hTint : ∫ r, T r * c r ≤ 2 * η * A := by
    have h1 : ∫ r, T r * c r ≤ ∫ r, ((Ico 0 h).indicator c r +
        ((Ico 0 η).indicator 1 r + (Icc h (h + η)).indicator 1 r) * A) :=
      integral_mono hTc (hIc.add hB) hpt
    rw [integral_add hIc hB, integral_indicator measurableSet_Ico, integral_mul_const,
      integral_add (fluxPairing_integrable_indicator_one_Ico 0 η) (fluxPairing_integrable_indicator_one_Icc h (h + η)),
      integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Icc,
      Real.volume_real_Ico, Real.volume_real_Icc, max_eq_left (by linarith),
      max_eq_left (by linarith)] at h1
    linarith
  have e : (fun r => fluxPairingKernel h η r * c r) =
      fun r => (∫ u, T u)⁻¹ * (T r * c r) := by
    funext r; unfold fluxPairingKernel; ring
  rw [e, integral_const_mul]
  calc (∫ u, T u)⁻¹ * ∫ r, T r * c r ≤ (∫ u, T u)⁻¹ * (2 * η * A) :=
        mul_le_mul_of_nonneg_left hTint (inv_nonneg.2 (hhη.le.trans hm))
    _ ≤ (h - η)⁻¹ * (2 * η * A) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hhη hm) (by positivity)

/-! ### Convergence of the mollified pairing -/

private theorem fluxPairing_aestronglyMeasurable_timeMollify {κ : ℝ → ℝ} (hκ : Continuous κ)
    {f : Vec d × ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (timeMollify κ f) volume := by
  have h : AEStronglyMeasurable (fun p : (Vec d × ℝ) × ℝ => κ p.2 * f (p.1.1, p.1.2 - p.2))
      ((volume : Measure (Vec d × ℝ)).prod (volume : Measure ℝ)) :=
    (hκ.comp continuous_snd).aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving fluxPairing_quasiMeasurePreserving_timeShift)
  exact h.integral_prod_right'

private theorem fluxPairing_kernel_integrable {κ : ℝ → ℝ} {ε : ℝ} (hk : IsSupportedTimeKernel κ ε) :
    Integrable κ :=
  Integrable.of_integral_ne_zero (by rw [hk.2.2.1]; exact one_ne_zero)

/-- **The mollified pairing converges** when `V` vanishes outside a measurable set of finite
measure: `∫ (κ_n ∗ₜ f) V → ∫ f V` for continuous kernels `κ_n` of integral one supported in
`[0, ε_n]`, `ε_n → 0` (`tendsto_lintegral_timeMollify_sub` and Hölder). The integrands are
integrable (`fluxPairing_integrable_mollify_mul`). -/
theorem tendsto_integral_timeMollify_mul {f V : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume)
    (hV : MemLp V 2 volume) {S : Set (Vec d × ℝ)} (hSm : MeasurableSet S) (hS : volume S ≠ ⊤)
    (hVS : ∀ w, w ∉ S → V w = 0) {κ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hκ : ∀ n, IsSupportedTimeKernel (κ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, timeMollify (κ n) f w * V w) atTop (𝓝 (∫ w, f w * V w)) := by
  have hlim := tendsto_lintegral_timeMollify_sub hf hS hκ hε
  set C : ℝ≥0∞ := (∫⁻ z in S, ‖V z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) with hC
  have hCtop : C ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lt_of_le_of_lt
      (setLIntegral_le_lintegral S _) ?_).ne
    have h2 := hV.integrable_sq.hasFiniteIntegral
    simp only [hasFiniteIntegral_iff_enorm, enorm_pow] at h2
    simpa only [ENNReal.rpow_two] using h2
  have hsub : ∀ n, (∫ w, timeMollify (κ n) f w * V w) - ∫ w, f w * V w =
      ∫ w, (timeMollify (κ n) f w - f w) * V w := by
    intro n
    rw [← integral_sub (f := fun w => timeMollify (κ n) f w * V w) (g := fun w => f w * V w)
      (fluxPairing_integrable_mollify_mul (fluxPairing_kernel_integrable (hκ n)) hf hV) (hf.integrable_mul hV)]
    congr 1; funext w; ring
  have hbound : ∀ n, ‖(∫ w, timeMollify (κ n) f w * V w) - ∫ w, f w * V w‖ₑ ≤
      (∫⁻ z in S, ‖timeMollify (κ n) f z - f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * C := by
    intro n
    rw [hsub n]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have e : ∫⁻ w, ‖(timeMollify (κ n) f w - f w) * V w‖ₑ =
        ∫⁻ w in S, ‖timeMollify (κ n) f w - f w‖ₑ * ‖V w‖ₑ := by
      rw [← lintegral_indicator hSm]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw, enorm_mul]
      · rw [indicator_of_notMem hw, hVS w hw, mul_zero, enorm_zero]
    rw [e]
    have hg : AEMeasurable (fun w => ‖timeMollify (κ n) f w - f w‖ₑ) (volume.restrict S) :=
      ((fluxPairing_aestronglyMeasurable_timeMollify (hκ n).1 hf.aestronglyMeasurable).sub
        hf.aestronglyMeasurable).enorm.restrict
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two
      hg hV.aestronglyMeasurable.enorm.restrict
  have hB : Tendsto (fun n =>
      (∫⁻ z in S, ‖timeMollify (κ n) f z - f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * C) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => (∫⁻ z in S, ‖timeMollify (κ n) f z - f z‖ₑ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simp only [ENNReal.rpow_two]
      have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hlim
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hCtop)
  have hdiff : Tendsto (fun n => (∫ w, timeMollify (κ n) f w * V w) - ∫ w, f w * V w) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => bot_le)
      hbound
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const (∫ w, f w * V w)

/-! ### The sign of the pairing from the sign of its time averages -/

private theorem abs_sum_shiftPairing_le {ι : Type*} [Fintype ι] {f W : ι → Vec d × ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 volume) (hW : ∀ i, MemLp (W i) 2 volume) (r : ℝ) :
    |∑ i, shiftPairing (f i) (W i) r| ≤
      ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_shiftPairing_le (hf i) (hW i) r)

/-- **The sign of the pairing against a field supported in a set of finite measure**: if every
average `∫_{[0, s)} Σᵢ ⟨fᵢ(· - r), Wᵢ⟩ dr` is nonpositive, then
`Σᵢ ∫ fᵢ Vᵢ ≤ Σᵢ ‖fᵢ‖ ‖Wᵢ - Vᵢ‖` for every `V` vanishing outside a set of finite measure. -/
private theorem fluxPairing_sum_le_of_shift_of_support {ι : Type*} [Fintype ι]
    {f W V : ι → Vec d × ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 volume) (hW : ∀ i, MemLp (W i) 2 volume)
    (hV : ∀ i, MemLp (V i) 2 volume) {S : Set (Vec d × ℝ)} (hSm : MeasurableSet S)
    (hS : volume S ≠ ⊤) (hVS : ∀ i w, w ∉ S → V i w = 0)
    (hshift : ∀ s : ℝ, 0 < s → ∫ r in Ico 0 s, ∑ i, shiftPairing (f i) (W i) r ≤ 0) :
    ∑ i, ∫ w, f i w * V i w ≤
      ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2) := by
  have hA0 : 0 ≤ ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcm : AEStronglyMeasurable (fun r => ∑ i, shiftPairing (f i) (W i) r) volume :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      aestronglyMeasurable_shiftPairing (hf i).aestronglyMeasurable
        (hW i).aestronglyMeasurable).congr (Eventually.of_forall fun r => by simp)
  let hs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) / 2
  have hs0 : ∀ n, 0 < hs n := fun n => by positivity
  have hs2 : ∀ n, hs n ≤ 1 / 2 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    show 1 / ((n : ℝ) + 1) / 2 ≤ 1 / 2
    linarith
  have hη0 : ∀ n, 0 < hs n ^ 2 := fun n => by positivity
  have hηh : ∀ n, hs n ^ 2 < hs n := fun n => by nlinarith [hs0 n, hs2 n]
  have hκ : ∀ n, IsSupportedTimeKernel (fluxPairingKernel (hs n) (hs n ^ 2)) (hs n + hs n ^ 2) :=
    fun n => isSupportedTimeKernel_fluxPairingKernel (hη0 n) (hηh n)
  have hs_lim : Tendsto hs atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 2) atTop (𝓝 0)
    simpa using this
  have hε : Tendsto (fun n => hs n + hs n ^ 2) atTop (𝓝 0) := by
    simpa using hs_lim.add (hs_lim.pow 2)
  have claim1 : ∀ n, ∑ i, ∫ w, timeMollify (fluxPairingKernel (hs n) (hs n ^ 2)) (f i) w * V i w ≤
      4 * (∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2)) * hs n +
        ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2) := by
    intro n
    have hk := integrable_fluxPairingKernel (h := hs n) (hη0 n)
    have step : ∀ i, ∫ w, timeMollify (fluxPairingKernel (hs n) (hs n ^ 2)) (f i) w * V i w ≤
        (∫ r, fluxPairingKernel (hs n) (hs n ^ 2) r * shiftPairing (f i) (W i) r) +
          Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2) := by
      intro i
      have e1 : ∫ w, timeMollify (fluxPairingKernel (hs n) (hs n ^ 2)) (f i) w * V i w =
          ∫ r, fluxPairingKernel (hs n) (hs n ^ 2) r * shiftPairing (f i) (V i) r :=
        fluxPairing_integral_mollify_mul hk (hf i) (hV i)
      rw [e1]
      have h1 : ∫ r, fluxPairingKernel (hs n) (hs n ^ 2) r * shiftPairing (f i) (V i) r ≤
          ∫ r, (fluxPairingKernel (hs n) (hs n ^ 2) r * shiftPairing (f i) (W i) r +
            fluxPairingKernel (hs n) (hs n ^ 2) r *
              (Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2))) := by
        refine integral_mono (integrable_mul_shiftPairing hk (hf i) (hV i))
          ((integrable_mul_shiftPairing hk (hf i) (hW i)).add (hk.mul_const _)) fun r => ?_
        have hb := (abs_sub_le_iff.1 (abs_shiftPairing_sub_le (hf i) (hW i) (hV i) r)).2
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) ((hκ n).2.1 r)
      rwa [integral_add (integrable_mul_shiftPairing hk (hf i) (hW i)) (hk.mul_const _),
        integral_mul_const, (hκ n).2.2.1, one_mul] at h1
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => step i
    rw [Finset.sum_add_distrib, ← integral_finsetSum _
      (fun i _ => integrable_mul_shiftPairing hk (hf i) (hW i))] at hsum
    have e2 : ∫ r, ∑ i, fluxPairingKernel (hs n) (hs n ^ 2) r * shiftPairing (f i) (W i) r =
        ∫ r, fluxPairingKernel (hs n) (hs n ^ 2) r * ∑ i, shiftPairing (f i) (W i) r := by
      congr 1; funext r; rw [Finset.mul_sum]
    rw [e2] at hsum
    have hker := integral_fluxPairingKernel_mul_le hcm (abs_sum_shiftPairing_le hf hW)
      (hη0 n) (hηh n) (hshift _ (hs0 n))
    have hpos : 0 < hs n - hs n ^ 2 := by linarith [hηh n]
    have h4 : (hs n - hs n ^ 2)⁻¹ * (2 * hs n ^ 2 *
        ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2)) ≤
        4 * (∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2)) * hs n := by
      rw [inv_mul_le_iff₀ hpos]
      nlinarith [mul_nonneg (mul_nonneg hA0 (sq_nonneg (hs n)))
        (by linarith [hs2 n] : (0 : ℝ) ≤ 1 - 2 * hs n)]
    linarith
  have claim2 : Tendsto (fun n => ∑ i, ∫ w,
      timeMollify (fluxPairingKernel (hs n) (hs n ^ 2)) (f i) w * V i w) atTop
      (𝓝 (∑ i, ∫ w, f i w * V i w)) :=
    tendsto_finsetSum _ fun i _ =>
      tendsto_integral_timeMollify_mul (hf i) (hV i) hSm hS (hVS i) hκ hε
  have claim3 : Tendsto (fun n =>
      4 * (∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2)) * hs n +
        ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2)) atTop
      (𝓝 (∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2))) := by
    simpa using (hs_lim.const_mul
      (4 * ∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, W i w ^ 2))).add_const
      (∑ i, Real.sqrt (∫ w, f i w ^ 2) * Real.sqrt (∫ w, (W i w - V i w) ^ 2))
  exact le_of_tendsto_of_tendsto' claim2 claim3 claim1

/-- The truncation of `W` to the box `B_n × (-n, n)`. -/
private def fluxPairingTrunc (n : ℕ) (W : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  (Metric.ball (0 : Vec d) n ×ˢ Ioo (-(n : ℝ)) n).indicator W

private theorem measurableSet_fluxPairingBox (n : ℕ) :
    MeasurableSet (Metric.ball (0 : Vec d) n ×ˢ Ioo (-(n : ℝ)) n) :=
  Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo

private theorem volume_fluxPairingBox_ne_top (n : ℕ) :
    volume (Metric.ball (0 : Vec d) n ×ˢ Ioo (-(n : ℝ)) n) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private theorem tendsto_integral_sq_sub_fluxPairingTrunc {W : Vec d × ℝ → ℝ} (hW : MemLp W 2 volume) :
    Tendsto (fun n : ℕ => ∫ w, (W w - fluxPairingTrunc n W w) ^ 2) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (fun w => W w ^ 2)
    (F := fun (n : ℕ) w => (W w - fluxPairingTrunc n W w) ^ 2) (f := fun _ => (0 : ℝ))
    (fun n => (hW.aestronglyMeasurable.sub (hW.aestronglyMeasurable.indicator (measurableSet_fluxPairingBox n))).pow 2)
    hW.integrable_sq ?_ ?_
  · simpa using h
  · intro n
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold fluxPairingTrunc
    by_cases hw : w ∈ Metric.ball (0 : Vec d) n ×ˢ Ioo (-(n : ℝ)) n
    · rw [indicator_of_mem hw, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; exact sq_nonneg _
    · rw [indicator_of_notMem hw, sub_zero]
  · refine Eventually.of_forall fun w => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max (dist w.1 0) |w.2|)
    refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hw : w ∈ Metric.ball (0 : Vec d) n ×ˢ Ioo (-(n : ℝ)) n := by
      refine ⟨Metric.mem_ball.2 ?_, ?_⟩
      · linarith [le_max_left (dist w.1 0) |w.2|]
      · have := abs_lt.1 (show |w.2| < n by linarith [le_max_right (dist w.1 0) |w.2|])
        exact ⟨this.1, this.2⟩
    show (0 : ℝ) = (W w - fluxPairingTrunc n W w) ^ 2
    unfold fluxPairingTrunc
    rw [indicator_of_mem hw, sub_self]; simp

/-- **The sign of the pairing from the sign of its time averages** (the limit `s → 0` of the
Steklov averages): for `fᵢ, Wᵢ ∈ L²(ℝ^d × ℝ)`, if
`∫_{[0, s)} Σᵢ ∫ fᵢ(x, t - r) Wᵢ(x, t) dx dt dr ≤ 0` for every `s > 0`, then `Σᵢ ∫ fᵢ Wᵢ ≤ 0`.
The averages are compared with the trapezoidal kernels of `IsSupportedTimeKernel`, the pairing
against a field supported in the box `B_n × (-n, n)` passes to the limit by
`tendsto_integral_timeMollify_mul`, and the boxes exhaust `ℝ^d × ℝ`. The integrals exist:
`integrable_mul_shiftPairing` with the indicator of `[0, s)`, and `fᵢ Wᵢ ∈ L¹`. -/
theorem fluxPairing_sum_nonpos_of_shift {ι : Type*} [Fintype ι] {f W : ι → Vec d × ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 volume) (hW : ∀ i, MemLp (W i) 2 volume)
    (hshift : ∀ s : ℝ, 0 < s → ∫ r in Ico 0 s, ∑ i, shiftPairing (f i) (W i) r ≤ 0) :
    ∑ i, ∫ w, f i w * W i w ≤ 0 := by
  have hV : ∀ (n : ℕ) i, MemLp (fluxPairingTrunc n (W i)) 2 volume := fun n i =>
    (hW i).indicator (measurableSet_fluxPairingBox n)
  have hle : ∀ n : ℕ, ∑ i, ∫ w, f i w * W i w ≤
      2 * ∑ i, Real.sqrt (∫ w, f i w ^ 2) *
        Real.sqrt (∫ w, (W i w - fluxPairingTrunc n (W i) w) ^ 2) := by
    intro n
    have h1 := fluxPairing_sum_le_of_shift_of_support (V := fun i => fluxPairingTrunc n (W i))
      hf hW (hV n) (measurableSet_fluxPairingBox n) (volume_fluxPairingBox_ne_top n)
      (fun i w hw => indicator_of_notMem hw _) hshift
    have h2 : ∑ i, ∫ w, f i w * W i w ≤ ∑ i, (∫ w, f i w * fluxPairingTrunc n (W i) w) +
        ∑ i, Real.sqrt (∫ w, f i w ^ 2) *
          Real.sqrt (∫ w, (W i w - fluxPairingTrunc n (W i) w) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (abs_sub_le_iff.1 (abs_shiftPairing_sub_le (hf i) (hW i) (hV n i) 0)).1
      rw [shiftPairing_zero, shiftPairing_zero] at this
      linarith
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 * ∑ i, Real.sqrt (∫ w, f i w ^ 2) *
      Real.sqrt (∫ w, (W i w - fluxPairingTrunc n (W i) w) ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_integral_sq_sub_fluxPairingTrunc (hW i))).const_mul
        (Real.sqrt (∫ w, f i w ^ 2))).const_mul 2
    simpa using this
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle

/-! ### The shift inequality for `H¹_par,⊔` -/

private theorem fluxPairing_restrict_prod (U : Set (Vec d)) (J : Set ℝ) :
    volume.restrict (U ×ˢ J) = (volume.restrict U).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- The backward integral over `r ∈ [0, s)` of the zero extension of `G` outside `U × I`, at
`x ∈ U` and `t < t₁`, is the integral of `G(x, ·)` over `(max(t₀, t - s), t]` (both sides are
Bochner integrals; they are equal whether or not they exist). -/
theorem fluxPairing_integral_kernel_slice {U : Set (Vec d)} {t₀ t₁ : ℝ}
    (G : Vec d × ℝ → Vec d) (i : Fin d) {x : Vec d} (hx : x ∈ U) {t s : ℝ} (ht : t < t₁) :
    ∫ r, (Ico 0 s).indicator 1 r * (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (x, t - r) =
      ∫ σ in Ioc (max t₀ (t - s)) t, G (x, σ) i := by
  have hpt : ∀ σ, (Ico 0 s).indicator (1 : ℝ → ℝ) (t - σ) *
      (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (x, σ) =
        (Ioc (max t₀ (t - s)) t).indicator (fun σ => G (x, σ) i) σ := by
    intro σ
    by_cases hA : t - σ ∈ Ico 0 s
    · by_cases hB : (x, σ) ∈ U ×ˢ Ioo t₀ t₁
      · have hC : σ ∈ Ioc (max t₀ (t - s)) t :=
          ⟨max_lt hB.2.1 (by linarith [hA.2]), by linarith [hA.1]⟩
        rw [indicator_of_mem hA, indicator_of_mem hB, indicator_of_mem hC, Pi.one_apply, one_mul]
      · have hC : σ ∉ Ioc (max t₀ (t - s)) t := fun hC =>
          hB ⟨hx, (le_max_left _ _).trans_lt hC.1, lt_of_le_of_lt hC.2 ht⟩
        rw [indicator_of_notMem hB, indicator_of_notMem hC, mul_zero]
    · have hC : σ ∉ Ioc (max t₀ (t - s)) t := fun hC =>
        hA ⟨by linarith [hC.2], by linarith [(le_max_right t₀ (t - s)).trans_lt hC.1]⟩
      rw [indicator_of_notMem hA, indicator_of_notMem hC, zero_mul]
  calc ∫ r, (Ico 0 s).indicator 1 r * (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (x, t - r)
      = ∫ σ, (Ico 0 s).indicator (1 : ℝ → ℝ) (t - σ) *
          (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (x, σ) := by
        have h := integral_sub_left_eq_self (fun σ => (Ico 0 s).indicator (1 : ℝ → ℝ) (t - σ) *
          (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (x, σ)) (volume : Measure ℝ) t
        simp only [sub_sub_cancel] at h
        exact h
    _ = ∫ σ, (Ioc (max t₀ (t - s)) t).indicator (fun σ => G (x, σ) i) σ := by
        congr 1; funext σ; exact hpt σ
    _ = ∫ σ in Ioc (max t₀ (t - s)) t, G (x, σ) i := integral_indicator measurableSet_Ioc

private theorem fluxPairing_integrable_dot {U : Set (Vec d)} {J : Set ℝ} (hJ : volume J ≠ ⊤)
    {G : Vec d × ℝ → Vec d} (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ J)))
    {D : Vec d → Vec d} (hD : ∀ i, MemLp (fun x => D x i) 2 (volume.restrict U)) (i : Fin d) :
    Integrable (fun p : Vec d × ℝ => G p i * D p.1 i) (volume.restrict (U ×ˢ J)) := by
  have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.2 hJ
  have hl : MemLp (fun p : Vec d × ℝ => D p.1 i) 2 (volume.restrict (U ×ˢ J)) := by
    rw [fluxPairing_restrict_prod]; exact (hD i).comp_fst _
  exact (hG i).integrable_mul hl

private theorem fluxPairing_integrableOn_dot {U : Set (Vec d)} {J : Set ℝ} (hJ : volume J ≠ ⊤)
    {G : Vec d × ℝ → Vec d} (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ J)))
    {D : Vec d → Vec d} (hD : ∀ i, MemLp (fun x => D x i) 2 (volume.restrict U)) :
    IntegrableOn (fun p : Vec d × ℝ => dot (G p) (D p.1)) (U ×ˢ J) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ => fluxPairing_integrable_dot hJ hG hD i

/-- Fubini on `U × J` for `G · D(x)`. -/
private theorem fluxPairing_integral_prod_dot_eq {U : Set (Vec d)} {J : Set ℝ} (hJ : volume J ≠ ⊤)
    {G : Vec d × ℝ → Vec d} (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ J)))
    {D : Vec d → Vec d} (hD : ∀ i, MemLp (fun x => D x i) 2 (volume.restrict U)) :
    ∫ p in U ×ˢ J, dot (G p) (D p.1) = ∫ x in U, ∑ i, (∫ σ in J, G (x, σ) i) * D x i := by
  have hint : ∀ i, Integrable (fun p : Vec d × ℝ => G p i * D p.1 i)
      ((volume.restrict U).prod (volume.restrict J)) := fun i => by
    rw [← fluxPairing_restrict_prod]; exact fluxPairing_integrable_dot hJ hG hD i
  have hdot : Integrable (fun p : Vec d × ℝ => dot (G p) (D p.1))
      ((volume.restrict U).prod (volume.restrict J)) := by
    unfold dot; exact integrable_finsetSum _ fun i _ => hint i
  rw [fluxPairing_restrict_prod, integral_prod _ hdot]
  have hae : ∀ᵐ x ∂(volume.restrict U), ∀ i,
      Integrable (fun σ => G (x, σ) i * D x i) (volume.restrict J) :=
    ae_all_iff.2 fun i => (hint i).prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  unfold dot
  rw [integral_finsetSum _ fun i _ => hx i]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

/-- **The shift inequality at one time**: for `t ∈ I` with `z(t) ∈ H¹₀(U)` (and `z(t - s) ∈ L²(U)`
if `t - s ∈ I`), `∫_U ∫_{max(t₀, t - s)}^t G(x, σ) · ∇z(x, t) dσ dx ≤ ½ ‖z̃(t - s)‖² - ½ ‖z(t)‖²`,
`z̃` the extension of `z` by zero. It is the slice identity at the times `t` and `t - s` tested
against `z(t)` (`integral_slice_mul_eq_neg_integral_flux_of_H01`), with
`(a - b) a ≥ (a² - b²) / 2`. The inner integral exists for almost every `x ∈ U`, and the outer one
is `∫_{U × (max(t₀, t - s), t]} G · ∇z(·, t)` of an integrable function
(`fluxPairing_integral_prod_dot_eq`). -/
theorem fluxPairing_slice_le {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    (z : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z G) {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Ioo t₀ t₁) (hH : H01 U (PDE.parSlice z.toFun t) (PDE.parSlice z.grad t))
    (hprev : t - s ∈ Ioo t₀ t₁ → MemLp (fun x => z.toFun (x, t - s)) 2 (volume.restrict U)) :
    ∫ x in U, ∑ i, (∫ σ in Ioc (max t₀ (t - s)) t, G (x, σ) i) * z.grad (x, t) i ≤
      1 / 2 * (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s) -
        1 / 2 * ∫ x in U, z.toFun (x, t) ^ 2 := by
  have hzt : MemLp (fun x => z.toFun (x, t)) 2 (volume.restrict U) := hH.1
  have hDi : ∀ i, MemLp (fun x => z.grad (x, t) i) 2 (volume.restrict U) := fun i =>
    hH.2.1.eval i
  have hsub : ∀ a, t₀ ≤ a → U ×ˢ Ioc a t ⊆ U ×ˢ Ioo t₀ t₁ := fun a ha =>
    prod_mono subset_rfl fun τ hτ => ⟨lt_of_le_of_lt ha hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  have hGJ : ∀ a, t₀ ≤ a → ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioc a t)) :=
    fun a ha i => (hG i).mono_measure (Measure.restrict_mono (hsub a ha) le_rfl)
  have hIoc : ∀ a, volume (Ioc a t) ≠ ⊤ := fun a => by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hfub := fluxPairing_integral_prod_dot_eq (D := fun x => z.grad (x, t))
    (hIoc (max t₀ (t - s))) (hGJ _ (le_max_left _ _)) hDi
  beta_reduce at hfub
  rw [← hfub]
  have h1 := integral_slice_mul_eq_neg_integral_flux_of_H01 hU z hG hz hsol ht hzt hH
  simp only [PDE.parSlice] at h1
  have hsq : ∫ x in U, z.toFun (x, t) * z.toFun (x, t) = ∫ x in U, z.toFun (x, t) ^ 2 := by
    congr 1; funext x; ring
  rw [hsq] at h1
  have hN0 : 0 ≤ ∫ x in U, z.toFun (x, t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  by_cases hts : t₀ < t - s
  · have hts' : t - s ∈ Ioo t₀ t₁ := ⟨hts, by linarith [ht.2]⟩
    have hp := hprev hts'
    have h2 := integral_slice_mul_eq_neg_integral_flux_of_H01 hU z hG hz hsol hts' hp hH
    simp only [PDE.parSlice] at h2
    rw [max_eq_right hts.le, indicator_of_mem hts']
    have hunion : U ×ˢ Ioc t₀ t = U ×ˢ Ioc t₀ (t - s) ∪ U ×ˢ Ioc (t - s) t := by
      rw [← prod_union, Ioc_union_Ioc_eq_Ioc hts.le (by linarith)]
    have hdisj : Disjoint (U ×ˢ Ioc t₀ (t - s)) (U ×ˢ Ioc (t - s) t) :=
      disjoint_prod.2 (Or.inr (Ioc_disjoint_Ioc_of_le le_rfl))
    have hon : IntegrableOn (fun p : Vec d × ℝ => dot (G p) (z.grad (p.1, t))) (U ×ˢ Ioc t₀ t) :=
      fluxPairing_integrableOn_dot (D := fun x => z.grad (x, t)) (hIoc t₀) (hGJ t₀ le_rfl) hDi
    have hsplit := setIntegral_union hdisj (hU.measurableSet.prod measurableSet_Ioc)
      (hon.mono_set (prod_mono subset_rfl (Ioc_subset_Ioc_right (by linarith))))
      (hon.mono_set (prod_mono subset_rfl (Ioc_subset_Ioc_left hts.le)))
    rw [← hunion] at hsplit
    have hcross : ∫ x in U, z.toFun (x, t - s) * z.toFun (x, t) ≤
        1 / 2 * (∫ x in U, z.toFun (x, t - s) ^ 2) + 1 / 2 * ∫ x in U, z.toFun (x, t) ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hp.integrable_sq.const_mul _) (hzt.integrable_sq.const_mul _)]
      exact integral_mono (hp.integrable_mul hzt)
        ((hp.integrable_sq.const_mul _).add (hzt.integrable_sq.const_mul _)) fun x => by
          nlinarith [sq_nonneg (z.toFun (x, t - s) - z.toFun (x, t))]
    linarith
  · rw [max_eq_left (not_lt.1 hts), indicator_of_notMem (fun h => hts h.1)]
    linarith

/-- **The shift inequality**: for `z ∈ H¹_par,⊔(I × U)` with `∂ₜz = ∇·G` and `s > 0`, the
average over `r ∈ [0, s)` of `∫ G̃(x, t - r) · ∇̃z(x, t) dx dt` is nonpositive, `G̃` and `∇̃z` the
extensions by zero outside `U × I`. The integrand in `r` is integrable
(`integrable_mul_shiftPairing`). -/
theorem fluxPairing_shift_nonpos {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    (z : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z G) {s : ℝ} (hs : 0 < s) :
    ∫ r in Ico 0 s, ∑ i, shiftPairing ((U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i))
      ((U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i)) r ≤ 0 := by
  have hEm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  have hf : ∀ i, MemLp ((U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i)) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hEm).2 (hG i)
  have hW : ∀ i, MemLp ((U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i)) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hEm).2 (z.gradMemL2 i)
  have hk : Integrable ((Ico 0 s).indicator (1 : ℝ → ℝ)) := fluxPairing_integrable_indicator_one_Ico 0 s
  have hint : ∀ i, Integrable (fun w : Vec d × ℝ =>
      (∫ r, (Ico 0 s).indicator 1 r *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (w.1, w.2 - r)) *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i) w) :=
    fun i => fluxPairing_integrable_mollify_mul hk (hf i) (hW i)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Vec d × ℝ → ℝ, Φ = fun w => ∑ i, (∫ r, (Ico 0 s).indicator 1 r *
      (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (w.1, w.2 - r)) * z.grad w i := ⟨_, rfl⟩
  have e1 : ∫ r in Ico 0 s, ∑ i, shiftPairing ((U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i))
      ((U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i)) r =
      ∑ i, ∫ w : Vec d × ℝ, (∫ r, (Ico 0 s).indicator 1 r *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (w.1, w.2 - r)) *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i) w := by
    rw [← integral_indicator measurableSet_Ico]
    have e : (Ico 0 s).indicator (fun r => ∑ i, shiftPairing
        ((U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i))
        ((U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i)) r) =
        fun r => ∑ i, (Ico 0 s).indicator 1 r * shiftPairing
          ((U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i))
          ((U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i)) r := by
      funext r; by_cases hr : r ∈ Ico 0 s <;> simp [hr]
    rw [e, integral_finsetSum _ fun i _ => integrable_mul_shiftPairing hk (hf i) (hW i)]
    exact Finset.sum_congr rfl fun i _ => (fluxPairing_integral_mollify_mul hk (hf i) (hW i)).symm
  have e2 : ∑ i, ∫ w : Vec d × ℝ, (∫ r, (Ico 0 s).indicator 1 r *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (w.1, w.2 - r)) *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i) w =
      ∫ w in U ×ˢ Ioo t₀ t₁, Φ w := by
    rw [← integral_finsetSum _ fun i _ => hint i, ← integral_indicator hEm, hΦ]
    congr 1; funext w
    by_cases hw : w ∈ U ×ˢ Ioo t₀ t₁
    · simp only [indicator_of_mem hw]
    · simp [indicator_of_notMem hw]
  have hΦint : Integrable Φ (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    have hsum : Integrable (fun w : Vec d × ℝ => ∑ i, (∫ r, (Ico 0 s).indicator 1 r *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) (w.1, w.2 - r)) *
        (U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i) w) :=
      integrable_finsetSum Finset.univ fun i _ => hint i
    refine (hsum.integrableOn (s := U ×ˢ Ioo t₀ t₁)).congr ?_
    filter_upwards [ae_restrict_mem hEm] with w hw
    rw [hΦ]; simp only [indicator_of_mem hw]
  rw [fluxPairing_restrict_prod] at hΦint
  rw [e1, e2, fluxPairing_restrict_prod, integral_prod_symm _ hΦint]
  have hNint : Integrable (fun t => ∫ x in U, z.toFun (x, t) ^ 2)
      (volume.restrict (Ioo t₀ t₁)) := by
    have := z.memL2.integrable_sq
    rw [fluxPairing_restrict_prod] at this
    exact this.integral_prod_right
  have hÑ : Integrable ((Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hNint
  have hÑs : Integrable (fun t =>
      (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s)) :=
    hÑ.comp_sub_right s
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)), ∫ x in U, Φ (x, t) ≤
      1 / 2 * (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s) -
        1 / 2 * ∫ x in U, z.toFun (x, t) ^ 2 := by
    have hH := hz.1
    have hH' : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo t₀ t₁ →
        H01 U (PDE.parSlice z.toFun τ) (PDE.parSlice z.grad τ) :=
      (ae_restrict_iff' measurableSet_Ioo).1 hH
    have hprev := (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hH'
    filter_upwards [hH, ae_restrict_of_ae hprev, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    have e3 : ∫ x in U, Φ (x, t) =
        ∫ x in U, ∑ i, (∫ σ in Ioc (max t₀ (t - s)) t, G (x, σ) i) * z.grad (x, t) i := by
      refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      rw [hΦ]
      dsimp only
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fluxPairing_integral_kernel_slice G i hx ht.2]
    rw [e3]
    exact fluxPairing_slice_le hU z hG hz hsol hs ht h1 fun h => (h2 h).1
  calc ∫ t, ∫ x, Φ (x, t) ∂(volume.restrict U) ∂(volume.restrict (Ioo t₀ t₁))
      ≤ ∫ t in Ioo t₀ t₁,
          (1 / 2 * (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s) -
            1 / 2 * ∫ x in U, z.toFun (x, t) ^ 2) :=
        integral_mono_ae hΦint.integral_prod_right
          ((hÑs.integrableOn.const_mul _).sub (hNint.const_mul _)) hae
    _ = 1 / 2 * (∫ t in Ioo t₀ t₁,
          (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s)) -
            1 / 2 * ∫ t in Ioo t₀ t₁, ∫ x in U, z.toFun (x, t) ^ 2 := by
        rw [integral_sub (hÑs.integrableOn.const_mul _) (hNint.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ 0 := by
        have h1 : ∫ t in Ioo t₀ t₁,
            (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s) ≤
            ∫ t, (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s) :=
          setIntegral_le_integral hÑs (Eventually.of_forall fun t =>
            indicator_nonneg (fun τ _ => integral_nonneg fun x => sq_nonneg _) _)
        have h2 : ∫ t, (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) (t - s) =
            ∫ t in Ioo t₀ t₁, ∫ x in U, z.toFun (x, t) ^ 2 := by
          rw [integral_sub_right_eq_self
            (fun t => (Ioo t₀ t₁).indicator (fun τ => ∫ x in U, z.toFun (x, τ) ^ 2) t) s,
            integral_indicator measurableSet_Ioo]
        linarith

/-- **The sign of `∫_I ⟨∂ₜz, z⟩`** for `z ∈ H¹_par,⊔(I × U)` with `∂ₜz = ∇·G`, `G ∈ L²`:
`∫_{U × I} G · ∇z ≤ 0` (filled gap: the printed inequality at AKM 19328-19331 uses
`∫⟨∂ₜz, z⟩ ≥ 0` without proof). Proof by Steklov averages in time: the shift inequality
`fluxPairing_shift_nonpos` and the limit `fluxPairing_sum_nonpos_of_shift`. -/
theorem parabolicDirichletZero_flux_pairing_nonpos :
    parabolicDirichletZero_flux_pairing_nonpos_statement := by
  intro d U hU t₀ t₁ _ z G hG hz hsol
  have hEm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  have hf : ∀ i, MemLp ((U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i)) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hEm).2 (hG i)
  have hW : ∀ i, MemLp ((U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i)) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hEm).2 (z.gradMemL2 i)
  have h := fluxPairing_sum_nonpos_of_shift hf hW fun s hs =>
    fluxPairing_shift_nonpos hU z hG hz hsol hs
  have e : ∑ i, ∫ w, (U ×ˢ Ioo t₀ t₁).indicator (fun w => G w i) w *
      (U ×ˢ Ioo t₀ t₁).indicator (fun w => z.grad w i) w =
      ∫ w in U ×ˢ Ioo t₀ t₁, dot (G w) (z.grad w) := by
    have hi : ∀ i, Integrable (fun w => G w i * z.grad w i)
        (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i => (hG i).integrable_mul (z.gradMemL2 i)
    unfold dot
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_indicator hEm]
    congr 1; funext w
    by_cases hw : w ∈ U ×ˢ Ioo t₀ t₁
    · simp only [indicator_of_mem hw]
    · simp [indicator_of_notMem hw]
  linarith

private theorem fluxPairing_integrable_dot_of_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → Vec d}
    (hf : ∀ i, MemLp (fun w => f w i) 2 μ) (hg : ∀ i, MemLp (fun w => g w i) 2 μ) :
    Integrable (fun w => dot (f w) (g w)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

/-- **The first lines of the proof of Lemma 8.5** (AKM, Section 8.2): for `z ∈ H¹_par,⊔(I × U)`
with `∂ₜz - ∇·a∇z = ∇·F` weakly, written `∂ₜz = ∇·G` with `G = a∇z + F`, and `a ≥ Id`, written
`|∇z|² ≤ (G - F) · ∇z` almost everywhere,
`∫ |∇z|² ≤ ∫ ∇z · a∇z ≤ ∫ z (∂ₜ - ∇·a∇) z = -∫ F · ∇z`, in weak form. The middle inequality is
`∫_I ⟨∂ₜz, z⟩ ≥ 0`, `parabolicDirichletZero_flux_pairing_nonpos`. The integrals exist: `∇z`, `G`
and `F` are in `L²(U × I)`. -/
theorem integral_euclideanSq_grad_le_of_flux_pairing_nonpos {U : Set (Vec d)}
    (hU : IsOpen U) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (z : PDE.ParH1Function U (Ioo t₀ t₁))
    {G F : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hF : ∀ i, MemLp (fun w => F w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z G)
    (hell : ∀ᵐ w ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      euclideanSq (z.grad w) ≤ dot (G w - F w) (z.grad w)) :
    ∫ w in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad w) ≤
      -∫ w in U ×ˢ Ioo t₀ t₁, dot (F w) (z.grad w) := by
  have h0 := parabolicDirichletZero_flux_pairing_nonpos d U hU t₀ t₁ ht z G hG hz hsol
  have hiG := fluxPairing_integrable_dot_of_memLp hG z.gradMemL2
  have hiF := fluxPairing_integrable_dot_of_memLp hF z.gradMemL2
  have hiz : Integrable (fun w => euclideanSq (z.grad w))
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fluxPairing_integrable_dot_of_memLp z.gradMemL2 z.gradMemL2
  have hpt : ∀ᵐ w ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      euclideanSq (z.grad w) ≤ dot (G w) (z.grad w) - dot (F w) (z.grad w) := by
    filter_upwards [hell] with w hw
    have e1 : dot (G w - F w) (z.grad w) = dot (G w) (z.grad w) - dot (F w) (z.grad w) := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e1] at hw
    exact hw
  have hint : ∫ w in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad w) ≤
      ∫ w in U ×ˢ Ioo t₀ t₁, (dot (G w) (z.grad w) - dot (F w) (z.grad w)) :=
    integral_mono_ae hiz (hiG.sub hiF) hpt
  rw [integral_sub hiG hiF] at hint
  linarith

end QSH
