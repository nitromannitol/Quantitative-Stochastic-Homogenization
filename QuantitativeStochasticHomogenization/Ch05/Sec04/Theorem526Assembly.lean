import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Variance
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Trimming
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526WeightLimit
import QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise

/-!
# Theorem 5.26, step 9 (c): the assembly of (5.119) for vector weights

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26 (AKM 14584-14771), with the vector weights of erratum E-5.26-S2.

This file collects the steps of the proof on one weight at a time, in the form used by the
assembly:

* step 1 ((5.85)) as a difference tending to zero in probability
  (`tendstoInMeasure_weightedFluct526_sub`), the pointwise form of
  `tendstoInDistribution_of_localization_526`;
* steps 3-5 ((5.88), Lemma A.4, the change of variables to `g(·, r)`) as a difference tending
  to zero in probability (`tendstoInMeasure_weightedFluct526_sub_weight`): the weighted
  fluctuation of `F_r` minus `r^{d/2} r^{-d} ∫ g (J_r - E J_r)` is `r^{d/2} (D - E D)`
  (`weightedFluct526_sub_eq_centered`, by Fubini in `integrable_integral_mul_and_swap_526`), with
  `|D| ≤ O_s(c_s c ∫ |f|)` by `osBound_step345_526`;
* step 1 at a polarization point (`tendstoInMeasure_weightedFluct526_version_sub_familyJ1`): the
  version `J₁(·, r^η, v_b, v'_b)` against `9 J₁^{(δ)}(·, r^η, v_b/3, v'_b/3)`, for `ηγ > d/2`;
* the decomposition of `∫ g J̄` into the cell terms (5.124), the frame terms (5.125) and the
  trimmed blocks, pathwise (`hasSum_trimmedTerm526`);
* the cell and frame series are negligible after the factor `r^{-d/2}`
  (`tendstoInMeasure_tsum_cellDiff526`, `tendstoInMeasure_tsum_frameTerm526`), along parameters
  `t(r)`, `t₁(r)`, `L(r)`, `w(r)` satisfying the hypotheses of (5.124) and (5.125);
* toward step 10 for the trimmed blocks: their independence (`iIndepFun_trimmedCombo526`), the
  scaling of a block of Remark 5.31 (`isNearGaussian_mul_comboIntegral_526`) and the smallness of
  the tails of a series of Lemma A.12 (`centeredOsBound_tsum_sub_sum_526`), the centered bound of
  a block (`exists_centeredOsBound_mul_comboIntegral_526`), and step 10 for the trimmed blocks at
  one scale (`isNearGaussian_tsum_trimmedCombo526`), with the blocks of Remark 5.31 on the trimmed
  cubes (`isNearGaussian_trimmedCombo_of_remark_526`) and the lattice bounds `m_k` of the vector
  weight (`latticeBound_weight526`); the main sum at one scale for the vector weight
  (`isNearGaussian_mainSum526`) and the variance of its blocks (`sq_mul_variance_eq_526`);
* step 11 along the parameters, for one weight and, by polarization, for products of weights
  (`tendsto_riemannSum_sq_weight526`, `tendsto_riemannSum_mul_weight526`, with the linearity
  `weight526_linear_526`);
* the Gaussian limit of variables `N(v_r, λ₁, c)` with `v_r → σ²`
  (`tendstoInDistribution_gaussianReal_of_isNearGaussian_tendsto_526`);
* the second moments of the limit `Q` at the polarization points (`memLp_quadFormValue_526`,
  `integral_sq_polarCombo_eq_sum_526`, `integral_sq_polarCombo_le_526`) and step 9 (b) for every
  combination (`eq_integral_sq_polarCombo_526`);
* the main sum `mainSum526` along the parameters (`eventually_isNearGaussian_mainSum526`), its
  decomposition (`mainSum526_eq`), and the limit of its variance `mainVar526`
  (`mainVar526_eq`, `tendsto_mainVar526`);
* steps 3-5 at a polarization point for the localized family
  (`tendstoInMeasure_weightedFluct526_familyJ1_sub_526`, with (5.88) from
  `LocalizedAdditivityInput`);
* the chain of steps 1-9 for a bounded vector weight: the sum of the weighted fluctuations of the
  version at the polarization points minus the main sum tends to zero in probability
  (`tendstoInMeasure_sum_version_sub_mainSum526`; helpers `measurable_tsum_of_summable_526`,
  `negligible_of_tendstoInMeasure_526`, `negligible_of_eventually_zero_526`,
  `weight526_eq_zero_of_integral_abs`);
* the Gaussian limit for a bounded vector weight (`tendstoInDistribution_sum_version_526`, with the
  measurable representative of the main sum by `IsNearGaussian.aemeasurable_526`), for any bound
  by scaling (`tendstoInDistribution_sum_version_bdd_526`);
* the parameters `t₁ = r^e`, `L = r^κ`, `t = r^{2η} - r^{2e}` of step 9 (c)
  (`exists_parameters_526`);
* the variance of the white noise (`sum_integral_inner_quadNoiseTest_eq_526`) and (5.77) for the
  version `V` (`tendstoInDistribution_version_whiteNoise_526`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Function

noncomputable section

namespace QSH

variable {d : ℕ}

section Fluct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A weight with `∫ |f| = 0` has zero weighted fluctuation. -/
theorem weightedFluct526_eq_zero_of_integral_abs {f : Vec d → ℝ} (hf : Integrable f)
    (h0 : ∫ x, |f x| = 0) (H : Ω → Vec d → ℝ) (r : ℝ) (a : Ω) :
    weightedFluct526 P H r f a = 0 := by
  have hae : f =ᵐ[volume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) hf.abs).1 h0]
      with x hx
    simpa using hx
  unfold weightedFluct526
  rw [integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]), mul_zero]

/-- **Step 1 of the proof of Theorem 5.26, for one weight**: if (5.85) holds at every center with
`r^{d/2} c(r) → 0`, the difference of the weighted fluctuations of `F_r` and `G_r` tends to zero in
probability. -/
theorem tendstoInMeasure_weightedFluct526_sub {F G : ℝ → Ω → Vec d → ℝ} {M s : ℝ}
    {c : ℝ → ℝ} (hs : 1 ≤ s)
    (hFm : ∀ r, Measurable fun p : Ω × Vec d => F r p.1 p.2)
    (hGm : ∀ r, Measurable fun p : Ω × Vec d => G r p.1 p.2)
    (hF : ∀ᶠ r in atTop, ∀ a z, |F r a z| ≤ M) (hG : ∀ᶠ r in atTop, ∀ a z, |G r a z| ≤ M)
    (hD : ∀ᶠ r in atTop, ∀ z, OsBound P (fun a => |F r a z - G r a z|) s (c r))
    (hc : Tendsto (fun r => r ^ ((d : ℝ) / 2) * c r) atTop (𝓝 0))
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    TendstoInMeasure P (fun r a => weightedFluct526 P (F r) r f a -
      weightedFluct526 P (G r) r f a) atTop 0 := by
  rcases (integral_nonneg (f := fun x => |f x|) fun x => abs_nonneg (f x)).lt_or_eq with hf0 | hf0
  swap
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [weightedFluct526_eq_zero_of_integral_abs hf hf0.symm, sub_self, Pi.zero_apply,
      norm_zero]
    simp only [not_le.2 hε, Set.ofPred_false, measure_empty, tendsto_const_nhds]
  set A : ℝ := ∫ x, |f x| with hA
  refine tendstoInMeasure_of_osBound_526 (s := s) (by linarith)
    (Y := fun r a => r ^ ((d : ℝ) / 2) * ∫ x, |f x| * |F r a (r • x) - G r a (r • x)|)
    (θ := fun r => lemmaA4Const s * A * (r ^ ((d : ℝ) / 2) * c r))
    (b := fun r => 2 * A * (r ^ ((d : ℝ) / 2) * c r)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 0, hD, hF, hG] with r hr hDr hFr hGr
    intro a
    have h := abs_weightedFluct526_sub_le hs (hFm r) (hGm r) hFr hGr hDr hf hr a
    have e : r ^ ((d : ℝ) / 2) * (2 * c r * ∫ x, |f x|) =
        2 * A * (r ^ ((d : ℝ) / 2) * c r) := by rw [hA]; ring
    rw [e] at h
    simpa only [Pi.sub_apply] using h
  · filter_upwards [eventually_gt_atTop 0, hD] with r hr hDr
    have hX : Measurable (uncurry fun (x : Vec d) (a : Ω) =>
        |F r a (r • x) - G r a (r • x)|) := by
      have hsm : Measurable fun p : Vec d × Ω => (p.2, r • p.1) :=
        measurable_snd.prodMk ((measurable_const_smul r).comp measurable_fst)
      exact (((hFm r).comp hsm).sub ((hGm r).comp hsm)).abs
    have hc0 : 0 < c r := (hDr 0).2.2.1
    have h := osBound_integral_mul_lemma536 (P := P) (G := fun x => |f x|) hfm.abs
      (fun x => abs_nonneg _) hf.abs hf0 hX (fun x a => abs_nonneg _) hc0
      (fun x => hDr (r • x))
    have h2 := h.const_mul (Real.rpow_pos_of_pos hr ((d : ℝ) / 2))
    have e : r ^ ((d : ℝ) / 2) * (lemmaA4Const s * (c r * ∫ x, |f x|)) =
        lemmaA4Const s * A * (r ^ ((d : ℝ) / 2) * c r) := by rw [hA]; ring
    rw [e] at h2
    exact h2
  · simpa using hc.const_mul (lemmaA4Const s * A)
  · simpa using hc.const_mul (2 * A)

omit [IsProbabilityMeasure P] in
/-- Fubini for a bounded jointly measurable field against an integrable weight:
`a ↦ ∫ g H(a, ·)` is integrable and `E ∫ g H(a, ·) = ∫ g E H`. -/
theorem integrable_integral_mul_and_swap_526 [IsFiniteMeasure P] {H : Ω → Vec d → ℝ} {M : ℝ}
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2) (hH : ∀ a z, |H a z| ≤ M)
    {g : Vec d → ℝ} (hg : Integrable g) :
    Integrable (fun a => ∫ x, g x * H a x) P ∧
      ∫ a, (∫ x, g x * H a x) ∂P = ∫ x, g x * ∫ a, H a x ∂P := by
  have hint : Integrable (uncurry fun (a : Ω) (x : Vec d) => g x * H a x) (P.prod volume) := by
    refine ((integrable_const M).mul_prod hg.abs).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := P))).mul hHm.aestronglyMeasurable
    · simp only [uncurry, Real.norm_eq_abs, abs_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hH _ _) (abs_nonneg _)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  exact integral_congr_ae (ae_of_all _ fun x => integral_const_mul _ _)

/-- The difference of steps 3-5 for one weight, at one scale: with
`D(a) = ∫ f(x) F(a, rx) dx - r^{-d} ∫ g J(a, ·)`, the weighted fluctuation of `F` minus
`r^{d/2} r^{-d} ∫ g (J - E J)` is `r^{d/2} (D - E D)`. -/
theorem weightedFluct526_sub_eq_centered {F J : Ω → Vec d → ℝ} {M : ℝ}
    (hFm : Measurable fun p : Ω × Vec d => F p.1 p.2)
    (hJm : Measurable fun p : Ω × Vec d => J p.1 p.2)
    (hF : ∀ a z, |F a z| ≤ M) (hJ : ∀ a z, |J a z| ≤ M)
    {f g : Vec d → ℝ} (hf : Integrable f) (hg : Integrable g) (r : ℝ) (a : Ω) :
    weightedFluct526 P F r f a -
        r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ * ∫ y, g y * centered526 P J a y) =
      r ^ ((d : ℝ) / 2) * ((∫ x, f x * F a (r • x)) - (r ^ d)⁻¹ * (∫ y, g y * J a y) -
        ∫ a', ((∫ x, f x * F a' (r • x)) - (r ^ d)⁻¹ * ∫ y, g y * J a' y) ∂P) := by
  have hFs : Measurable fun p : Ω × Vec d => F p.1 (r • p.2) :=
    hFm.comp (measurable_fst.prodMk ((measurable_const_smul r).comp measurable_snd))
  have hEb : ∀ (H : Ω → Vec d → ℝ), (Measurable fun p : Ω × Vec d => H p.1 p.2) →
      (∀ a z, |H a z| ≤ M) → ∀ {h : Vec d → ℝ}, Integrable h →
      Integrable (fun x => h x * H a x) ∧ Integrable (fun x => h x * ∫ a', H a' x ∂P) := by
    intro H hHm hH h hh
    refine ⟨hh.mul_bdd (hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hH a x), ?_⟩
    refine hh.mul_bdd (c := M) hHm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine (norm_integral_le_of_norm_le_const (C := M)
      (Eventually.of_forall fun a' => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact hH a' x
    · simp
  obtain ⟨hF1, hF2⟩ := hEb (fun a z => F a (r • z)) hFs (fun a z => hF a _) hf
  obtain ⟨hJ1, hJ2⟩ := hEb J hJm hJ hg
  obtain ⟨hIF, hEF⟩ := integrable_integral_mul_and_swap_526 (P := P)
    (H := fun a z => F a (r • z)) hFs (fun a z => hF a _) hf
  obtain ⟨hIJ, hEJ⟩ := integrable_integral_mul_and_swap_526 (P := P) hJm hJ hg
  have e1 : ∫ x, f x * centered526 P F a (r • x) =
      (∫ x, f x * F a (r • x)) - ∫ x, f x * ∫ a', F a' (r • x) ∂P := by
    simp only [centered526, mul_sub]
    exact integral_sub hF1 hF2
  have e2 : ∫ y, g y * centered526 P J a y = (∫ y, g y * J a y) - ∫ y, g y * ∫ a', J a' y ∂P := by
    simp only [centered526, mul_sub]
    exact integral_sub hJ1 hJ2
  have e3 : ∫ a', ((∫ x, f x * F a' (r • x)) - (r ^ d)⁻¹ * ∫ y, g y * J a' y) ∂P =
      (∫ x, f x * ∫ a', F a' (r • x) ∂P) - (r ^ d)⁻¹ * ∫ y, g y * ∫ a', J a' y ∂P := by
    rw [integral_sub hIF (hIJ.const_mul _), integral_const_mul]
    rw [hEF, hEJ]
  rw [weightedFluct526, e1, e2, e3]
  ring

/-- **Steps 3-5 of the proof of Theorem 5.26, for one weight**: if (5.88) holds at every center
with `ρ = ρ(r)` and `r^{d/2} c(r) → 0`, the weighted fluctuation of `F_r` and
`r^{d/2} r^{-d} ∫ g (J_r - E J_r)`, `g = weight526 f r ρ²`, differ by a quantity tending to zero
in probability: the difference is `r^{d/2} (D - E D)` (`weightedFluct526_sub_eq_centered`) with
`|D| ≤ O_s(c_s c ∫ |f|)` (`osBound_step345_526`). -/
theorem tendstoInMeasure_weightedFluct526_sub_weight {F J : ℝ → Ω → Vec d → ℝ} {M s : ℝ}
    {c ρ : ℝ → ℝ} (hs : 1 ≤ s) (hρ : ∀ r, 0 < ρ r)
    (hFm : ∀ r, Measurable fun p : Ω × Vec d => F r p.1 p.2)
    (hJm : ∀ r, Measurable fun p : Ω × Vec d => J r p.1 p.2)
    (hF : ∀ᶠ r in atTop, ∀ a z, |F r a z| ≤ M) (hJ : ∀ᶠ r in atTop, ∀ a z, |J r a z| ≤ M)
    (hD : ∀ᶠ r in atTop, ∀ z,
      OsBound P (fun a => |F r a z - ∫ y, heatKernel z (ρ r) y * J r a y|) s (c r))
    (hc : Tendsto (fun r => r ^ ((d : ℝ) / 2) * c r) atTop (𝓝 0))
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    TendstoInMeasure P (fun r a => weightedFluct526 P (F r) r f a -
      r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
        ∫ y, weight526 f r (ρ r ^ 2) y * centered526 P (J r) a y)) atTop 0 := by
  set D : ℝ → Ω → ℝ := fun r a => (∫ x, f x * F r a (r • x)) -
    (r ^ d)⁻¹ * ∫ y, weight526 f r (ρ r ^ 2) y * J r a y with hDdef
  have heq : ∀ r, 0 < r → (∀ a z, |F r a z| ≤ M) → (∀ a z, |J r a z| ≤ M) → ∀ a,
      weightedFluct526 P (F r) r f a - r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
        ∫ y, weight526 f r (ρ r ^ 2) y * centered526 P (J r) a y) =
      r ^ ((d : ℝ) / 2) * (D r a - ∫ a', D r a' ∂P) := fun r hr hFr hJr a =>
    weightedFluct526_sub_eq_centered (P := P) (hFm r) (hJm r) hFr hJr hf
      (integrable_weight526 hfm hf hr (pow_pos (hρ r) 2)) r a
  rcases (integral_nonneg (f := fun x => |f x|) fun x => abs_nonneg (f x)).lt_or_eq
    with hf0 | hf0
  swap
  · have hae : f =ᵐ[volume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) hf.abs).1
        hf0.symm] with x hx
      simpa using hx
    have hD0 : ∀ r, 0 < r → (∀ a z, |J r a z| ≤ M) → ∀ a, D r a = 0 := by
      intro r hr hJr a
      have hJa : Measurable (J r a) := (hJm r).comp (measurable_const.prodMk measurable_id)
      simp only [hDdef]
      rw [← integral_mul_heatAverage_eq_weight526 hfm hf hJa (hJr a) hr (hρ r),
        integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]),
        integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]), sub_zero]
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hF, hJ] with r hr hFr hJr
    have hempty : {a | ε ≤ ‖weightedFluct526 P (F r) r f a -
        r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
          ∫ y, weight526 f r (ρ r ^ 2) y * centered526 P (J r) a y) - (0 : Ω → ℝ) a‖} = ∅ := by
      ext a
      simp [heq r hr hFr hJr a, hD0 r hr hJr, not_le.2 hε]
    rw [hempty, measure_empty]
  set A : ℝ := ∫ x, |f x| with hA
  refine tendstoInMeasure_of_osBound_526 (s := s) (by linarith)
    (Y := fun r a => r ^ ((d : ℝ) / 2) * |D r a|)
    (θ := fun r => r ^ ((d : ℝ) / 2) * (lemmaA4Const s * (c r * A)))
    (b := fun r => r ^ ((d : ℝ) / 2) * (2 * (lemmaA4Const s * (c r * A)))) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hD, hF, hJ] with r hr hDr hFr hJr
    intro a
    have hO : OsBound P (fun a => |D r a|) s (lemmaA4Const s * (c r * A)) :=
      (osBound_step345_526 (hρ r) (hFm r) (hJm r) hFr hJr hDr hfm hf hf0 hr
        (L := 1) one_pos).2
    have hE := (hO.integrable_and_integral_le hs fun _ => abs_nonneg _).2
    have hpos : 0 ≤ r ^ ((d : ℝ) / 2) := Real.rpow_nonneg hr.le _
    rw [heq r hr hFr hJr a, abs_mul, abs_of_nonneg hpos, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) hpos
    exact abs_integral_le_integral_abs.trans hE
  · filter_upwards [eventually_gt_atTop 0, hD, hF, hJ] with r hr hDr hFr hJr
    exact (osBound_step345_526 (hρ r) (hFm r) (hJm r) hFr hJr hDr hfm hf hf0 hr
      (L := 1) one_pos).2.const_mul (Real.rpow_pos_of_pos hr _)
  · have h := hc.const_mul (lemmaA4Const s * A)
    rw [mul_zero] at h
    exact h.congr fun r => by ring
  · have h := hc.const_mul (2 * lemmaA4Const s * A)
    rw [mul_zero] at h
    exact h.congr fun r => by ring

/-- A centered `𝒪_s` family with scale tending to zero tends to zero in probability
(Lemma A.1 through `CenteredOsBound.osBound_abs`). -/
theorem tendstoInMeasure_of_centeredOsBound_526 {X : ℝ → Ω → ℝ} {s : ℝ} {θ : ℝ → ℝ}
    (hX : ∀ᶠ r in atTop, CenteredOsBound P (X r) s (θ r)) (hθ : Tendsto θ atTop (𝓝 0)) :
    TendstoInMeasure P X atTop 0 := by
  obtain ⟨r₀, hr₀⟩ := hX.exists
  have hs : 0 < s := by linarith [(hr₀).2.1]
  refine tendstoInMeasure_of_osBound_526 (s := s) hs (Y := fun r a => |X r a|)
    (θ := fun r => (8 : ℝ) ^ s⁻¹ * (4 * θ r)) (b := fun _ => 0)
    (Eventually.of_forall fun r a => by simp) ?_ ?_ tendsto_const_nhds
  · filter_upwards [hX] with r hr
    exact hr.osBound_abs
  · simpa using (hθ.const_mul 4).const_mul ((8 : ℝ) ^ s⁻¹)

/-- `r^{-d/2} K (r^d A)^{1/2} = K A^{1/2}` for `r > 0`, `A ≥ 0`. -/
theorem rpow_neg_half_mul_sqrt_526 {r : ℝ} (hr : 0 < r) (K A : ℝ) :
    r ^ (-(d : ℝ) / 2) * (K * Real.sqrt (r ^ d * A)) = K * Real.sqrt A := by
  have h1 : r ^ (-(d : ℝ) / 2) * Real.sqrt (r ^ d) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    have e : -(d : ℝ) / 2 + (d : ℝ) * (1 / 2) = 0 := by ring
    rw [e, Real.rpow_zero]
  rw [Real.sqrt_mul (pow_nonneg hr.le d)]
  calc r ^ (-(d : ℝ) / 2) * (K * (Real.sqrt (r ^ d) * Real.sqrt A))
      = K * Real.sqrt A * (r ^ (-(d : ℝ) / 2) * Real.sqrt (r ^ d)) := by ring
    _ = K * Real.sqrt A := by rw [h1, mul_one]

/-- **The tails of the series of Lemma A.12 are small** (the hypothesis `htail` of
`isNearGaussian_tsum_526`): under the hypotheses of `centeredOsBound_tsum_cells_526`, for every
`ε > 0` there is a finite `G₀` such that `Σ_k X_k - Σ_{k ∈ G} X_k = 𝒪_s(ε)` for all `G ⊇ G₀`.
The summands in `G` are replaced by zero (with the scale `τ θ_k`, `τ` small) and Lemma A.12 is
applied to the rest. -/
theorem centeredOsBound_tsum_sub_sum_526 {F : Set (Vec d) → MeasurableSpace Ω}
    (hF : HasUnitRange P F) (hmono : Monotone F) {L : ℝ} (hL : 1 ≤ L)
    {U : (Fin d → ℤ) → Set (Vec d)} (hU : ∀ k, MeasurableSet (U k))
    (hUc : ∀ k, ∀ x ∈ U k, ∀ i, |x i - L * k i| < L)
    {X : (Fin d → ℤ) → Ω → ℝ} {s : ℝ} {θ : (Fin d → ℤ) → ℝ}
    (hXloc : ∀ k, Measurable[F (U k)] (X k)) (hX : ∀ k, CenteredOsBound P (X k) s (θ k))
    (hθ : Summable fun k => θ k ^ 2) (hsum : ∀ ω, Summable fun k => X k ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G₀ : Finset (Fin d → ℤ), ∀ G : Finset (Fin d → ℤ), G₀ ⊆ G →
      CenteredOsBound P (fun ω => ∑' k, X k ω - ∑ k ∈ G, X k ω) s ε := by
  classical
  set T : ℝ := ∑' k, θ k ^ 2 with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun k => sq_nonneg _
  set K : ℝ := 2 * 4 ^ d with hK
  have hK0 : 0 < K := by positivity
  set κ : ℝ := ε ^ 2 / K / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨G₀, hG₀⟩ := Filter.eventually_atTop.1
    (hθ.hasSum.eventually (Ioi_mem_nhds (by linarith : T - κ < T)))
  refine ⟨G₀, fun G hG => ?_⟩
  have hGT : T - κ < ∑ k ∈ G, θ k ^ 2 := hG₀ G hG
  set τ : ℝ := Real.sqrt (κ / (T + 1)) with hτ
  have hτ0 : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ2 : τ ^ 2 = κ / (T + 1) := Real.sq_sqrt (by positivity)
  have hs := (hX 0).2.1
  have hs2 := (hX 0).2.2.1
  set X' : (Fin d → ℤ) → Ω → ℝ := fun k ω => X k ω - if k ∈ G then X k ω else 0 with hX'
  set θ' : (Fin d → ℤ) → ℝ := fun k => if k ∈ G then τ * θ k else θ k with hθ'
  have hX'in : ∀ k ∈ G, X' k = fun _ => 0 := fun k hk => by
    funext ω
    simp [hX', hk]
  have hX'out : ∀ k ∉ G, X' k = X k := fun k hk => by
    funext ω
    simp [hX', hk]
  have hX'b : ∀ k, CenteredOsBound P (X' k) s (θ' k) := by
    intro k
    by_cases hk : k ∈ G
    · rw [hX'in k hk]
      simp only [hθ', hk, ↓reduceIte]
      exact centeredOsBound_zero' hs hs2 (mul_pos hτ0 (hX k).2.2.2.1)
    · rw [hX'out k hk]
      simp only [hθ', hk, ↓reduceIte]
      exact hX k
  have hX'loc : ∀ k, Measurable[F (U k)] (X' k) := by
    intro k
    by_cases hk : k ∈ G
    · rw [hX'in k hk]
      exact measurable_const
    · rw [hX'out k hk]
      exact hXloc k
  have hsq : ∀ k, θ' k ^ 2 ≤ τ ^ 2 * θ k ^ 2 + (if k ∈ G then 0 else θ k ^ 2) := by
    intro k
    by_cases hk : k ∈ G
    · simp [hθ', hk, mul_pow]
    · simp only [hθ', hk, ↓reduceIte]
      nlinarith [sq_nonneg τ, sq_nonneg (θ k)]
  have hfinS : Summable fun k => if k ∈ G then θ k ^ 2 else 0 :=
    (hasSum_sum_of_ne_finset_zero (s := G) fun k hk => by simp [hk]).summable
  have hind : Summable fun k => if k ∈ G then 0 else θ k ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hθ
    · split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    · split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hind_eq : ∑' k, (if k ∈ G then 0 else θ k ^ 2) = T - ∑ k ∈ G, θ k ^ 2 := by
    have h1 : (fun k => if k ∈ G then 0 else θ k ^ 2) =
        fun k => θ k ^ 2 - if k ∈ G then θ k ^ 2 else 0 := by
      funext k
      split_ifs <;> ring
    rw [h1, hθ.tsum_sub hfinS, tsum_eq_sum (f := fun k => if k ∈ G then θ k ^ 2 else 0) (s := G)
      fun k hk => ite_eq_right_of_eq_false _ _ (eq_false hk)]
    exact congrArg _ (Finset.sum_congr rfl fun k hk => ite_eq_left_of_eq_true _ _ (eq_true hk))
  have hθ'sum : Summable fun k => θ' k ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hsq ((hθ.mul_left (τ ^ 2)).add hind)
  have hbound : ∑' k, θ' k ^ 2 ≤ 2 * κ := by
    have hTT : κ / (T + 1) * T ≤ κ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc ∑' k, θ' k ^ 2
        ≤ ∑' k, (τ ^ 2 * θ k ^ 2 + if k ∈ G then 0 else θ k ^ 2) :=
          hθ'sum.tsum_le_tsum hsq ((hθ.mul_left _).add hind)
      _ = τ ^ 2 * T + (T - ∑ k ∈ G, θ k ^ 2) := by
          rw [(hθ.mul_left _).tsum_add hind, tsum_mul_left, hind_eq]
      _ ≤ 2 * κ := by
          rw [hτ2]
          linarith
  have hfinX : ∀ ω, Summable fun k => if k ∈ G then X k ω else 0 := fun ω =>
    (hasSum_sum_of_ne_finset_zero (s := G) fun k hk => by simp [hk]).summable
  have hpath : ∀ ω, Summable fun k => X' k ω := fun ω => (hsum ω).sub (hfinX ω)
  have hA := centeredOsBound_tsum_cells_526 hF hmono hL hU hUc hX'loc hX'b hθ'sum hpath
  have heq : (fun ω => ∑' k, X' k ω) = fun ω => ∑' k, X k ω - ∑ k ∈ G, X k ω := by
    funext ω
    simp only [hX']
    rw [(hsum ω).tsum_sub (hfinX ω), tsum_eq_sum (f := fun k => if k ∈ G then X k ω else 0)
      (s := G) fun k hk => ite_eq_right_of_eq_false _ _ (eq_false hk)]
    exact congrArg _ (Finset.sum_congr rfl fun k hk => ite_eq_left_of_eq_true _ _ (eq_true hk))
  rw [heq] at hA
  refine hA.mono_scale ?_
  calc Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑' k, θ' k ^ 2)
      ≤ Real.sqrt K * Real.sqrt (2 * κ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)
    _ = ε := by
        rw [← Real.sqrt_mul hK0.le, hκ, show K * (2 * (ε ^ 2 / K / 2)) = ε ^ 2 by
          field_simp, Real.sqrt_sq hε.le]

end Fluct

section Localization

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ} {s δ γ α σ θ C₀ C' : ℝ}

/-- `r^{d/2} K (r^η)^{-γ} → 0` when `ηγ > d/2`. -/
theorem tendsto_rpow_half_mul_rpow_neg_526 {η γ : ℝ} (hηγ : (d : ℝ) / 2 < η * γ) (K : ℝ) :
    Tendsto (fun r : ℝ => r ^ ((d : ℝ) / 2) * (K * (r ^ η) ^ (-γ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.2 hηγ)).const_mul K
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← Real.rpow_mul hr.le, mul_left_comm, ← Real.rpow_add hr]
  congr 2
  ring

/-- **Step 1 of the proof of Theorem 5.26 at a polarization point** ((5.85)): the weighted
fluctuations of the version `J₁(·, r^η, v_b, v'_b)` and of `9 J₁^{(δ)}(·, r^η, v_b/3, v'_b/3)`
differ by a quantity tending to zero in probability, for `ηγ > d/2`. The version is
`9 J₁(·, r^η, v_b/3, v'_b/3)` since it is a quadratic form (`quadFormValue_eq_nine_mul`), and
(5.85) at `(v_b/3, v'_b/3)` is `osBound_abs_heatVersion_sub_familyJ1`. -/
theorem tendstoInMeasure_weightedFluct526_version_sub_familyJ1 (hs : 1 ≤ s) (hΛ : 0 ≤ Λ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hW : IsLocalization P s δ γ α σ θ C₀ C' W) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η : ℝ} (hη : 0 < η) (hηγ : (d : ℝ) / 2 < η * γ) (l : Fin (polarCount d))
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    TendstoInMeasure P (fun r a =>
      weightedFluct526 P (fun a z => V a (z, r ^ η, pairFst (polarPoint l),
        pairSnd (polarPoint l))) r f a -
      weightedFluct526 P (fun a z => 9 * familyJ1 W a z (r ^ η) (polarP3 l) (polarQ3 l)) r f a)
      atTop 0 := by
  have hsq : ∀ v : Vec d, euclideanNorm v < 1 → euclideanSq v ≤ 1 := fun v hv => by
    unfold euclideanNorm at hv
    have h0 := euclideanSq_nonneg v
    have := Real.sqrt_lt' one_pos |>.mp hv
    linarith
  have hp : euclideanNorm (polarP3 l) < 1 := norm_pairFst_polarPoint_lt l
  have hq : euclideanNorm (polarQ3 l) < 1 := norm_pairSnd_polarPoint_lt l
  have hV9 : ∀ a x t, 0 < t → V a (x, t, pairFst (polarPoint l), pairSnd (polarPoint l)) =
      9 * V a (x, t, polarP3 l, polarQ3 l) := fun a x t ht => by
    simp only [polarP3, polarQ3]
    rw [hVq a x _ ht, hVq a x _ ht ((3 : ℝ)⁻¹ • _), quadFormValue_eq_nine_mul]
  have hVk3 : ∀ a x t, 0 < t → |V a (x, t, polarP3 l, polarQ3 l)| ≤ Λ + 1 := by
    intro a x t ht
    obtain ⟨h0, h1⟩ := hVb a x t ht (polarP3 l) (polarQ3 l)
    have := hsq _ hp
    have := hsq _ hq
    rw [abs_of_nonneg h0]
    nlinarith
  have h9 : (0 : ℝ) < 9 := by norm_num
  set K : ℝ := max (9 * (Λ + 1)) (9 * (linearCoefficient d Λ (polarP3 l) (polarQ3 l) ^ 2 / 2))
  refine tendstoInMeasure_weightedFluct526_sub (M := K) hs
    (c := fun r => 9 * C' * (r ^ η) ^ (-γ)) (fun r => measurable_heatVersion hVm _ _ _)
    (fun r => (measurable_familyJ1_prod hΛ hσ hθ hC₀ W _ _ _).const_mul 9) ?_ ?_ ?_
    (tendsto_rpow_half_mul_rpow_neg_526 hηγ (9 * C')) hfm hf
  · filter_upwards [eventually_gt_atTop 0] with r hr a z
    have ht := Real.rpow_pos_of_pos hr η
    rw [hV9 a z _ ht, abs_mul, abs_of_pos h9]
    exact (mul_le_mul_of_nonneg_left (hVk3 a z _ ht) h9.le).trans (le_max_left _ _)
  · refine Eventually.of_forall fun r a z => ?_
    rw [abs_mul, abs_of_pos h9]
    exact (mul_le_mul_of_nonneg_left (abs_familyJ1_le hΛ W a z _ _ _) h9.le).trans
      (le_max_right _ _)
  · filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop 2] with r hr z
    have ht : 0 < r ^ η := by linarith
    have h := (osBound_abs_heatVersion_sub_familyJ1 hΛ hσ hθ hC₀ W hW hVm hV hr hp hq z).const_mul
      h9
    rw [← mul_assoc] at h
    refine h.of_le ?_ fun a => le_of_eq ?_
    · exact (((measurable_heatVersion hVm _ _ _).sub
        ((measurable_familyJ1_prod hΛ hσ hθ hC₀ W _ _ _).const_mul 9)).abs).comp
        (measurable_id.prodMk measurable_const)
    · rw [hV9 a z _ ht, ← mul_sub, abs_mul, abs_of_pos h9]

end Localization

section Decomposition

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- **The decomposition of step 9 (c)**, pathwise ((5.122), then (5.124) and (5.125) on each
cell): with `g = weight526 f r t`, the cubes `□_L(Lk)` and their trimmings `□̃_k` of width `w`,
`∫_{□(Lk)} g J̄ = ∫_{□(Lk)} (g - g(Lk)) J̄ + g(Lk) ∫_{□_L(Lk) \ □̃_k} J̄ + g(Lk) ∫_{□̃_k} J̄`.
When the series of the first two terms (`cellDiff526`, `frameTerm526`) converge, the series of
the trimmed blocks converges to `∫ g J̄` minus their sums. -/
theorem hasSum_trimmedTerm526 (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (P : Measure (CoefficientField d Λ))
    [IsProbabilityMeasure P] {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    {r t t₁ L w : ℝ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L) (hw : 0 ≤ w) (p q : Vec d)
    (a : CoefficientField d Λ)
    (hcs : Summable fun k => cellDiff526 P W f r t t₁ L p q k a)
    (hfs : Summable fun k => frameTerm526 P W f r t t₁ L w p q k a) :
    HasSum (fun k => weight526 f r t (L • latticeShift k) *
        ∫ y in trimmedCube (L • latticeShift k) L w, centeredJ1 P W t₁ p q a y)
      ((∫ y, weight526 f r t y * centeredJ1 P W t₁ p q a y) -
        ((∑' k, cellDiff526 P W f r t t₁ L p q k a) +
          ∑' k, frameTerm526 P W f r t t₁ L w p q k a)) := by
  set g : Vec d → ℝ := weight526 f r t with hgdef
  set J : Vec d → ℝ := centeredJ1 P W t₁ p q a with hJdef
  have hg : Integrable g := integrable_weight526 hfm hf hr ht
  have hJm : Measurable J :=
    ((measurable_familyJ1_prod hΛ hσ hθ hC₀ W t₁ p q).comp
      (measurable_const.prodMk measurable_id)).sub
      (measurable_integral_familyJ1 hΛ hσ hθ hC₀ W t₁ p q P)
  have hgJ : Integrable fun y => g y * J y :=
    hg.mul_bdd hJm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact abs_centeredJ1_le_526 hΛ W P t₁ p q a y)
  have hcell : ∀ k : LatticeIndex d, volume (latticeCell L k) < ⊤ := fun k => by
    rw [volume_latticeCell hL]
    exact ENNReal.ofReal_lt_top
  have hk : ∀ k, ∫ y in latticeCell L k, g y * J y =
      cellDiff526 P W f r t t₁ L p q k a + frameTerm526 P W f r t t₁ L w p q k a +
        g (L • latticeShift k) * ∫ y in trimmedCube (L • latticeShift k) L w, J y := by
    intro k
    have hJc : IntegrableOn J (latticeCell L k) :=
      integrableOn_centeredJ1 hΛ hσ hθ hC₀ W P t₁ p q a (hcell k)
    have hJq : IntegrableOn J (cube (L • latticeShift k) L) :=
      integrableOn_centeredJ1 hΛ hσ hθ hC₀ W P t₁ p q a (volume_cube_lt_top _ _)
    have e : ∫ y in latticeCell L k, (g y - g (L • latticeShift k)) * J y =
        (∫ y in latticeCell L k, g y * J y) -
          g (L • latticeShift k) * ∫ y in latticeCell L k, J y := by
      rw [← integral_const_mul, ← integral_sub hgJ.integrableOn (hJc.const_mul _)]
      exact setIntegral_congr_fun (measurableSet_latticeCell L k) fun y _ => by ring
    rw [cellDiff526, frameTerm526, setIntegral_sdiff (measurableSet_trimmedCube _ _ _) hJq
      (trimmedCube_subset_cube _ hw), setIntegral_congr_set (cube_ae_eq_latticeCell_526 hL k)]
    rw [e]
    ring
  have h2 := (hasSum_integral_latticeCell_of_pos hgJ hL).sub (hcs.hasSum.add hfs.hasSum)
  convert h2 using 1
  funext k
  rw [hk k]
  ring

end Decomposition

section Negligible

variable {Λ δ γ α σ θ C₀ C' : ℝ}

/-- **(5.124) is negligible**: along parameters `t(r)`, `t₁(r)`, `L(r)` satisfying the
hypotheses of `exists_centeredOsBound_tsum_cellDiff526` for large `r`, with `L/√t → 0`, the
series of the cell terms converges for every field and `r^{-d/2} Σ_k cellDiff526 → 0` in
probability (its scale is `C (L/√t) (∫ f²)^{1/2}`). -/
theorem tendstoInMeasure_tsum_cellDiff526 {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1)
    {f : Vec d → ℝ} (hfm : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (hf : Integrable f)
    (hf0 : 0 < ∫ x, |f x|) {t t₁ L : ℝ → ℝ}
    (hpar : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ η ≤ t₁ r ∧ t₁ r ≤ L r ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ (d : ℝ) * L r ^ 2 ≤ t r)
    (hLt : Tendsto (fun r => L r / Real.sqrt (t r)) atTop (𝓝 0)) :
    (∀ᶠ r in atTop, ∀ a, Summable fun k => cellDiff526 P W f r (t r) (t₁ r) (L r) p q k a) ∧
      TendstoInMeasure P (fun r a =>
        r ^ (-(d : ℝ) / 2) * ∑' k, cellDiff526 P W f r (t r) (t₁ r) (L r) p q k a) atTop 0 := by
  obtain ⟨C, -, hB⟩ := exists_centeredOsBound_tsum_cellDiff526 hd hΛ hw hc
  have hB' : ∀ᶠ r in atTop, 0 < r ∧
      (∀ a, Summable fun k => cellDiff526 P W f r (t r) (t₁ r) (L r) p q k a) ∧
      CenteredOsBound P (fun a => ∑' k, cellDiff526 P W f r (t r) (t₁ r) (L r) p q k a) s
        (C * (L r / Real.sqrt (t r)) * Real.sqrt (r ^ d * ∫ x, f x ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0, hpar] with r hr hpr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpr
    exact ⟨hr, hB P hP W hW p q hp hq f hfm hf1 hf hf0 r (t r) (t₁ r) (L r) hr h1 h2 h3 h4 h5 h6⟩
  refine ⟨hB'.mono fun r h => h.2.1, tendstoInMeasure_of_centeredOsBound_526 (s := s)
    (θ := fun r => C * (L r / Real.sqrt (t r)) * Real.sqrt (∫ x, f x ^ 2)) ?_ ?_⟩
  · filter_upwards [hB'] with r hrh
    obtain ⟨hr, -, h⟩ := hrh
    have h2 := h.const_mul (Real.rpow_pos_of_pos hr (-(d : ℝ) / 2))
    rwa [rpow_neg_half_mul_sqrt_526 hr] at h2
  · simpa using (hLt.const_mul C).mul_const (Real.sqrt (∫ x, f x ^ 2))

/-- **(5.125) is negligible**: along parameters `t(r)`, `t₁(r)`, `L(r) → ∞`, `w(r)` satisfying
the hypotheses of `exists_centeredOsBound_tsum_frameTerm526` for large `r`, with `β < 1`, the
series of the frame terms converges for every field and `r^{-d/2} Σ_k frameTerm526 → 0` in
probability (its scale is `C L^{-(1-β)/2} (∫ f²)^{1/2}`). -/
theorem tendstoInMeasure_tsum_frameTerm526 {s η β : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1)
    {f : Vec d → ℝ} (hfm : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (hf : Integrable f)
    (hf0 : 0 < ∫ x, |f x|) {t t₁ L w : ℝ → ℝ}
    (hpar : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ (β * η) ≤ t₁ r ∧
      t₁ r ≤ L r ^ (β / (1 + δ)) ∧ 2 * w r ≤ L r ^ β ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ L r ^ 2 ≤ 4 * t r)
    (hL : Tendsto L atTop atTop) :
    (∀ᶠ r in atTop, ∀ a, Summable fun k =>
        frameTerm526 P W f r (t r) (t₁ r) (L r) (w r) p q k a) ∧
      TendstoInMeasure P (fun r a => r ^ (-(d : ℝ) / 2) *
        ∑' k, frameTerm526 P W f r (t r) (t₁ r) (L r) (w r) p q k a) atTop 0 := by
  obtain ⟨C, -, hB⟩ := exists_centeredOsBound_tsum_frameTerm526 hd hΛ hw hβ0 hβ1.le hc
  have hB' : ∀ᶠ r in atTop, 0 < r ∧
      (∀ a, Summable fun k => frameTerm526 P W f r (t r) (t₁ r) (L r) (w r) p q k a) ∧
      CenteredOsBound P (fun a => ∑' k, frameTerm526 P W f r (t r) (t₁ r) (L r) (w r) p q k a) s
        (C * L r ^ (-((1 - β) / 2)) * Real.sqrt (r ^ d * ∫ x, f x ^ 2)) := by
    filter_upwards [eventually_gt_atTop 0, hpar] with r hr hpr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpr
    exact ⟨hr, hB P hP W hW p q hp hq f hfm hf1 hf hf0 r (t r) (t₁ r) (L r) (w r) hr h1 h2 h3 h4
      h5 h6 h7⟩
  refine ⟨hB'.mono fun r h => h.2.1, tendstoInMeasure_of_centeredOsBound_526 (s := s)
    (θ := fun r => C * L r ^ (-((1 - β) / 2)) * Real.sqrt (∫ x, f x ^ 2)) ?_ ?_⟩
  · filter_upwards [hB'] with r hrh
    obtain ⟨hr, -, h⟩ := hrh
    have h2 := h.const_mul (Real.rpow_pos_of_pos hr (-(d : ℝ) / 2))
    rwa [rpow_neg_half_mul_sqrt_526 hr] at h2
  · have hLβ : Tendsto (fun r => L r ^ (-((1 - β) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - β) / 2)).comp hL
    simpa using (hLβ.const_mul C).mul_const (Real.sqrt (∫ x, f x ^ 2))

end Negligible

section LatticeBounds

/-- For `|f| ≤ 1`, `∫ |f(x/r)| Φ(s, x - z) dx ≤ 1`. -/
theorem integral_abs_comp_mul_heat_le_one_526 {f : Vec d → ℝ} (hf1 : ∀ x, |f x| ≤ 1)
    (hf : Integrable f) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z : Vec d) :
    ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel s (x - z) ≤ 1 := by
  have hfr : Integrable fun x : Vec d => f (r⁻¹ • x) := hf.comp_smul (inv_ne_zero hr.ne')
  have hK : Integrable fun x : Vec d => euclideanHeatKernel s (x - z) :=
    (integrable_euclideanHeatKernel hs).comp_sub_right z
  calc ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel s (x - z)
      ≤ ∫ x, euclideanHeatKernel s (x - z) :=
        integral_mono (integrable_abs_mul_heat_526 hfr hs z) hK fun x =>
          mul_le_of_le_one_left (euclideanHeatKernel_nonneg hs.le _) (hf1 _)
    _ = 1 := by
        rw [integral_sub_right_eq_self (μ := volume) (fun w => euclideanHeatKernel s w) z]
        exact integral_euclideanHeatKernel hs

/-- **The lattice bounds of the vector weight** `g_b = weight526 f_b r t` at the cube centers:
`I_b(k) = ∫ |f_b(x/r)| Φ(t, x - Lk) dx` bounds `|g_b(Lk)|`, lies in `[0, 1]` for `|f_b| ≤ 1`, and
`m_k = Σ_b I_b(k)` is summable, with `Σ_k m_k² ≤ n (e⁵/L)^d r^d Σ_b ∫ |f_b|` for `L² ≤ 4t`. -/
theorem latticeBound_weight526 {n : ℕ} {f : Fin n → Vec d → ℝ} (hf1 : ∀ b x, |f b x| ≤ 1)
    (hf : ∀ b, Integrable (f b)) {r t L : ℝ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (hLt : L ^ 2 ≤ 4 * t) :
    (∀ b k, |weight526 (f b) r t (L • latticeShift k)| ≤
        ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k)) ∧
    (∀ k, ∑ b, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) ≤ n) ∧
    Summable (fun k : LatticeIndex d =>
      ∑ b, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k)) ∧
    Summable (fun k : LatticeIndex d =>
      (∑ b, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k)) ^ 2) ∧
    ∑' k : LatticeIndex d,
        (∑ b, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k)) ^ 2 ≤
      n * ((Real.exp 5 / L) ^ d * (r ^ d * ∑ b, ∫ x, |f b x|)) := by
  set I : Fin n → LatticeIndex d → ℝ := fun b k =>
    ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) with hIdef
  have hI0 : ∀ b k, 0 ≤ I b k := fun b k =>
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg ht.le _)
  have hI1 : ∀ b k, I b k ≤ 1 := fun b k =>
    integral_abs_comp_mul_heat_le_one_526 (hf1 b) (hf b) hr ht _
  have hIs : ∀ b, Summable (I b) ∧ ∑' k, I b k ≤ (Real.exp 5 / L) ^ d * (r ^ d * ∫ x, |f b x|) := by
    intro b
    obtain ⟨h1, h2⟩ := summable_and_tsum_integral_heat_lattice_le_526 hL ht hLt
      ((hf b).comp_smul (inv_ne_zero hr.ne'))
    refine ⟨h1, h2.trans_eq ?_⟩
    have hsub := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => |f b x|) hr.le
    rw [Module.finrank_fin_fun, smul_eq_mul] at hsub
    rw [hsub]
  have hsq : ∀ k, (∑ b, I b k) ^ 2 ≤ n * ∑ b, I b k := fun k => by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (Nat.cast_nonneg _)
    rw [sq]
    exact mul_le_of_le_one_left (hI0 b k) (hI1 b k)
  have hsumI : Summable fun k => ∑ b, I b k := summable_sum fun b _ => (hIs b).1
  refine ⟨fun b k => abs_weight526_le_526 _ _ ht _, fun k => ?_, hsumI, ?_, ?_⟩
  · calc ∑ b, I b k ≤ ∑ _b : Fin n, (1 : ℝ) := Finset.sum_le_sum fun b _ => hI1 b k
      _ = n := by simp
  · exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) hsq (hsumI.mul_left _)
  · calc ∑' k, (∑ b, I b k) ^ 2 ≤ ∑' k, (n : ℝ) * ∑ b, I b k :=
          (Summable.of_nonneg_of_le (fun k => sq_nonneg _) hsq (hsumI.mul_left _)).tsum_le_tsum
            hsq (hsumI.mul_left _)
      _ = n * ∑ b, ∑' k, I b k := by
          rw [tsum_mul_left, Summable.tsum_finsetSum fun b _ => (hIs b).1]
      _ ≤ n * ∑ b, (Real.exp 5 / L) ^ d * (r ^ d * ∫ x, |f b x|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => (hIs b).2) (Nat.cast_nonneg _)
      _ = n * ((Real.exp 5 / L) ^ d * (r ^ d * ∑ b, ∫ x, |f b x|)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]

end LatticeBounds

section MainSum

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- **The trimmed blocks of step 9 (c) are independent**: the combinations over the cubes
`□_L(Lk)` trimmed by `trimWidth δ t₁ = 2 t₁^{1+δ} + 2` per side depend on the field on separated
sets (`separatedByUnit_trimmedCube`), hence are independent under (P1)-(P2). -/
theorem iIndepFun_trimmedCombo526 (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (hP : LawHypotheses P) {t₁ L : ℝ} (ht₁ : 0 ≤ t₁) (hL : 0 ≤ L)
    {n : ℕ} (c : LatticeIndex d → Fin n → ℝ) (p q : Fin n → Vec d) (A : LatticeIndex d → ℝ) :
    iIndepFun (fun k a => A k * comboIntegral P W t₁ (c k) p q
      (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)) a) P := by
  have hρ : 0 ≤ localizationOuterRadius δ t₁ := Real.rpow_nonneg ht₁ _
  refine iIndepFun_of_localSigma hP (U := fun k => euclideanThickening
      (localizationOuterRadius δ t₁) (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)))
    (fun _ => measurableSet_euclideanThickening _ _) (fun k k' hkk => ?_) fun k => ?_
  · have h := separatedByUnit_trimmedCube (c := (0 : Vec d)) hL hρ hkk
    simp only [zero_add] at h
    exact h
  · exact (measurable_comboIntegral_localSigma hΛ hσ hθ hC₀ W P t₁ (c k) p q
      (measurableSet_trimmedCube _ _ _)).const_mul _

/-- **Scaling of a block of Remark 5.31**: if `R^{-d/2} ∫_S` of the combination with
coefficients `c / m` is `N(ς², l, c')`, then `A ∫_S` of the combination with coefficients `c` is
`N(a² ς², l/|a|, a² c')` with `a = A m R^{d/2}`. -/
theorem isNearGaussian_mul_comboIntegral_526 (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) {n : ℕ} (c : Fin n → ℝ)
    (p q : Fin n → Vec d) (S : Set (Vec d)) {R m A v l c' : ℝ} (hR : 0 < R) (hm : 0 < m)
    (h : IsNearGaussian P (fun a => R ^ (-(d : ℝ) / 2) *
      comboIntegral P W t (fun b => m⁻¹ * c b) p q S a) v l c') :
    IsNearGaussian P (fun a => A * comboIntegral P W t c p q S a)
      ((A * m * R ^ ((d : ℝ) / 2)) ^ 2 * v) (l / |A * m * R ^ ((d : ℝ) / 2)|)
      ((A * m * R ^ ((d : ℝ) / 2)) ^ 2 * c') := by
  have hRR : R ^ ((d : ℝ) / 2) * R ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hR]
    have e : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [e, Real.rpow_zero]
  have e : (fun a => A * comboIntegral P W t c p q S a) = fun a =>
      A * m * R ^ ((d : ℝ) / 2) * (R ^ (-(d : ℝ) / 2) *
        comboIntegral P W t (fun b => m⁻¹ * c b) p q S a) := by
    funext a
    rw [comboIntegral_const_mul_526]
    calc A * comboIntegral P W t c p q S a
        = A * comboIntegral P W t c p q S a * (m * m⁻¹) *
            (R ^ ((d : ℝ) / 2) * R ^ (-(d : ℝ) / 2)) := by
          rw [mul_inv_cancel₀ hm.ne', hRR, mul_one, mul_one]
      _ = _ := by ring
  rw [e]
  exact h.const_mul _

/-- **A block of step 9 (c) is centered `𝒪_s`** (Lemma 5.29 (i) for the combination,
`exists_osBound_abs_comboIntegral_cube`, and Lemma A.9): for coefficients `|c_b| ≤ m`, `m > 0`,
and `A > 0`, `A ∫_{□_R(z)}` of the combination is `𝒪_s(C A m R^{d/2})` (centered), with `C`
depending on the number `n` of points only through the factor `n + 1`. -/
theorem exists_centeredOsBound_mul_comboIntegral_526 {s η C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) {m : ℝ}, 0 < m → (∀ b, |c b| ≤ m) →
      (∀ b, euclideanNorm (p b) < 1) → (∀ b, euclideanNorm (q b) < 1) →
      ∀ R t A : ℝ, 1 ≤ R → 2 ≤ t → R ^ η ≤ t → t ≤ R → 0 < A → ∀ z : Vec d,
      CenteredOsBound P (fun a => A * comboIntegral P W t c p q (cube z R) a) s
        (A * m * R ^ ((d : ℝ) / 2) * ((n + 1) * C)) := by
  obtain ⟨Cb, hCb, hB⟩ := exists_osBound_abs_comboIntegral_cube hd hΛ hw hc
  obtain ⟨C9, hC9, hA9⟩ := exists_centeredOsBound_of_osBound_abs hw.1 hw.2.1.le
  refine ⟨C9 * Cb, by positivity, ?_⟩
  intro P hP W hW n c p q m hm hcm hp hq R t A hR ht ht1 ht2 hA z
  have := hP.1
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hR0 : 0 < R := by linarith
  have hc1 : ∀ b, |m⁻¹ * c b| ≤ 1 := fun b => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm, mul_one]
    exact hcm b
  set X : CoefficientField d Λ → ℝ := fun a =>
    R ^ (-(d : ℝ) / 2) * comboIntegral P W t (fun b => m⁻¹ * c b) p q (cube z R) a with hXdef
  have hXm : Measurable X :=
    (measurable_comboIntegral hΛ0 hσc hθc hC₀c W P t _ p q (measurableSet_cube z R)).const_mul _
  have hX0 : ∫ a, X a ∂P = 0 := by
    rw [integral_const_mul, integral_comboIntegral hΛ0 hσc hθc hC₀c W P t _ p q
      (measurableSet_cube z R) (volume_cube_lt_top z R), mul_zero]
  have hXc := hA9 P X _ hXm (hB P hP W hW _ p q hc1 hp hq R t hR ht ht1 ht2 z) hX0
  have hpos : 0 < A * m * R ^ ((d : ℝ) / 2) := by
    have := Real.rpow_pos_of_pos hR0 ((d : ℝ) / 2)
    positivity
  have h2 := hXc.const_mul hpos
  have hRR : R ^ ((d : ℝ) / 2) * R ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hR0]
    have e : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [e, Real.rpow_zero]
  have e : (fun a => A * m * R ^ ((d : ℝ) / 2) * X a) =
      fun a => A * comboIntegral P W t c p q (cube z R) a := by
    funext a
    simp only [hXdef]
    rw [comboIntegral_const_mul_526]
    calc A * m * R ^ ((d : ℝ) / 2) * (R ^ (-(d : ℝ) / 2) *
          (m⁻¹ * comboIntegral P W t c p q (cube z R) a))
        = A * comboIntegral P W t c p q (cube z R) a * (m * m⁻¹) *
            (R ^ ((d : ℝ) / 2) * R ^ (-(d : ℝ) / 2)) := by ring
      _ = A * comboIntegral P W t c p q (cube z R) a := by
          rw [mul_inv_cancel₀ hm.ne', hRR, mul_one, mul_one]
  rw [e] at h2
  have e2 : A * m * R ^ ((d : ℝ) / 2) * (C9 * ((n + 1) * Cb)) =
      A * m * R ^ ((d : ℝ) / 2) * ((n + 1) * (C9 * Cb)) := by ring
  rwa [e2] at h2

/-- **Step 10 for the trimmed blocks at one scale** ("an immediate generalization of
Lemma 5.28"): let `Y_k = A ∫_{□̃_k}` of the combination with coefficients `c_k`, `|c_k| ≤ m_k`,
`Σ m_k² < ∞`, over the cubes `□_L(Lk)` trimmed by `w = trimWidth δ t₁`, with the hypotheses of
Lemma 5.29 (i) at the side `L - 2w`. If `Σ_k Y_k` converges pathwise and each
`Y_k = N(v_k, l, c_k')` with `Σ v_k`, `Σ c_k'` finite, then for every `ε > 0`,
`Σ_k Y_k = N(Σ v_k, l/2, Σ c_k' + ε)`: the blocks are independent
(`iIndepFun_trimmedCombo526`) and the tails are small (`centeredOsBound_tsum_sub_sum_526`, with
the per-block bound `exists_centeredOsBound_mul_comboIntegral_526`). -/
theorem isNearGaussian_tsum_trimmedCombo526 {s η C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {n : ℕ} {p q : Fin n → Vec d} (hp : ∀ b, euclideanNorm (p b) < 1)
    (hq : ∀ b, euclideanNorm (q b) < 1) {c : LatticeIndex d → Fin n → ℝ}
    {m : LatticeIndex d → ℝ} (hm : ∀ k, 0 < m k) (hcm : ∀ k b, |c k b| ≤ m k)
    (hm2 : Summable fun k => m k ^ 2) {L t₁ A : ℝ} (hA : 0 < A)
    (hL1 : 1 ≤ L - 2 * trimWidth δ t₁) (ht₁ : 2 ≤ t₁)
    (hLη : (L - 2 * trimWidth δ t₁) ^ η ≤ t₁) (ht₁L : t₁ ≤ L - 2 * trimWidth δ t₁)
    (hsum : ∀ a, Summable fun k => A * comboIntegral P W t₁ (c k) p q
      (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)) a)
    {v c' : LatticeIndex d → ℝ} {l : ℝ} (hl : 0 < l) (hv : ∀ k, 0 ≤ v k) (hc' : ∀ k, 0 ≤ c' k)
    (hvs : Summable v) (hcs : Summable c')
    (hN : ∀ k, IsNearGaussian P (fun a => A * comboIntegral P W t₁ (c k) p q
      (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)) a) (v k) l (c' k))
    {ε : ℝ} (hε : 0 < ε) :
    IsNearGaussian P (fun a => ∑' k, A * comboIntegral P W t₁ (c k) p q
        (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)) a)
      (∑' k, v k) (l / 2) (∑' k, c' k + ε) := by
  obtain ⟨C, hC, hB⟩ := exists_centeredOsBound_mul_comboIntegral_526 hd hΛ hw hc
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  set w : ℝ := trimWidth δ t₁ with hwdef
  set ρ : ℝ := localizationOuterRadius δ t₁ with hρdef
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
  have hw0 : w = 2 * ρ + 2 := rfl
  have hL : 1 ≤ L := by linarith
  set R : ℝ := L - 2 * w with hRdef
  set Y : LatticeIndex d → CoefficientField d Λ → ℝ := fun k a =>
    A * comboIntegral P W t₁ (c k) p q (trimmedCube (L • latticeShift k) L w) a with hYdef
  set Θ : LatticeIndex d → ℝ := fun k => A * m k * R ^ ((d : ℝ) / 2) * ((n + 1) * C)
    with hΘdef
  have hcob : ∀ k, CenteredOsBound P (Y k) s (Θ k) := fun k =>
    hB P hP W hW (c k) p q (hm k) (hcm k) hp hq R t₁ A hL1 ht₁ hLη ht₁L hA _
  have hΘsum : Summable fun k => Θ k ^ 2 :=
    (hm2.mul_left ((A * R ^ ((d : ℝ) / 2) * ((n + 1) * C)) ^ 2)).congr fun k => by
      simp only [hΘdef]
      ring
  have hloc : ∀ k, Measurable[localSigma (euclideanThickening ρ
      (trimmedCube (L • latticeShift k) L w))] (Y k) := fun k =>
    (measurable_comboIntegral_localSigma hΛ0 hσc hθc hC₀c W P t₁ (c k) p q
      (measurableSet_trimmedCube _ _ _)).const_mul _
  have hUc : ∀ k : LatticeIndex d,
      ∀ x ∈ euclideanThickening ρ (trimmedCube (L • latticeShift k) L w),
      ∀ i, |x i - L * k i| < L := by
    intro k x hx i
    obtain ⟨y, hy, hxy⟩ := hx
    have h1 := abs_lt.1 ((abs_apply_le_euclideanNorm (x - y) i).trans_lt hxy)
    have h2 := abs_lt.1 (hy i)
    simp only [Pi.sub_apply, Pi.smul_apply, latticeShift, smul_eq_mul] at h1 h2
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hind := iIndepFun_trimmedCombo526 hΛ0 hσc hθc hC₀c W hP (t₁ := t₁) (by linarith)
    (by linarith : (0 : ℝ) ≤ L) c p q (fun _ => A)
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    (measurable_comboIntegral hΛ0 hσc hθc hC₀c W P t₁ (c k) p q
      (measurableSet_trimmedCube _ _ _)).const_mul _
  exact isNearGaussian_tsum_526 hw.1 hw.2.1.le hind hYm hl hv hc' hvs hcs hN
    (fun θ' hθ' => centeredOsBound_tsum_sub_sum_526 hP.hasUnitRange monotone_localSigma hL
      (fun k => measurableSet_euclideanThickening _ _) hUc hloc hcob hΘsum hsum hθ') hε

/-- **Remark 5.31 for the trimmed blocks**: if the blocks of Remark 5.31 at the scale `L`
(`L^{-d/2} ∫_S` of the combination with coefficients `|e| ≤ 1`, for `L^η ≤ t ≤ L^b` and
`□_{L - L^β}(z) ⊆ S ⊆ □_L(z)`) are `N(ς(e)², l, c)`, then for the trimming width `w`,
`2w ≤ L^β`, and coefficients `|c_k| ≤ m_k`, the block `Y_k = A ∫_{□̃_k}` is
`N(a_k² ς(c_k/m_k)², l, a_k² c)` with `a_k = A m_k L^{d/2} ≤ 1`. -/
theorem isNearGaussian_trimmedCombo_of_remark_526 {P : Measure (CoefficientField d Λ)}
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) {n : ℕ} (p q : Fin n → Vec d)
    {ς : (Fin n → ℝ) → ℝ} {L η b β l cc t₁ w A : ℝ} (hL : 0 < L)
    (hrem : ∀ t : ℝ, L ^ η ≤ t → t ≤ L ^ b → ∀ (z : Vec d) (S : Set (Vec d)), MeasurableSet S →
      cube z (L - L ^ β) ⊆ S → S ⊆ cube z L → ∀ e : Fin n → ℝ, (∀ k, |e k| ≤ 1) →
        IsNearGaussian P (fun a => L ^ (-(d : ℝ) / 2) * comboIntegral P W t e p q S a)
          (ς e ^ 2) l cc)
    (ht₁ : L ^ η ≤ t₁) (ht₁b : t₁ ≤ L ^ b) (hw0 : 0 ≤ w) (hwβ : 2 * w ≤ L ^ β)
    {c : LatticeIndex d → Fin n → ℝ} {m : LatticeIndex d → ℝ} (hm : ∀ k, 0 < m k)
    (hcm : ∀ k b, |c k b| ≤ m k) (ha : ∀ k, A * m k * L ^ ((d : ℝ) / 2) ≤ 1) (hA : 0 < A)
    (hl : 0 ≤ l) (k : LatticeIndex d) :
    IsNearGaussian P (fun a => A * comboIntegral P W t₁ (c k) p q
        (trimmedCube (L • latticeShift k) L w) a)
      ((A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * ς (fun b => (m k)⁻¹ * c k b) ^ 2) l
      ((A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * cc) := by
  have hc1 : ∀ b, |(m k)⁻¹ * c k b| ≤ 1 := fun b => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hm k)), inv_mul_le_iff₀ (hm k), mul_one]
    exact hcm k b
  have h := hrem t₁ ht₁ ht₁b (L • latticeShift k) _ (measurableSet_trimmedCube _ _ _)
    (cube_mono _ (by linarith)) (trimmedCube_subset_cube _ hw0) _ hc1
  have h2 := isNearGaussian_mul_comboIntegral_526 (A := A) P W t₁ (c k) p q _ hL (hm k) h
  have hpos : 0 < A * m k * L ^ ((d : ℝ) / 2) := by
    have := Real.rpow_pos_of_pos hL ((d : ℝ) / 2)
    have := hm k
    positivity
  refine h2.mono ?_ le_rfl
  rw [abs_of_pos hpos, le_div_iff₀ hpos]
  exact mul_le_of_le_one_right hl (ha k)

/-- `|∫_S Σ_b c_b J̄₁^{(δ)}(·, t, p_b, q_b)| ≤ Σ_b |c_b| ℓ(p_b, q_b)² |S|`. -/
theorem abs_comboIntegral_le_526 (hΛ : 0 ≤ Λ) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P] (t : ℝ) {n : ℕ}
    (c : Fin n → ℝ) (p q : Fin n → Vec d) {S : Set (Vec d)} (hS : volume S < ⊤)
    (a : CoefficientField d Λ) :
    |comboIntegral P W t c p q S a| ≤
      ∑ b, |c b| * (linearCoefficient d Λ (p b) (q b) ^ 2 * volume.real S) := by
  unfold comboIntegral
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hS fun x _ => by
    rw [Real.norm_eq_abs]
    exact abs_centeredJ1_le_526 hΛ W P t (p b) (q b) a x

theorem sq_rpow_neg_half_526 {x : ℝ} (hx : 0 < x) : (x ^ (-(d : ℝ) / 2)) ^ 2 = (x ^ d)⁻¹ := by
  rw [← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x d,
    ← Real.rpow_neg hx.le]
  congr 1
  push_cast
  ring

theorem sq_rpow_half_526 {x : ℝ} (hx : 0 < x) : (x ^ ((d : ℝ) / 2)) ^ 2 = x ^ d := by
  rw [← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x d]
  congr 1
  push_cast
  ring

/-- **The main sum of step 9 (c) at one scale** (steps 9-10 for the vector weight): with
`g_b = weight526 f_b r t`, the lattice bounds `m_k` of `latticeBound_weight526` and
`A = 9 r^{-d/2}`, if the blocks of Remark 5.31 at the scale `L` are `N(ς(e)², l, c)` with
`ς(e)² ≤ K` for `|e| ≤ 1`, then
`Σ_k A ∫_{□̃_k} Σ_b g_b(Lk) J̄₁^{(δ)}(·, t₁, v_b/3, v'_b/3) = N(Σ_k a_k² ς(g(Lk)/m_k)², l/2,
81 |B| e^{5d} (Σ_b ∫ |f_b|) c + ε)` with `a_k = A m_k L^{d/2}`. -/
theorem isNearGaussian_mainSum526 {s η b β C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {f : Fin (polarCount d) → Vec d → ℝ} (hf1 : ∀ b x, |f b x| ≤ 1) (hf : ∀ b, Integrable (f b))
    {b₀ : Fin (polarCount d)} (hf0 : 0 < ∫ x, |f b₀ x|)
    {ς : (Fin (polarCount d) → ℝ) → ℝ} {K l cc : ℝ}
    (hςK : ∀ e : Fin (polarCount d) → ℝ, (∀ b, |e b| ≤ 1) → ς e ^ 2 ≤ K) (hl : 0 < l)
    (hcc : 0 ≤ cc) {r t t₁ L : ℝ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L) (hLt : L ^ 2 ≤ 4 * t)
    (hrem : ∀ t : ℝ, L ^ η ≤ t → t ≤ L ^ b → ∀ (z : Vec d) (S : Set (Vec d)), MeasurableSet S →
      cube z (L - L ^ β) ⊆ S → S ⊆ cube z L → ∀ e : Fin (polarCount d) → ℝ, (∀ k, |e k| ≤ 1) →
        IsNearGaussian P (fun a => L ^ (-(d : ℝ) / 2) *
          comboIntegral P W t e polarP3 polarQ3 S a) (ς e ^ 2) l cc)
    (ht₁ : L ^ η ≤ t₁) (ht₁b : t₁ ≤ L ^ b) (hwβ : 2 * trimWidth δ t₁ ≤ L ^ β)
    (hL1 : 1 ≤ L - 2 * trimWidth δ t₁) (ht₁2 : 2 ≤ t₁)
    (hLη : (L - 2 * trimWidth δ t₁) ^ η ≤ t₁) (ht₁L : t₁ ≤ L - 2 * trimWidth δ t₁)
    (ha : 9 * r ^ (-(d : ℝ) / 2) * polarCount d * L ^ ((d : ℝ) / 2) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    IsNearGaussian P (fun a => ∑' k, 9 * r ^ (-(d : ℝ) / 2) * comboIntegral P W t₁
        (fun b => weight526 (f b) r t (L • latticeShift k)) polarP3 polarQ3
        (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)) a)
      (∑' k, (9 * r ^ (-(d : ℝ) / 2) *
          (∑ b, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k)) *
          L ^ ((d : ℝ) / 2)) ^ 2 *
        ς (fun b => (∑ b', ∫ x, |f b' (r⁻¹ • x)| *
          euclideanHeatKernel t (x - L • latticeShift k))⁻¹ *
          weight526 (f b) r t (L • latticeShift k)) ^ 2)
      (l / 2) (81 * polarCount d * Real.exp 5 ^ d * (∑ b, ∫ x, |f b x|) * cc + ε) := by
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have := hP.1
  obtain ⟨hgm, hmB, hms, hm2s, hm2le⟩ := latticeBound_weight526 (L := L) hf1 hf hr ht hL hLt
  set I : Fin (polarCount d) → LatticeIndex d → ℝ := fun b k =>
    ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) with hIdef
  set m : LatticeIndex d → ℝ := fun k => ∑ b, I b k with hmdef
  set c : LatticeIndex d → Fin (polarCount d) → ℝ := fun k b =>
    weight526 (f b) r t (L • latticeShift k) with hcdef
  set A : ℝ := 9 * r ^ (-(d : ℝ) / 2) with hAdef
  set w : ℝ := trimWidth δ t₁ with hwdef
  have hI0 : ∀ b k, 0 ≤ I b k := fun b k =>
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg ht.le _)
  have hIm : ∀ b k, I b k ≤ m k := fun b k =>
    Finset.single_le_sum (f := fun b => I b k) (fun b _ => hI0 b k) (Finset.mem_univ b)
  have hm : ∀ k, 0 < m k := fun k =>
    (integral_abs_comp_mul_heat_pos_526 (hf b₀) hf0 hr ht _).trans_le (hIm b₀ k)
  have hcm : ∀ k b, |c k b| ≤ m k := fun k b => (hgm b k).trans (hIm b k)
  have hA : 0 < A := by have := Real.rpow_pos_of_pos hr (-(d : ℝ) / 2); positivity
  have hLd : 0 < L ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  have hak : ∀ k, A * m k * L ^ ((d : ℝ) / 2) ≤ 1 := fun k =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmB k) hA.le) hLd.le).trans ha
  have hw0 : 0 ≤ w := by
    have : 0 ≤ localizationOuterRadius δ t₁ := Real.rpow_nonneg (by linarith) _
    simp only [hwdef, trimWidth]
    linarith
  have hN := isNearGaussian_trimmedCombo_of_remark_526 W polarP3 polarQ3 hL hrem ht₁ ht₁b hw0
    hwβ hm hcm hak hA hl.le
  set G : ℝ := (A * L ^ ((d : ℝ) / 2)) ^ 2 with hGdef
  have hsqk : ∀ k, (A * m k * L ^ ((d : ℝ) / 2)) ^ 2 = G * m k ^ 2 := fun k => by
    simp only [hGdef]; ring
  have hv : ∀ k, 0 ≤ (A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * ς (fun b => (m k)⁻¹ * c k b) ^ 2 :=
    fun k => by positivity
  have hc' : ∀ k, 0 ≤ (A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * cc := fun k => by positivity
  have he1 : ∀ k b, |(m k)⁻¹ * c k b| ≤ 1 := fun k b => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hm k)), inv_mul_le_iff₀ (hm k), mul_one]
    exact hcm k b
  have hvs : Summable fun k =>
      (A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * ς (fun b => (m k)⁻¹ * c k b) ^ 2 := by
    refine Summable.of_nonneg_of_le hv (fun k => ?_) (hm2s.mul_left (G * K))
    rw [hsqk]
    have := hςK _ (he1 k)
    have : 0 ≤ G * m k ^ 2 := by positivity
    nlinarith
  have hcs : Summable fun k => (A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * cc :=
    (hm2s.mul_left (G * cc)).congr fun k => by rw [hsqk]; ring
  -- pathwise summability
  set V : ℝ := ∑ b, linearCoefficient d Λ (polarP3 b) (polarQ3 b) ^ 2 *
    volume.real (trimmedCube (0 : Vec d) L w) with hVdef
  have hvol : ∀ k, volume.real (cube (L • latticeShift k) (L - 2 * w)) =
      volume.real (trimmedCube (0 : Vec d) L w) := fun k => by
    simp only [trimmedCube, measureReal_def]
    rw [toReal_volume_cube _ (by linarith), toReal_volume_cube _ (by linarith)]
  have hsum : ∀ a, Summable fun k => A * comboIntegral P W t₁ (c k) polarP3 polarQ3
      (trimmedCube (L • latticeShift k) L w) a := by
    intro a
    refine Summable.of_norm_bounded (hms.mul_left (A * V)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hA, mul_assoc A V (m k)]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    refine (abs_comboIntegral_le_526 hΛ0 W P t₁ (c k) polarP3 polarQ3
      (volume_cube_lt_top _ _) a).trans ?_
    rw [mul_comm V (m k), hVdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [hvol k]
    exact mul_le_mul_of_nonneg_right (hcm k b) (mul_nonneg (sq_nonneg _) measureReal_nonneg)
  have hmain := isNearGaussian_tsum_trimmedCombo526 hd hΛ hw hc hP W hW
    (p := polarP3) (q := polarQ3) norm_pairFst_polarPoint_lt norm_pairSnd_polarPoint_lt hm hcm
    hm2s hA hL1 ht₁2 hLη ht₁L hsum hl hv hc' hvs hcs hN hε
  refine hmain.mono le_rfl ?_
  -- the constant
  have hG : G * ((Real.exp 5 / L) ^ d * r ^ d) = 81 * Real.exp 5 ^ d := by
    simp only [hGdef, hAdef]
    rw [mul_pow, mul_pow, sq_rpow_neg_half_526 hr, sq_rpow_half_526 hL, div_pow]
    field_simp
    norm_num
  have h1 : ∑' k, (A * m k * L ^ ((d : ℝ) / 2)) ^ 2 * cc = G * cc * ∑' k, m k ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by rw [hsqk]; ring
  rw [h1]
  have h2 : G * cc * ∑' k, m k ^ 2 ≤
      G * cc * (polarCount d * ((Real.exp 5 / L) ^ d * (r ^ d * ∑ b, ∫ x, |f b x|))) :=
    mul_le_mul_of_nonneg_left hm2le (by positivity)
  have h3 : G * cc * (polarCount d * ((Real.exp 5 / L) ^ d * (r ^ d * ∑ b, ∫ x, |f b x|))) =
      81 * polarCount d * Real.exp 5 ^ d * (∑ b, ∫ x, |f b x|) * cc := by
    rw [show (81 : ℝ) * polarCount d * Real.exp 5 ^ d * (∑ b, ∫ x, |f b x|) * cc =
      81 * Real.exp 5 ^ d * (polarCount d * (∑ b, ∫ x, |f b x|) * cc) by ring, ← hG]
    ring
  linarith

/-- `polarCombo` is homogeneous in the coefficients. -/
theorem polarCombo_const_mul_526 (x : ℝ) (e : Fin (polarCount d) → ℝ)
    (M : Fin (d + d) → Fin (d + d) → ℝ) :
    polarCombo (fun b => x * e b) M = x * polarCombo e M := by
  unfold polarCombo
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The variance of a block of the main sum**: if `81 ς(e)² = ∫ polarCombo(e)² dμ` at
`e = c/m` (step 9 (b)), then `(9 r^{-d/2} m L^{d/2})² ς(c/m)² = r^{-d} L^d ∫ polarCombo(c)² dμ`. -/
theorem sq_mul_variance_eq_526 (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))
    {r L m : ℝ} (hr : 0 < r) (hL : 0 < L) (hm : 0 < m) (c : Fin (polarCount d) → ℝ) {ςe : ℝ}
    (h81 : 81 * ςe ^ 2 = ∫ M, polarCombo (fun b => m⁻¹ * c b) M ^ 2 ∂μ) :
    (9 * r ^ (-(d : ℝ) / 2) * m * L ^ ((d : ℝ) / 2)) ^ 2 * ςe ^ 2 =
      (r ^ d)⁻¹ * L ^ d * ∫ M, polarCombo c M ^ 2 ∂μ := by
  simp_rw [polarCombo_const_mul_526, mul_pow] at h81
  rw [integral_const_mul] at h81
  have hm2 : (m⁻¹) ^ 2 * m ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hm.ne', one_pow]
  set I : ℝ := ∫ M, polarCombo c M ^ 2 ∂μ with hI
  calc (9 * r ^ (-(d : ℝ) / 2) * m * L ^ ((d : ℝ) / 2)) ^ 2 * ςe ^ 2
      = (r ^ (-(d : ℝ) / 2)) ^ 2 * m ^ 2 * (L ^ ((d : ℝ) / 2)) ^ 2 * (81 * ςe ^ 2) := by ring
    _ = (r ^ d)⁻¹ * L ^ d * I * ((m⁻¹) ^ 2 * m ^ 2) := by
        rw [h81, sq_rpow_neg_half_526 hr, sq_rpow_half_526 hL]
        ring
    _ = (r ^ d)⁻¹ * L ^ d * I := by rw [hm2, mul_one]

end MainSum

section Riemann

/-- **Step 11 for one weight**: along `t(r)`, `L(r)` with `L² ≤ t`, `d L² ≤ t`, `L/√t → 0` and
`t/r² → 0⁺`, `r^{-d} L^d Σ_k g(Lk)² → ‖f‖₂²` for `g = weight526 f r t`
(`abs_riemannSum_weight526_sub_le` and `tendsto_integral_sq_weight526`). -/
theorem tendsto_riemannSum_sq_weight526 {f : Vec d → ℝ} (hfm : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (hf : MemLp f 2 volume) {t L : ℝ → ℝ}
    (hpar : ∀ᶠ r in atTop, 0 < t r ∧ 0 < L r ∧ L r ^ 2 ≤ t r ∧ d * L r ^ 2 ≤ t r)
    (hLt : Tendsto (fun r => L r / Real.sqrt (t r)) atTop (𝓝 0))
    (hτ : Tendsto (fun r => t r / r ^ 2) atTop (𝓝[>] 0)) :
    (∀ᶠ r in atTop, Summable fun k : LatticeIndex d =>
        weight526 f r (t r) (L r • latticeShift k) ^ 2) ∧
      Tendsto (fun r => (r ^ d)⁻¹ *
        (L r ^ d * ∑' k : LatticeIndex d, weight526 f r (t r) (L r • latticeShift k) ^ 2))
        atTop (𝓝 (∫ x, f x ^ 2)) := by
  have hf2 : Integrable fun x => f x ^ 2 :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  set C0 : ℝ := riemann526Const d * (2 * 2 ^ d + riemann526Const d) * Real.exp 5 ^ d with hC0
  have hR : ∀ᶠ r in atTop, 0 < r ∧
      Summable (fun k : LatticeIndex d => weight526 f r (t r) (L r • latticeShift k) ^ 2) ∧
      |L r ^ d * ∑' k : LatticeIndex d, weight526 f r (t r) (L r • latticeShift k) ^ 2 -
        ∫ y, weight526 f r (t r) y ^ 2| ≤
        C0 * (L r / Real.sqrt (t r)) * (r ^ d * ∫ x, f x ^ 2) := by
    filter_upwards [eventually_gt_atTop 0, hpar] with r hr hp
    obtain ⟨ht, hL, h1, h2⟩ := hp
    obtain ⟨hs, -, hb⟩ := abs_riemannSum_weight526_sub_le hfm hf1 hf2 hr ht hL h1 h2
    exact ⟨hr, hs, hb⟩
  refine ⟨hR.mono fun r h => h.2.1, ?_⟩
  have hI := tendsto_integral_sq_weight526 hfm hf hτ
  have hD : Tendsto (fun r => (r ^ d)⁻¹ *
      (L r ^ d * ∑' k : LatticeIndex d, weight526 f r (t r) (L r • latticeShift k) ^ 2 -
        ∫ y, weight526 f r (t r) y ^ 2)) atTop (𝓝 0) := by
    have hB : Tendsto (fun r => C0 * (L r / Real.sqrt (t r)) * ∫ x, f x ^ 2) atTop (𝓝 0) := by
      simpa using (hLt.const_mul C0).mul_const (∫ x, f x ^ 2)
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [hR] with r h
    obtain ⟨hr, -, hb⟩ := h
    have hrd : 0 < r ^ d := pow_pos hr d
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hrd)]
    calc (r ^ d)⁻¹ * |L r ^ d * ∑' k : LatticeIndex d,
            weight526 f r (t r) (L r • latticeShift k) ^ 2 - ∫ y, weight526 f r (t r) y ^ 2|
        ≤ (r ^ d)⁻¹ * (C0 * (L r / Real.sqrt (t r)) * (r ^ d * ∫ x, f x ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hrd.le)
      _ = C0 * (L r / Real.sqrt (t r)) * ∫ x, f x ^ 2 := by
          field_simp
  simpa using (hI.add hD).congr fun r => by ring

/-- `weight526` is linear in the weight. -/
theorem weight526_linear_526 {f f' : Vec d → ℝ} (hf : Integrable f) (hf' : Integrable f')
    (a a' : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (y : Vec d) :
    weight526 (fun x => a * f x + a' * f' x) r t y =
      a * weight526 f r t y + a' * weight526 f' r t y := by
  have hK : AEStronglyMeasurable (fun x : Vec d => euclideanHeatKernel t (x - y)) volume :=
    ((continuous_euclideanHeatKernel t).measurable.comp
      (measurable_id.sub_const y)).aestronglyMeasurable
  have hKb : ∀ᵐ x ∂(volume : Measure (Vec d)), ‖euclideanHeatKernel t (x - y)‖ ≤
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
    exact euclideanHeatKernel_le_prefactor ht _
  have hi : ∀ {h : Vec d → ℝ}, Integrable h →
      Integrable fun x => h (r⁻¹ • x) * euclideanHeatKernel t (x - y) := fun hh =>
    (hh.comp_smul (inv_ne_zero hr.ne')).mul_bdd hK hKb
  unfold weight526
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi hf).const_mul a)
    ((hi hf').const_mul a')]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- **Step 11 for a product of weights** (polarization of `tendsto_riemannSum_sq_weight526`):
`r^{-d} L^d Σ_k g(Lk) g'(Lk) → ∫ f f'`. -/
theorem tendsto_riemannSum_mul_weight526 {f f' : Vec d → ℝ} (hfm : Measurable f)
    (hf'm : Measurable f') (hf1 : ∀ x, |f x| ≤ 1) (hf'1 : ∀ x, |f' x| ≤ 1)
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (hfi : Integrable f)
    (hf'i : Integrable f') {t L : ℝ → ℝ}
    (hpar : ∀ᶠ r in atTop, 0 < t r ∧ 0 < L r ∧ L r ^ 2 ≤ t r ∧ d * L r ^ 2 ≤ t r)
    (hLt : Tendsto (fun r => L r / Real.sqrt (t r)) atTop (𝓝 0))
    (hτ : Tendsto (fun r => t r / r ^ 2) atTop (𝓝[>] 0)) :
    (∀ᶠ r in atTop, Summable fun k : LatticeIndex d =>
        weight526 f r (t r) (L r • latticeShift k) *
          weight526 f' r (t r) (L r • latticeShift k)) ∧
      Tendsto (fun r => (r ^ d)⁻¹ * (L r ^ d * ∑' k : LatticeIndex d,
        weight526 f r (t r) (L r • latticeShift k) *
          weight526 f' r (t r) (L r • latticeShift k))) atTop (𝓝 (∫ x, f x * f' x)) := by
  set hp : Vec d → ℝ := fun x => (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f' x with hhp
  set hm : Vec d → ℝ := fun x => (1 / 2 : ℝ) * f x + (-1 / 2 : ℝ) * f' x with hhm
  have hb : ∀ (a a' : ℝ), |a| ≤ 1 / 2 → |a'| ≤ 1 / 2 → ∀ x, |a * f x + a' * f' x| ≤ 1 := by
    intro a a' ha ha' x
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha (hf1 x) (abs_nonneg _) (by norm_num)
    have := mul_le_mul ha' (hf'1 x) (abs_nonneg _) (by norm_num)
    linarith
  have h12 : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_pos]
  have h12' : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_neg]
  obtain ⟨hsp, hlp⟩ := tendsto_riemannSum_sq_weight526 (f := hp)
    (((hfm.const_mul _).add (hf'm.const_mul _))) (hb _ _ h12 h12)
    ((hf.const_mul _).add (hf'.const_mul _)) hpar hLt hτ
  obtain ⟨hsm, hlm⟩ := tendsto_riemannSum_sq_weight526 (f := hm)
    (((hfm.const_mul _).add (hf'm.const_mul _))) (hb _ _ h12 h12')
    ((hf.const_mul _).add (hf'.const_mul _)) hpar hLt hτ
  have hpos : ∀ᶠ r in atTop, 0 < r ∧ 0 < t r := by
    filter_upwards [eventually_gt_atTop 0, hpar] with r hr hp'
    exact ⟨hr, hp'.1⟩
  have hid : ∀ᶠ r in atTop, ∀ k : LatticeIndex d,
      weight526 f r (t r) (L r • latticeShift k) * weight526 f' r (t r) (L r • latticeShift k) =
        weight526 hp r (t r) (L r • latticeShift k) ^ 2 -
          weight526 hm r (t r) (L r • latticeShift k) ^ 2 := by
    filter_upwards [hpos] with r h k
    rw [weight526_linear_526 hfi hf'i _ _ h.1 h.2, weight526_linear_526 hfi hf'i _ _ h.1 h.2]
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hid, hsp, hsm] with r h h1 h2
    exact (h1.sub h2).congr fun k => (h k).symm
  · have hsq : ∀ {h : Vec d → ℝ}, MemLp h 2 volume → Integrable fun x => h x ^ 2 := fun hh =>
      (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
    have hpL : MemLp hp 2 volume := (hf.const_mul _).add (hf'.const_mul _)
    have hmL : MemLp hm 2 volume := (hf.const_mul _).add (hf'.const_mul _)
    have hlim : (∫ x, hp x ^ 2) - ∫ x, hm x ^ 2 = ∫ x, f x * f' x := by
      rw [← integral_sub (hsq hpL) (hsq hmL)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hhp, hhm]; ring)
    rw [← hlim]
    refine (hlp.sub hlm).congr' ?_
    filter_upwards [hid, hsp, hsm] with r h h1 h2
    rw [tsum_congr h, h1.tsum_sub h2]
    ring

end Riemann

section GaussianLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The Gaussian limit with converging variances** (steps 10-11 of the proof of Theorem 5.26):
if for every `λ₁` and `c > 0`, eventually `X_r = N(v_r, λ₁, c)`, with `v_r ≥ 0` eventually and
`v_r → σ²`, then `X_r → N(0, σ²)` in law. -/
theorem tendstoInDistribution_gaussianReal_of_isNearGaussian_tendsto_526 {X : ℝ → Ω → ℝ}
    {v : ℝ → ℝ} {σ2 : ℝ} (hX : ∀ r, AEMeasurable (X r) P)
    (h : ∀ l c : ℝ, 0 < c → ∀ᶠ r in atTop, IsNearGaussian P (X r) (v r) l c)
    (hv0 : ∀ᶠ r in atTop, 0 ≤ v r) (hv : Tendsto v atTop (𝓝 σ2)) :
    TendstoInDistribution X atTop id (fun _ => P) (gaussianReal 0 σ2.toNNReal) := by
  have hσ2 : 0 ≤ σ2 := ge_of_tendsto hv hv0
  have hclose : ∀ c : ℝ, 0 < c → ∀ᶠ r in atTop, |v r - σ2| < c := fun c hc =>
    (Metric.tendsto_nhds.1 hv c hc).mono fun r hr => by rwa [Real.dist_eq] at hr
  have h' : ∀ l c : ℝ, 0 < c → ∃ σ : ℝ, ∀ᶠ r in atTop, IsNearGaussian P (X r) (σ ^ 2) l c := by
    intro l c hc
    refine ⟨Real.sqrt σ2, ?_⟩
    filter_upwards [h l (c / 2) (by positivity), hclose c hc] with r h1 h2
    rw [Real.sq_sqrt hσ2]
    have h3 : IsNearGaussian P (X r) (σ2 + (v r - σ2)) l (c / 2) := by
      rwa [add_sub_cancel]
    exact h3.of_add_variance.mono le_rfl (by linarith)
  obtain ⟨σ, hσ, hlim⟩ := tendstoInDistribution_gaussianReal_of_isNearGaussian hX h'
  have hvar : σ ^ 2 = σ2 := by
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨r, h1, h2, h3⟩ := ((hσ 1 (ε / 8) (by positivity)).and
      ((h 1 (ε / 8) (by positivity)).and (hclose (ε / 8) (by positivity)))).exists
    have := h1.abs_sub_variance_le h2 one_pos
    have h4 := abs_sub_le (σ ^ 2) (v r) σ2
    linarith
  rwa [hvar] at hlim

end GaussianLimit

section QuadraticMoments

variable {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)}

/-- The entries of a Gaussian quadratic form are in `L²(μ)`. -/
theorem memLp_entry_526 (hμ : IsGaussianQuadraticForm μ) (i j : Fin (d + d)) :
    MemLp (fun M : Fin (d + d) → Fin (d + d) → ℝ => M i j) 2
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have := hμ.1
  let L : StrongDual ℝ (Fin (d + d) → Fin (d + d) → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => Fin (d + d) → ℝ) i)
  have hL := IsGaussian.memLp_dual (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) L 2
    (by simp)
  exact hL

/-- `Q(p, q)` is in `L²(μ)` for a Gaussian quadratic form. -/
theorem memLp_quadFormValue_526 (hμ : IsGaussianQuadraticForm μ) (p q : Vec d) :
    MemLp (fun M : Fin (d + d) → Fin (d + d) → ℝ => quadFormValue M p q) 2
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have he : ∀ i j, MemLp (fun M : Fin (d + d) → Fin (d + d) → ℝ =>
      pairVec p q i * M i j * pairVec p q j) 2
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := fun i j =>
    ((memLp_entry_526 hμ i j).const_mul (pairVec p q i)).mul_const (pairVec p q j)
  have hs : MemLp (fun M : Fin (d + d) → Fin (d + d) → ℝ =>
      ∑ i, ∑ j, pairVec p q i * M i j * pairVec p q j) 2
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => he i j
  exact hs.const_mul (1 / 2 : ℝ)

/-- `Σ_b λ_b Q(v_b, v'_b)` is in `L²(μ)`. -/
theorem memLp_polarCombo_526 (hμ : IsGaussianQuadraticForm μ) (e : Fin (polarCount d) → ℝ) :
    MemLp (polarCombo e) 2 (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  unfold polarCombo
  exact memLp_finsetSum _ fun b _ => (memLp_quadFormValue_526 hμ _ _).const_mul (e b)

/-- **The second moment of a combination** (step 11): `E[(Σ_b λ_b Q_b)²] = Σ_{b,b'} λ_b λ_{b'}
E[Q_b Q_{b'}]`, `Q_b = Q(v_b, v'_b)`. -/
theorem integral_sq_polarCombo_eq_sum_526 (hμ : IsGaussianQuadraticForm μ)
    (e : Fin (polarCount d) → ℝ) :
    ∫ M, polarCombo e M ^ 2 ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) =
      ∑ b, ∑ b', e b * e b' *
        ∫ M, quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) *
          quadFormValue M (pairFst (polarPoint b')) (pairSnd (polarPoint b'))
          ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have hint : ∀ b b' : Fin (polarCount d), Integrable (fun M : Fin (d + d) → Fin (d + d) → ℝ =>
      quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) *
        quadFormValue M (pairFst (polarPoint b')) (pairSnd (polarPoint b')))
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := fun b b' =>
    (memLp_quadFormValue_526 hμ _ _).integrable_mul (memLp_quadFormValue_526 hμ _ _)
  have h : ∀ M, polarCombo e M ^ 2 = ∑ b, ∑ b', e b * e b' *
      (quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) *
        quadFormValue M (pairFst (polarPoint b')) (pairSnd (polarPoint b'))) := fun M => by
    rw [polarCombo, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => (hint b b').const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun b' _ => (hint b b').const_mul _]
  simp_rw [integral_const_mul]

/-- **The bound `ς(λ)² ≤ K` for `|λ| ≤ 1`** in its form under `μ`:
`E[(Σ_b λ_b Q_b)²] ≤ E[|B| Σ_b Q_b²]`. -/
theorem integral_sq_polarCombo_le_526 (hμ : IsGaussianQuadraticForm μ)
    (e : Fin (polarCount d) → ℝ) (he : ∀ b, |e b| ≤ 1) :
    ∫ M, polarCombo e M ^ 2 ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) ≤
      ∫ M, (polarCount d : ℝ) * ∑ b,
        quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) ^ 2
        ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have hQ : ∀ b : Fin (polarCount d), Integrable (fun M : Fin (d + d) → Fin (d + d) → ℝ =>
      quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) ^ 2)
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := fun b =>
    (memLp_two_iff_integrable_sq (memLp_quadFormValue_526 hμ _ _).aestronglyMeasurable).1
      (memLp_quadFormValue_526 hμ _ _)
  refine integral_mono ((memLp_two_iff_integrable_sq
    (memLp_polarCombo_526 hμ e).aestronglyMeasurable).1 (memLp_polarCombo_526 hμ e))
    ((integrable_finsetSum _ fun b _ => hQ b).const_mul _) fun M => ?_
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (Nat.cast_nonneg _)
  rw [mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (he b)

end QuadraticMoments

section MainSumAlong

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- The main sum of step 9 (c):
`Σ_k 9 r^{-d/2} ∫_{□̃_k} Σ_b g_b(Lk) J̄₁^{(δ)}(·, t₁, v_b/3, v'_b/3)` with
`g_b = weight526 f_b r t` and the trimmed cubes `□̃_k = trimmedCube (Lk) L (trimWidth δ t₁)`. -/
def mainSum526 (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (f : Fin (polarCount d) → Vec d → ℝ) (r t t₁ L : ℝ) (a : CoefficientField d Λ) : ℝ :=
  ∑' k, 9 * r ^ (-(d : ℝ) / 2) * comboIntegral P W t₁
    (fun b => weight526 (f b) r t (L • latticeShift k)) polarP3 polarQ3
    (trimmedCube (L • latticeShift k) L (trimWidth δ t₁)) a

/-- The variance of the main sum given by the blocks of Remark 5.31:
`Σ_k a_k² ς(g(Lk)/m_k)²` with `m_k = Σ_b ∫ |f_b(x/r)| Φ(t, x - Lk) dx` and
`a_k = 9 r^{-d/2} m_k L^{d/2}`. -/
def mainVar526 (ς : (Fin (polarCount d) → ℝ) → ℝ) (f : Fin (polarCount d) → Vec d → ℝ)
    (r t L : ℝ) : ℝ :=
  ∑' k, (9 * r ^ (-(d : ℝ) / 2) *
      (∑ b, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k)) *
      L ^ ((d : ℝ) / 2)) ^ 2 *
    ς (fun b => (∑ b', ∫ x, |f b' (r⁻¹ • x)| *
      euclideanHeatKernel t (x - L • latticeShift k))⁻¹ *
      weight526 (f b) r t (L • latticeShift k)) ^ 2

/-- **The main sum along the parameters** (steps 9-10 as `r → ∞`): with `ς` of Remark 5.31
uniformly (`remark_5_31_uniform_526`), `ς(e)² ≤ K` for `|e| ≤ 1`, `L(r) → ∞` and the geometric
conditions of `isNearGaussian_mainSum526` eventually, for every `λ₁` and `c > 0`, eventually the
main sum is `N(Σ_k a_k² ς(g(Lk)/m_k)², λ₁, c)`. -/
theorem eventually_isNearGaussian_mainSum526 {s η b β C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {f : Fin (polarCount d) → Vec d → ℝ} (hf1 : ∀ b x, |f b x| ≤ 1) (hf : ∀ b, Integrable (f b))
    {b₀ : Fin (polarCount d)} (hf0 : 0 < ∫ x, |f b₀ x|)
    {ς : (Fin (polarCount d) → ℝ) → ℝ} {K : ℝ}
    (hςK : ∀ e : Fin (polarCount d) → ℝ, (∀ b, |e b| ≤ 1) → ς e ^ 2 ≤ K)
    (hrem : ∀ L cc : ℝ, 0 < cc → ∀ᶠ R in atTop, ∀ t : ℝ, R ^ η ≤ t → t ≤ R ^ b →
      ∀ (z : Vec d) (S : Set (Vec d)), MeasurableSet S → cube z (R - R ^ β) ⊆ S →
      S ⊆ cube z R → ∀ e : Fin (polarCount d) → ℝ, (∀ k, |e k| ≤ 1) →
        IsNearGaussian P (fun a => R ^ (-(d : ℝ) / 2) *
          comboIntegral P W t e polarP3 polarQ3 S a) (ς e ^ 2) L cc)
    {t t₁ L : ℝ → ℝ} (hL : Tendsto L atTop atTop)
    (hpar : ∀ᶠ r in atTop, 0 < t r ∧ L r ^ 2 ≤ 4 * t r ∧ L r ^ η ≤ t₁ r ∧ t₁ r ≤ L r ^ b ∧
      2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧ 1 ≤ L r - 2 * trimWidth δ (t₁ r) ∧ 2 ≤ t₁ r ∧
      (L r - 2 * trimWidth δ (t₁ r)) ^ η ≤ t₁ r ∧ t₁ r ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      9 * r ^ (-(d : ℝ) / 2) * polarCount d * L r ^ ((d : ℝ) / 2) ≤ 1)
    (l c : ℝ) (hc0 : 0 < c) :
    ∀ᶠ r in atTop, IsNearGaussian P (mainSum526 P W f r (t r) (t₁ r) (L r))
      (mainVar526 ς f r (t r) (L r)) l c := by
  set X : ℝ := 81 * polarCount d * Real.exp 5 ^ d * (∑ b, ∫ x, |f b x|) with hXdef
  have hX : 0 ≤ X := by
    have : 0 ≤ ∑ b, ∫ x, |f b x| :=
      Finset.sum_nonneg fun b _ => integral_nonneg fun x => abs_nonneg _
    rw [hXdef]
    exact mul_nonneg (by positivity) this
  set cc : ℝ := c / (2 * (X + 1)) with hccdef
  have hcc : 0 < cc := div_pos hc0 (by linarith)
  have hXcc : X * cc ≤ c / 2 := by
    rw [hccdef, mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  filter_upwards [hL.eventually (hrem (2 * max l 1) cc hcc), hL.eventually_gt_atTop 0,
    eventually_gt_atTop 0, hpar] with r hR hL0 hr hp
  obtain ⟨ht, hLt, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  have hN := isNearGaussian_mainSum526 hd hΛ hw hc hP W hW hf1 hf hf0 hςK
    (l := 2 * max l 1) (by have := le_max_right l 1; linarith) hcc.le hr ht hL0 hLt hR h1 h2 h3 h4
    h5 h6 h7 h8
    (ε := c / 2) (by positivity)
  refine hN.mono ?_ ?_
  · have := le_max_left l 1
    linarith
  · rw [← hXdef]
    linarith

/-- **Step 9 (b) for every combination**: with `ς` of Remark 5.31 uniformly
(`remark_5_31_uniform_526`, at the window `η₀`, with `η₀ ≤ b`, `0 ≤ β`) and `μ` the law of the limit
`Q` of (5.72), `81 ς(λ)² = E_μ[(Σ_b λ_b Q(v_b, v'_b))²]` for `|λ| ≤ 1`
(`map_polarCombo_eq_gaussianReal_526` at `R = r`, `t = r^{η₀}`, `S = □_r`). -/
theorem eq_integral_sq_polarCombo_526 {s η₀ b β C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η₀) (hb : η₀ ≤ b)
    (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η₁ : ℝ} (hη₁ : η₁ < 1) (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (hμ : IsJ1QuadraticLimit P η₁ μ) {ς : (Fin (polarCount d) → ℝ) → ℝ}
    (hrem : ∀ L cc : ℝ, 0 < cc → ∀ᶠ R in atTop, ∀ t : ℝ, R ^ η₀ ≤ t → t ≤ R ^ b →
      ∀ (z : Vec d) (S : Set (Vec d)), MeasurableSet S → cube z (R - R ^ β) ⊆ S →
      S ⊆ cube z R → ∀ e : Fin (polarCount d) → ℝ, (∀ k, |e k| ≤ 1) →
        IsNearGaussian P (fun a => R ^ (-(d : ℝ) / 2) *
          comboIntegral P W t e polarP3 polarQ3 S a) (ς e ^ 2) L cc)
    (e : Fin (polarCount d) → ℝ) (he : ∀ k, |e k| ≤ 1) :
    81 * ς e ^ 2 = ∫ M, polarCombo e M ^ 2 ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have hς : ∀ L c : ℝ, 0 < c → ∀ᶠ r in atTop,
      IsNearGaussian P (comboBlock P W η₀ e polarP3 polarQ3 r 0) (ς e ^ 2) L c := by
    intro L c hc'
    filter_upwards [hrem L c hc', eventually_ge_atTop 1] with R h hR
    have hRb : R ^ η₀ ≤ R ^ b := Real.rpow_le_rpow_of_exponent_le hR hb
    have hRβ : 0 ≤ R ^ β := Real.rpow_nonneg (by linarith) β
    exact h (R ^ η₀) le_rfl hRb 0 (cube 0 R) (measurableSet_cube 0 R)
      (cube_mono _ (by linarith)) subset_rfl e he
  have h := map_polarCombo_eq_gaussianReal_526 hd hΛ hw hc hP W hW hVm hV hVb hVq hη₁ μ hμ e hς
  rw [integral_sq_polarCombo_526 μ e (by positivity) h]

/-- **The main sum and the decomposition of step 9 (c)**, pathwise: when the cell series
(5.124) and the frame series (5.125) converge for every `b`, the main sum is
`9 r^{-d/2} Σ_b (∫ g_b J̄_b - (Σ_k cells + Σ_k frames))` (`hasSum_trimmedTerm526` for each `b`),
`J̄_b = J̄₁^{(δ)}(·, t₁, v_b/3, v'_b/3)`. -/
theorem mainSum526_eq (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (P : Measure (CoefficientField d Λ))
    [IsProbabilityMeasure P] {f : Fin (polarCount d) → Vec d → ℝ} (hfm : ∀ b, Measurable (f b))
    (hf : ∀ b, Integrable (f b)) {r t t₁ L : ℝ} (hr : 0 < r) (ht : 0 < t) (hL : 0 < L)
    (hw : 0 ≤ trimWidth δ t₁) (a : CoefficientField d Λ)
    (hcs : ∀ b, Summable fun k => cellDiff526 P W (f b) r t t₁ L (polarP3 b) (polarQ3 b) k a)
    (hfs : ∀ b, Summable fun k =>
      frameTerm526 P W (f b) r t t₁ L (trimWidth δ t₁) (polarP3 b) (polarQ3 b) k a) :
    mainSum526 P W f r t t₁ L a = 9 * r ^ (-(d : ℝ) / 2) * ∑ b,
      ((∫ y, weight526 (f b) r t y * centeredJ1 P W t₁ (polarP3 b) (polarQ3 b) a y) -
        ((∑' k, cellDiff526 P W (f b) r t t₁ L (polarP3 b) (polarQ3 b) k a) +
          ∑' k, frameTerm526 P W (f b) r t t₁ L (trimWidth δ t₁) (polarP3 b) (polarQ3 b) k a)) := by
  unfold mainSum526 comboIntegral
  exact ((hasSum_sum fun b _ => hasSum_trimmedTerm526 hΛ hσ hθ hC₀ W P (hfm b) (hf b) hr ht hL
    hw (polarP3 b) (polarQ3 b) a (hcs b) (hfs b)).mul_left (9 * r ^ (-(d : ℝ) / 2))).tsum_eq

end MainSumAlong

section VarianceLimit

/-- The second moments `E_μ[Q_b Q_{b'}]`, `Q_b = Q(v_b, v'_b)`, of the limit `Q` of (5.72) at the
polarization points. -/
def polarMoment526 (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (b b' : Fin (polarCount d)) : ℝ :=
  ∫ M, quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) *
    quadFormValue M (pairFst (polarPoint b')) (pairSnd (polarPoint b'))
    ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))

/-- **The variance of the main sum as a Riemann sum** (step 11 at one scale): if
`81 ς(λ)² = E_μ[(Σ_b λ_b Q_b)²]` for `|λ| ≤ 1` (step 9 (b)), then
`Σ_k a_k² ς(g(Lk)/m_k)² = Σ_{b,b'} E_μ[Q_b Q_{b'}] r^{-d} L^d Σ_k g_b(Lk) g_{b'}(Lk)`. -/
theorem mainVar526_eq {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)}
    (hμ : IsGaussianQuadraticForm μ) {ς : (Fin (polarCount d) → ℝ) → ℝ}
    (h81 : ∀ e : Fin (polarCount d) → ℝ, (∀ b, |e b| ≤ 1) →
      81 * ς e ^ 2 = ∫ M, polarCombo e M ^ 2 ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)))
    {f : Fin (polarCount d) → Vec d → ℝ} (hf1 : ∀ b x, |f b x| ≤ 1) (hf : ∀ b, Integrable (f b))
    {b₀ : Fin (polarCount d)} (hf0 : 0 < ∫ x, |f b₀ x|) {r t L : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hL : 0 < L) (hLt : L ^ 2 ≤ 4 * t)
    (hs : ∀ b b', Summable fun k : LatticeIndex d =>
      weight526 (f b) r t (L • latticeShift k) * weight526 (f b') r t (L • latticeShift k)) :
    mainVar526 ς f r t L = ∑ b, ∑ b', polarMoment526 μ b b' * ((r ^ d)⁻¹ * (L ^ d *
      ∑' k : LatticeIndex d,
        weight526 (f b) r t (L • latticeShift k) * weight526 (f b') r t (L • latticeShift k))) := by
  obtain ⟨hgm, -, -, -, -⟩ := latticeBound_weight526 (L := L) hf1 hf hr ht hL hLt
  have hI0 : ∀ b k, 0 ≤ ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) :=
    fun b k => integral_nonneg fun x =>
      mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg ht.le _)
  have hIm : ∀ b k, ∫ x, |f b (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) ≤
      ∑ b', ∫ x, |f b' (r⁻¹ • x)| * euclideanHeatKernel t (x - L • latticeShift k) :=
    fun b k => Finset.single_le_sum (f := fun b' => ∫ x, |f b' (r⁻¹ • x)| *
      euclideanHeatKernel t (x - L • latticeShift k)) (fun b' _ => hI0 b' k) (Finset.mem_univ b)
  have hm : ∀ k, 0 < ∑ b', ∫ x, |f b' (r⁻¹ • x)| *
      euclideanHeatKernel t (x - L • latticeShift k) := fun k =>
    (integral_abs_comp_mul_heat_pos_526 (hf b₀) hf0 hr ht _).trans_le (hIm b₀ k)
  have he1 : ∀ k b, |(∑ b', ∫ x, |f b' (r⁻¹ • x)| *
      euclideanHeatKernel t (x - L • latticeShift k))⁻¹ *
      weight526 (f b) r t (L • latticeShift k)| ≤ 1 := fun k b => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hm k)), inv_mul_le_iff₀ (hm k), mul_one]
    exact (hgm b k).trans (hIm b k)
  have hs' : ∀ b b', Summable fun k : LatticeIndex d => polarMoment526 μ b b' * ((r ^ d)⁻¹ *
      (L ^ d * (weight526 (f b) r t (L • latticeShift k) *
        weight526 (f b') r t (L • latticeShift k)))) := fun b b' =>
    (((hs b b').mul_left (L ^ d)).mul_left (r ^ d)⁻¹).mul_left _
  have hR : ∑ b, ∑ b', polarMoment526 μ b b' * ((r ^ d)⁻¹ * (L ^ d *
      ∑' k : LatticeIndex d,
        weight526 (f b) r t (L • latticeShift k) * weight526 (f b') r t (L • latticeShift k))) =
      ∑' k : LatticeIndex d, ∑ b, ∑ b', polarMoment526 μ b b' * ((r ^ d)⁻¹ *
        (L ^ d * (weight526 (f b) r t (L • latticeShift k) *
          weight526 (f b') r t (L • latticeShift k)))) := by
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun b' _ => hs' b b']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Summable.tsum_finsetSum fun b' _ => hs' b b']
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
  calc mainVar526 ς f r t L
      = ∑' k : LatticeIndex d, (r ^ d)⁻¹ * L ^ d * ∫ M, polarCombo
          (fun b => weight526 (f b) r t (L • latticeShift k)) M ^ 2
          ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) :=
        tsum_congr fun k => sq_mul_variance_eq_526 (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))
          hr hL (hm k) (fun b => weight526 (f b) r t (L • latticeShift k)) (h81 _ (he1 k))
    _ = ∑' k : LatticeIndex d, (r ^ d)⁻¹ * L ^ d * ∑ b, ∑ b',
          weight526 (f b) r t (L • latticeShift k) * weight526 (f b') r t (L • latticeShift k) *
            polarMoment526 μ b b' :=
        tsum_congr fun k => by rw [integral_sq_polarCombo_eq_sum_526 hμ]; rfl
    _ = _ := by
        rw [hR]
        refine tsum_congr fun k => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        ring

/-- **Step 11 for the vector weight**: along `t(r)`, `L(r)` with `L² ≤ t`, `d L² ≤ t`,
`L/√t → 0`, `t/r² → 0⁺`, the variance of the main sum converges:
`Σ_k a_k² ς(g(Lk)/m_k)² → Σ_{b,b'} E_μ[Q_b Q_{b'}] ∫ f_b f_{b'}`. -/
theorem tendsto_mainVar526 {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)}
    (hμ : IsGaussianQuadraticForm μ) {ς : (Fin (polarCount d) → ℝ) → ℝ}
    (h81 : ∀ e : Fin (polarCount d) → ℝ, (∀ b, |e b| ≤ 1) →
      81 * ς e ^ 2 = ∫ M, polarCombo e M ^ 2 ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)))
    {f : Fin (polarCount d) → Vec d → ℝ} (hfm : ∀ b, Measurable (f b))
    (hf1 : ∀ b x, |f b x| ≤ 1) (hf2 : ∀ b, MemLp (f b) 2 volume) (hf : ∀ b, Integrable (f b))
    {b₀ : Fin (polarCount d)} (hf0 : 0 < ∫ x, |f b₀ x|) {t L : ℝ → ℝ}
    (hpar : ∀ᶠ r in atTop, 0 < t r ∧ 0 < L r ∧ L r ^ 2 ≤ t r ∧ d * L r ^ 2 ≤ t r)
    (hLt : Tendsto (fun r => L r / Real.sqrt (t r)) atTop (𝓝 0))
    (hτ : Tendsto (fun r => t r / r ^ 2) atTop (𝓝[>] 0)) :
    Tendsto (fun r => mainVar526 ς f r (t r) (L r)) atTop
      (𝓝 (∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, f b x * f b' x)) := by
  have hR := fun b b' => tendsto_riemannSum_mul_weight526 (hfm b) (hfm b') (hf1 b) (hf1 b')
    (hf2 b) (hf2 b') (hf b) (hf b') hpar hLt hτ
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin (polarCount d))) fun b _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin (polarCount d))) fun b' _ =>
      (hR b b').2.const_mul (polarMoment526 μ b b')
  refine hlim.congr' ?_
  have hsum := eventually_all.2 fun b => eventually_all.2 fun b' => (hR b b').1
  filter_upwards [hsum, hpar, eventually_gt_atTop 0] with r hs hp hr
  obtain ⟨ht, hL, hLt1, -⟩ := hp
  exact (mainVar526_eq hμ h81 hf1 hf hf0 hr ht hL (by linarith) hs).symm

end VarianceLimit

section Step345Polar

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- `r^{d/2} r^{-d} = r^{-d/2}`. -/
theorem rpow_half_mul_inv_pow_526 {r : ℝ} (hr : 0 < r) :
    r ^ ((d : ℝ) / 2) * (r ^ d)⁻¹ = r ^ (-(d : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  ring

/-- **Steps 3-5 at a polarization point** ((5.88) by `LocalizedAdditivityInput`, Lemma A.4 and
the change of variables, `tendstoInMeasure_weightedFluct526_sub_weight`): for `t₁(r) ≥ 2`,
`t₁(r) < r^η`, `ρ(r) = √(r^{2η} - t₁(r)²)` and `r^{d/2} t₁(r)^{-γ} → 0`, the weighted
fluctuation of `9 J₁^{(δ)}(·, r^η, p, q)` and `9 r^{-d/2} ∫ g J̄₁^{(δ)}(·, t₁, p, q)`,
`g = weight526 f r ρ²`, differ by a quantity tending to zero in probability. -/
theorem tendstoInMeasure_weightedFluct526_familyJ1_sub_526 {s η₀ C' : ℝ} (hd : 2 ≤ d)
    (hΛ : 1 < Λ) (hw : BlockWindow d s δ γ η₀) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1) {η : ℝ} (hη : 0 < η)
    {t₁ ρ : ℝ → ℝ} (hρ : ∀ r, 0 < ρ r)
    (hpar : ∀ᶠ r in atTop, 2 ≤ t₁ r ∧ t₁ r < r ^ η ∧
      ρ r = Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2))
    (ht₁ : Tendsto (fun r => r ^ ((d : ℝ) / 2) * t₁ r ^ (-γ)) atTop (𝓝 0))
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    TendstoInMeasure P (fun r a =>
      weightedFluct526 P (fun a z => 9 * familyJ1 W a z (r ^ η) p q) r f a -
        9 * r ^ (-(d : ℝ) / 2) *
          ∫ y, weight526 f r (ρ r ^ 2) y * centeredJ1 P W (t₁ r) p q a y) atTop 0 := by
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨M, hM, hloc⟩ := localizedFieldInput d hd Λ s δ γ η₀ hΛ hw α σ θ C₀ C' hc
  obtain ⟨CA, hCA, hadd⟩ := localizedAdditivityInput_of_uniformAdditivityJ1
    uniformAdditivityJ1_holds homogenizationDataExists d hd Λ s δ γ η₀ hΛ hw α σ θ C₀ C' hc
  have hs : 1 ≤ s := hw.1.le
  have hrη : ∀ᶠ r : ℝ in atTop, 2 ≤ r ^ η := (tendsto_rpow_atTop hη).eventually_ge_atTop 2
  have hc9 : Tendsto (fun r => r ^ ((d : ℝ) / 2) * (9 * (CA * t₁ r ^ (-γ)))) atTop (𝓝 0) := by
    have h := ht₁.const_mul (9 * CA)
    rw [mul_zero] at h
    exact h.congr fun r => by ring
  have hmain := tendstoInMeasure_weightedFluct526_sub_weight (P := P) (M := 9 * M) (s := s)
    (F := fun r a z => 9 * familyJ1 W a z (r ^ η) p q)
    (J := fun r a y => 9 * familyJ1 W a y (t₁ r) p q)
    (c := fun r => 9 * (CA * t₁ r ^ (-γ))) (ρ := ρ) hs hρ
    (fun r => (measurable_familyJ1_prod hΛ0 hσc hθc hC₀c W (r ^ η) p q).const_mul 9)
    (fun r => (measurable_familyJ1_prod hΛ0 hσc hθc hC₀c W (t₁ r) p q).const_mul 9)
    (hrη.mono fun r hr a z => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact mul_le_mul_of_nonneg_left ((hloc P hP W hW (r ^ η) hr p q hp hq).1 a z)
        (by norm_num))
    (hpar.mono fun r hr a z => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      exact mul_le_mul_of_nonneg_left ((hloc P hP W hW (t₁ r) hr.1 p q hp hq).1 a z)
        (by norm_num))
    (hpar.mono fun r hr z => by
      obtain ⟨h2, hlt, hρr⟩ := hr
      have h := (hadd P hP W hW z (t₁ r) (r ^ η) h2 hlt p q hp hq).const_mul
        (by norm_num : (0 : ℝ) < 9)
      have e : (fun a => |9 * familyJ1 W a z (r ^ η) p q -
          ∫ y, heatKernel z (ρ r) y * (9 * familyJ1 W a y (t₁ r) p q)|) =
          fun a => 9 * |familyJ1 W a z (r ^ η) p q -
            ∫ y, heatKernel z (Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2)) y *
              familyJ1 W a y (t₁ r) p q| := by
        funext a
        rw [hρr]
        have hi : ∫ y, heatKernel z (Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2)) y *
            (9 * familyJ1 W a y (t₁ r) p q) =
            9 * ∫ y, heatKernel z (Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2)) y *
              familyJ1 W a y (t₁ r) p q := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        rw [hi, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      rw [e]
      exact h)
    hc9 hfm hf
  refine hmain.congr' ?_ (ae_of_all _ fun _ => rfl)
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine ae_of_all _ fun a => ?_
  have hcen : ∀ y, centered526 P (fun a y => 9 * familyJ1 W a y (t₁ r) p q) a y =
      9 * centeredJ1 P W (t₁ r) p q a y := fun y => by
    simp only [centered526, centeredJ1, integral_const_mul, mul_sub]
  have hint : ∫ y, weight526 f r (ρ r ^ 2) y *
      centered526 P (fun a y => 9 * familyJ1 W a y (t₁ r) p q) a y =
      9 * ∫ y, weight526 f r (ρ r ^ 2) y * centeredJ1 P W (t₁ r) p q a y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hcen]; ring)
  simp only
  rw [hint, ← mul_assoc, ← mul_assoc, rpow_half_mul_inv_pow_526 hr]
  ring

end Step345Polar

section VectorChain

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A series of measurable functions converging at every point is measurable. -/
theorem measurable_tsum_of_summable_526 {ι : Type*} [Countable ι] {Y : ι → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (hs : ∀ a, Summable fun k => Y k a) :
    Measurable fun a => ∑' k, Y k a :=
  measurable_of_tendsto_metrizable' (SummationFilter.unconditional ι).filter
    (f := fun s a => ∑ k ∈ s, Y k a) (fun s => Finset.measurable_sum s fun k _ => hY k)
    (tendsto_pi_nhds.2 fun a => (hs a).hasSum)

/-- Convergence to zero in probability is `Negligible`. -/
theorem negligible_of_tendstoInMeasure_526 {X : ℝ → Ω → ℝ} (h : TendstoInMeasure P X atTop 0) :
    Negligible P X := by
  rw [tendstoInMeasure_iff_norm] at h
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using h ε hε

/-- A family that vanishes for large `r` is `Negligible`. -/
theorem negligible_of_eventually_zero_526 {X : ℝ → Ω → ℝ} (h : ∀ᶠ r in atTop, ∀ ω, X r ω = 0) :
    Negligible P X := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with r hr
  have e : {ω | ε ≤ |X r ω|} = ∅ := by
    ext ω
    simp [hr ω, not_le.2 hε]
  rw [e, measure_empty]

end General

/-- The weight of a function with `∫ |f| = 0` vanishes. -/
theorem weight526_eq_zero_of_integral_abs {f : Vec d → ℝ} (hf : Integrable f)
    (h0 : ∫ x, |f x| = 0) {r : ℝ} (hr : 0 < r) (t : ℝ) (y : Vec d) : weight526 f r t y = 0 := by
  have hsub := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => |f x|) hr.le
  have h1 : ∫ x, |f (r⁻¹ • x)| = 0 := hsub.trans (by simp only [h0, smul_zero])
  have hae : (fun x => f (r⁻¹ • x)) =ᵐ[volume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f (r⁻¹ • x)))
      (hf.comp_smul (inv_ne_zero hr.ne')).abs).1 h1] with x hx
    simpa using hx
  unfold weight526
  refine integral_eq_zero_of_ae (hae.mono fun x hx => ?_)
  simp only [Pi.zero_apply] at hx ⊢
  rw [hx, zero_mul]

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- **Steps 1-9 for a bounded vector weight** (the negligible terms): with
`J_b = V(·, r^η, v_b, v'_b)`, the sum `Σ_b` of the weighted fluctuations of `J_b` against `F_b`
(`|F_b| ≤ 1`) and the main sum `mainSum526` at the parameters `t = ρ²`, `t₁`, `L` differ by a
quantity tending to zero in probability: step 1 at the polarization points
(`tendstoInMeasure_weightedFluct526_version_sub_familyJ1`), steps 3-5
(`tendstoInMeasure_weightedFluct526_familyJ1_sub_526`), the decomposition (`mainSum526_eq`) and
the cell and frame series (`tendstoInMeasure_tsum_cellDiff526`,
`tendstoInMeasure_tsum_frameTerm526`; for `∫ |F_b| = 0` they vanish). -/
theorem tendstoInMeasure_sum_version_sub_mainSum526 {s η₀ β C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η₀) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η : ℝ} (hη : 0 < η) (hηγ : (d : ℝ) / 2 < η * γ)
    {F : Fin (polarCount d) → Vec d → ℝ} (hFm : ∀ b, Measurable (F b))
    (hF1 : ∀ b x, |F b x| ≤ 1) (hF : ∀ b, Integrable (F b))
    {t₁ ρ L : ℝ → ℝ} (hρ : ∀ r, 0 < ρ r)
    (hpar : ∀ᶠ r in atTop, 2 ≤ t₁ r ∧ t₁ r < r ^ η ∧
      ρ r = Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2))
    (ht₁ : Tendsto (fun r => r ^ ((d : ℝ) / 2) * t₁ r ^ (-γ)) atTop (𝓝 0))
    (hparC : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ (d : ℝ) * L r ^ 2 ≤ ρ r ^ 2)
    (hLt : Tendsto (fun r => L r / Real.sqrt (ρ r ^ 2)) atTop (𝓝 0))
    (hparF : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ (β * η₀) ≤ t₁ r ∧
      t₁ r ≤ L r ^ (β / (1 + δ)) ∧ 2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ L r ^ 2 ≤ 4 * ρ r ^ 2)
    (hL : Tendsto L atTop atTop) :
    TendstoInMeasure P (fun r a =>
      (∑ b, weightedFluct526 P (fun a z => V a (z, r ^ η, pairFst (polarPoint b),
        pairSnd (polarPoint b))) r (F b) a) -
      mainSum526 P W F r (ρ r ^ 2) (t₁ r) (L r) a) atTop 0 := by
  obtain ⟨-, -, -, hσc, -, hθc, -, hC₀c, -⟩ := id hc
  have hΛ0 : 0 ≤ Λ := by linarith
  have hs : 1 ≤ s := hw.1.le
  -- step 1 and steps 3-5 at each polarization point
  have hD1 := fun b : Fin (polarCount d) => negligible_of_tendstoInMeasure_526
    (tendstoInMeasure_weightedFluct526_version_sub_familyJ1 hs hΛ0 hσc hθc hC₀c W hW hVm hV hVb
      hVq hη hηγ b (hFm b) (hF b))
  have hD2 := fun b : Fin (polarCount d) => negligible_of_tendstoInMeasure_526
    (tendstoInMeasure_weightedFluct526_familyJ1_sub_526 hd hΛ hw hc hP W hW
      (p := polarP3 b) (q := polarQ3 b) (norm_pairFst_polarPoint_lt b)
      (norm_pairSnd_polarPoint_lt b) hη hρ hpar ht₁ (hFm b) (hF b))
  -- the cell and frame series
  have hCF : ∀ b : Fin (polarCount d),
      (∀ᶠ r in atTop, ∀ a, Summable fun k =>
        cellDiff526 P W (F b) r (ρ r ^ 2) (t₁ r) (L r) (polarP3 b) (polarQ3 b) k a) ∧
      (∀ᶠ r in atTop, ∀ a, Summable fun k => frameTerm526 P W (F b) r (ρ r ^ 2) (t₁ r) (L r)
        (trimWidth δ (t₁ r)) (polarP3 b) (polarQ3 b) k a) ∧
      Negligible P (fun r a => r ^ (-(d : ℝ) / 2) *
        ∑' k, cellDiff526 P W (F b) r (ρ r ^ 2) (t₁ r) (L r) (polarP3 b) (polarQ3 b) k a) ∧
      Negligible P (fun r a => r ^ (-(d : ℝ) / 2) * ∑' k, frameTerm526 P W (F b) r (ρ r ^ 2)
        (t₁ r) (L r) (trimWidth δ (t₁ r)) (polarP3 b) (polarQ3 b) k a) := by
    intro b
    have hI0 : (0 : ℝ) ≤ ∫ x, |F b x| := integral_nonneg fun x => abs_nonneg _
    rcases hI0.eq_or_lt with h0 | h0
    · have hz : ∀ᶠ r : ℝ in atTop, (∀ a k,
          cellDiff526 P W (F b) r (ρ r ^ 2) (t₁ r) (L r) (polarP3 b) (polarQ3 b) k a = 0) ∧
          ∀ a k, frameTerm526 P W (F b) r (ρ r ^ 2) (t₁ r) (L r) (trimWidth δ (t₁ r))
            (polarP3 b) (polarQ3 b) k a = 0 := by
        filter_upwards [eventually_gt_atTop 0] with r hr
        refine ⟨fun a k => ?_, fun a k => ?_⟩
        · simp only [cellDiff526, weight526_eq_zero_of_integral_abs (hF b) h0.symm hr, sub_self,
            zero_mul, integral_zero]
        · simp only [frameTerm526, weight526_eq_zero_of_integral_abs (hF b) h0.symm hr, zero_mul]
      refine ⟨hz.mono fun r hr a => ?_, hz.mono fun r hr a => ?_,
        negligible_of_eventually_zero_526 (hz.mono fun r hr a => ?_),
        negligible_of_eventually_zero_526 (hz.mono fun r hr a => ?_)⟩
      · simp only [hr.1 a]
        exact summable_zero
      · simp only [hr.2 a]
        exact summable_zero
      · simp only [hr.1 a, tsum_zero, mul_zero]
      · simp only [hr.2 a, tsum_zero, mul_zero]
    · obtain ⟨hcs, hcn⟩ := tendstoInMeasure_tsum_cellDiff526 hd hΛ hw hc hP W hW
        (norm_pairFst_polarPoint_lt b) (norm_pairSnd_polarPoint_lt b) (hFm b) (hF1 b) (hF b) h0
        (t := fun r => ρ r ^ 2) (t₁ := t₁) (L := L) hparC hLt
      obtain ⟨hfs, hfn⟩ := tendstoInMeasure_tsum_frameTerm526 hd hΛ hw hβ0 hβ1 hc hP W hW
        (norm_pairFst_polarPoint_lt b) (norm_pairSnd_polarPoint_lt b) (hFm b) (hF1 b) (hF b) h0
        (t := fun r => ρ r ^ 2) (t₁ := t₁) (L := L) (w := fun r => trimWidth δ (t₁ r)) hparF hL
      exact ⟨hcs, hfs, negligible_of_tendstoInMeasure_526 hcn,
        negligible_of_tendstoInMeasure_526 hfn⟩
  have hN := negligible_finset_sum (Finset.univ : Finset (Fin (polarCount d))) fun b _ =>
    (((hD1 b).add (hD2 b)).add ((hCF b).2.2.1.const_mul 9)).add ((hCF b).2.2.2.const_mul 9)
  refine hN.tendstoInMeasure_526.congr' ?_ (ae_of_all _ fun _ => rfl)
  have hcs := eventually_all.2 fun b => (hCF b).1
  have hfs := eventually_all.2 fun b => (hCF b).2.1
  filter_upwards [eventually_gt_atTop 0, hcs, hfs, hparC] with r hr hc' hf' hp
  refine ae_of_all _ fun a => ?_
  have hL0 : 0 < L r := by linarith [hp.1]
  have hw0 : 0 ≤ trimWidth δ (t₁ r) := by
    have : 0 ≤ localizationOuterRadius δ (t₁ r) := Real.rpow_nonneg (by linarith [hp.2.1]) _
    simp only [trimWidth]
    linarith
  have hρ2 : 0 < ρ r ^ 2 := by have := hρ r; positivity
  simp only
  rw [mainSum526_eq hΛ0 hσc hθc hC₀c W P hFm hF hr hρ2 hL0 hw0 a (fun b => hc' b a)
    (fun b => hf' b a), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end VectorChain

section GaussianVector

/-- A variable that is `N(v, l, c)` for some `l > 0` is a.e. measurable: `X = t⁻¹ log e^{tX}`. -/
theorem IsNearGaussian.aemeasurable_526 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v l c : ℝ} (h : IsNearGaussian P X v l c) (hl : 0 < l) : AEMeasurable X P := by
  have ht : l / 2 ∈ Set.Ioo (-l) l := ⟨by linarith, by linarith⟩
  have hm := ((Real.measurable_log.comp_aemeasurable (h (l / 2) ht).1.aemeasurable).const_mul
    (l / 2)⁻¹)
  refine hm.congr (ae_of_all _ fun ω => ?_)
  simp only [Function.comp_apply, Real.log_exp]
  field_simp

/-- A bounded integrable function is in `L²`. -/
theorem memLp_two_of_abs_le_one_526 {f : Vec d → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (hf : Integrable f) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 ?_
  refine hf.abs.mono' (hf.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf1 x)

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- **Steps 1-11 for a bounded vector weight** (the Gaussian limit and Slutsky): with
`J_b = V(·, r^η, v_b, v'_b)`, `|F_b| ≤ 1` and some `∫ |F_{b₀}| > 0`, along the parameters `t₁`,
`ρ`, `L` of the steps 3-5, of the cells (5.124), of the frames (5.125) and of the main sum,
`Σ_b r^{d/2} ∫ F_b(x) (J_b(rx) - E J_b(rx)) dx → N(0, Σ_{b,b'} E_μ[Q_b Q_{b'}] ∫ F_b F_{b'})` in
law: `ς` from Remark 5.31 uniformly (`remark_5_31_uniform_526`), step 9 (b)
(`eq_integral_sq_polarCombo_526`), the main sum along `r` (`eventually_isNearGaussian_mainSum526`),
the limit of its variance (`tendsto_mainVar526`), the Gaussian limit
(`tendstoInDistribution_gaussianReal_of_isNearGaussian_tendsto_526`) and Slutsky with the
negligible terms (`tendstoInMeasure_sum_version_sub_mainSum526`). -/
theorem tendstoInDistribution_sum_version_526 {s η₀ bb β C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η₀) (hb : η₀ ≤ bb) (hb1 : bb < 1) (hbβ : bb * (1 + δ) ≤ β)
    (hβ1 : β < 1) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η₁ : ℝ} (hη₁ : η₁ < 1) (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (hμG : IsGaussianQuadraticForm μ) (hμ : IsJ1QuadraticLimit P η₁ μ)
    {η : ℝ} (hη : 0 < η) (hηγ : (d : ℝ) / 2 < η * γ)
    {F : Fin (polarCount d) → Vec d → ℝ} (hFm : ∀ b, Measurable (F b))
    (hF1 : ∀ b x, |F b x| ≤ 1) (hF : ∀ b, Integrable (F b))
    {b₀ : Fin (polarCount d)} (hF0 : 0 < ∫ x, |F b₀ x|)
    {t₁ ρ L : ℝ → ℝ} (hρ : ∀ r, 0 < ρ r)
    (hpar : ∀ᶠ r in atTop, 2 ≤ t₁ r ∧ t₁ r < r ^ η ∧
      ρ r = Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2))
    (ht₁ : Tendsto (fun r => r ^ ((d : ℝ) / 2) * t₁ r ^ (-γ)) atTop (𝓝 0))
    (hparC : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ (d : ℝ) * L r ^ 2 ≤ ρ r ^ 2)
    (hLt : Tendsto (fun r => L r / Real.sqrt (ρ r ^ 2)) atTop (𝓝 0))
    (hparF : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ (β * η₀) ≤ t₁ r ∧
      t₁ r ≤ L r ^ (β / (1 + δ)) ∧ 2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ L r ^ 2 ≤ 4 * ρ r ^ 2)
    (hparM : ∀ᶠ r in atTop, t₁ r ≤ L r ^ bb ∧ 1 ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      (L r - 2 * trimWidth δ (t₁ r)) ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      9 * r ^ (-(d : ℝ) / 2) * polarCount d * L r ^ ((d : ℝ) / 2) ≤ 1)
    (hL : Tendsto L atTop atTop) (hτ : Tendsto (fun r => ρ r ^ 2 / r ^ 2) atTop (𝓝[>] 0)) :
    TendstoInDistribution (fun r a => ∑ b, weightedFluct526 P (fun a z => V a (z, r ^ η,
        pairFst (polarPoint b), pairSnd (polarPoint b))) r (F b) a) atTop id (fun _ => P)
      (gaussianReal 0 (∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, F b x * F b' x).toNNReal) := by
  classical
  have hη0 : 0 < η₀ := by linarith [hw.2.2.2.2.2.1]
  have hβ0 : 0 ≤ β := le_trans (mul_nonneg (by linarith) (by linarith [hw.2.2.1])) hbβ
  -- `ς` of Remark 5.31, uniformly
  obtain ⟨ς, hrem⟩ := remark_5_31_uniform_526 hd hΛ hw hb hb1 hbβ hβ1 hc P hP W hW
    polarP3 polarQ3 norm_pairFst_polarPoint_lt norm_pairSnd_polarPoint_lt
  -- step 9 (b) and the bound `ς² ≤ K`
  have h81 := eq_integral_sq_polarCombo_526 hd hΛ hw hb hc hP W hW hVm hV hVb hVq hη₁ μ hμ hrem
  set K : ℝ := (∫ M, (polarCount d : ℝ) * ∑ b,
    quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) ^ 2
    ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))) / 81 with hKdef
  have hςK : ∀ e : Fin (polarCount d) → ℝ, (∀ b, |e b| ≤ 1) → ς e ^ 2 ≤ K := fun e he => by
    have h1 := h81 e he
    have h2 := integral_sq_polarCombo_le_526 hμG e he
    rw [hKdef, le_div_iff₀ (by norm_num : (0 : ℝ) < 81)]
    linarith
  -- the main sum along `r`
  have hparE : ∀ᶠ r in atTop, 0 < ρ r ^ 2 ∧ L r ^ 2 ≤ 4 * ρ r ^ 2 ∧ L r ^ η₀ ≤ t₁ r ∧
      t₁ r ≤ L r ^ bb ∧ 2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧ 1 ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      2 ≤ t₁ r ∧ (L r - 2 * trimWidth δ (t₁ r)) ^ η₀ ≤ t₁ r ∧
      t₁ r ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      9 * r ^ (-(d : ℝ) / 2) * polarCount d * L r ^ ((d : ℝ) / 2) ≤ 1 := by
    filter_upwards [hparC, hparF, hparM] with r hC hF' hM
    exact ⟨by have := hρ r; positivity, hF'.2.2.2.2.2.2, hC.2.2.1, hM.1, hF'.2.2.2.2.1, hM.2.1,
      hC.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  have hNG := fun l c (hc0 : 0 < c) => eventually_isNearGaussian_mainSum526 hd hΛ hw hc hP W hW
    hF1 hF hF0 hςK hrem (t := fun r => ρ r ^ 2) hL hparE l c hc0
  -- a measurable representative of the main sum
  set Y : ℝ → CoefficientField d Λ → ℝ := fun r =>
    if AEMeasurable (mainSum526 P W F r (ρ r ^ 2) (t₁ r) (L r)) P then
      mainSum526 P W F r (ρ r ^ 2) (t₁ r) (L r) else 0 with hYdef
  have hYm : ∀ r, AEMeasurable (Y r) P := fun r => by
    by_cases h : AEMeasurable (mainSum526 P W F r (ρ r ^ 2) (t₁ r) (L r)) P
    · simp only [hYdef, h, ↓reduceIte]
    · simp only [hYdef, h, ↓reduceIte]
      exact aemeasurable_const
  have hYe : ∀ᶠ r in atTop, Y r = mainSum526 P W F r (ρ r ^ 2) (t₁ r) (L r) :=
    (hNG 1 1 one_pos).mono fun r hr => by
      simp only [hYdef, hr.aemeasurable_526 one_pos, ↓reduceIte]
  have hYlim := tendstoInDistribution_gaussianReal_of_isNearGaussian_tendsto_526 hYm
    (v := fun r => mainVar526 ς F r (ρ r ^ 2) (L r))
    (fun l c hc0 => (hNG l c hc0).and hYe |>.mono fun r hr => by rw [hr.2]; exact hr.1)
    (Eventually.of_forall fun r => by
      unfold mainVar526
      exact tsum_nonneg fun k => by positivity)
    (tendsto_mainVar526 hμG h81 hFm hF1 (fun b => memLp_two_of_abs_le_one_526 (hF1 b) (hF b))
      hF hF0 (t := fun r => ρ r ^ 2) (L := L)
      (by
        filter_upwards [hparC] with r hC
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        refine ⟨by have := hρ r; positivity, by linarith [hC.1], ?_, hC.2.2.2.2.2⟩
        nlinarith [hC.2.2.2.2.2, sq_nonneg (L r)])
      hLt hτ)
  -- Slutsky with the negligible terms
  have h7b := tendstoInMeasure_sum_version_sub_mainSum526 hd hΛ hw hβ0 hβ1 hc hP W hW hVm hV hVb
    hVq hη hηγ hFm hF1 hF hρ hpar ht₁ hparC hLt hparF hL
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hYlim ?_ fun r => ?_
  · refine h7b.congr' ?_ (ae_of_all _ fun _ => rfl)
    filter_upwards [hYe] with r hr
    refine ae_of_all _ fun a => ?_
    simp only [Pi.sub_apply, hr]
  · refine (Finset.measurable_sum _ fun b _ => measurable_weightedFluct526
      (hVm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) (hFm b)
        r).aemeasurable

end GaussianVector


section Parameters

/-- `C r^a ≤ r^b` for large `r` when `a < b`. -/
theorem eventually_const_mul_rpow_le_526 {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, C * r ^ a ≤ r ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop C,
    eventually_gt_atTop 0] with r hC hr
  have e : r ^ b = r ^ (b - a) * r ^ a := by rw [← Real.rpow_add hr]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le a)

/-- The trimming width at `t₁ = r^e`: `2 w ≤ 8 r^{e(1+δ)}`, `r^e + 2w ≤ 9 r^{e(1+δ)}`,
`2 t₁^{1+δ} ≤ 9 r^{e(1+δ)}` and `w ≥ 0`, for `r ≥ 1`. -/
theorem trimWidth_rpow_le_526 {e δ r : ℝ} (he : 0 < e) (hδ : 0 < δ) (hr : 1 ≤ r) :
    2 * trimWidth δ (r ^ e) ≤ 8 * r ^ (e * (1 + δ)) ∧
      r ^ e + 2 * trimWidth δ (r ^ e) ≤ 9 * r ^ (e * (1 + δ)) ∧
      2 * localizationOuterRadius δ (r ^ e) ≤ 9 * r ^ (e * (1 + δ)) ∧
      0 ≤ trimWidth δ (r ^ e) := by
  have hX1 : 1 ≤ r ^ (e * (1 + δ)) := Real.one_le_rpow hr (by positivity)
  have hX : localizationOuterRadius δ (r ^ e) = r ^ (e * (1 + δ)) := by
    rw [localizationOuterRadius, ← Real.rpow_mul (by linarith)]
  have heX : r ^ e ≤ r ^ (e * (1 + δ)) :=
    Real.rpow_le_rpow_of_exponent_le hr (by nlinarith)
  simp only [trimWidth, hX]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The algebra of `ρ² = C² - B²` with `(2d + 2) A ≤ C` and `2B ≤ C`:
`d A² ≤ ρ²`, `A² ≤ ρ²`, `C ≤ 2ρ` and `ρ² ≤ C²`. -/
theorem sq_bounds_526 {A B C ρ D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (h3 : (2 * D + 2) * A ≤ C) (h4 : 2 * B ≤ C) (hρ2 : ρ ^ 2 = C ^ 2 - B ^ 2) :
    D * A ^ 2 ≤ ρ ^ 2 ∧ A ^ 2 ≤ ρ ^ 2 ∧ C ≤ 2 * ρ ∧ ρ ^ 2 ≤ C ^ 2 := by
  have hAC : ((2 * D + 2) * A) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hBC : (2 * B) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have hdA : D * A ^ 2 ≤ C ^ 2 / 4 := by nlinarith [sq_nonneg A]
  have hA4 : 4 * A ^ 2 ≤ C ^ 2 := by
    have : 4 * A ^ 2 ≤ ((2 * D + 2) * A) ^ 2 := by
      nlinarith [sq_nonneg A, mul_nonneg hD (sq_nonneg A)]
    linarith
  rw [hρ2]
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have h2 : C ^ 2 ≤ (2 * ρ) ^ 2 := by rw [mul_pow, hρ2]; nlinarith
  exact (pow_le_pow_iff_left₀ hC.le (by positivity) two_ne_zero).1 h2

/-- `ρ² / r² → 0⁺` when `ρ > 0` and eventually `ρ² ≤ r^{2η}`, `η < 1`. -/
theorem tendsto_sq_div_sq_526 {ρ : ℝ → ℝ} {η : ℝ} (hη1 : η < 1) (hρ : ∀ r, 0 < ρ r)
    (hb : ∀ᶠ r in atTop, ρ r ^ 2 ≤ (r ^ η) ^ 2) :
    Tendsto (fun r => ρ r ^ 2 / r ^ 2) atTop (𝓝[>] 0) := by
  have h0 : Tendsto (fun r : ℝ => (r ^ (-(1 - η))) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hη1)).pow 2
  have hτ0 : Tendsto (fun r : ℝ => ρ r ^ 2 / r ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun r => div_nonneg (sq_nonneg (ρ r))
      (sq_nonneg r)) ?_ h0
    filter_upwards [hb, eventually_gt_atTop 0] with r hb hr0
    rw [neg_sub, Real.rpow_sub_one hr0.ne', div_pow]
    exact (div_le_div_iff_of_pos_right (pow_pos hr0 2)).2 hb
  exact tendsto_nhdsWithin_iff.2 ⟨hτ0, (eventually_gt_atTop 0).mono fun r hr0 =>
    div_pos (pow_pos (hρ r) 2) (pow_pos hr0 2)⟩

/-- `r^κ / √(ρ²) → 0` when `κ < η` and eventually `r^η ≤ 2ρ`. -/
theorem tendsto_rpow_div_sqrt_526 {ρ : ℝ → ℝ} {κ η : ℝ} (hκη : κ < η) (hρ : ∀ r, 0 < ρ r)
    (hb : ∀ᶠ r in atTop, r ^ η ≤ 2 * ρ r) :
    Tendsto (fun r => r ^ κ / Real.sqrt (ρ r ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ => 2 * r ^ (-(η - κ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hκη)).const_mul 2
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun r hr =>
    div_nonneg (Real.rpow_nonneg hr.le _) (Real.sqrt_nonneg _)) ?_ h0
  filter_upwards [hb, eventually_gt_atTop 0] with r hb hr0
  have hC := Real.rpow_pos_of_pos hr0 η
  have hA := Real.rpow_pos_of_pos hr0 κ
  rw [Real.sqrt_sq (hρ r).le, div_le_iff₀ (hρ r), neg_sub, Real.rpow_sub hr0,
    mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hC]
  nlinarith

/-- The conditions of the main sum at `t₁ = r^e`, `L = r^κ`. -/
theorem eventually_parM_526 (hd : 2 ≤ d) {e κ δ bb η₀ : ℝ} (he : 0 < e) (hδ : 0 < δ) (hκ1 : κ < 1)
    (hκ : 0 < κ) (hebb : e ≤ κ * bb) (hη₀ : κ * η₀ ≤ e) (hη₀0 : 0 ≤ η₀)
    (heκ : e * (1 + δ) < κ) :
    ∀ᶠ r : ℝ in atTop, r ^ e ≤ (r ^ κ) ^ bb ∧ 1 ≤ r ^ κ - 2 * trimWidth δ (r ^ e) ∧
      (r ^ κ - 2 * trimWidth δ (r ^ e)) ^ η₀ ≤ r ^ e ∧
      r ^ e ≤ r ^ κ - 2 * trimWidth δ (r ^ e) ∧
      9 * r ^ (-(d : ℝ) / 2) * polarCount d * (r ^ κ) ^ ((d : ℝ) / 2) ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  filter_upwards [eventually_gt_atTop 1, eventually_const_mul_rpow_le_526 heκ 9,
    eventually_const_mul_rpow_le_526 (a := κ * ((d : ℝ) / 2)) (b := (d : ℝ) / 2)
      (by nlinarith) (9 * polarCount d)] with r h1 h5 h7
  have hr0 : 0 < r := by linarith
  obtain ⟨hw1, hw2, -, hw0⟩ := trimWidth_rpow_le_526 he hδ h1.le
  have hX1 : 1 ≤ r ^ (e * (1 + δ)) := Real.one_le_rpow h1.le (by positivity)
  have hB := Real.rpow_pos_of_pos hr0 e
  have hsub : 0 ≤ r ^ κ - 2 * trimWidth δ (r ^ e) := by linarith
  refine ⟨?_, by linarith, ?_, by linarith, ?_⟩
  · rw [← Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1.le hebb
  · refine (Real.rpow_le_rpow (y := r ^ κ) hsub (by linarith) hη₀0).trans ?_
    rw [← Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1.le hη₀
  · rw [← Real.rpow_mul hr0.le]
    have e1 : r ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hr0]
      ring_nf
      exact Real.rpow_zero r
    have hN := Real.rpow_pos_of_pos hr0 (-(d : ℝ) / 2)
    calc 9 * r ^ (-(d : ℝ) / 2) * polarCount d * r ^ (κ * ((d : ℝ) / 2))
        = r ^ (-(d : ℝ) / 2) * (9 * polarCount d * r ^ (κ * ((d : ℝ) / 2))) := by ring
      _ ≤ r ^ (-(d : ℝ) / 2) * r ^ ((d : ℝ) / 2) := mul_le_mul_of_nonneg_left h7 hN.le
      _ = 1 := e1

/-- **The parameters of the proof of Theorem 5.26** (step 9 (c)): `t₁ = r^e`, `L = r^κ`,
`ρ = √(r^{2η} - r^{2e})` (`t = ρ²`), for exponents with `eγ > d/2`, `e(1 + δ) < κβ`,
`e ≤ κ b`, `κ η₀ ≤ e`, `κ < η < 1`, satisfy the conditions of the steps 3-5, of the cells
(5.124), of the frames (5.125) and of the main sum. -/
theorem exists_parameters_526 (hd : 2 ≤ d) {e κ η β bb δ γ η₀ : ℝ} (he : 0 < e) (hδ : 0 < δ)
    (hκ : 0 < κ) (hκη : κ < η) (hη1 : η < 1) (heγ : (d : ℝ) / 2 < e * γ) (hβ1 : β < 1)
    (heβ : e * (1 + δ) < κ * β) (hebb : e ≤ κ * bb) (hη₀ : κ * η₀ ≤ e) (hη₀0 : 0 ≤ η₀) :
    ∃ t₁ ρ L : ℝ → ℝ, (∀ r, 0 < ρ r) ∧
      (∀ᶠ r in atTop, 2 ≤ t₁ r ∧ t₁ r < r ^ η ∧ ρ r = Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2)) ∧
      Tendsto (fun r => r ^ ((d : ℝ) / 2) * t₁ r ^ (-γ)) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r ∧
        2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ (d : ℝ) * L r ^ 2 ≤ ρ r ^ 2) ∧
      Tendsto (fun r => L r / Real.sqrt (ρ r ^ 2)) atTop (𝓝 0) ∧
      (∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ (β * η₀) ≤ t₁ r ∧
        t₁ r ≤ L r ^ (β / (1 + δ)) ∧ 2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧
        2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ L r ^ 2 ≤ 4 * ρ r ^ 2) ∧
      (∀ᶠ r in atTop, t₁ r ≤ L r ^ bb ∧ 1 ≤ L r - 2 * trimWidth δ (t₁ r) ∧
        (L r - 2 * trimWidth δ (t₁ r)) ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r - 2 * trimWidth δ (t₁ r) ∧
        9 * r ^ (-(d : ℝ) / 2) * polarCount d * L r ^ ((d : ℝ) / 2) ≤ 1) ∧
      Tendsto L atTop atTop ∧ Tendsto (fun r => ρ r ^ 2 / r ^ 2) atTop (𝓝[>] 0) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβκ : κ * β < κ := by nlinarith
  have heκ : e * (1 + δ) < κ := heβ.trans hβκ
  have heη : e < η := by nlinarith
  have hκ1 : κ < 1 := hκη.trans hη1
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ, ρ = fun r => if 0 < (r ^ η) ^ 2 - (r ^ e) ^ 2 then
    Real.sqrt ((r ^ η) ^ 2 - (r ^ e) ^ 2) else 1 := ⟨_, rfl⟩
  have hρ : ∀ r, 0 < ρ r := fun r => by
    simp only [hρdef]
    split_ifs with h
    · exact Real.sqrt_pos.2 h
    · exact one_pos
  -- the eventual inequalities
  have hev : ∀ᶠ r : ℝ in atTop, 1 < r ∧ 2 ≤ r ^ e ∧ (2 * d + 2) * r ^ κ ≤ r ^ η ∧
      2 * r ^ e ≤ r ^ η ∧ 9 * r ^ (e * (1 + δ)) ≤ r ^ κ ∧
      9 * r ^ (e * (1 + δ)) ≤ r ^ (κ * β) := by
    filter_upwards [eventually_gt_atTop 1, (tendsto_rpow_atTop he).eventually_ge_atTop 2,
      eventually_const_mul_rpow_le_526 hκη (2 * d + 2), eventually_const_mul_rpow_le_526 heη 2,
      eventually_const_mul_rpow_le_526 heκ 9, eventually_const_mul_rpow_le_526 heβ 9]
      with r h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hρe : ∀ᶠ r : ℝ in atTop, ρ r = Real.sqrt ((r ^ η) ^ 2 - (r ^ e) ^ 2) ∧
      ρ r ^ 2 = (r ^ η) ^ 2 - (r ^ e) ^ 2 := by
    filter_upwards [hev] with r h
    have hr0 : 0 < r := by linarith [h.1]
    have hlt : r ^ e < r ^ η := Real.rpow_lt_rpow_of_exponent_lt h.1 heη
    have hpos : 0 < (r ^ η) ^ 2 - (r ^ e) ^ 2 := by
      have := Real.rpow_pos_of_pos hr0 e
      nlinarith
    have h1 : ρ r = Real.sqrt ((r ^ η) ^ 2 - (r ^ e) ^ 2) := by
      simp only [hρdef, hpos, ↓reduceIte]
    exact ⟨h1, by rw [h1, Real.sq_sqrt hpos.le]⟩
  have hρb : ∀ᶠ r : ℝ in atTop, (d : ℝ) * (r ^ κ) ^ 2 ≤ ρ r ^ 2 ∧ (r ^ κ) ^ 2 ≤ ρ r ^ 2 ∧
      r ^ η ≤ 2 * ρ r ∧ ρ r ^ 2 ≤ (r ^ η) ^ 2 := by
    filter_upwards [hev, hρe] with r h hρr
    have hr0 : 0 < r := by linarith [h.1]
    exact sq_bounds_526 (Real.rpow_pos_of_pos hr0 κ) (Real.rpow_pos_of_pos hr0 e)
      (Real.rpow_pos_of_pos hr0 η) (hρ r) hd0 h.2.2.1 h.2.2.2.1 hρr.2
  refine ⟨fun r => r ^ e, ρ, fun r => r ^ κ, hρ, ?_, ?_, ?_,
    tendsto_rpow_div_sqrt_526 hκη hρ (hρb.mono fun r h => h.2.2.1), ?_,
    eventually_parM_526 hd he hδ hκ1 hκ hebb hη₀ hη₀0 heκ, tendsto_rpow_atTop hκ,
    tendsto_sq_div_sq_526 hη1 hρ (hρb.mono fun r h => h.2.2.2)⟩
  · filter_upwards [hev, hρe] with r h hρr
    exact ⟨h.2.1, Real.rpow_lt_rpow_of_exponent_lt h.1 heη, hρr.1⟩
  · exact (tendsto_rpow_half_mul_rpow_neg_526 heγ 1).congr fun r => by rw [one_mul]
  · filter_upwards [hev, hρb] with r h hb
    have hr0 : 0 < r := by linarith [h.1]
    refine ⟨Real.one_le_rpow h.1.le hκ.le, h.2.1, ?_, ?_, ?_, hb.1⟩
    · rw [← Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow_of_exponent_le h.1.le hη₀
    · exact Real.rpow_le_rpow_of_exponent_le h.1.le (by nlinarith)
    · exact (trimWidth_rpow_le_526 he hδ h.1.le).2.2.1.trans h.2.2.2.2.1
  · filter_upwards [hev, hρb] with r h hb
    have hr0 : 0 < r := by linarith [h.1]
    have hw := trimWidth_rpow_le_526 he hδ h.1.le
    have hX1 : 1 ≤ r ^ (e * (1 + δ)) := Real.one_le_rpow h.1.le (by positivity)
    refine ⟨Real.one_le_rpow h.1.le hκ.le, h.2.1, ?_, ?_, ?_, hw.2.2.1.trans h.2.2.2.2.1,
      by nlinarith [hb.2.1, sq_nonneg (ρ r)]⟩
    · rw [← Real.rpow_mul hr0.le]
      refine Real.rpow_le_rpow_of_exponent_le h.1.le ?_
      have : β * η₀ ≤ η₀ := mul_le_of_le_one_left hη₀0 hβ1.le
      nlinarith
    · rw [← Real.rpow_mul hr0.le]
      refine Real.rpow_le_rpow_of_exponent_le h.1.le ?_
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      linarith
    · rw [← Real.rpow_mul hr0.le]
      linarith [hw.1, h.2.2.2.2.2]

end Parameters



section General7d

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} [IsProbabilityMeasure P] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']

/-- Convergence in law depends on the limit only through its law. -/
theorem tendstoInDistribution_congr_limit_526 {X : ℝ → Ω → ℝ} {Z : Ω' → ℝ} {Z' : Ω'' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ => P) μ') (hZ' : AEMeasurable Z' μ'')
    (he : μ'.map Z = μ''.map Z') : TendstoInDistribution X atTop Z' (fun _ => P) μ'' := by
  refine ⟨h.forall_aemeasurable, hZ', ?_⟩
  have e : (⟨μ''.map Z', inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ'.map Z, inferInstance⟩ := Subtype.ext he.symm
  rw [e]
  exact h.tendsto

/-- A family vanishing identically converges in law to `N(0, 0)`. -/
theorem tendstoInDistribution_zero_526 :
    TendstoInDistribution (fun (_ : ℝ) (_ : Ω) => (0 : ℝ)) atTop id (fun _ => P)
      (gaussianReal 0 0) := by
  refine ⟨fun _ => aemeasurable_const, aemeasurable_id, ?_⟩
  have e : (⟨P.map fun _ => (0 : ℝ), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 0).map id,
        inferInstance⟩ := Subtype.ext (by
    simp only [Measure.map_const, measure_univ, one_smul, Measure.map_id, gaussianReal_zero_var])
  exact tendsto_const_nhds.congr fun _ => e.symm

end General7d

section BoundedWeight

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- The weighted fluctuation is linear in the weight: `fluct(H, c f) = c fluct(H, f)`. -/
theorem weightedFluct526_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Ω → Vec d → ℝ) (r c : ℝ) (f : Vec d → ℝ) (a : Ω) :
    weightedFluct526 P H r (fun x => c * f x) a = c * weightedFluct526 P H r f a := by
  unfold weightedFluct526
  simp only [mul_assoc, integral_const_mul]
  ring

/-- **Steps 1-11 for a bounded vector weight** (any bound `|F_b| ≤ C`): the sum
`Σ_b r^{d/2} ∫ F_b(x) (J_b(rx) - E J_b(rx)) dx` converges in law to
`N(0, Σ_{b,b'} E_μ[Q_b Q_{b'}] ∫ F_b F_{b'})`: by scaling from `|F_b| ≤ 1`
(`tendstoInDistribution_sum_version_526`), and for `∫ |F_b| = 0` for every `b` the sum vanishes. -/
theorem tendstoInDistribution_sum_version_bdd_526 {s η₀ bb β C' : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η₀) (hb : η₀ ≤ bb) (hb1 : bb < 1) (hbβ : bb * (1 + δ) ≤ β)
    (hβ1 : β < 1) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η₁ : ℝ} (hη₁ : η₁ < 1) (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (hμG : IsGaussianQuadraticForm μ) (hμ : IsJ1QuadraticLimit P η₁ μ)
    {η : ℝ} (hη : 0 < η) (hηγ : (d : ℝ) / 2 < η * γ)
    {F : Fin (polarCount d) → Vec d → ℝ} (hFm : ∀ b, Measurable (F b)) {C : ℝ}
    (hFC : ∀ b x, |F b x| ≤ C) (hF : ∀ b, Integrable (F b))
    {t₁ ρ L : ℝ → ℝ} (hρ : ∀ r, 0 < ρ r)
    (hpar : ∀ᶠ r in atTop, 2 ≤ t₁ r ∧ t₁ r < r ^ η ∧
      ρ r = Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2))
    (ht₁ : Tendsto (fun r => r ^ ((d : ℝ) / 2) * t₁ r ^ (-γ)) atTop (𝓝 0))
    (hparC : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ (d : ℝ) * L r ^ 2 ≤ ρ r ^ 2)
    (hLt : Tendsto (fun r => L r / Real.sqrt (ρ r ^ 2)) atTop (𝓝 0))
    (hparF : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ (β * η₀) ≤ t₁ r ∧
      t₁ r ≤ L r ^ (β / (1 + δ)) ∧ 2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ L r ^ 2 ≤ 4 * ρ r ^ 2)
    (hparM : ∀ᶠ r in atTop, t₁ r ≤ L r ^ bb ∧ 1 ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      (L r - 2 * trimWidth δ (t₁ r)) ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      9 * r ^ (-(d : ℝ) / 2) * polarCount d * L r ^ ((d : ℝ) / 2) ≤ 1)
    (hL : Tendsto L atTop atTop) (hτ : Tendsto (fun r => ρ r ^ 2 / r ^ 2) atTop (𝓝[>] 0)) :
    TendstoInDistribution (fun r a => ∑ b, weightedFluct526 P (fun a z => V a (z, r ^ η,
        pairFst (polarPoint b), pairSnd (polarPoint b))) r (F b) a) atTop id (fun _ => P)
      (gaussianReal 0 (∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, F b x * F b' x).toNNReal) := by
  by_cases h0 : ∀ b, ∫ x, |F b x| = 0
  · have hae : ∀ b, F b =ᵐ[volume] 0 := fun b => by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (F b x))
        (hF b).abs).1 (h0 b)] with x hx
      simpa using hx
    have hX : (fun r a => ∑ b, weightedFluct526 P (fun a z => V a (z, r ^ η,
        pairFst (polarPoint b), pairSnd (polarPoint b))) r (F b) a) = fun _ _ => 0 :=
      funext fun r => funext fun a => Finset.sum_eq_zero fun b _ =>
        weightedFluct526_eq_zero_of_integral_abs (hF b) (h0 b) _ r a
    have hv : ∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, F b x * F b' x = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => by
        rw [integral_eq_zero_of_ae ((hae b).mono fun x hx => by simp [hx]), mul_zero]
    rw [hX, hv, Real.toNNReal_zero]
    exact tendstoInDistribution_zero_526
  push Not at h0
  obtain ⟨b₀, hb₀⟩ := h0
  have hF0 : 0 < ∫ x, |F b₀ x| :=
    lt_of_le_of_ne (integral_nonneg fun x => abs_nonneg _) (Ne.symm hb₀)
  set K : ℝ := max C 1 with hKdef
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set G : Fin (polarCount d) → Vec d → ℝ := fun b x => K⁻¹ * F b x with hGdef
  have hG1 : ∀ b x, |G b x| ≤ 1 := fun b x => by
    simp only [hGdef, abs_mul, abs_of_pos (inv_pos.2 hK), inv_mul_le_iff₀ hK, mul_one]
    exact (hFC b x).trans (le_max_left _ _)
  have hG0 : 0 < ∫ x, |G b₀ x| := by
    simp only [hGdef, abs_mul, abs_of_pos (inv_pos.2 hK), integral_const_mul]
    exact mul_pos (inv_pos.2 hK) hF0
  have h := tendstoInDistribution_sum_version_526 hd hΛ hw hb hb1 hbβ hβ1 hc hP W hW hVm hV hVb
    hVq hη₁ μ hμG hμ hη hηγ (F := G) (fun b => (hFm b).const_mul _) hG1
    (fun b => (hF b).const_mul _) hG0 hρ hpar ht₁ hparC hLt hparF hparM hL hτ
  have hK' := h.continuous_comp (continuous_const_mul K)
  have hX : (fun r => (fun x => K * x) ∘ fun a => ∑ b, weightedFluct526 P (fun a z =>
      V a (z, r ^ η, pairFst (polarPoint b), pairSnd (polarPoint b))) r (G b) a) =
      fun r a => ∑ b, weightedFluct526 P (fun a z => V a (z, r ^ η,
        pairFst (polarPoint b), pairSnd (polarPoint b))) r (F b) a := by
    funext r a
    simp only [Function.comp_apply, hGdef, weightedFluct526_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by field_simp
  rw [hX] at hK'
  refine tendstoInDistribution_congr_limit_526 hK' aemeasurable_id ?_
  rw [Measure.map_id, show ((fun x => K * x) ∘ id : ℝ → ℝ) = (K * ·) from rfl,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  have hv : ∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, G b x * G b' x =
      (K ^ 2)⁻¹ * ∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, F b x * F b' x := by
    simp only [Finset.mul_sum, hGdef]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext x
    field_simp
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', hv]
  rw [mul_max_of_nonneg _ _ (sq_nonneg K), mul_zero, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

end BoundedWeight


section WhiteNoiseMatch

open scoped InnerProductSpace RealInnerProductSpace

/-- Convergence in law is unchanged by changing the variables for small `r`. -/
theorem tendstoInDistribution_congr_eventually_526 {E Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {X Y : ℝ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) μ') (hY : ∀ r, AEMeasurable (Y r) P)
    (he : ∀ᶠ r in atTop, X r = Y r) : TendstoInDistribution Y atTop Z (fun _ => P) μ' := by
  refine ⟨hY, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [he] with r hr
  exact Subtype.ext (congrArg (fun g => P.map g) hr)

/-- `E[Q(p, q) Q(p', q')] = Σ_{b,b'} c_b(p, q) c_{b'}(p', q') E[Q_b Q_{b'}]` (polarization,
`polarCombo_polarCoeff`). -/
theorem integral_quadFormValue_mul_eq_526 {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)}
    (hμ : IsGaussianQuadraticForm μ) (p q p' q' : Vec d) :
    ∫ M, quadFormValue M p q * quadFormValue M p' q'
      ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) =
      ∑ b, ∑ b', polarCoeff p q b * polarCoeff p' q' b' * polarMoment526 μ b b' := by
  have hint : ∀ b b' : Fin (polarCount d), Integrable (fun M : Fin (d + d) → Fin (d + d) → ℝ =>
      quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) *
        quadFormValue M (pairFst (polarPoint b')) (pairSnd (polarPoint b')))
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := fun b b' =>
    (memLp_quadFormValue_526 hμ _ _).integrable_mul (memLp_quadFormValue_526 hμ _ _)
  have h : ∀ M, quadFormValue M p q * quadFormValue M p' q' = ∑ b, ∑ b',
      polarCoeff p q b * polarCoeff p' q' b' *
        (quadFormValue M (pairFst (polarPoint b)) (pairSnd (polarPoint b)) *
          quadFormValue M (pairFst (polarPoint b')) (pairSnd (polarPoint b'))) := fun M => by
    rw [← polarCombo_polarCoeff M p q, ← polarCombo_polarCoeff M p' q', polarCombo, polarCombo,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => (hint b b').const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun b' _ => (hint b b').const_mul _]
  simp_rw [integral_const_mul]
  rfl

/-- **The variance of the limit** (step 11 against (5.76)): for `g_k = f_k` a.e., the variance
`Σ_{k,l} t_k t_l ∫ ⟪f_k ⊗ c(p_k, q_k), K (f_l ⊗ c(p_l, q_l))⟫` of `Σ_k t_k ∫ f_k W(·, p_k, q_k)`
is `Σ_{b,b'} E_μ[Q_b Q_{b'}] ∫ F_b F_{b'}` with the vector weight
`F_b = Σ_k t_k c_b(p_k, q_k) g_k`. -/
theorem sum_integral_inner_quadNoiseTest_eq_526
    {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)} (hμ : IsGaussianQuadraticForm μ)
    {κ : Type*} [Fintype κ] (t : κ → ℝ) (f : κ → Lp ℝ 2 (volume : Measure (Vec d)))
    (g : κ → Vec d → ℝ) (hfg : ∀ k, (f k : Vec d → ℝ) =ᵐ[volume] g k) (p q : κ → Vec d) :
    ∑ k, ∑ l, t k * t l * ∫ x, ⟪quadNoiseTest (f k) (p k) (q k) x,
        Matrix.toEuclideanLin (quadFormCovariance μ) (quadNoiseTest (f l) (p l) (q l) x)⟫ =
      ∑ b, ∑ b', polarMoment526 μ b b' * ∫ x, (∑ k, t k * polarCoeff (p k) (q k) b * g k x) *
        (∑ l, t l * polarCoeff (p l) (q l) b' * g l x) := by
  have hg2 : ∀ k, MemLp (g k) 2 volume := fun k => (Lp.memLp (f k)).ae_eq (hfg k)
  have hI : ∀ k l, ∫ x, f k x * f l x = ∫ x, g k x * g l x := fun k l =>
    integral_congr_ae (by filter_upwards [hfg k, hfg l] with x h1 h2; rw [h1, h2])
  have hint : ∀ k l, Integrable fun x => g k x * g l x := fun k l =>
    (hg2 k).integrable_mul (hg2 l)
  set T : κ → κ → Fin (polarCount d) → Fin (polarCount d) → ℝ := fun k l b b' =>
    t k * polarCoeff (p k) (q k) b * (t l * polarCoeff (p l) (q l) b') *
      (∫ x, g k x * g l x) * polarMoment526 μ b b' with hTdef
  calc _ = ∑ k, ∑ l, ∑ b, ∑ b', T k l b b' := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [integral_inner_quadNoiseTest, inner_quadCoeff_quadFormCovariance hμ,
          integral_quadFormValue_mul_eq_526 hμ, hI]
        simp only [Finset.mul_sum, hTdef]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        ring
    _ = ∑ k, ∑ b, ∑ l, ∑ b', T k l b b' :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ b, ∑ b', ∑ l, T k l b b' :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ k, ∑ b', ∑ l, T k l b b' := Finset.sum_comm
    _ = ∑ b, ∑ b', ∑ k, ∑ l, T k l b b' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        have e : ∀ x, (∑ k, t k * polarCoeff (p k) (q k) b * g k x) *
            (∑ l, t l * polarCoeff (p l) (q l) b' * g l x) = ∑ k, ∑ l,
              t k * polarCoeff (p k) (q k) b * (t l * polarCoeff (p l) (q l) b') *
                (g k x * g l x) := fun x => by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        simp_rw [e]
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          (hint k l).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul]
        simp only [hTdef]
        ring

variable {Λ δ γ α σ θ C₀ : ℝ}

/-- **(5.77) for the version** (steps 2-11, with the white noise): for bounded measurable
integrable `g_k = f_k` a.e., the weighted fluctuations of `V(·, r^η, p_k, q_k)` converge jointly
in law to `(∫ f_k W(·, p_k, q_k))_k`: step 2 (`tendstoInDistribution_of_entryWeights_526`, the
fields are quadratic forms by `hVq`), each vector weight by
`tendstoInDistribution_sum_version_bdd_526`, and the variance of the white noise by
`sum_integral_inner_quadNoiseTest_eq_526`. -/
theorem tendstoInDistribution_version_whiteNoise_526 {s η₀ bb β C' : ℝ} (hd : 2 ≤ d)
    (hΛ : 1 < Λ) (hw : BlockWindow d s δ γ η₀) (hb : η₀ ≤ bb) (hb1 : bb < 1)
    (hbβ : bb * (1 + δ) ≤ β) (hβ1 : β < 1) (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}
    (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hVb : ∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
      V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    {η₁ : ℝ} (hη₁ : η₁ < 1) (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ))
    (hμG : IsGaussianQuadraticForm μ) (hμ : IsJ1QuadraticLimit P η₁ μ)
    {Ω : Type*} [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
    (Wn : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ)
    (hWn : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) Wn)
    {η : ℝ} (hη : 0 < η) (hηγ : (d : ℝ) / 2 < η * γ)
    {κ : Type*} [Fintype κ] (f : κ → Lp ℝ 2 (volume : Measure (Vec d))) (g : κ → Vec d → ℝ)
    (hgm : ∀ k, Measurable (g k)) {B : ℝ} (hgB : ∀ k x, |g k x| ≤ B)
    (hg : ∀ k, Integrable (g k)) (hfg : ∀ k, (f k : Vec d → ℝ) =ᵐ[volume] g k)
    (pf qf : κ → Vec d)
    {t₁ ρ L : ℝ → ℝ} (hρ : ∀ r, 0 < ρ r)
    (hpar : ∀ᶠ r in atTop, 2 ≤ t₁ r ∧ t₁ r < r ^ η ∧
      ρ r = Real.sqrt ((r ^ η) ^ 2 - t₁ r ^ 2))
    (ht₁ : Tendsto (fun r => r ^ ((d : ℝ) / 2) * t₁ r ^ (-γ)) atTop (𝓝 0))
    (hparC : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ (d : ℝ) * L r ^ 2 ≤ ρ r ^ 2)
    (hLt : Tendsto (fun r => L r / Real.sqrt (ρ r ^ 2)) atTop (𝓝 0))
    (hparF : ∀ᶠ r in atTop, 1 ≤ L r ∧ 2 ≤ t₁ r ∧ L r ^ (β * η₀) ≤ t₁ r ∧
      t₁ r ≤ L r ^ (β / (1 + δ)) ∧ 2 * trimWidth δ (t₁ r) ≤ L r ^ β ∧
      2 * localizationOuterRadius δ (t₁ r) ≤ L r ∧ L r ^ 2 ≤ 4 * ρ r ^ 2)
    (hparM : ∀ᶠ r in atTop, t₁ r ≤ L r ^ bb ∧ 1 ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      (L r - 2 * trimWidth δ (t₁ r)) ^ η₀ ≤ t₁ r ∧ t₁ r ≤ L r - 2 * trimWidth δ (t₁ r) ∧
      9 * r ^ (-(d : ℝ) / 2) * polarCount d * L r ^ ((d : ℝ) / 2) ≤ 1)
    (hL : Tendsto L atTop atTop) (hτ : Tendsto (fun r => ρ r ^ 2 / r ^ 2) atTop (𝓝[>] 0)) :
    TendstoInDistribution (fun r a k => weightedFluct526 P (fun a z => V a (z, r ^ η, pf k, qf k))
        r (g k) a) atTop (fun o k => Wn (quadNoiseTest (f k) (pf k) (qf k)) o) (fun _ => P) Pw := by
  classical
  set c : κ → Fin (polarCount d) → ℝ := fun k b => polarCoeff (pf k) (qf k) b with hcdef
  set J : ℝ → Fin (polarCount d) → CoefficientField d Λ → Vec d → ℝ := fun r b a z =>
    if 0 < r then V a (z, r ^ η, pairFst (polarPoint b), pairSnd (polarPoint b)) else 0
    with hJdef
  set M : ℝ := ∑ b : Fin (polarCount d), (Λ * euclideanSq (pairFst (polarPoint b)) +
    euclideanSq (pairSnd (polarPoint b))) with hMdef
  have hsq : ∀ v : Vec d, 0 ≤ euclideanSq v := euclideanSq_nonneg_of_vec
  have hM0 : ∀ b : Fin (polarCount d), 0 ≤ Λ * euclideanSq (pairFst (polarPoint b)) +
      euclideanSq (pairSnd (polarPoint b)) := fun b =>
    add_nonneg (mul_nonneg (by linarith) (hsq _)) (hsq _)
  have hJm : ∀ r b, Measurable fun p : CoefficientField d Λ × Vec d => J r b p.1 p.2 := by
    intro r b
    by_cases hr : 0 < r
    · simp only [hJdef, hr, ↓reduceIte]
      exact hVm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    · simp only [hJdef, hr, ↓reduceIte]
      exact measurable_const
  have hJ : ∀ r b a z, |J r b a z| ≤ M := by
    intro r b a z
    by_cases hr : 0 < r
    · simp only [hJdef, hr, ↓reduceIte]
      obtain ⟨h0, h1⟩ := hVb a z (r ^ η) (Real.rpow_pos_of_pos hr η) _ _
      rw [abs_of_nonneg h0]
      exact h1.trans (Finset.single_le_sum (fun b _ => hM0 b) (Finset.mem_univ b))
    · simp only [hJdef, hr, ↓reduceIte, abs_zero]
      exact Finset.sum_nonneg fun b _ => hM0 b
  have hZ : AEMeasurable (fun o k => Wn (quadNoiseTest (f k) (pf k) (qf k)) o) Pw :=
    (measurable_pi_iff.2 fun k => hWn.1 _).aemeasurable
  -- step 2 with the fields `H_k = Σ_b c_{kb} J_b`
  have h2 := tendstoInDistribution_of_entryWeights_526 (P := P) (P' := Pw) (J := J) (c := c)
    (H := fun r k a z => ∑ b, c k b * J r b a z) hJm hJ (fun r k a z => rfl) hgm hg hZ
    (fun t => ?_)
  · refine tendstoInDistribution_congr_eventually_526 h2 (Y := fun r a k =>
      weightedFluct526 P (fun a z => V a (z, r ^ η, pf k, qf k)) r (g k) a)
      (fun r => (measurable_pi_iff.2 fun k =>
      measurable_weightedFluct526 (hVm.comp (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const))) (hgm k) r).aemeasurable) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    funext a k
    congr 1
    funext a' z
    simp only [hJdef, hr, ↓reduceIte, hcdef]
    rw [sum_polarCoeff_mul, ← hVq a' z (r ^ η) (Real.rpow_pos_of_pos hr η)]
  -- each vector weight
  set F : Fin (polarCount d) → Vec d → ℝ := fun b x => ∑ k, t k * c k b * g k x with hFdef
  have hFm : ∀ b, Measurable (F b) := fun b =>
    Finset.measurable_sum _ fun k _ => (hgm k).const_mul _
  have hF : ∀ b, Integrable (F b) := fun b =>
    integrable_finsetSum _ fun k _ => (hg k).const_mul _
  have hFC : ∀ b x, |F b x| ≤ ∑ b', ∑ k, |t k * c k b'| * B := fun b x => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun b' => ∑ k, |t k * c k b'| * B)
      (fun b' _ => Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
        ((abs_nonneg _).trans (hgB k x))) (Finset.mem_univ b))
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hgB k x) (abs_nonneg _)
  have h1 := tendstoInDistribution_sum_version_bdd_526 hd hΛ hw hb hb1 hbβ hβ1 hc hP W hW hVm hV
    hVb hVq hη₁ μ hμG hμ hη hηγ hFm hFC hF hρ hpar ht₁ hparC hLt hparF hparM hL hτ
  have h1' := tendstoInDistribution_congr_eventually_526 h1 (Y := fun r a =>
      ∑ b, weightedFluct526 P (J r b) r
      (fun x => ∑ k, t k * c k b * g k x) a)
    (fun r => (Finset.measurable_sum _ fun b _ => measurable_weightedFluct526 (hJm r b)
      (hFm b) r).aemeasurable) (by
    filter_upwards [eventually_gt_atTop 0] with r hr
    funext a
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    funext a' z
    simp only [hJdef, hr, ↓reduceIte])
  refine tendstoInDistribution_congr_limit_526 h1' ((Finset.measurable_sum _ fun k _ =>
    (hWn.1 _).const_mul _).aemeasurable) ?_
  rw [Measure.map_id, hWn.map_sum t]
  congr 2
  exact (sum_integral_inner_quadNoiseTest_eq_526 hμG t f g hfg pf qf).symm

end WhiteNoiseMatch

end QSH
