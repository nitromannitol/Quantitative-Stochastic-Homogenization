import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Variance
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Trimming
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526WeightLimit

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
  `t(r)`, `t₁(r)`, `L(r)`, `w(r)` satisfying the hypotheses of (5.124) and (5.125).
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

end QSH
