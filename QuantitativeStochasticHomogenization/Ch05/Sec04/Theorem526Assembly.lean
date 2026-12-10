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
  `|D| ≤ O_s(c_s c ∫ |f|)` by `osBound_step345_526`.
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
    (hF : ∀ r a z, |F r a z| ≤ M) (hG : ∀ r a z, |G r a z| ≤ M)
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
  · filter_upwards [eventually_ge_atTop 0, hD] with r hr hDr
    intro a
    have h := abs_weightedFluct526_sub_le hs (hFm r) (hGm r) (hF r) (hG r) hDr hf hr a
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
    (hF : ∀ r a z, |F r a z| ≤ M) (hJ : ∀ r a z, |J r a z| ≤ M)
    (hD : ∀ᶠ r in atTop, ∀ z,
      OsBound P (fun a => |F r a z - ∫ y, heatKernel z (ρ r) y * J r a y|) s (c r))
    (hc : Tendsto (fun r => r ^ ((d : ℝ) / 2) * c r) atTop (𝓝 0))
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    TendstoInMeasure P (fun r a => weightedFluct526 P (F r) r f a -
      r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
        ∫ y, weight526 f r (ρ r ^ 2) y * centered526 P (J r) a y)) atTop 0 := by
  set D : ℝ → Ω → ℝ := fun r a => (∫ x, f x * F r a (r • x)) -
    (r ^ d)⁻¹ * ∫ y, weight526 f r (ρ r ^ 2) y * J r a y with hDdef
  have heq : ∀ r, 0 < r → ∀ a, weightedFluct526 P (F r) r f a -
      r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
        ∫ y, weight526 f r (ρ r ^ 2) y * centered526 P (J r) a y) =
      r ^ ((d : ℝ) / 2) * (D r a - ∫ a', D r a' ∂P) := fun r hr a =>
    weightedFluct526_sub_eq_centered (P := P) (hFm r) (hJm r) (hF r) (hJ r) hf
      (integrable_weight526 hfm hf hr (pow_pos (hρ r) 2)) r a
  rcases (integral_nonneg (f := fun x => |f x|) fun x => abs_nonneg (f x)).lt_or_eq
    with hf0 | hf0
  swap
  · have hae : f =ᵐ[volume] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) hf.abs).1
        hf0.symm] with x hx
      simpa using hx
    have hD0 : ∀ r, 0 < r → ∀ a, D r a = 0 := by
      intro r hr a
      have hJa : Measurable (J r a) := (hJm r).comp (measurable_const.prodMk measurable_id)
      simp only [hDdef]
      rw [← integral_mul_heatAverage_eq_weight526 hfm hf hJa (hJ r a) hr (hρ r),
        integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]),
        integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]), sub_zero]
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hempty : {a | ε ≤ ‖weightedFluct526 P (F r) r f a -
        r ^ ((d : ℝ) / 2) * ((r ^ d)⁻¹ *
          ∫ y, weight526 f r (ρ r ^ 2) y * centered526 P (J r) a y) - (0 : Ω → ℝ) a‖} = ∅ := by
      ext a
      simp [heq r hr a, hD0 r hr, not_le.2 hε]
    rw [hempty, measure_empty]
  set A : ℝ := ∫ x, |f x| with hA
  refine tendstoInMeasure_of_osBound_526 (s := s) (by linarith)
    (Y := fun r a => r ^ ((d : ℝ) / 2) * |D r a|)
    (θ := fun r => r ^ ((d : ℝ) / 2) * (lemmaA4Const s * (c r * A)))
    (b := fun r => r ^ ((d : ℝ) / 2) * (2 * (lemmaA4Const s * (c r * A)))) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hD] with r hr hDr
    intro a
    have hO : OsBound P (fun a => |D r a|) s (lemmaA4Const s * (c r * A)) :=
      (osBound_step345_526 (hρ r) (hFm r) (hJm r) (hF r) (hJ r) hDr hfm hf hf0 hr
        (L := 1) one_pos).2
    have hE := (hO.integrable_and_integral_le hs fun _ => abs_nonneg _).2
    have hpos : 0 ≤ r ^ ((d : ℝ) / 2) := Real.rpow_nonneg hr.le _
    rw [heq r hr a, abs_mul, abs_of_nonneg hpos, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) hpos
    exact abs_integral_le_integral_abs.trans hE
  · filter_upwards [eventually_gt_atTop 0, hD] with r hr hDr
    exact (osBound_step345_526 (hρ r) (hFm r) (hJm r) (hF r) (hJ r) hDr hfm hf hf0 hr
      (L := 1) one_pos).2.const_mul (Real.rpow_pos_of_pos hr _)
  · have h := hc.const_mul (lemmaA4Const s * A)
    rw [mul_zero] at h
    exact h.congr fun r => by ring
  · have h := hc.const_mul (2 * lemmaA4Const s * A)
    rw [mul_zero] at h
    exact h.congr fun r => by ring

end Fluct

end QSH
