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
  `tendstoInDistribution_of_localization_526`.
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

end Fluct

end QSH
