import QuantitativeStochasticHomogenization.Ch04.Sec03.GaussianJensen

/-!
# Jensen's inequality for heat kernel averages over the semigroup

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
the proofs of Lemma 4.15 (Steps 0 and 1) and of Lemma 4.16. With `T = √(R² - r²)`, Jensen's
inequality and the semigroup property `Φ_{x,T} ∗ Φ_r = Φ_{x,R}` give
`‖f ∗ Φ_r - ξ‖_{L²(Φ_{x,T})} ≤ ‖f - ξ‖_{L²(Φ_{x,R})}`, where `(f ∗ Φ_r)(y) = ∫ Φ_{y,r}(z) f(z) dz`.

Proved here:
* `integrable_heatKernel_mul_euclideanSq_sub`: `Φ_{x,R} |f - ξ|²` is integrable when
  `Φ_{x,R} |f|²` is;
* `integrable_heatKernel_smul_of_euclideanSq`: `Φ_{y,r} f` is integrable when `Φ_{y,r} |f|²` is;
* `ae_integrable_heatKernel_smul_of_gaussian`: for `r < R`, `Φ_{y,r} f` is integrable for almost
  every `y` when `Φ_{x,R} |f|²` is;
* `euclideanSq_integral_heatKernel_smul_sub_le`: the pointwise Jensen inequality
  `|∫ Φ_{y,r} f - ξ|² ≤ ∫ Φ_{y,r} |f - ξ|²`;
* `integrable_heatKernel_mul_euclideanSq_smoothed_sub` and
  `integral_heatKernel_mul_euclideanSq_smoothed_sub_le`: for `R² = T² + r²`,
  `y ↦ Φ_{x,T}(y) |∫ Φ_{y,r} f - ξ|²` is integrable and
  `∫ Φ_{x,T}(y) |∫ Φ_{y,r} f - ξ|² dy ≤ ∫ Φ_{x,R} |f - ξ|²`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `|v - ξ|² ≤ 2 |v|² + 2 |ξ|²`. -/
private theorem euclideanSq_sub_const_le_jensen (v ξ : Vec d) :
    euclideanSq (v - ξ) ≤ 2 * euclideanSq v + 2 * euclideanSq ξ := by
  simp only [euclideanSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (v i + ξ i)]

private theorem euclideanSq_nonneg_jensen (v : Vec d) : 0 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem continuous_euclideanSq_sub_const_jensen (ξ : Vec d) :
    Continuous fun v : Vec d => euclideanSq (v - ξ) := by
  unfold euclideanSq dot
  fun_prop

private theorem aestronglyMeasurable_heatKernel_mul_euclideanSq_sub (x : Vec d) (R : ℝ)
    {f : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume) (ξ : Vec d) :
    AEStronglyMeasurable (fun z => heatKernel x R z * euclideanSq (f z - ξ)) volume :=
  (heatKernel_aestronglyMeasurable x R).mul
    ((continuous_euclideanSq_sub_const_jensen ξ).comp_aestronglyMeasurable hfm)

/-- `Φ_{x,R} |f - ξ|²` is integrable when `f` is measurable and `Φ_{x,R} |f|²` is integrable. -/
theorem integrable_heatKernel_mul_euclideanSq_sub (x : Vec d) {R : ℝ} (hR : 0 < R)
    {f : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel x R z * euclideanSq (f z)) (ξ : Vec d) :
    Integrable fun z => heatKernel x R z * euclideanSq (f z - ξ) := by
  refine ((hf.const_mul 2).add ((integrable_heatKernel x hR).mul_const (2 * euclideanSq ξ))).mono'
    (aestronglyMeasurable_heatKernel_mul_euclideanSq_sub x R hfm ξ)
    (Filter.Eventually.of_forall fun z => ?_)
  have h0 := heatKernel_nonneg x R z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (euclideanSq_nonneg_jensen _))]
  have := mul_le_mul_of_nonneg_left (euclideanSq_sub_const_le_jensen (f z) ξ) h0
  simp only [Pi.add_apply]
  linarith

/-- `Φ_{y,r} f` is integrable when `f` is measurable and `Φ_{y,r} |f|²` is integrable. -/
theorem integrable_heatKernel_smul_of_euclideanSq (y : Vec d) {r : ℝ} (hr : 0 < r)
    {f : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel y r z * euclideanSq (f z)) :
    Integrable fun z => heatKernel y r z • f z := by
  refine ((integrable_heatKernel y hr).add hf).mono'
    ((heatKernel_aestronglyMeasurable y r).smul hfm) (Filter.Eventually.of_forall fun z => ?_)
  have h0 := heatKernel_nonneg y r z
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have hle : ‖f z‖ ≤ 1 + euclideanSq (f z) := by
    refine (pi_norm_le_iff_of_nonneg
      (add_nonneg zero_le_one (euclideanSq_nonneg_jensen _))).2 fun i => ?_
    rw [Real.norm_eq_abs]
    have hi : f z i * f z i ≤ euclideanSq (f z) := by
      simp only [euclideanSq, dot]
      exact Finset.single_le_sum (f := fun l => f z l * f z l) (fun l _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    nlinarith [abs_mul_abs_self (f z i), sq_nonneg (|f z i| - 1)]
  have := mul_le_mul_of_nonneg_left hle h0
  simp only [Pi.add_apply]
  linarith

/-- For `0 < r < R`, `Φ_{y,r} f` is integrable for almost every `y` when `f` is measurable and
`Φ_{x,R} |f|²` is integrable. -/
theorem ae_integrable_heatKernel_smul_of_gaussian (x : Vec d) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) {f : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel x R z * euclideanSq (f z)) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), Integrable fun z => heatKernel y r z • f z := by
  filter_upwards [(integral_heatKernel_mul_eq_integral_integral x hr hrR hf).1] with y hy
  exact integrable_heatKernel_smul_of_euclideanSq y hr hfm hy

/-- **Jensen's inequality for a heat kernel average**: `|∫ Φ_{y,r} f - ξ|² ≤ ∫ Φ_{y,r} |f - ξ|²`
when `f` is measurable and `Φ_{y,r} |f|²` is integrable. -/
theorem euclideanSq_integral_heatKernel_smul_sub_le (y : Vec d) {r : ℝ} (hr : 0 < r)
    {f : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel y r z * euclideanSq (f z)) (ξ : Vec d) :
    euclideanSq ((∫ z, heatKernel y r z • f z) - ξ) ≤
      ∫ z, heatKernel y r z * euclideanSq (f z - ξ) := by
  have hfξm : AEStronglyMeasurable (fun z => f z - ξ) volume := hfm.sub aestronglyMeasurable_const
  have hfξ := integrable_heatKernel_mul_euclideanSq_sub y hr hfm hf ξ
  have hv := integrable_heatKernel_smul_of_euclideanSq y hr hfξm hfξ
  have hmean : (∫ z, heatKernel y r z • f z) - ξ = ∫ z, heatKernel y r z • (f z - ξ) := by
    simp only [smul_sub]
    rw [integral_sub (integrable_heatKernel_smul_of_euclideanSq y hr hfm hf)
      ((integrable_heatKernel y hr).smul_const ξ), integral_smul_const, integral_heatKernel y hr,
      one_smul]
  rw [hmean]
  exact euclideanSq_integral_heatKernel_le y hr hv hfξ

private theorem heatKernel_semigroup_data {r T R : ℝ} (hr : 0 < r) (hT : 0 < T) (hR : 0 < R)
    (hRTr : R ^ 2 = T ^ 2 + r ^ 2) : r < R ∧ Real.sqrt (R ^ 2 - r ^ 2) = T := by
  refine ⟨?_, ?_⟩
  · nlinarith
  · rw [hRTr, add_sub_cancel_right, Real.sqrt_sq hT.le]

/-- The Gaussian average `y ↦ ∫ Φ_{y,r} f` is measurable. -/
private theorem aestronglyMeasurable_integral_heatKernel_smul (r : ℝ) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun y => ∫ z, heatKernel y r z • f z) volume := by
  have hF : AEStronglyMeasurable (fun w : Vec d × Vec d => heatKernel w.1 r w.2 • f w.2)
      (volume.prod volume) :=
    (continuous_heatKernel_uncurry r).aestronglyMeasurable.smul (hfm.comp_snd (μ := volume))
  exact hF.integral_prod_right'

/-- The integrand of the smoothed `L²(Φ_{x,T})` bound is dominated by the semigroup average
`Φ_{x,T}(y) ∫ Φ_{y,r} |f - ξ|²`, which is integrable with integral `∫ Φ_{x,R} |f - ξ|²`. -/
private theorem smoothed_sub_le_data (x : Vec d) {r T R : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hR : 0 < R) (hRTr : R ^ 2 = T ^ 2 + r ^ 2) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel x R z * euclideanSq (f z)) (ξ : Vec d) :
    (Integrable fun y => heatKernel x T y * ∫ z, heatKernel y r z * euclideanSq (f z - ξ)) ∧
      (∫ z, heatKernel x R z * euclideanSq (f z - ξ)) =
        (∫ y, heatKernel x T y * ∫ z, heatKernel y r z * euclideanSq (f z - ξ)) ∧
      (∀ᵐ y ∂(volume : Measure (Vec d)),
        heatKernel x T y * euclideanSq ((∫ z, heatKernel y r z • f z) - ξ) ≤
          heatKernel x T y * ∫ z, heatKernel y r z * euclideanSq (f z - ξ)) := by
  obtain ⟨hrR, hTeq⟩ := heatKernel_semigroup_data hr hT hR hRTr
  have hg := integrable_heatKernel_mul_euclideanSq_sub x hR hfm hf ξ
  obtain ⟨-, hint, heq⟩ := integral_heatKernel_mul_eq_integral_integral x hr hrR hg
  rw [hTeq] at hint heq
  refine ⟨hint, heq, ?_⟩
  filter_upwards [(integral_heatKernel_mul_eq_integral_integral x hr hrR hf).1] with y hy
  exact mul_le_mul_of_nonneg_left (euclideanSq_integral_heatKernel_smul_sub_le y hr hfm hy ξ)
    (heatKernel_nonneg x T y)

/-- For `R² = T² + r²` with `r, T, R > 0`, the function `y ↦ Φ_{x,T}(y) |∫ Φ_{y,r} f - ξ|²` is
integrable when `f` is measurable and `Φ_{x,R} |f|²` is integrable. -/
theorem integrable_heatKernel_mul_euclideanSq_smoothed_sub (x : Vec d) {r T R : ℝ} (hr : 0 < r)
    (hT : 0 < T) (hR : 0 < R) (hRTr : R ^ 2 = T ^ 2 + r ^ 2) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel x R z * euclideanSq (f z)) (ξ : Vec d) :
    Integrable fun y => heatKernel x T y * euclideanSq ((∫ z, heatKernel y r z • f z) - ξ) := by
  obtain ⟨hint, -, hle⟩ := smoothed_sub_le_data x hr hT hR hRTr hfm hf ξ
  refine hint.mono' ((heatKernel_aestronglyMeasurable x T).mul
    ((continuous_euclideanSq_sub_const_jensen ξ).comp_aestronglyMeasurable
      (aestronglyMeasurable_integral_heatKernel_smul r hfm))) ?_
  filter_upwards [hle] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg x T y)
    (euclideanSq_nonneg_jensen _))]
  exact hy

/-- **Jensen's inequality over the heat semigroup** (AKM, proofs of Lemmas 4.15 and 4.16): for
`R² = T² + r²` with `r, T, R > 0`, `f` measurable with `Φ_{x,R} |f|²` integrable, and `ξ ∈ ℝᵈ`,
`∫ Φ_{x,T}(y) |∫ Φ_{y,r} f - ξ|² dy ≤ ∫ Φ_{x,R} |f - ξ|²`. -/
theorem integral_heatKernel_mul_euclideanSq_smoothed_sub_le (x : Vec d) {r T R : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hR : 0 < R) (hRTr : R ^ 2 = T ^ 2 + r ^ 2) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun z => heatKernel x R z * euclideanSq (f z)) (ξ : Vec d) :
    ∫ y, heatKernel x T y * euclideanSq ((∫ z, heatKernel y r z • f z) - ξ) ≤
      ∫ z, heatKernel x R z * euclideanSq (f z - ξ) := by
  obtain ⟨hint, heq, hle⟩ := smoothed_sub_le_data x hr hT hR hRTr hfm hf ξ
  rw [heq]
  exact integral_mono_ae
    (integrable_heatKernel_mul_euclideanSq_smoothed_sub x hr hT hR hRTr hfm hf ξ) hint hle

end QSH
