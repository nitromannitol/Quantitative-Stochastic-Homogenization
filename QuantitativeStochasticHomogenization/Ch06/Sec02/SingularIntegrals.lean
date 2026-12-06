import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Section 6.2: two singular integrals in polar coordinates

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8 (the estimate of the fractional seminorm of `ζ_ε ∗ g`).

For the Euclidean norm `|z|` of `ℝ^d`, `d ≥ 1`, and `θ > 0`:

* `exists_lintegral_rpow_lt_le`: `∫_{0 < |z| < θ} |z|^{γ - d} dz ≤ c(d, γ) θ^γ` for `γ > 0`;
* `exists_lintegral_rpow_ge_le`: `∫_{|z| ≥ θ} |z|^{-d - s} dz ≤ c(d, s) θ^{-s}` for `s > 0`.

Both are obtained from the formula for the integral of a radial function
(`lintegral_ofReal_comp_euclideanNorm`), which transports the integral to `EuclideanSpace ℝ (Fin d)`
and uses the polar coordinates of Mathlib.
-/

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Euclidean norm is measurable. -/
private theorem measurable_euclideanNorm : Measurable (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- **Polar coordinates.** For a nonnegative `f` with `y ↦ y^(d-1) f(y)` integrable on `(0, ∞)`,
`∫ f(|z|) dz = d |B₁| ∫_0^∞ y^(d-1) f(y) dy`. -/
theorem lintegral_ofReal_comp_euclideanNorm (hd : 0 < d) {f : ℝ → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hf : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0)) :
    ∫⁻ z : Vec d, ENNReal.ofReal (f (euclideanNorm z)) =
      ENNReal.ofReal (d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have h1 : ∫⁻ z : Vec d, ENNReal.ofReal (f (euclideanNorm z)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f ‖y‖) := by
    have h := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun y : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (f ‖y‖))
    simpa [euclideanNorm_eq_norm_toLp] using h
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) => f ‖y‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))]
    simpa [finrank_euclideanSpace_fin] using hf
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y => hf0 _),
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) f]
  congr 1
  simp only [finrank_euclideanSpace_fin, Measure.real, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The volume of the unit ball of `EuclideanSpace ℝ (Fin d)` is positive and finite. -/
theorem volume_unitBall_toReal_pos :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- **The integral of `|z|^{γ - d}` over `{0 < |z| < θ}`** is `d |B₁| θ^γ / γ`. -/
theorem exists_lintegral_rpow_lt_le (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ →
      ∫⁻ z in {z : Vec d | 0 < euclideanNorm z ∧ euclideanNorm z < θ},
          ENNReal.ofReal (euclideanNorm z ^ (γ - d)) ≤ ENNReal.ofReal (c * θ ^ γ) := by
  refine ⟨d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal / γ,
    by have := volume_unitBall_toReal_pos (d := d); positivity, fun θ hθ => ?_⟩
  set f : ℝ → ℝ := (Ioo 0 θ).indicator (fun y => y ^ (γ - d)) with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf, indicator_apply]
    split_ifs with h
    · exact Real.rpow_nonneg h.1.le _
    · exact le_rfl
  have hfy : ∀ y ∈ Ioi (0 : ℝ), y ^ (d - 1) * f y = (Ioo 0 θ).indicator (fun y => y ^ (γ - 1)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [hf, indicator_apply, indicator_apply]
    split_ifs
    · rw [← Real.rpow_natCast, Nat.cast_pred hd, ← Real.rpow_add hy0]
      congr 1
      ring
    · simp
  have hmeas : MeasurableSet {z : Vec d | 0 < euclideanNorm z ∧ euclideanNorm z < θ} :=
    (measurableSet_lt measurable_const measurable_euclideanNorm).inter
      (measurableSet_lt measurable_euclideanNorm measurable_const)
  have hI : IntegrableOn (fun y : ℝ => y ^ (γ - 1)) (Ioo 0 θ) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hθ).2 (by linarith)
  have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (hfy y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ioo).2 hI).integrableOn
  have hpol := lintegral_ofReal_comp_euclideanNorm hd hf0 hint
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y = θ ^ γ / γ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfy, setIntegral_indicator measurableSet_Ioo,
      Ioi_inter_Ioo, max_self, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.le,
      integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]
    congr 1
    · rw [sub_add_cancel, sub_zero]
    · ring
  have hle : ∫⁻ z in {z : Vec d | 0 < euclideanNorm z ∧ euclideanNorm z < θ},
      ENNReal.ofReal (euclideanNorm z ^ (γ - d)) ≤ ∫⁻ z : Vec d, ENNReal.ofReal (f (euclideanNorm z)) := by
    rw [← lintegral_indicator hmeas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ {z : Vec d | 0 < euclideanNorm z ∧ euclideanNorm z < θ}
    · rw [indicator_of_mem hz, hf, indicator_of_mem (show euclideanNorm z ∈ Ioo 0 θ from hz)]
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine hle.trans (hpol.le.trans (le_of_eq ?_))
  rw [hval]
  congr 1
  ring

/-- **The integral of `|z|^{-d-s}` over `{|z| ≥ θ}`** is `d |B₁| θ^{-s} / s`. -/
theorem exists_lintegral_rpow_ge_le (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ →
      ∫⁻ z in {z : Vec d | θ ≤ euclideanNorm z},
          ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - s)) ≤ ENNReal.ofReal (c * θ ^ (-s)) := by
  refine ⟨d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal / s,
    by have := volume_unitBall_toReal_pos (d := d); positivity, fun θ hθ => ?_⟩
  set f : ℝ → ℝ := (Ici θ).indicator (fun y => y ^ (-(d : ℝ) - s)) with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf, indicator_apply]
    split_ifs with h
    · exact Real.rpow_nonneg (hθ.le.trans h) _
    · exact le_rfl
  have hfy : ∀ y ∈ Ioi (0 : ℝ), y ^ (d - 1) * f y = (Ici θ).indicator (fun y => y ^ (-1 - s)) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [hf, indicator_apply, indicator_apply]
    split_ifs
    · rw [← Real.rpow_natCast, Nat.cast_pred hd, ← Real.rpow_add hy0]
      congr 1
      ring
    · simp
  have hmeas : MeasurableSet {z : Vec d | θ ≤ euclideanNorm z} :=
    measurableSet_le measurable_const measurable_euclideanNorm
  have hI : IntegrableOn (fun y : ℝ => y ^ (-1 - s)) (Ici θ) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by linarith) hθ)
  have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) * f y) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (hfy y hy).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ici).2 hI).integrableOn
  have hpol := lintegral_ofReal_comp_euclideanNorm hd hf0 hint
  have hval : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y = θ ^ (-s) / s := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfy, setIntegral_indicator measurableSet_Ici,
      show Ioi (0 : ℝ) ∩ Ici θ = Ici θ from
        inter_eq_right.2 (fun y hy => lt_of_lt_of_le hθ hy),
      integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith) hθ]
    rw [show -1 - s + 1 = -s by ring]
    have hs' : -s ≠ 0 := by linarith
    field_simp
  have hle : ∫⁻ z in {z : Vec d | θ ≤ euclideanNorm z},
      ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - s)) ≤
        ∫⁻ z : Vec d, ENNReal.ofReal (f (euclideanNorm z)) := by
    rw [← lintegral_indicator hmeas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ {z : Vec d | θ ≤ euclideanNorm z}
    · rw [indicator_of_mem hz, hf, indicator_of_mem (show euclideanNorm z ∈ Ici θ from hz)]
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine hle.trans (hpol.le.trans (le_of_eq ?_))
  rw [hval]
  congr 1
  ring

/-- The measurable set `{y | 0 < |x - y| < θ}`. -/
theorem measurableSet_near (x : Vec d) (θ : ℝ) :
    MeasurableSet {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < θ} :=
  (measurableSet_lt measurable_const (measurable_euclideanNorm.comp (measurable_const.sub
    measurable_id))).inter (measurableSet_lt (measurable_euclideanNorm.comp
      (measurable_const.sub measurable_id)) measurable_const)

/-- **The near kernel, centered at `x`**: `∫_{0 < |x - y| < θ} |x - y|^{γ - d} dy ≤ c θ^γ`. -/
theorem exists_lintegral_indicator_near_le (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∀ x : Vec d,
      ∫⁻ y, {y : Vec d | 0 < euclideanNorm (x - y) ∧ euclideanNorm (x - y) < θ}.indicator
        (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (γ - d))) y ≤
        ENNReal.ofReal (c * θ ^ γ) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_rpow_lt_le hd hγ
  refine ⟨c, hc, fun θ hθ x => ?_⟩
  have h1 := lintegral_sub_left_eq_self (μ := (volume : Measure (Vec d)))
    ({z : Vec d | 0 < euclideanNorm z ∧ euclideanNorm z < θ}.indicator
      (fun z => ENNReal.ofReal (euclideanNorm z ^ (γ - d)))) x
  rw [lintegral_indicator (by
    exact (measurableSet_lt measurable_const measurable_euclideanNorm).inter
      (measurableSet_lt measurable_euclideanNorm measurable_const))] at h1
  refine le_trans (le_of_eq ?_) ((h θ hθ).trans' h1.le)
  refine lintegral_congr fun y => ?_
  simp only [indicator, mem_ofPred_eq]

/-- The measurable set `{y | θ ≤ |x - y|}`. -/
theorem measurableSet_far (x : Vec d) (θ : ℝ) :
    MeasurableSet {y : Vec d | θ ≤ euclideanNorm (x - y)} :=
  measurableSet_le measurable_const (measurable_euclideanNorm.comp (measurable_const.sub
    measurable_id))

/-- **The far kernel, centered at `x`**: `∫_{|x - y| ≥ θ} |x - y|^{-d-s} dy ≤ c θ^{-s}`. -/
theorem exists_lintegral_indicator_far_le (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∀ x : Vec d,
      ∫⁻ y, {y : Vec d | θ ≤ euclideanNorm (x - y)}.indicator
        (fun y => ENNReal.ofReal (euclideanNorm (x - y) ^ (-(d : ℝ) - s))) y ≤
        ENNReal.ofReal (c * θ ^ (-s)) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_rpow_ge_le hd hs
  refine ⟨c, hc, fun θ hθ x => ?_⟩
  have h1 := lintegral_sub_left_eq_self (μ := (volume : Measure (Vec d)))
    ({z : Vec d | θ ≤ euclideanNorm z}.indicator
      (fun z => ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - s)))) x
  rw [lintegral_indicator (measurableSet_le measurable_const measurable_euclideanNorm)] at h1
  exact (h θ hθ).trans' h1.le

end QSH
