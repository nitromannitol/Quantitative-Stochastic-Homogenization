import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Integral
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Scaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Section 8.6: Lemma 8.24

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 8.24 and its proof (AKM.txt 20895-20960), assembled:

* the weak identity `(∂ₜ − ∇·a∇)H = ∇·F + f` on `ℝ^d × (1, ∞)` is G6's
  `lemma824_weak_identity`;
* the bound (8.84) is `lemma_8_24_bound`;
* the integrability statements: `S_{e_k,ij} ∈ L¹(B_{√t}(y))` (from `S_e ∈ H¹_loc`), and
  `F_i, f ∈ L²(B_R × (T₀, T₁))` for `0 < T₀ < T₁`.
  Filled gap: the print takes the latter for granted. On a bounded cylinder away from `t = 0`,
  the factors of `P̄` and its derivatives are bounded (they are continuous for `t > 0`,
  `continuousOn_greenSlope_joint`, ...), the time functions `(S_{e_k})_{B_{√t}(y)}` and
  `(φ_{e_k} ∗ Φ(t, ·))(y)` are continuous in `t > 0`, the time derivative
  `∂ₜ(φ_{e_k} ∗ Φ(t, ·))(y)` is bounded by the heat average of `|φ_{e_k}|` at time `2T₁`
  (`abs_heatAverageTimeDeriv_le`), and `φ_{e_k}, S_{e_k} ∈ L²(B_R)`.
-/

open MeasureTheory Set Filter
open scoped Matrix ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The bounded cylinder -/

private theorem measurableSet_cyl_g7 (R T₀ T₁ : ℝ) :
    MeasurableSet (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁) :=
  (measurableSet_ball' 0 R).prod measurableSet_Ioo

private theorem cyl_subset_compact_g7 (R T₀ T₁ : ℝ) :
    ball (0 : Vec d) R ×ˢ Ioo T₀ T₁ ⊆ Metric.closedBall (0 : Vec d) R ×ˢ Icc T₀ T₁ :=
  prod_mono (ball_subset_closedBall_zero R) Ioo_subset_Icc_self

/-- The bounded cylinder `B_R × (T₀, T₁)` has finite measure. -/
theorem isFiniteMeasure_restrict_cyl (R T₀ T₁ : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
    ((isCompact_closedBall (0 : Vec d) R).prod isCompact_Icc).measure_lt_top.ne
    (measure_mono (cyl_subset_compact_g7 R T₀ T₁)))

/-- A function continuous for `t > 0` is bounded and measurable on `B_R × (T₀, T₁)`,
`T₀ > 0`. -/
theorem memLp_top_cyl_of_continuousOn {G : Vec d × ℝ → ℝ} (hG : ContinuousOn G (posTime d))
    (R : ℝ) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) :
    MemLp G ⊤ (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) := by
  have hK := (isCompact_closedBall (0 : Vec d) R).prod (isCompact_Icc (a := T₀) (b := T₁))
  have hsub := cyl_subset_compact_g7 (d := d) R T₀ T₁
  have hKpos : Metric.closedBall (0 : Vec d) R ×ˢ Icc T₀ T₁ ⊆ posTime d :=
    fun z hz => lt_of_lt_of_le hT₀ hz.2.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hG.mono hKpos)
  have hmeas := measurableSet_cyl_g7 (d := d) R T₀ T₁
  exact memLp_top_of_bound ((hG.mono (hsub.trans hKpos)).aestronglyMeasurable hmeas) C
    ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun z hz => hC z (hsub hz)))

/-- A function of `t` continuous for `t > 0`, on `B_R × (T₀, T₁)`. -/
theorem memLp_top_cyl_of_continuousOn_time {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (R : ℝ) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) :
    MemLp (fun z : Vec d × ℝ => g z.2) ⊤ (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) :=
  memLp_top_cyl_of_continuousOn (hg.comp continuous_snd.continuousOn fun _ hz => hz) R hT₀

/-- A function of `x` in `L²(B_R)`, on `B_R × (T₀, T₁)`. -/
theorem memLp_two_cyl_of_memLp {u : Vec d → ℝ} {R : ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) R))) (T₀ T₁ : ℝ) :
    MemLp (fun z : Vec d × ℝ => u z.1) 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo T₀ T₁)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hu.comp_fst _

/-- A bounded measurable function of `x`, on `B_R × (T₀, T₁)`. -/
theorem memLp_top_cyl_of_bound {u : Vec d → ℝ} (hu : AEStronglyMeasurable u volume) {M : ℝ}
    (hM : ∀ x, |u x| ≤ M) (R T₀ T₁ : ℝ) :
    MemLp (fun z : Vec d × ℝ => u z.1) ⊤ (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) := by
  have hm : AEStronglyMeasurable (fun z : Vec d × ℝ => u z.1) volume := by
    rw [Measure.volume_eq_prod]
    exact hu.comp_fst
  exact memLp_top_of_bound hm.restrict M (Eventually.of_forall fun z => hM z.1)

/-! ## The time derivative of the heat average -/

/-- `|∂ₜ(K ∗ Φ(τ, ·))(y)| ≤ 2^d (24 + d)/T₀ (T₁/T₀)^{d/2} ∫ |K Φ(2T₁, · − y)|` for
`τ ∈ [T₀, T₁]`. -/
theorem abs_heatAverageTimeDeriv_le {K : Vec d → ℝ} {y : Vec d} {T₀ T₁ τ : ℝ} (hT₀ : 0 < T₀)
    (hτ0 : T₀ ≤ τ) (hτ1 : τ ≤ T₁) (hK : HasHeatAverage K (2 * T₁) y) :
    |heatAverageTimeDeriv K τ y| ≤ 2 ^ d * ((24 + d) / T₀) * (T₁ / T₀) ^ ((d : ℝ) / 2) *
      ∫ x, ‖K x * euclideanHeatKernel (2 * T₁) (x - y)‖ := by
  have hτ : 0 < τ := lt_of_lt_of_le hT₀ hτ0
  have hT₁ : 0 < T₁ := lt_of_lt_of_le hτ hτ1
  have hc0 : 0 ≤ 2 ^ d * ((24 + d) / T₀) * (T₁ / T₀) ^ ((d : ℝ) / 2) := by positivity
  rw [heatAverageTimeDeriv, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (g := fun x => 2 ^ d * ((24 + d) / T₀) *
    (T₁ / T₀) ^ ((d : ℝ) / 2) * ‖K x * euclideanHeatKernel (2 * T₁) (x - y)‖)
    (hK.norm.const_mul _) (Eventually.of_forall fun x => ?_)) (le_of_eq (integral_const_mul _ _))
  have hΦ := euclideanHeatKernel_pos' (by positivity : (0 : ℝ) < 2 * T₁) (x - y)
  have h1 := abs_heatKernelTimeDeriv_le (τ := τ) hτ (by linarith) (by linarith) (x - y)
  have h2 := euclideanHeatKernel_le_mul (by positivity : (0 : ℝ) < 2 * τ)
    (by linarith : 2 * τ ≤ 2 * T₁) (x - y)
  have h3 : (2 * T₁ / (2 * τ)) ^ ((d : ℝ) / 2) ≤ (T₁ / T₀) ^ ((d : ℝ) / 2) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [mul_div_mul_left _ _ two_ne_zero]
    exact div_le_div_of_nonneg_left hT₁.le hT₀ hτ0
  have h4 : (24 + (d : ℝ)) / τ ≤ (24 + d) / T₀ := div_le_div_of_nonneg_left (by positivity) hT₀ hτ0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hΦ]
  have hΦτ : 0 ≤ euclideanHeatKernel (2 * τ) (x - y) :=
    (euclideanHeatKernel_pos' (by positivity) _).le
  calc |K x| * |heatKernelTimeDeriv τ (x - y)|
      ≤ |K x| * (2 ^ d * ((24 + d) / τ) * euclideanHeatKernel (2 * τ) (x - y)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |K x| * (2 ^ d * ((24 + d) / T₀) * ((T₁ / T₀) ^ ((d : ℝ) / 2) *
          euclideanHeatKernel (2 * T₁) (x - y))) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_ hΦτ (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_right h3 hΦ.le)
    _ = _ := by ring

/-- `t ↦ ∂ₜ(K ∗ Φ(t, ·))(y)` is bounded and measurable on `B_R × (T₀, T₁)`. -/
theorem memLp_top_cyl_heatAverageTimeDeriv {K : Vec d → ℝ} {y : Vec d}
    (hK : ∀ s : ℝ, 0 < s → HasHeatAverage K s y) (R : ℝ) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀)
    (hT : T₀ < T₁) :
    MemLp (fun z : Vec d × ℝ => heatAverageTimeDeriv K z.2 y) ⊤
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) := by
  have hmeas := measurableSet_cyl_g7 (d := d) R T₀ T₁
  have he : (fun z : Vec d × ℝ => deriv (fun s => heatKernelConvolution s K y) z.2) =ᵐ[
      volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)]
      fun z => heatAverageTimeDeriv K z.2 y :=
    (ae_restrict_iff' hmeas).2 (Eventually.of_forall fun z hz =>
      (hasDerivAt_heatKernelConvolution_of_hasHeatAverage hK (hT₀.trans hz.2.1)).deriv)
  have hm : AEStronglyMeasurable (fun z : Vec d × ℝ => heatAverageTimeDeriv K z.2 y)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo T₀ T₁)) :=
    (((measurable_deriv _).comp measurable_snd).aestronglyMeasurable).congr he
  exact memLp_top_of_bound hm _ ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun z hz => by
    rw [Real.norm_eq_abs]
    exact abs_heatAverageTimeDeriv_le hT₀ hz.2.1.le hz.2.2.le (hK _ (by linarith))))

/-! ## `F` and `f` on bounded cylinders -/

/-- **`F_i, f ∈ L²(B_R × (T₀, T₁))`** for `0 < T₀ < T₁` (Filled gap: the print takes it for
granted). -/
theorem memLp_greenExpansion_cyl {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R : ℝ} (hR : 0 < R) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T₁) :
    (∀ i : Fin d, MemLp (fun z : Vec d × ℝ => greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y i) 2
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁))) ∧
    MemLp (fun z : Vec d × ℝ => greenExpansionSource aBar cd.φ z.2 z.1 y) 2
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := by
  have := isFiniteMeasure_restrict_cyl (d := d) R T₀ T₁
  have hmeas := measurableSet_cyl_g7 (d := d) R T₀ T₁
  have hu : ∀ k : Fin d, euclideanNorm (unitVector k : Vec d) = 1 := euclideanNorm_unitVector
  have hφ' : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (cd.φ (unitVector k)) s y :=
    fun k s hs => hφ s hs k
  -- the factors
  have hφ2 : ∀ k : Fin d, MemLp (fun z : Vec d × ℝ => cd.φ (unitVector k) z.1) 2
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k =>
    memLp_two_cyl_of_memLp ((cd.corrector_h1 _ (hu k)).1 R hR).1 T₀ T₁
  have hS2 : ∀ k i j : Fin d, MemLp (fun z : Vec d × ℝ => cd.S (unitVector k) z.1 i j) 2
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k i j =>
    memLp_two_cyl_of_memLp ((cd.flux_h1 _ (hu k) i j).1 R hR).1 T₀ T₁
  have hmS : ∀ k i j : Fin d, MemLp (fun z : Vec d × ℝ =>
      ⨍ w in ball y (Real.sqrt z.2), cd.S (unitVector k) w i j) 2
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k i j => by
    refine (memLp_top_cyl_of_continuousOn_time (g := fun s =>
      ⨍ w in ball y (Real.sqrt s), cd.S (unitVector k) w i j) ?_ R hT₀).mono_exponent le_top
    exact fun s hs => (continuousAt_ballMean_sqrt (locallyIntegrableOn_univ.1
      (cd.flux_h1 _ (hu k) i j).locallyIntegrableOn) y hs).continuousWithinAt
  have hh : ∀ k : Fin d, MemLp (fun z : Vec d × ℝ =>
      heatKernelConvolution z.2 (cd.φ (unitVector k)) y) 2
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k => by
    refine (memLp_top_cyl_of_continuousOn_time (g := fun s =>
      heatKernelConvolution s (cd.φ (unitVector k)) y) ?_ R hT₀).mono_exponent le_top
    exact fun s hs => (hasDerivAt_heatKernelConvolution_of_hasHeatAverage (hφ' k)
      hs).continuousAt.continuousWithinAt
  have ha : ∀ i j : Fin d, MemLp (fun z : Vec d × ℝ => a z.1 i j) ⊤
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun i j =>
    memLp_top_cyl_of_bound (a.locally_integrable i j).aestronglyMeasurable
      (fun x => abs_coefficient_entry_le a x i j) R T₀ T₁
  have hD2 : ∀ j k : Fin d, MemLp (fun z : Vec d × ℝ =>
      coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar z.2)) (z.1 - y))
      ⊤ (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun j k =>
    memLp_top_cyl_of_continuousOn (continuousOn_greenSlope_deriv_joint hsymm y j k) R hT₀
  have hD1 : ∀ k : Fin d, MemLp (fun z : Vec d × ℝ =>
      coordinateDerivative k (homogenizedHeatKernel aBar z.2) (z.1 - y))
      ⊤ (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k =>
    memLp_top_cyl_of_continuousOn (continuousOn_greenSlope_joint hsymm y k) R hT₀
  have hDt : ∀ k : Fin d, MemLp (fun z : Vec d × ℝ =>
      homogenizedSlopeTimeDeriv aBar z.2 (z.1 - y) k)
      ⊤ (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k =>
    memLp_top_cyl_of_continuousOn (continuousOn_homogenizedSlopeTimeDeriv_joint aBar y k) R hT₀
  have hh' : ∀ k : Fin d, MemLp (fun z : Vec d × ℝ =>
      heatAverageTimeDeriv (cd.φ (unitVector k)) z.2 y) ⊤
      (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := fun k =>
    memLp_top_cyl_heatAverageTimeDeriv (hφ' k) R hT₀ hT
  refine ⟨fun i => ?_, ?_⟩
  · simp only [greenExpansionFlux]
    refine memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => ?_
    exact (hD2 j k).fun_mul (((hS2 k i j).sub (hmS k i j)).sub
      ((ha i j).fun_mul ((hφ2 k).sub (hh k))))
  · have hE : MemLp (fun z : Vec d × ℝ => greenSourceExplicit aBar cd.φ z.2 z.1 y) 2
        (volume.restrict (ball 0 R ×ˢ Ioo T₀ T₁)) := by
      simp only [greenSourceExplicit]
      refine memLp_finsetSum _ fun k _ => ?_
      exact ((hh' k).neg.fun_mul ((hD1 k).mono_exponent (p := 2) le_top)).add
        (((hφ2 k).sub (hh k)).fun_mul (hDt k))
    refine hE.ae_eq ((ae_restrict_iff' hmeas).2 (Eventually.of_forall fun z hz => ?_))
    exact (greenExpansionSource_eq hsymm hφ' (hT₀.trans hz.2.1) z.1).symm

/-! ## Lemma 8.24 -/

/-- **Lemma 8.24** (AKM.txt 20895-20960). -/
theorem lemma_8_24 : lemma_8_24_statement := by
  intro d Λ hd θ hθ0 hθ1 α hα0 hαΛ K
  obtain ⟨C, hC, hb⟩ := lemma_8_24_bound hd hθ0 hθ1 hα0 hαΛ K
  refine ⟨C, hC, fun a aBar hsymm hAb cd y => ⟨fun hφ => ⟨?_, ?_, fun ψ => ?_⟩,
    fun X hX hφX hSX t ht => hb a aBar hsymm hAb cd.φ cd.S y X hX hφX hSX t ht⟩⟩
  · intro t ht k i j
    have hloc := locallyIntegrableOn_univ.1
      (cd.flux_h1 _ (euclideanNorm_unitVector k) i j).locallyIntegrableOn
    have hsub : ball y (Real.sqrt t) ⊆
        Metric.closedBall (0 : Vec d) (euclideanNorm y + Real.sqrt t) := by
      refine fun x hx => ball_subset_closedBall_zero _ ?_
      show euclideanNorm (x - 0) < euclideanNorm y + Real.sqrt t
      have hx' : euclideanNorm (x - y) < Real.sqrt t := hx
      have := euclideanNorm_add_le (x - y) y
      rw [sub_add_cancel] at this
      rw [sub_zero]
      linarith
    exact (hloc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set hsub
  · intro R hR T₀ T₁ hT₀ hT
    exact memLp_greenExpansion_cyl hsymm cd y hφ hR hT₀ hT
  · have hdet : IsUnit aBar.det := by
      obtain ⟨Q, lam, -, hlam, hdet', -⟩ := exists_inverse_eigenframe hsymm hAb
      exact isUnit_iff_ne_zero.2 (lt_of_lt_of_le one_pos (one_le_det_of_frame hlam hdet')).ne'
    exact lemma824_weak_identity hsymm hdet cd y hφ ψ

end QSH
