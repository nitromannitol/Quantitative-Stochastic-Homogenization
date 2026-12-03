import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate

/-!
# Gaussian squared energy of flux-corrector gradients

The lattice-cell gradient bounds control the Gaussian integral of the squared
norm of the actual gradient uniformly at scales at least one.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- The Gaussian-weighted squared gradient is integrable and has a stochastic
bound with exponent strictly greater than one. -/
theorem exists_fluxCorrector_gradient_gaussian_square_energy_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (S : FluxCorrector φ) (i j : Fin d) (y : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, (∀ z : LatticeIndex d,
              IntegrableOn (fun x => euclideanSq (S.grad a i j x)) (latticeCell 1 z)) ∧
              Integrable (fun x => heatKernel y r x * euclideanSq (S.grad a i j x))) ∧
            OsBound P (fun a => ∫ x, heatKernel y r x * euclideanSq (S.grad a i j x))
              (1 + δ) C := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_lattice_cell_tail d hd K hK
  refine ⟨δ / 2, gaussianLatticeCellSumBound d * C ^ 2, by positivity,
    mul_pos (gaussianLatticeCellSumBound_pos d) (sq_pos_of_pos hC), ?_⟩
  intro P hP e he φ S i j y r hr
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨W, hW0, hW, hcell⟩ := htail P hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hwpos (z : LatticeIndex d) : 0 < gaussianLatticeCellWeight y r z := by
    unfold gaussianLatticeCellWeight
    exact mul_pos (gaussianLatticeCellFactor_pos d)
      (heatKernel_pos y (show 0 < 2 * r by positivity) (latticeShift z))
  have hscales : Summable (fun z => gaussianLatticeCellWeight y r z * C ^ 2) :=
    (summable_gaussianLatticeCellWeight y hr0).mul_right (C ^ 2)
  have hscalespos : 0 < ∑' z, gaussianLatticeCellWeight y r z * C ^ 2 :=
    hscales.tsum_pos (fun z => (mul_pos (hwpos z) (sq_pos_of_pos hC)).le) 0
      (mul_pos (hwpos 0) (sq_pos_of_pos hC))
  have hseries := osBound_tsum_of_summable_scale (P := P)
    (X := fun z a => gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) ^ 2)
    (θ := fun z => gaussianLatticeCellWeight y r z * C ^ 2)
    (s := 1 + δ / 2) (by linarith)
    (fun z a => mul_nonneg (hwpos z).le (sq_nonneg _)) hscales hscalespos
    (fun z => by
      have h := ((hW z).rpow (fun a => hW0 _) (by norm_num : (0 : ℝ) < 2)).const_mul (hwpos z)
      convert h using 1 <;> norm_num [Real.rpow_two]
      ring)
  have hpoint : ∀ᵐ a ∂P,
      (∀ z : LatticeIndex d, IntegrableOn (fun x => euclideanSq (S.grad a i j x))
        (latticeCell 1 z)) ∧
      Integrable (fun x => heatKernel y r x * euclideanSq (S.grad a i j x)) ∧
      (∫ x, heatKernel y r x * euclideanSq (S.grad a i j x)) ≤
        ∑' z, gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) ^ 2 := by
    filter_upwards [hseries.1, hcell e he φ S] with a ha hc
    have hgm : Measurable (S.grad a i j) :=
      (S.measurable_grad i j).comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun x => euclideanSq (S.grad a i j x)) := by
      simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
        (measurable_euclideanNorm.comp hgm).pow_const (2 : ℝ)
    have hfi (z : LatticeIndex d) :
        IntegrableOn (fun x => euclideanSq (S.grad a i j x)) (latticeCell 1 z) ∧
          (∫ x in latticeCell 1 z, euclideanSq (S.grad a i j x)) ≤
            W (translate (latticeShift z) a) ^ 2 := by
      have h := hc z i j
      rw [← latticeCell_one_eq_translate_unitCell] at h
      refine ⟨h.1, ?_⟩
      have hnonneg : 0 ≤ ∫ x in latticeCell 1 z, euclideanSq (S.grad a i j x) :=
        integral_nonneg fun x => euclideanSq_nonneg _
      nlinarith [Real.sq_sqrt hnonneg, hW0 (translate (latticeShift z) a), Real.sqrt_nonneg
        (∫ x in latticeCell 1 z, euclideanSq (S.grad a i j x))]
    refine ⟨fun z => (hfi z).1, ?_⟩
    exact integrable_heatKernel_mul_and_integral_le_tsum y hr hm
      (fun x => euclideanSq_nonneg _) (fun z => W (translate (latticeShift z) a) ^ 2)
      (fun z => sq_nonneg _) (fun z => (hfi z).1) (fun z => (hfi z).2) ha
  have hmeas : Measurable (fun a => ∫ x, heatKernel y r x * euclideanSq (S.grad a i j x)) := by
    have hg : Measurable (fun p : CoefficientField d K × Vec d => euclideanSq (S.grad p.1 i j p.2)) := by
      simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
        (measurable_euclideanNorm.comp (S.measurable_grad i j)).pow_const (2 : ℝ)
    have hm := ((measurable_heatKernel_fixed y r).comp measurable_snd).mul hg
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  refine ⟨hpoint.mono fun a ha => ⟨ha.1, ha.2.1⟩, ?_⟩
  apply (hseries.2.of_le_ae hmeas (hpoint.mono fun a ha => ha.2.2)).mono_scale
  calc
    (∑' z, gaussianLatticeCellWeight y r z * C ^ 2) =
        (∑' z, gaussianLatticeCellWeight y r z) * C ^ 2 := by rw [tsum_mul_right]
    _ ≤ gaussianLatticeCellSumBound d * C ^ 2 :=
      mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le y hr) (sq_nonneg C)

/-- Every positive-scale convolution of a gradient entry is integrable almost surely. -/
theorem ae_integrable_fluxCorrector_gradient_gaussian (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) (P : Measure (CoefficientField d K)) (hP : LawHypotheses P)
    (e : Vec d) (he : euclideanNorm e = 1) (φ : Corrector P e)
    (S : FluxCorrector φ) (i j : Fin d) (y : Vec d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x • S.grad a i j x) := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_gaussian_square_energy_tail d hd K hK
  have henergy := (htail P hP e he φ S i j y (max 1 r) (le_max_left _ _)).1
  filter_upwards [henergy] with a ha
  have hgm : Measurable (S.grad a i j) :=
    (S.measurable_grad i j).comp (measurable_const.prodMk measurable_id)
  have hs : Measurable (fun x => euclideanSq (S.grad a i j x)) := by
    simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
      (measurable_euclideanNorm.comp hgm).pow_const (2 : ℝ)
  have hsq : Integrable (fun x => heatKernel y r x * euclideanSq (S.grad a i j x)) := by
    apply (ha.2.const_mul ((max 1 r / r) ^ d)).mono'
      ((measurable_heatKernel_fixed y r).mul hs).aestronglyMeasurable
    filter_upwards with x
    change ‖heatKernel y r x * euclideanSq (S.grad a i j x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _)
      (euclideanSq_nonneg _))]
    have h := mul_le_mul_of_nonneg_right (heatKernel_le_mul y hr (le_max_right 1 r) x)
      (euclideanSq_nonneg (S.grad a i j x))
    simpa only [mul_assoc] using h
  have hmajor : Integrable (fun x => heatKernel y r x +
      heatKernel y r x * euclideanSq (S.grad a i j x)) :=
    (integrable_heatKernel y hr).add hsq
  apply hmajor.mono' ((measurable_heatKernel_fixed y r).smul hgm).aestronglyMeasurable
  filter_upwards with x
  change ‖heatKernel y r x • S.grad a i j x‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  have hn : euclideanNorm (S.grad a i j x) ≤ 1 + euclideanSq (S.grad a i j x) := by
    rw [euclideanSq_eq_euclideanNorm_sq]
    nlinarith [sq_nonneg (euclideanNorm (S.grad a i j x) - 1)]
  calc
    heatKernel y r x * ‖S.grad a i j x‖ ≤
        heatKernel y r x * euclideanNorm (S.grad a i j x) :=
      mul_le_mul_of_nonneg_left (norm_le_euclideanNorm _) (heatKernel_nonneg _ _ _)
    _ ≤ heatKernel y r x * (1 + euclideanSq (S.grad a i j x)) :=
      mul_le_mul_of_nonneg_left hn (heatKernel_nonneg _ _ _)
    _ = _ := by ring

/-- The set of parameters for which the positive-time convolution is integrable
is measurable. -/
theorem measurableSet_fluxCorrector_gradient_gaussian_integrable {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} {e : Vec d} (φ : Corrector P e)
    (S : FluxCorrector φ) (i j : Fin d) :
    MeasurableSet {p : (ℝ × Vec d) × CoefficientField d K |
      Integrable (fun y => heatKernel p.1.2 (Real.sqrt p.1.1) y • S.grad p.2 i j y)} := by
  have ht : Measurable fun q : ((ℝ × Vec d) × CoefficientField d K) × Vec d => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable fun q : ((ℝ × Vec d) × CoefficientField d K) × Vec d => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have ha : Measurable fun q : ((ℝ × Vec d) × CoefficientField d K) × Vec d => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hparam : Measurable fun q : ((ℝ × Vec d) × CoefficientField d K) × Vec d =>
      ((q.1.1.2, Real.sqrt q.1.1.1), q.2) := (hx.prodMk ht.sqrt).prodMk measurable_snd
  have hk := (measurable_heatKernel_center_radius (d := d)).comp hparam
  have hg := (S.measurable_grad i j).comp (ha.prodMk measurable_snd)
  exact measurableSet_integrable (hk.smul hg).stronglyMeasurable

/-- On the unit time interval, the convolution is integrable for almost every
coefficient field, time and center. -/
theorem ae_ae_ae_integrable_fluxCorrector_gradient_gaussian (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) (P : Measure (CoefficientField d K)) (hP : LawHypotheses P)
    (e : Vec d) (he : euclideanNorm e = 1) (φ : Corrector P e)
    (S : FluxCorrector φ) (i j : Fin d) :
    ∀ᵐ a ∂P, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ᵐ x ∂(volume : Measure (Vec d)),
        Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y) := by
  let : IsProbabilityMeasure P := hP.1
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hpos : ∀ᵐ tx ∂(μ.prod (volume : Measure (Vec d))), 0 < tx.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with t ht
    exact Eventually.of_forall fun _ => ht.1
  have hpoint : ∀ᵐ tx ∂(μ.prod (volume : Measure (Vec d))), ∀ᵐ a ∂P,
      Integrable (fun y => heatKernel tx.2 (Real.sqrt tx.1) y • S.grad a i j y) := by
    filter_upwards [hpos] with tx ht
    exact ae_integrable_fluxCorrector_gradient_gaussian d hd K hK P hP e he φ S i j tx.2
      (Real.sqrt_pos.mpr ht)
  have h := (Measure.ae_ae_comm
    (measurableSet_fluxCorrector_gradient_gaussian_integrable φ S i j)).mp hpoint
  filter_upwards [h] with a ha
  exact Measure.ae_ae_of_ae_prod ha

end QSH
