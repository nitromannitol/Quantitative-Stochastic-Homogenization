import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy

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

end QSH
