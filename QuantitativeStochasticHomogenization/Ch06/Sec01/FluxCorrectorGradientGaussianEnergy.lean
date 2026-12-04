import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientLatticeCellTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellIntegration
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatSemigroupAverages

/-!
# Gaussian averages of flux-corrector gradients

The lattice-cell gradient estimate and a summable Gaussian envelope give
spatial integrability and a uniform stretched-exponential bound.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- Gaussian averages of the norm of the actual flux-corrector gradient are
integrable and satisfy a uniform above-quadratic stochastic bound. -/
theorem exists_fluxCorrector_gradient_gaussian_energy_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (S : FluxCorrector φ) (i j : Fin d) (y : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x *
              euclideanNorm (S.grad a i j x))) ∧
            OsBound P (fun a => ∫ x, heatKernel y r x *
              euclideanNorm (S.grad a i j x)) (2 + δ) C := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_lattice_cell_tail d hd K hK
  refine ⟨δ, gaussianLatticeCellSumBound d * C, hδ,
    mul_pos (gaussianLatticeCellSumBound_pos d) hC, ?_⟩
  intro P hP e he φ S i j y r hr
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨W, hW0, hW, hcell⟩ := htail P hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hwpos (z : LatticeIndex d) : 0 < gaussianLatticeCellWeight y r z := by
    unfold gaussianLatticeCellWeight
    exact mul_pos (gaussianLatticeCellFactor_pos d)
      (heatKernel_pos y (show 0 < 2 * r by positivity) (latticeShift z))
  have hscales : Summable (fun z => gaussianLatticeCellWeight y r z * C) :=
    (summable_gaussianLatticeCellWeight y hr0).mul_right C
  have hscalespos : 0 < ∑' z, gaussianLatticeCellWeight y r z * C :=
    hscales.tsum_pos (fun z => (mul_pos (hwpos z) hC).le) 0
      (mul_pos (hwpos 0) hC)
  have hseries := osBound_tsum_of_summable_scale (P := P)
    (X := fun z a => gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a))
    (θ := fun z => gaussianLatticeCellWeight y r z * C)
    (s := 2 + δ) (by linarith)
    (fun z a => mul_nonneg (hwpos z).le (hW0 _)) hscales hscalespos
    (fun z => (hW z).const_mul (hwpos z))
  have hpoint : ∀ᵐ a ∂P,
      Integrable (fun x => heatKernel y r x * euclideanNorm (S.grad a i j x)) ∧
      (∫ x, heatKernel y r x * euclideanNorm (S.grad a i j x)) ≤
        ∑' z, gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) := by
    filter_upwards [hseries.1, hcell e he φ S] with a ha hc
    have hgm : Measurable (S.grad a i j) :=
      (S.measurable_grad i j).comp (measurable_const.prodMk measurable_id)
    have hfi (z : LatticeIndex d) :
        IntegrableOn (fun x => euclideanNorm (S.grad a i j x)) (latticeCell 1 z) ∧
          (∫ x in latticeCell 1 z, euclideanNorm (S.grad a i j x)) ≤
            W (translate (latticeShift z) a) := by
      have henergy : IntegrableOn (fun x => euclideanSq (S.grad a i j x))
          (latticeCell 1 z) := by
        simpa only [latticeCell_one_eq_translate_unitCell] using (hc z i j).1
      obtain ⟨hi, hb⟩ := integral_euclideanNorm_latticeCell_le hgm z henergy
      refine ⟨hi, hb.trans ?_⟩
      simpa only [latticeCell_one_eq_translate_unitCell] using (hc z i j).2
    exact integrable_heatKernel_mul_and_integral_le_tsum y hr
      (measurable_euclideanNorm.comp hgm) (fun x => euclideanNorm_nonneg' _)
      (fun z => W (translate (latticeShift z) a)) (fun z => hW0 _)
      (fun z => (hfi z).1) (fun z => (hfi z).2) ha
  have hmeas : Measurable (fun a => ∫ x, heatKernel y r x *
      euclideanNorm (S.grad a i j x)) := by
    have hm : Measurable (fun p : CoefficientField d K × Vec d =>
        heatKernel y r p.2 * euclideanNorm (S.grad p.1 i j p.2)) :=
      ((measurable_heatKernel_fixed y r).comp measurable_snd).mul
        (measurable_euclideanNorm.comp (S.measurable_grad i j))
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  refine ⟨hpoint.mono fun a ha => ha.1, ?_⟩
  apply (hseries.2.of_le_ae hmeas (hpoint.mono fun a ha => ha.2)).mono_scale
  calc
    (∑' z, gaussianLatticeCellWeight y r z * C) =
        (∑' z, gaussianLatticeCellWeight y r z) * C := by rw [tsum_mul_right]
    _ ≤ gaussianLatticeCellSumBound d * C :=
      mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le y hr) hC.le

end QSH
