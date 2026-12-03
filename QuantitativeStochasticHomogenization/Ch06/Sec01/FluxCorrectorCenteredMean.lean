import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorCenteredTail

/-!
# Zero mean of the centered heat potential

The expected signed cell integral determines the deterministic normalization.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

private theorem ae_integrable_cell_of_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (F : Ω × Vec d → ℝ) (hm : Measurable F)
    (hi : ∀ᵐ a ∂P, IntegrableOn (fun x => (F (a, x)) ^ 2) (unitCell d) volume) :
    ∀ᵐ a ∂P, IntegrableOn (fun x => F (a, x)) (unitCell d) volume := by
  let μ : Measure (Vec d) := volume.restrict (unitCell d)
  let : IsProbabilityMeasure μ := ⟨by
    change (volume.restrict (unitCell d)) Set.univ = 1
    rw [Measure.restrict_apply_univ]
    have h := volume_latticeCell_one (0 : LatticeIndex d)
    rw [latticeCell_one_eq_translate_unitCell] at h
    have hz : latticeShift (0 : LatticeIndex d) = 0 := by
      ext i
      simp [latticeShift]
    simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h⟩
  filter_upwards [hi] with a ha
  have hf : Measurable (fun x => F (a, x)) := hm.comp (measurable_const.prodMk measurable_id)
  have hf₂ : MemLp (fun x => F (a, x)) 2 μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ha
  exact hf₂.integrable (by norm_num)

/-- The heat potential has zero expected cell integral after subtraction of
its deterministic expected cell mean. -/
theorem Corrector.integral_fluxHeatPotential_sub_cellMean_eq_zero_of_law
    {d : ℕ} (hd : 3 ≤ d) {K : ℝ} (hK : 1 < K)
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) (φ : Corrector P e) (i j : Fin d) :
    (∫ a, ∫ x in unitCell d, (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j)
      ∂volume ∂P) = 0 := by
  obtain ⟨_, _, _, _, hcell⟩ := exists_corrector_flux_heat_cell_mean_bound d hd K hK
  obtain ⟨hi, _, hmean, _⟩ := hcell P hP e he φ i j
  have hm' : @Measurable (CoefficientField d K × Vec d) (Fin d → Fin d → ℝ) _
      MeasurableSpace.pi (fun p => φ.fluxHeatPotential p.1 p.2) := by
    rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
    exact φ.measurable_fluxHeatPotential
  have hm : Measurable (fun p : CoefficientField d K × Vec d => φ.fluxHeatPotential p.1 p.2 i j) :=
    measurable_pi_iff.mp (measurable_pi_iff.mp hm' i) j
  exact φ.integral_fluxHeatPotential_sub_cellMean_eq_zero hP i j
    (ae_integrable_cell_of_sq (fun p => φ.fluxHeatPotential p.1 p.2 i j) hm hi) hmean

private theorem integrable_centered_cell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Ω × Vec d → ℝ) (c : ℝ)
    (hcell : ∀ᵐ a ∂P, IntegrableOn (fun x => F (a, x)) (unitCell d) volume)
    (hmean : Integrable (fun a => ∫ x in unitCell d, F (a, x)) P) :
    Integrable (fun a => ∫ x in unitCell d, (F (a, x) - c)) P := by
  let μ : Measure (Vec d) := volume.restrict (unitCell d)
  let : IsProbabilityMeasure μ := ⟨by
    change (volume.restrict (unitCell d)) Set.univ = 1
    rw [Measure.restrict_apply_univ]
    have h := volume_latticeCell_one (0 : LatticeIndex d)
    rw [latticeCell_one_eq_translate_unitCell] at h
    have hz : latticeShift (0 : LatticeIndex d) = 0 := by
      ext i
      simp [latticeShift]
    simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h⟩
  have heq : (fun a => ∫ x in unitCell d, (F (a, x) - c)) =ᵐ[P]
      fun a => (∫ x in unitCell d, F (a, x)) - c := by
    filter_upwards [hcell] with a ha
    rw [integral_sub ha (integrable_const _), integral_const, probReal_univ, one_smul]
  exact (hmean.sub (integrable_const c)).congr heq.symm

/-- The signed cell integral of the centered potential is integrable. -/
theorem Corrector.integrable_fluxHeatPotential_sub_cellMean_of_law
    {d : ℕ} (hd : 3 ≤ d) {K : ℝ} (hK : 1 < K)
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) (φ : Corrector P e) (i j : Fin d) :
    Integrable (fun a => ∫ x in unitCell d,
      (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j)) P := by
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨_, _, _, _, hcell⟩ := exists_corrector_flux_heat_cell_mean_bound d hd K hK
  obtain ⟨hi, _, hmean, _⟩ := hcell P hP e he φ i j
  have hm' : @Measurable (CoefficientField d K × Vec d) (Fin d → Fin d → ℝ) _
      MeasurableSpace.pi (fun p => φ.fluxHeatPotential p.1 p.2) := by
    rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
    exact φ.measurable_fluxHeatPotential
  have hm : Measurable (fun p : CoefficientField d K × Vec d => φ.fluxHeatPotential p.1 p.2 i j) :=
    measurable_pi_iff.mp (measurable_pi_iff.mp hm' i) j
  exact integrable_centered_cell (fun p => φ.fluxHeatPotential p.1 p.2 i j) _
    (ae_integrable_cell_of_sq (fun p => φ.fluxHeatPotential p.1 p.2 i j) hm hi) hmean

/-- The stationary heat representative can be normalized to zero expected
cell mean while retaining the supplied gradient and the cell L² tail. -/
theorem exists_centered_fullHeatRepresentative_cell_tail (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)) (hP : LawHypotheses P)
      (e : Vec d) (he : euclideanNorm e = 1) (φ : Corrector P e) (S : FluxCorrector φ),
        let T := (S.fullHeatRepresentative hd hK hP he).subConstant
          φ.fluxHeatCellMean
        T.grad = S.grad ∧
        (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
          T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x) ∧
        (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T.potential a x i j) P ∧
          (∫ a, ∫ x in unitCell d, T.potential a x i j ∂volume ∂P) = 0) ∧
        ∀ i j : Fin d,
          (∀ᵐ a ∂P, IntegrableOn (fun x => (T.potential a x i j) ^ 2) (unitCell d) volume) ∧
          OsBound P (fun a => Real.sqrt (∫ x in unitCell d, (T.potential a x i j) ^ 2)) s C := by
  obtain ⟨s, C, hs, hC, htail⟩ := exists_corrector_centered_heat_cell_tail d hd K hK
  refine ⟨s, C, hs, hC, ?_⟩
  intro P hP e he φ S
  refine ⟨rfl, S.ae_subConstant_fullHeatRepresentative_translate hd hK hP he _, ?_, ?_⟩
  · intro i j
    exact ⟨φ.integrable_fluxHeatPotential_sub_cellMean_of_law hd hK hP he i j,
      φ.integral_fluxHeatPotential_sub_cellMean_eq_zero_of_law hd hK hP he i j⟩
  · intro i j
    exact htail P hP e he φ i j

end QSH
