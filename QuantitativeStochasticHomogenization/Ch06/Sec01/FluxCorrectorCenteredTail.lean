import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorCentering

/-!
# Cell tails of the centered heat potential

The deterministic expected cell mean is controlled by the uncentered cell
norm. The triangle inequality transfers its stochastic tail to the centered
potential.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

private theorem cell_l2_sub_const_le {d : ℕ} {f : Vec d → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun x => f x ^ 2) (unitCell d)) (c : ℝ) :
    IntegrableOn (fun x => (f x - c) ^ 2) (unitCell d) ∧
    Real.sqrt (∫ x in unitCell d, (f x - c) ^ 2) ≤
      Real.sqrt (∫ x in unitCell d, f x ^ 2) + |c| := by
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
  have hf₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  have hc₂ : MemLp (fun _ : Vec d => c) 2 μ := memLp_const c
  have hsub := hf₂.sub hc₂
  refine ⟨hsub.integrable_sq, ?_⟩
  have hh : Real.sqrt (∫ x in unitCell d, |(f - (fun _ : Vec d => c)) x| ^ 2) ≤
      Real.sqrt (∫ x in unitCell d, |f x| ^ 2) +
        Real.sqrt (∫ _x in unitCell d, |c| ^ 2) := by
    rw [← toReal_eLpNorm_two_eq hsub, ← toReal_eLpNorm_two_eq hf₂,
      ← toReal_eLpNorm_two_eq hc₂, ← ENNReal.toReal_add hf₂.eLpNorm_ne_top hc₂.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₂.eLpNorm_ne_top, hc₂.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (by norm_num))
  simpa only [Pi.sub_apply, sq_abs, integral_const, probReal_univ, one_smul,
    Real.sqrt_sq_eq_abs] using hh

private theorem ae_cell_sub_const_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (F : Ω × Vec d → ℝ) (hm : Measurable F) (c b : ℝ)
    (hc : |c| ≤ b)
    (hi : ∀ᵐ a ∂P, IntegrableOn (fun x => (F (a, x)) ^ 2) (unitCell d) volume) :
    ∀ᵐ a ∂P, IntegrableOn (fun x => (F (a, x) - c) ^ 2) (unitCell d) volume ∧
      Real.sqrt (∫ x in unitCell d, (F (a, x) - c) ^ 2) ≤
        Real.sqrt (∫ x in unitCell d, (F (a, x)) ^ 2) + b := by
  filter_upwards [hi] with a ha
  have hf : Measurable (fun x => F (a, x)) := hm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨h₁, h₂⟩ := cell_l2_sub_const_le hf ha c
  exact ⟨h₁, h₂.trans (add_le_add_right hc _)⟩

/-- Every centered heat-potential entry has an above-quadratic tail for its
unsquared cell L² norm. -/
theorem exists_corrector_centered_heat_cell_tail (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (i j : Fin d),
        (∀ᵐ a ∂P, IntegrableOn (fun x =>
          (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j) ^ 2) (unitCell d) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d,
          (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j) ^ 2)) s C := by
  obtain ⟨s, C, hs, hC, hcell⟩ := exists_corrector_flux_heat_cell_mean_bound d hd K hK
  let D := 2 * C / Real.log 2 ^ s⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨s, C + D, hs, add_pos hC hD, ?_⟩
  intro P hP e he φ i j
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨hi, ht, _, hmBound⟩ := hcell P hP e he φ i j
  have hm' : @Measurable (CoefficientField d K × Vec d) (Fin d → Fin d → ℝ) _
      MeasurableSpace.pi (fun p => φ.fluxHeatPotential p.1 p.2) := by
    rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
    exact φ.measurable_fluxHeatPotential
  have hm : Measurable (fun p : CoefficientField d K × Vec d => φ.fluxHeatPotential p.1 p.2 i j) :=
    measurable_pi_iff.mp (measurable_pi_iff.mp hm' i) j
  have hnorm : Measurable (fun a => Real.sqrt (∫ x in unitCell d,
      (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j) ^ 2)) :=
    (((hm.sub measurable_const).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (unitCell d))).measurable.sqrt
  have hgood := ae_cell_sub_const_le (fun p => φ.fluxHeatPotential p.1 p.2 i j) hm
    (φ.fluxHeatCellMean i j) (2 * C) hmBound hi
  have hconst : OsBound P (fun _ => 2 * C) s D := by
    apply osBound_of_le_const measurable_const (by linarith) (by positivity)
    exact Eventually.of_forall fun _ => le_rfl
  exact ⟨hgood.mono fun _ h => h.1,
    (osBound_add ht hconst (by linarith)).of_le_ae hnorm (hgood.mono fun _ h => h.2)⟩

end QSH
