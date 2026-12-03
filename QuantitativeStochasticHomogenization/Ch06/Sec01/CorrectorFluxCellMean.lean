import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxFullPotentialTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatKernelThirdDerivative

/-!
# Cell means of the heat potential

The centered unit cell has unit volume. The local heat-potential estimate
therefore controls both the cell L² norm and the signed cell integral.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

private theorem unitCell_subset_heatBall {d : ℕ} :
    unitCell d ⊆ ball (0 : Vec d) (2 + Real.sqrt d) := by
  intro x hx
  have hcoord (i : Fin d) : |x i| ≤ 1 := by
    have hi : x i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) := hx i (Set.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith [hi.1, hi.2]
  change euclideanNorm (x - 0) < 2 + Real.sqrt d
  have h := euclideanNorm_le_sqrt_mul_of_abs_le hcoord
  simp only [sub_zero, mul_one] at h ⊢
  linarith

private theorem volume_unitCell_eq_one {d : ℕ} : volume (unitCell d) = 1 := by
  have h := volume_latticeCell_one (0 : LatticeIndex d)
  rw [latticeCell_one_eq_translate_unitCell] at h
  have hz : latticeShift (0 : LatticeIndex d) = 0 := by
    ext i
    simp [latticeShift]
  simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h

private theorem abs_integral_unitCell_le {d : ℕ} {f : Vec d → ℝ}
    (hf : Measurable f) (henergy : IntegrableOn (fun x => f x ^ 2) (unitCell d)) :
    |∫ x in unitCell d, f x| ≤ Real.sqrt (∫ x in unitCell d, f x ^ 2) := by
  let μ : Measure (Vec d) := volume.restrict (unitCell d)
  let : IsProbabilityMeasure μ := ⟨by
    change (volume.restrict (unitCell d)) Set.univ = 1
    rw [Measure.restrict_apply_univ, volume_unitCell_eq_one]⟩
  have hf₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr henergy
  have hone : MemLp (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (f x))
    (Eventually.of_forall fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hf₂.norm) hone
  have hh' : (∫ x in unitCell d, |f x|) ≤
      Real.sqrt (∫ x in unitCell d, f x ^ 2) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, one_smul,
      Real.one_rpow, Real.sqrt_eq_rpow, sq_abs] using hh
  exact abs_integral_le_integral_abs.trans hh'

private theorem signed_cell_mean_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Ω × Vec d → ℝ)
    (hm : Measurable F) {s C : ℝ} (hs : 1 ≤ s)
    (hc : ∀ᵐ a ∂P, IntegrableOn (fun x => (F (a, x)) ^ 2)
      (unitCell d) volume)
    (ht : OsBound P (fun a => Real.sqrt (∫ x in unitCell d,
      (F (a, x)) ^ 2)) s C) :
    Integrable (fun a => ∫ x in unitCell d, F (a, x)) P ∧
      |∫ a, ∫ x in unitCell d, F (a, x) ∂volume ∂P| ≤ 2 * C := by
  have hmean : Measurable (fun a => ∫ x in unitCell d, F (a, x)) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (unitCell d))).measurable
  have hni := ht.integrable_and_integral_le hs (fun _ => Real.sqrt_nonneg _)
  have habs : ∀ᵐ a ∂P, |∫ x in unitCell d, F (a, x)| ≤
      Real.sqrt (∫ x in unitCell d, (F (a, x)) ^ 2) := by
    filter_upwards [hc] with a ha
    have hf : Measurable (fun x => F (a, x)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact abs_integral_unitCell_le hf ha
  have hmi : Integrable (fun a => ∫ x in unitCell d, F (a, x)) P := by
    apply hni.1.mono' hmean.aestronglyMeasurable
    filter_upwards [habs] with a ha
    simpa only [Real.norm_eq_abs] using ha
  refine ⟨hmi, ?_⟩
  calc
    |∫ a, ∫ x in unitCell d, F (a, x) ∂volume ∂P| ≤
        ∫ a, |∫ x in unitCell d, F (a, x)| ∂P :=
          abs_integral_le_integral_abs
    _ ≤ ∫ a, Real.sqrt (∫ x in unitCell d, (F (a, x)) ^ 2) ∂P :=
      integral_mono_ae hmi.abs hni.1 habs
    _ ≤ 2 * C := hni.2

/-- The heat potential has an above-quadratic cell L² tail, and its signed
cell integral has finite expectation. -/
theorem exists_corrector_flux_heat_cell_mean_bound (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (i j : Fin d),
        (∀ᵐ a ∂P, IntegrableOn (fun x => (φ.fluxHeatPotential a x i j) ^ 2)
          (unitCell d) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d,
          (φ.fluxHeatPotential a x i j) ^ 2)) s C ∧
        Integrable (fun a => ∫ x in unitCell d, φ.fluxHeatPotential a x i j) P ∧
        |∫ a, ∫ x in unitCell d, φ.fluxHeatPotential a x i j ∂volume ∂P| ≤ 2 * C := by
  obtain ⟨s, C, hs, hC, hball⟩ := exists_corrector_flux_full_time_potential_bound d hd K hK
  refine ⟨s, C, hs, hC, ?_⟩
  intro P hP e he φ i j
  let : IsProbabilityMeasure P := hP.1
  have hm' : @Measurable (CoefficientField d K × Vec d) (Fin d → Fin d → ℝ) _
      MeasurableSpace.pi (fun p => φ.fluxHeatPotential p.1 p.2) := by
    rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
    exact φ.measurable_fluxHeatPotential
  have hm : Measurable (fun p : CoefficientField d K × Vec d => φ.fluxHeatPotential p.1 p.2 i j) :=
    measurable_pi_iff.mp (measurable_pi_iff.mp hm' i) j
  have hnorm : Measurable (fun a => Real.sqrt (∫ x in unitCell d,
      (φ.fluxHeatPotential a x i j) ^ 2)) :=
    ((hm.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (unitCell d))).measurable.sqrt
  obtain ⟨hbi, hbt⟩ := hball P hP e he φ i j
  have hc : ∀ᵐ a ∂P, IntegrableOn (fun x => (φ.fluxHeatPotential a x i j) ^ 2)
      (unitCell d) volume ∧
      Real.sqrt (∫ x in unitCell d, (φ.fluxHeatPotential a x i j) ^ 2) ≤
        Real.sqrt (∫ x in ball (0 : Vec d) (2 + Real.sqrt d),
          (φ.fluxHeatPotential a x i j) ^ 2) := by
    filter_upwards [hbi] with a ha
    refine ⟨ha.mono_set unitCell_subset_heatBall, Real.sqrt_le_sqrt ?_⟩
    exact setIntegral_mono_set ha (Eventually.of_forall fun x => sq_nonneg _) 
      unitCell_subset_heatBall.eventuallyLE
  have ht := hbt.of_le_ae hnorm (hc.mono fun _ h => h.2)
  exact ⟨hc.mono fun _ h => h.1, ht,
    signed_cell_mean_bound (fun p => φ.fluxHeatPotential p.1 p.2 i j) hm (by linarith) (hc.mono fun _ h => h.1) ht⟩

end QSH
