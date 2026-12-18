import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Widening the ellipticity bound

The widening map leaves the coefficient field unchanged at every point. The image law
retains stationarity and unit range of dependence, and the expected energies and
homogenized matrix agree. Stochastic bounds under the image law pull back by composition.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace QSH

namespace Theorem815RandomScale

variable {d : ℕ}

/-! ## Widening the ellipticity bound -/

/-- A field with ellipticity bound `Λ` is a field with bound `Λ' ≥ Λ` (the same matrix field). -/
def coefficientFieldWiden {Λ Λ' : ℝ} (h : Λ ≤ Λ') (a : CoefficientField d Λ) :
    CoefficientField d Λ' where
  field := a.field
  locally_integrable := a.locally_integrable
  symmetric := a.symmetric
  elliptic := fun x ξ => ⟨(a.elliptic x ξ).1, (a.elliptic x ξ).2.trans
    (mul_le_mul_of_nonneg_right h
      (by unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _))⟩

/-- The widening is measurable: it does not change the test integrals generating the σ-algebra. -/
theorem measurable_coefficientFieldWiden {Λ Λ' : ℝ} (h : Λ ≤ Λ') :
    Measurable (coefficientFieldWiden (d := d) h) := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (coefficientFieldWiden h)
      (⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d, MeasurableSpace.comap
        (fun a : CoefficientField d Λ' => testIntegral a u i j) inferInstance) ≤
    ⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d, MeasurableSpace.comap
        (fun a : CoefficientField d Λ => testIntegral a u i j) inferInstance
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact le_rfl

/-- The preimage of a set of `F(U)` under the widening is in `F(U)`. -/
theorem measurableSet_localSigma_preimage_widen {Λ Λ' : ℝ} (h : Λ ≤ Λ') (U : Set (Vec d))
    {t : Set (CoefficientField d Λ')} (ht : MeasurableSet[localSigma U] t) :
    MeasurableSet[localSigma U] (coefficientFieldWiden h ⁻¹' t) := by
  have hle : MeasurableSpace.comap (coefficientFieldWiden (d := d) h)
      (localSigma (Λ := Λ') U) ≤ localSigma (Λ := Λ) U := by
    unfold localSigma
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  exact hle _ ⟨t, ht, rfl⟩

/-- **Filled gap (the case `Λ = 1`)**: the image law of a law satisfying (0.10)-(0.11) under the
widening satisfies (0.10)-(0.11): the widening commutes with the translations and pulls `F(U)`
back into `F(U)`. -/
theorem lawHypotheses_map_widen {Λ Λ' : ℝ} (h : Λ ≤ Λ') {Pr : Measure (CoefficientField d Λ)}
    (hPr : LawHypotheses Pr) : LawHypotheses (Pr.map (coefficientFieldWiden h)) := by
  have hm := measurable_coefficientFieldWiden (d := d) h
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hPr.1, fun z => ?_,
    fun U W hU hW hsep => ?_⟩
  · have hc : translate (latticeShift z) ∘ coefficientFieldWiden h =
        coefficientFieldWiden h ∘ translate (latticeShift z) := rfl
    rw [Measure.map_map (measurable_translateCoefficient _) hm, hc,
      ← Measure.map_map hm (measurable_translateCoefficient _), hPr.2.1 z]
  · have hI := (Indep_iff _ _ _).1 (hPr.2.2 U W hU hW hsep)
    refine (Indep_iff _ _ _).2 fun t1 t2 ht1 ht2 => ?_
    have hle (V : Set (Vec d)) : localSigma (Λ := Λ') V ≤
        (inferInstance : MeasurableSpace (CoefficientField d Λ')) :=
      iSup_le fun u => le_iSup_of_le u.1 le_rfl
    have hs1 := hle U t1 ht1
    have hs2 := hle W t2 ht2
    rw [Measure.map_apply hm (hs1.inter hs2), Measure.map_apply hm hs1, Measure.map_apply hm hs2,
      preimage_inter]
    exact hI _ _ (measurableSet_localSigma_preimage_widen h U ht1)
      (measurableSet_localSigma_preimage_widen h W ht2)

/-- An `O_s` bound under an image law gives the bound of the composition. -/
theorem osBound_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {T : Ω → Ω'} (hT : Measurable T) {P : Measure Ω} {X : Ω' → ℝ} {s θ : ℝ}
    (h : OsBound (P.map T) X s θ) : OsBound P (fun ω => X (T ω)) s θ := by
  obtain ⟨hX, hs, hθ, hint⟩ := h
  refine ⟨hX.comp hT, hs, hθ, ?_⟩
  rwa [lintegral_map (f := fun ω' => ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω') 0) ^ s)))
    (ENNReal.measurable_ofReal.comp (measurable_osIntegrand hX s θ)) hT] at hint

end Theorem815RandomScale

open Theorem815RandomScale

/-- Changing the ellipticity upper bound leaves the homogenized matrix unchanged. -/
theorem homogenizedMatrix_map_widen {d : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ') (hΛ' : 0 ≤ Λ')
    (P : Measure (CoefficientField d Λ)) :
    homogenizedMatrix (P.map (coefficientFieldWiden h)) = homogenizedMatrix P := by
  apply congrArg polarizationMatrix
  funext e
  unfold limitDirichletEnergy
  apply iInf_congr
  intro n
  unfold expectedDirichletEnergy
  rw [integral_map (measurable_coefficientFieldWiden h).aemeasurable
    (measurable_dirichletEnergy_triadicCube hΛ' n e).aestronglyMeasurable]
  rfl

end QSH
