import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarMeshMaximumOs

/-!
# Spatial essential supremum of heat-Haar increments

The measurable continuum majorant controls the spatial essential supremum on the
same Gaussian sample and has a centered quadratic stochastic bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The spatial essential supremum is bounded by the continuum majorant almost surely. -/
theorem eLpNormEssSup_unitCubeHeatHaarIncrement_le_meshMajorant_ae
    {d n : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ t) (ht₁ : t ≤ 1) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
      eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume ≤
        ENNReal.ofReal (unitCubeHeatHaarMeshMajorant d n t ω) := by
  filter_upwards [abs_unitCubeHeatHaarIncrement_le_meshMajorant_ae hd ht ht₁] with ω hω
  apply eLpNormEssSup_le_of_ae_bound
  exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hω x

/-- In dimension zero the nonzero-mask index is empty, so the increment vanishes. -/
theorem unitCubeHeatHaarIncrement_zero_dimension (n : ℕ) (t : ℝ) (x : Vec 0)
    (ω : DyadicHaarGlobalIndex 0 → ℝ) : unitCubeHeatHaarIncrement 0 n t x ω = 0 := by
  unfold unitCubeHeatHaarIncrement heatHaarIncrement
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro m _
  exact (m.2 (Subsingleton.elim _ _)).elim

/-- In dimension zero the spatial essential supremum is zero. -/
theorem eLpNormEssSup_unitCubeHeatHaarIncrement_zero_dimension
    (n : ℕ) (t : ℝ) (ω : DyadicHaarGlobalIndex 0 → ℝ) :
    eLpNormEssSup (fun x : Vec 0 => unitCubeHeatHaarIncrement 0 n t x ω) volume = 0 := by
  simp only [unitCubeHeatHaarIncrement_zero_dimension]
  exact eLpNormEssSup_zero

end QSH.WhiteNoise
