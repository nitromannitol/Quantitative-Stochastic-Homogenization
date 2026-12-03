import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarCancellation

/-!
# Haar pairings and local oscillation

A nonconstant dyadic Haar function pairs with a locally bounded test function
with a bound controlled by the oscillation on its parent cell.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

/-- A locally bounded test has an integrable product with the Haar representative. -/
theorem integrableOn_dyadicHaar_mul_of_oscillation {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) (D : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (dyadicCell n z)))
    (hD : ∀ x ∈ dyadicCell n z,
      |f x - f (fun i => (2 : ℝ) ^ (-n) * (z i : ℝ))| ≤ D) :
    IntegrableOn (fun x => dyadicHaar n z m x * f x) (dyadicCell n z) volume := by
  let a : Fin d → ℝ := fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)
  have hvol : volume (dyadicCell n z) ≠ ∞ := by
    rw [volume_dyadicCell]
    exact ENNReal.ofReal_ne_top
  have hH : IntegrableOn (dyadicHaar n z m) (dyadicCell n z) volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) hvol
  apply hH.mul_bdd hf (c := (D : ℝ) + ‖f a‖)
  filter_upwards [ae_restrict_mem (measurableSet_dyadicCell n z)] with x hx
  calc
    ‖f x‖ = ‖(f x - f a) + f a‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f a‖ + ‖f a‖ := norm_add_le _ _
    _ ≤ (D : ℝ) + ‖f a‖ :=
      add_le_add (by simpa only [Real.norm_eq_abs, a] using hD x hx) le_rfl

/-- A locally bounded test has a globally integrable product with the Haar representative. -/
theorem integrable_dyadicHaar_mul_of_oscillation {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) (D : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (dyadicCell n z)))
    (hD : ∀ x ∈ dyadicCell n z,
      |f x - f (fun i => (2 : ℝ) ^ (-n) * (z i : ℝ))| ≤ D) :
    Integrable (fun x => dyadicHaar n z m x * f x) volume := by
  refine ((integrableOn_dyadicHaar_mul_of_oscillation n z m D f hf hD).integrable_indicator
    (measurableSet_dyadicCell n z)).congr ?_
  filter_upwards [dyadicHaar_ae_eq_zero_off_cell n z m] with x hx
  by_cases h : x ∈ dyadicCell n z
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, hx h, zero_mul]

/-- The global pairing with a nonconstant Haar function is bounded by local oscillation. -/
theorem abs_integral_dyadicHaar_mul_le_of_oscillation {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {m : Fin d → Fin 2} (hm : m ≠ 0) (D : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (dyadicCell n z)))
    (hD : ∀ x ∈ dyadicCell n z,
      |f x - f (fun i => (2 : ℝ) ^ (-n) * (z i : ℝ))| ≤ D) :
    |∫ x, dyadicHaar n z m x * f x ∂volume| ≤
      (D : ℝ) * Real.sqrt (volume.real (dyadicCell n z)) := by
  let a : Fin d → ℝ := fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)
  have hvol : volume (dyadicCell n z) ≠ ∞ := by
    rw [volume_dyadicCell]
    exact ENNReal.ofReal_ne_top
  have hp : 0 < volume.real (dyadicCell n z) := by
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hn : Real.sqrt (volume.real (dyadicCell n z)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have : IsFiniteMeasure (volume.restrict (dyadicCell n z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hvol⟩
  have hH : IntegrableOn (dyadicHaar n z m) (dyadicCell n z) volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) hvol
  have hraw := integrableOn_dyadicHaar_mul_of_oscillation n z m D f hf hD
  have hconst : IntegrableOn (fun x => dyadicHaar n z m x * f a) (dyadicCell n z) volume :=
    hH.mul_const (f a)
  have heq : (∫ x in dyadicCell n z, dyadicHaar n z m x * (f x - f a) ∂volume) =
      ∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume := by
    calc
      _ = ∫ x in dyadicCell n z, (dyadicHaar n z m x * f x -
          dyadicHaar n z m x * f a) ∂volume := by
            congr 1
            funext x
            ring
      _ = (∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume) -
          ∫ x in dyadicCell n z, dyadicHaar n z m x * f a ∂volume :=
            integral_sub hraw hconst
      _ = _ := by rw [integral_mul_const, integral_dyadicHaar_cell_eq_zero n z hm]; simp
  have hbound : ∀ᵐ x ∂(volume.restrict (dyadicCell n z)),
      ‖dyadicHaar n z m x * (f x - f a)‖ ≤
        (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ * (D : ℝ) := by
    filter_upwards [ae_mono Measure.restrict_le_self (norm_dyadicHaar_ae_on_cell n z m),
      ae_restrict_mem (measurableSet_dyadicCell n z)] with x hmag hx
    rw [norm_mul, hmag hx]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, a] using hD x hx)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hest := norm_integral_le_of_norm_le_const hbound
  have hvolume : (volume.restrict (dyadicCell n z)).real univ =
      volume.real (dyadicCell n z) := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  rw [heq, Real.norm_eq_abs, hvolume] at hest
  have halg : (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ * (D : ℝ) *
      volume.real (dyadicCell n z) = (D : ℝ) * Real.sqrt (volume.real (dyadicCell n z)) := by
    calc
      _ = (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ * (D : ℝ) *
          (Real.sqrt (volume.real (dyadicCell n z))) ^ 2 := by rw [Real.sq_sqrt hp.le]
      _ = _ := by field_simp <;> ring
  change |∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume| ≤ _ at hest
  rw [halg] at hest
  have hglobal : (∫ x, dyadicHaar n z m x * f x ∂volume) =
      ∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume := by
    rw [← integral_indicator (measurableSet_dyadicCell n z)]
    apply integral_congr_ae
    filter_upwards [dyadicHaar_ae_eq_zero_off_cell n z m] with x hx
    by_cases h : x ∈ dyadicCell n z
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, hx h, zero_mul]
  rw [hglobal]
  exact hest

end QSH.WhiteNoise
