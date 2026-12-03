import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarZeroMask

/-!
# Cancellation for dyadic Haar functions

Nonconstant dyadic Haar functions have mean zero on their parent cell.
-/

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

private theorem cell_volume_ne_top {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    volume (dyadicCell n z) ≠ ∞ := by
  rw [volume_dyadicCell]
  exact ENNReal.ofReal_ne_top

/-- The representative of a dyadic Haar function vanishes almost everywhere off its parent. -/
theorem dyadicHaar_ae_eq_zero_off_cell {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) :
    ∀ᵐ x ∂volume, x ∉ dyadicCell n z → dyadicHaar n z m x = 0 := by
  classical
  let I (η : Fin d → Fin 2) : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
    indicatorConstLp 2 (measurableSet_dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ)))
      (cell_volume_ne_top (n + 1) (fun i => 2 * z i + (η i : ℕ))) 1
  let c (η : Fin d → Fin 2) := (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ * haarChildSign m η
  have hrep : dyadicHaar n z m = ∑ η, c η • I η := dyadicHaar_eq_indicator_sum n z m
  have hi : ∀ η, ∀ᵐ x ∂volume, x ∉ childCell n z η → I η x = 0 :=
    fun _ => indicatorConstLp_coeFn_notMem
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun η => c η • I η),
    ae_all_iff.mpr (fun η => Lp.coeFn_smul (c η) (I η)), ae_all_iff.mpr hi] with x hs hc hi
  intro hx
  rw [hrep, hs]
  apply Finset.sum_eq_zero
  intro η _
  have hsub : childCell n z η ⊆ dyadicCell n z := by
    rw [dyadicCell_eq_iUnion_children]
    exact subset_iUnion (fun η => childCell n z η) η
  simp only [hc η, Pi.smul_apply, hi η (fun h => hx (hsub h)), smul_zero]

/-- On its parent, a Haar function has the reciprocal square root of the volume as magnitude. -/
theorem norm_dyadicHaar_ae_on_cell {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) :
    ∀ᵐ x ∂volume, x ∈ dyadicCell n z →
      ‖dyadicHaar n z m x‖ = (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ := by
  classical
  let I (η : Fin d → Fin 2) : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
    indicatorConstLp 2 (measurableSet_dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ)))
      (cell_volume_ne_top (n + 1) (fun i => 2 * z i + (η i : ℕ))) 1
  let c (η : Fin d → Fin 2) := (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ * haarChildSign m η
  have hrep : dyadicHaar n z m = ∑ η, c η • I η := dyadicHaar_eq_indicator_sum n z m
  have hi : ∀ η, ⇑(I η) =ᵐ[volume] (childCell n z η).indicator (fun _ => 1) :=
    fun _ => indicatorConstLp_coeFn
  have hsign (η : Fin d → Fin 2) : |haarChildSign m η| = 1 := by
    simp only [haarChildSign, Finset.abs_prod, haarSign, abs_ite, abs_neg, abs_one,
      ite_self, Finset.prod_const_one]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun η => c η • I η),
    ae_all_iff.mpr (fun η => Lp.coeFn_smul (c η) (I η)), ae_all_iff.mpr hi] with x hs hc hi
  intro hx
  obtain ⟨η, hη⟩ := Set.mem_iUnion.mp ((dyadicCell_eq_iUnion_children n z) ▸ hx)
  change x ∈ childCell n z η at hη
  rw [hrep, hs, Finset.sum_eq_single η]
  · simp only [hc η, Pi.smul_apply, hi η, indicator_of_mem hη, smul_eq_mul, mul_one,
      c, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hsign]
  · intro θ _ hθ
    have hnot : x ∉ childCell n z θ := fun h =>
      Set.disjoint_left.mp (pairwise_disjoint_dyadicCell_children n z hθ) h hη
    simp only [hc θ, Pi.smul_apply, hi θ, indicator_of_notMem hnot, smul_zero]
  · exact fun h => (h (Finset.mem_univ η)).elim

/-- A nonzero Haar mask has zero integral over its parent cell. -/
theorem integral_dyadicHaar_cell_eq_zero {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {m : Fin d → Fin 2} (hm : m ≠ 0) :
    ∫ x in dyadicCell n z, dyadicHaar n z m x ∂volume = 0 := by
  have hp : 0 < volume.real (dyadicCell n z) := by
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have h := inner_dyadicHaar_dyadicCellIndicator_eq_zero n z hm
  rw [real_inner_comm, dyadicCellIndicator, inner_smul_left] at h
  simp only [RCLike.conj_to_real, L2.inner_indicatorConstLp_one] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hp).ne')

/-- Every point of a cell lies within one side length of its lower corner in the sup norm. -/
theorem norm_sub_dyadicCell_lowerCorner_le {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {x : Fin d → ℝ} (hx : x ∈ dyadicCell n z) :
    ‖x - (fun i => (2 : ℝ) ^ (-n) * (z i : ℝ))‖ ≤ (2 : ℝ) ^ (-n) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hi := (mem_dyadicCell_iff.mp hx) i
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi.1)]
  nlinarith [hi.2]

/-- Pairing a Haar representative with a Lipschitz function is integrable on the parent cell. -/
theorem integrableOn_dyadicHaar_mul_lipschitz {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) (K : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : LipschitzWith K f) :
    IntegrableOn (fun x => dyadicHaar n z m x * f x) (dyadicCell n z) volume := by
  let a : Fin d → ℝ := fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)
  have hH : IntegrableOn (dyadicHaar n z m) (dyadicCell n z) volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) (cell_volume_ne_top n z)
  apply hH.mul_bdd (hf.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (c := (K : ℝ) * (2 : ℝ) ^ (-n) + ‖f a‖)
  filter_upwards [ae_restrict_mem (measurableSet_dyadicCell n z)] with x hx
  have hf' : ‖f x - f a‖ ≤ (K : ℝ) * (2 : ℝ) ^ (-n) :=
    (hf.norm_sub_le x a).trans (mul_le_mul_of_nonneg_left
      (norm_sub_dyadicCell_lowerCorner_le n z hx) K.coe_nonneg)
  calc
    ‖f x‖ = ‖(f x - f a) + f a‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f a‖ + ‖f a‖ := norm_add_le _ _
    _ ≤ (K : ℝ) * (2 : ℝ) ^ (-n) + ‖f a‖ := add_le_add hf' le_rfl

/-- A nonconstant Haar function gains one side length when paired with a Lipschitz test. -/
theorem abs_integral_dyadicHaar_mul_le {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {m : Fin d → Fin 2} (hm : m ≠ 0) (K : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : LipschitzWith K f) :
    |∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume| ≤
      (K : ℝ) * (2 : ℝ) ^ (-n) * Real.sqrt (volume.real (dyadicCell n z)) := by
  let a : Fin d → ℝ := fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)
  have hp : 0 < volume.real (dyadicCell n z) := by
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hn : Real.sqrt (volume.real (dyadicCell n z)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have : IsFiniteMeasure (volume.restrict (dyadicCell n z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (cell_volume_ne_top n z)⟩
  have hH : IntegrableOn (dyadicHaar n z m) (dyadicCell n z) volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) (cell_volume_ne_top n z)
  have hraw := integrableOn_dyadicHaar_mul_lipschitz n z m K f hf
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
        (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ * ((K : ℝ) * (2 : ℝ) ^ (-n)) := by
    filter_upwards [ae_mono Measure.restrict_le_self (norm_dyadicHaar_ae_on_cell n z m),
      ae_restrict_mem (measurableSet_dyadicCell n z)] with x hmag hx
    rw [norm_mul, hmag hx]
    exact mul_le_mul_of_nonneg_left
      ((hf.norm_sub_le x a).trans (mul_le_mul_of_nonneg_left
        (norm_sub_dyadicCell_lowerCorner_le n z hx) K.coe_nonneg))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hest := norm_integral_le_of_norm_le_const hbound
  have hvolume : (volume.restrict (dyadicCell n z)).real univ =
      volume.real (dyadicCell n z) := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  rw [heq, Real.norm_eq_abs, hvolume] at hest
  have halg : (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ *
      ((K : ℝ) * (2 : ℝ) ^ (-n)) * volume.real (dyadicCell n z) =
      (K : ℝ) * (2 : ℝ) ^ (-n) * Real.sqrt (volume.real (dyadicCell n z)) := by
    calc
      _ = (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ *
          ((K : ℝ) * (2 : ℝ) ^ (-n)) * (Real.sqrt (volume.real (dyadicCell n z))) ^ 2 := by
            rw [Real.sq_sqrt hp.le]
      _ = _ := by field_simp
  change |∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume| ≤ _ at hest
  rw [halg] at hest
  exact hest

/-- The supported Haar pairing with a Lipschitz function is globally integrable. -/
theorem integrable_dyadicHaar_mul_lipschitz {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) (K : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : LipschitzWith K f) :
    Integrable (fun x => dyadicHaar n z m x * f x) volume := by
  refine ((integrableOn_dyadicHaar_mul_lipschitz n z m K f hf).integrable_indicator
    (measurableSet_dyadicCell n z)).congr ?_
  filter_upwards [dyadicHaar_ae_eq_zero_off_cell n z m] with x hx
  by_cases h : x ∈ dyadicCell n z
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, hx h, zero_mul]

/-- The global Haar pairing satisfies the single-cell cancellation estimate. -/
theorem abs_integral_dyadicHaar_mul_le_global {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {m : Fin d → Fin 2} (hm : m ≠ 0) (K : ℝ≥0) (f : (Fin d → ℝ) → ℝ)
    (hf : LipschitzWith K f) :
    |∫ x, dyadicHaar n z m x * f x ∂volume| ≤
      (K : ℝ) * (2 : ℝ) ^ (-n) * Real.sqrt (volume.real (dyadicCell n z)) := by
  have heq : (∫ x, dyadicHaar n z m x * f x ∂volume) =
      ∫ x in dyadicCell n z, dyadicHaar n z m x * f x ∂volume := by
    rw [← integral_indicator (measurableSet_dyadicCell n z)]
    apply integral_congr_ae
    filter_upwards [dyadicHaar_ae_eq_zero_off_cell n z m] with x hx
    by_cases h : x ∈ dyadicCell n z
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, hx h, zero_mul]
  rw [heq]
  exact abs_integral_dyadicHaar_mul_le n z hm K f hf

end QSH.WhiteNoise
