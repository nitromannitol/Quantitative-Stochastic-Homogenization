import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaar
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Haar functions on a dyadic cell

The normalized indicators of the children form an orthonormal family, and their
Walsh transform gives the Haar functions on the parent cell.
-/

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise
/-- The child of a dyadic cell indexed by a binary mask. -/
def childCell {d : ℕ} (n : ℤ) (z : Fin d → ℤ) (η : Fin d → Fin 2) : Set (Fin d → ℝ) :=
  dyadicCell (n + 1) (fun i => 2 * z i + (η i : ℕ))

private theorem childCell_ne_top {d : ℕ} (n : ℤ) (z : Fin d → ℤ) (η : Fin d → Fin 2) :
    volume (childCell n z η) ≠ ∞ := by
  rw [childCell, volume_dyadicCell]
  exact ENNReal.ofReal_ne_top

/-- The normalized indicator of one child, as an element of `L²`. -/
def normalizedChild {d : ℕ} (n : ℤ) (z : Fin d → ℤ) (η : Fin d → Fin 2) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
  (Real.sqrt (volume.real (childCell n z η)))⁻¹ •
    indicatorConstLp 2 (measurableSet_dyadicCell _ _) (childCell_ne_top n z η) (1 : ℝ)

/-- Normalized child indicators form an orthonormal family. -/
theorem normalizedChild_orthonormal {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    Orthonormal ℝ (normalizedChild n z) := by
  classical
  rw [orthonormal_iff_ite]
  intro η θ
  by_cases h : η = θ
  · subst θ
    have hp : 0 < volume.real (childCell n z η) := by
      rw [measureReal_def, childCell, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
      positivity
    have hs := Real.sq_sqrt hp.le
    have hn : Real.sqrt (volume.real (childCell n z η)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    simp only [normalizedChild, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ite_true]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_dyadicCell _ _) (measurableSet_dyadicCell _ _)
      (childCell_ne_top n z η) (childCell_ne_top n z η)]
    simp only [Set.inter_self]
    field_simp
    dsimp only [childCell] at *
    nlinarith
  · simp only [normalizedChild, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      h, ↓reduceIte]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (measurableSet_dyadicCell _ _) (measurableSet_dyadicCell _ _)
      (childCell_ne_top n z η) (childCell_ne_top n z θ)]
    rw [Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_dyadicCell_children n z h),
      measureReal_empty, mul_zero, mul_zero]

/-- A parent cell has `2 ^ d` times the volume of each child. -/
theorem volume_parent_eq_card_mul_child {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (η : Fin d → Fin 2) :
    volume.real (dyadicCell n z) = (2 : ℝ) ^ d * volume.real (childCell n z η) := by
  have hs : (2 : ℝ) ^ (-n) = 2 * (2 : ℝ) ^ (-(n + 1)) := by
    have h : -(n + 1) = -n + (-1) := by omega
    rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  simp only [measureReal_def, childCell, volume_dyadicCell]
  rw [ENNReal.toReal_ofReal (show 0 ≤ ((2 : ℝ) ^ (-n)) ^ d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ ((2 : ℝ) ^ (-(n + 1))) ^ d by positivity),
    hs, mul_pow]
/-- Weighted Walsh transforms of an orthonormal finite family are orthonormal. -/
theorem orthonormal_haar_transform {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : (Fin d → Fin 2) → E) (hv : Orthonormal ℝ v)
    (c : ℝ) (hc : c ^ 2 * (2 : ℝ) ^ d = 1) :
    Orthonormal ℝ (fun m : Fin d → Fin 2 =>
      ∑ η, (c * haarChildSign m η) • v η) := by
  classical
  rw [orthonormal_iff_ite]
  intro m k
  rw [hv.inner_sum _ _ Finset.univ]
  simp only [RCLike.conj_to_real]
  have heq : (∑ η : Fin d → Fin 2, (c * haarChildSign m η) * (c * haarChildSign k η)) =
      c ^ 2 * ∑ η, haarChildSign m η * haarChildSign k η := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    ring
  rw [heq, sum_haarChildSign_mul]
  split_ifs <;> simp_all

/-- The Haar function associated with a mask on the children of a dyadic cell. -/
def dyadicHaar {d : ℕ} (n : ℤ) (z : Fin d → ℤ) (m : Fin d → Fin 2) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
  ∑ η, ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * haarChildSign m η) • normalizedChild n z η

/-- The Haar functions associated with one parent form an orthonormal family. -/
theorem orthonormal_dyadicHaar {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    Orthonormal ℝ (dyadicHaar n z) := by
  apply orthonormal_haar_transform _ (normalizedChild_orthonormal n z)
  have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hs := Real.sq_sqrt hp.le
  have hn : Real.sqrt ((2 : ℝ) ^ d) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp
  nlinarith

/-- The two normalization factors combine to the reciprocal square root of the
volume of the parent cell. -/
theorem haar_normalization_eq_parent {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (η : Fin d → Fin 2) :
    (Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
      (Real.sqrt (volume.real (childCell n z η)))⁻¹ =
      (Real.sqrt (volume.real (dyadicCell n z)))⁻¹ := by
  rw [volume_parent_eq_card_mul_child n z η, Real.sqrt_mul (by positivity), mul_inv_rev]
  ring

/-- The Haar functions use the reciprocal square root of the parent volume. -/
theorem dyadicHaar_eq_indicator_sum {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) :
    dyadicHaar n z m = ∑ η, ((Real.sqrt (volume.real (dyadicCell n z)))⁻¹ *
      haarChildSign m η) •
      indicatorConstLp 2 (measurableSet_dyadicCell _ _) (childCell_ne_top n z η) (1 : ℝ) := by
  classical
  unfold dyadicHaar normalizedChild
  apply Finset.sum_congr rfl
  intro η _
  rw [smul_smul]
  congr 1
  rw [← haar_normalization_eq_parent n z η]
  ring

end QSH.WhiteNoise
