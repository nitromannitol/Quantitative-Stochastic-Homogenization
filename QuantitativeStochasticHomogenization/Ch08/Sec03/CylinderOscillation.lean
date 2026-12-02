import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma81
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallMeanSquareComparison

/-!
# Oscillation on parabolic cylinders

The normalized square mean and oscillation on nested backward cylinders are controlled by
volume scaling in spatial dimension `d` and parabolic dimension `d + 2`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Backward cylinders increase with positive radius. -/
theorem parabolicCylinder_subset {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    parabolicCylinder d r ⊆
      parabolicCylinder d t := by
  intro z hz
  refine ⟨lt_of_lt_of_le hz.1 hrt, ?_, hz.2.2⟩
  have hsq : r ^ 2 ≤ t ^ 2 := by nlinarith
  linarith [hz.2.1]

/-- Positive-radius backward cylinders have positive finite volume. -/
theorem volume_real_parabolicCylinder_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (parabolicCylinder d r) := by
  rw [volume_real_parabolicCylinder]
  exact mul_pos (ball_volume_pos_finite d r hr) (sq_pos_of_pos hr)

/-- The cylinder volume scales with parabolic degree `d + 2`. -/
theorem volume_real_parabolicCylinder_mul {L r : ℝ} (hL : 0 < L) :
    volume.real (parabolicCylinder d (L * r)) =
      L ^ (d + 2) * volume.real (parabolicCylinder d r) := by
  rw [volume_real_parabolicCylinder, volume_real_parabolicCylinder, measureReal_def,
    volume_ball_zero_mul hL, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hL.le d)]
  rw [pow_add, mul_pow]
  simp only [measureReal_def]
  ring

private theorem scalarRms_le_sqrt_mul_of_subset' {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U V : Set X} {g : X → ℝ} {κ : ℝ}
    (hUV : U ⊆ V) (hU0 : μ U ≠ 0) (hVt : μ V ≠ ⊤)
    (hκ : μ.real V ≤ κ * μ.real U) (hκ0 : 0 ≤ κ)
    (hg : IntegrableOn (fun x => g x ^ 2) V μ) :
    scalarRms μ U g ≤ Real.sqrt κ * scalarRms μ V g := by
  unfold scalarRms
  rw [← Real.sqrt_mul hκ0]
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hUt : μ U ≠ ⊤ := ne_top_of_le_ne_top hVt (measure_mono hUV)
  have hUr : 0 < μ.real U := ENNReal.toReal_pos hU0 hUt
  have hVr : 0 < μ.real V :=
    ENNReal.toReal_pos (fun h => hU0 (measure_mono_null hUV h)) hVt
  have hint : ∫ x in U, g x ^ 2 ∂μ ≤ ∫ x in V, g x ^ 2 ∂μ :=
    setIntegral_mono_set hg (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hUV)
  have hnn : 0 ≤ ∫ x in V, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have key : (μ.real U)⁻¹ ≤ κ * (μ.real V)⁻¹ := by
    have h1 : (μ.real U)⁻¹ * μ.real V ≤ κ := by
      rw [inv_mul_le_iff₀ hUr]
      linarith
    calc (μ.real U)⁻¹ = (μ.real U)⁻¹ * μ.real V * (μ.real V)⁻¹ := by field_simp
      _ ≤ κ * (μ.real V)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hVr.le)
  calc (μ.real U)⁻¹ * ∫ x in U, g x ^ 2 ∂μ
      ≤ (μ.real U)⁻¹ * ∫ x in V, g x ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hUr.le)
    _ ≤ κ * (μ.real V)⁻¹ * ∫ x in V, g x ^ 2 ∂μ := mul_le_mul_of_nonneg_right key hnn
    _ = κ * ((μ.real V)⁻¹ * ∫ x in V, g x ^ 2 ∂μ) := by ring

/-- The normalized square mean on a smaller cylinder is controlled by volume scaling. -/
theorem scalarRms_parabolicCylinder_le {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    {f : Vec d × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (parabolicCylinder d t))) :
    scalarRms volume (parabolicCylinder d r) f ≤
      Real.sqrt ((t / r) ^ (d + 2)) *
        scalarRms volume (parabolicCylinder d t) f := by
  have ht : 0 < t := lt_of_lt_of_le hr hrt
  have hrt0 := volume_real_parabolicCylinder_pos (d := d) hr
  have htt := volume_real_parabolicCylinder_pos (d := d) ht
  have hr0 : volume (parabolicCylinder d r) ≠ 0 := by
    intro h; simp [measureReal_def, h] at hrt0
  have httop : volume (parabolicCylinder d t) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at htt
  have htr : t = t / r * r := by field_simp
  have hvol : volume.real (parabolicCylinder d t) ≤
      (t / r) ^ (d + 2) * volume.real (parabolicCylinder d r) := by
    conv_lhs => rw [htr]
    rw [volume_real_parabolicCylinder_mul (div_pos ht hr)]
  exact scalarRms_le_sqrt_mul_of_subset' (parabolicCylinder_subset hr.le hrt) hr0 httop hvol
    (pow_nonneg (div_nonneg ht.le hr.le) _) hf.integrable_sq

/-- The mean minimizes the normalized square deviation on a finite nonzero set. -/
private theorem scalarRms_sub_average_le_const {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU0 : μ U ≠ 0) (hU : μ U ≠ ⊤)
    {u : X → ℝ} (hu : MemLp u 2 (μ.restrict U)) (c : ℝ) :
    scalarRms μ U (fun x => u x - ⨍ y in U, u y ∂μ) ≤
      scalarRms μ U (fun x => u x - c) := by
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hμ : (μ.restrict U).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨hU0, hU⟩
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  rw [average_sq_sub_const _ hμ hu, average_sq_sub_const _ hμ hu]
  nlinarith [sq_nonneg (c - ⨍ y in U, u y ∂μ)]

/-- Normalized `L²` oscillation restricts with the parabolic volume factor. -/
theorem scalarRms_sub_average_parabolicCylinder_le {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    {u : Vec d × ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (parabolicCylinder d t))) :
    scalarRms volume (parabolicCylinder d r)
        (fun x => u x - ⨍ y in parabolicCylinder d r, u y) ≤
      Real.sqrt ((t / r) ^ (d + 2)) *
        scalarRms volume (parabolicCylinder d t)
          (fun x => u x - ⨍ y in parabolicCylinder d t, u y) := by
  have hp := volume_real_parabolicCylinder_pos (d := d) hr
  have h0 : volume (parabolicCylinder d r) ≠ 0 := by
    intro h; simp [measureReal_def, h] at hp
  have ht : volume (parabolicCylinder d r) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hp
  have hpt := volume_real_parabolicCylinder_pos (d := d) (lt_of_lt_of_le hr hrt)
  have htop : volume (parabolicCylinder d t) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hpt
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d t)) :=
    isFiniteMeasure_restrict.mpr htop
  have hur := hu.mono_measure (Measure.restrict_mono (parabolicCylinder_subset hr.le hrt) le_rfl)
  exact (scalarRms_sub_average_le_const h0 ht hur _).trans
    (scalarRms_parabolicCylinder_le hr hrt (hu.sub (memLp_const _)))

end QSH
