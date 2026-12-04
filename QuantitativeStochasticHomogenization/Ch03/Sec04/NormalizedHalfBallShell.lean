import QuantitativeStochasticHomogenization.Ch03.Sec04.ShellHolder
import PDEFoundation.Measure.NormalizedLp

/-!
# Normalized cutoff complement estimate on a half ball

A support measure bound and Hölder's inequality control the normalized `L²` norm
of the cutoff complement by the normalized `Lᵖ` norm.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH.TwoScale

/-- The normalized `L²` norm of the cutoff complement on a half ball. -/
theorem normalized_half_ball_cutoff_complement {d : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) {η f : Vec d → ℝ} (hη : Continuous η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hf : MemLp f p (volume.restrict (ball 0 (r / 2))))
    (hs : volume.real {x ∈ ball (0 : Vec d) (r / 2) | η x ≠ 1} ≤
      (d : ℝ) * t * volume.real (ball (0 : Vec d) (r / 2))) :
    MemLp (fun x => (1 - η x) * f x) 2 (volume.restrict (ball 0 (r / 2))) ∧
    PDE.eLpMeanNormOn (ball 0 (r / 2)) 2 (fun x => (1 - η x) * f x) ≠ ⊤ ∧
    PDE.eLpMeanNormOn (ball 0 (r / 2)) p f ≠ ⊤ ∧
    (PDE.eLpMeanNormOn (ball 0 (r / 2)) 2 (fun x => (1 - η x) * f x)).toReal ≤
      ((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) *
        (PDE.eLpMeanNormOn (ball 0 (r / 2)) p f).toReal := by
  let U : Set (Vec d) := ball 0 (r / 2)
  have hU0 : volume U ≠ 0 := (volume_ball_pos 0 (by positivity : 0 < r / 2)).ne'
  have hUt : volume U ≠ ⊤ := (volume_ball_lt_top 0 (r / 2)).ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hdt : 0 ≤ (d : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.le
  have he : 0 ≤ 1 / (2 : ℝ) - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with htop | htop
    · simp [htop]
    · have hp' : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp')
  obtain ⟨hmem, hraw⟩ := memLp_l2_cutoff_complement hUt hη hη01 hp hf
  have hfactor : (volume.real {x ∈ U | η x ≠ 1}) ^ (1 / 2 - 1 / p.toReal) ≤
      ((d : ℝ) * t * volume.real U) ^ (1 / 2 - 1 / p.toReal) :=
    Real.rpow_le_rpow (measureReal_nonneg) hs he
  have hn2 : PDE.eLpMeanNormOn U 2 (fun x => (1 - η x) * f x) ≠ ⊤ := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 hU0)) hmem.eLpNorm_ne_top
  have hnp : PDE.eLpMeanNormOn U p f ≠ ⊤ := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 hU0)) hf.eLpNorm_ne_top
  refine ⟨hmem, hn2, hnp, ?_⟩
  have hnorm (q : ℝ≥0∞) (g : Vec d → ℝ) :
      (PDE.eLpMeanNormOn U q g).toReal =
        (volume.real U) ^ (-(1 / q.toReal)) * (eLpNorm g q (volume.restrict U)).toReal := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv]
    change (volume.real U)⁻¹ ^ (1 / q).toReal * (PDE.eLpNormOn U q g).toReal = _
    rw [Real.inv_rpow hV.le, ← Real.rpow_neg hV.le]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, PDE.eLpNormOn, PDE.volumeOn,
      measureReal_def]
  rw [hnorm, hnorm]
  simp only [ENNReal.toReal_ofNat] at *
  rw [Real.mul_rpow hdt hV.le] at hfactor
  have hraw' : l2 U (fun x => (1 - η x) * f x) ≤
      (eLpNorm f p (volume.restrict U)).toReal *
        (((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) *
          (volume.real U) ^ (1 / 2 - 1 / p.toReal)) :=
    hraw.trans (mul_le_mul_of_nonneg_left hfactor ENNReal.toReal_nonneg)
  have hpow : (volume.real U) ^ (-(1 / 2 : ℝ)) *
      (volume.real U) ^ (1 / 2 - 1 / p.toReal) =
      (volume.real U) ^ (-(1 / p.toReal)) := by
    rw [← Real.rpow_add hV]
    congr 1
    ring
  change (volume.real U) ^ (-(1 / 2 : ℝ)) * l2 U (fun x => (1 - η x) * f x) ≤ _
  calc
    _ ≤ (volume.real U) ^ (-(1 / 2 : ℝ)) *
        ((eLpNorm f p (volume.restrict U)).toReal *
          (((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) *
            (volume.real U) ^ (1 / 2 - 1 / p.toReal))) :=
      mul_le_mul_of_nonneg_left hraw' (Real.rpow_nonneg hV.le _)
    _ = _ := by rw [← hpow]; ring

end QSH.TwoScale
