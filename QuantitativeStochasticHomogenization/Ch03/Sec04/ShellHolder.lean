import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleConstants

/-!
# Hölder bound on the omitted part of a cutoff

The complement of a cutoff has an `L²` bound controlled by the measure of
the set on which the cutoff differs from one.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH.TwoScale

/-- A bounded cutoff complement reduces the `L²` norm to an `Lᵖ` norm on its support. -/
theorem memLp_l2_cutoff_complement {d : ℕ} {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {η f : Vec d → ℝ} (hη : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hf : MemLp f p (volume.restrict U)) :
    MemLp (fun x => (1 - η x) * f x) 2 (volume.restrict U) ∧
      l2 U (fun x => (1 - η x) * f x) ≤
        (eLpNorm f p (volume.restrict U)).toReal *
          (volume.real {x ∈ U | η x ≠ 1}) ^ (1 / 2 - 1 / p.toReal) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  let S : Set (Vec d) := {x | η x ≠ 1}
  have hS : MeasurableSet S := (measurableSet_singleton (1 : ℝ)).compl.preimage hη.measurable
  have hf₂ : MemLp f 2 (volume.restrict U) := hf.mono_exponent hp
  have hFS : MemLp (S.indicator f) 2 (volume.restrict U) := hf₂.indicator hS
  have hprod : AEStronglyMeasurable (fun x => (1 - η x) * f x) (volume.restrict U) :=
    (continuous_const.sub hη).aestronglyMeasurable.mul hf₂.aestronglyMeasurable
  have hdom (x : Vec d) : |(1 - η x) * f x| ≤ |S.indicator f x| := by
    by_cases hx : η x = 1
    · simp [hx]
    · rw [Set.indicator_of_mem (show x ∈ S from hx), abs_mul]
      have hle : |1 - η x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hη01 x).2)]
        linarith [(hη01 x).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (abs_nonneg (f x))
  refine ⟨hFS.of_le hprod (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hdom x), ?_⟩
  have hcut : l2 U (fun x => (1 - η x) * f x) ≤ l2 U (S.indicator f) := by
    simpa only [one_mul] using
      l2_le_mul hprod hFS (M := 1) zero_le_one (fun x => by simpa only [one_mul] using hdom x)
  have hres : eLpNorm (S.indicator f) 2 (volume.restrict U) =
      eLpNorm f 2 (volume.restrict (S ∩ U)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS, Measure.restrict_restrict hS]
  have hsub : volume.restrict (S ∩ U) ≤ volume.restrict U :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (S ∩ U)) hp
    (hf₂.aestronglyMeasurable.mono_measure hsub)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hhold
  have he : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with htop | htop
    · simp [htop]
    · have hp' : (2 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
      simp only [ENNReal.toReal_ofNat]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp')
  have hfinite : volume (S ∩ U) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top_of_subset inter_subset_right hUt)
  have hbound := hhold.trans (mul_le_mul_left (eLpNorm_mono_measure f hsub) _)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hfinite) hbound
  have hset : {x ∈ U | η x ≠ 1} = S ∩ U := by
    ext x
    simp [S, and_comm]
  apply hcut.trans
  simpa only [l2, hres, hset, measureReal_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofNat] using hreal

end QSH.TwoScale
