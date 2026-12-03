import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindowTranslation
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation

/-!
# Translation on balls for heat-selected flux gradients

Translation transports local integrability and local L² norms between balls.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Translating the argument transports the Lᵖ seminorm to the translated ball. -/
theorem eLpNorm_add_ball (f : Vec d → ℝ) (z : Vec d) (r : ℝ) (p : ENNReal) :
    eLpNorm (fun x => f (x + z)) p (volume.restrict (ball 0 r)) =
      eLpNorm f p (volume.restrict (ball z r)) := by
  have hm := measurePreserving_add_ball (c := z) (z := z) (z' := 0) (by simp) r
  have he := (measurableEmbedding_addLeft z).eLpNorm_map_measure (g := f)
    (p := p) (μ := volume.restrict (ball (0 : Vec d) r))
  rw [hm.map_eq] at he
  simpa only [Function.comp_def, add_comm] using he.symm

/-- A translated local Lᵖ seminorm is bounded by the seminorm on any containing ball. -/
theorem eLpNorm_add_ball_le (f : Vec d → ℝ) (z : Vec d) {r R : ℝ} (p : ENNReal)
    (h : ball z r ⊆ ball 0 R) :
    eLpNorm (fun x => f (x + z)) p (volume.restrict (ball 0 r)) ≤
      eLpNorm f p (volume.restrict (ball 0 R)) := by
  rw [eLpNorm_add_ball]
  exact eLpNorm_mono_measure _ ((volume : Measure (Vec d)).restrict_mono_set h)

/-- Local L² integrability on a containing ball survives translation. -/
theorem memLp_add_ball_of_subset {f : Vec d → ℝ} (z : Vec d) {r R : ℝ}
    (h : ball z r ⊆ ball 0 R) (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => f (x + z)) 2 (volume.restrict (ball 0 r)) := by
  have hm := measurePreserving_add_ball (c := z) (z := z) (z' := 0) (by simp) r
  simpa only [Function.comp_def, add_comm] using
    (hf.mono_measure ((volume : Measure (Vec d)).restrict_mono_set h)).comp_measurePreserving hm

/-- The heat-selected flux gradient commutes with spatial translations. -/
theorem IsHeatSelectedFluxGradient.translate {g : Vec d → Vec d}
    {G : Fin d → Fin d → Vec d → Vec d} (h : IsHeatSelectedFluxGradient g G)
    (z : Vec d) : IsHeatSelectedFluxGradient (fun x => g (x + z))
      (fun j k x => G j k (x + z)) := by
  intro j k l R
  obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm z + (R : ℝ) + 1)
  have hsub : ball z ((R : ℝ) + 1) ⊆ ball 0 ((N : ℝ) + 1) := by
    apply ball_subset_ball_of_add_le
    simp only [sub_zero] at hN ⊢
    linarith
  have hm := measurePreserving_add_ball (c := z) (z := z) (z' := 0)
    (by simp) ((R : ℝ) + 1)
  obtain ⟨hint, htr, hG, hlim⟩ := h j k l N
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n
    have hlocal := (ae_mono ((volume : Measure (Vec d)).restrict_mono_set hsub)) (hint m n)
    change _ ∈ ae (ballMeasure z ((R : ℝ) + 1)) at hlocal
    rw [← hm.map_eq] at hlocal
    have hpull := (measurableEmbedding_addLeft z).ae_map_iff.mp hlocal
    filter_upwards [hpull] with x hx
    simp only [add_comm z x] at hx
    constructor
    · filter_upwards [hx.1] with t ht
      have ht' := ((measurePreserving_add_right volume z).integrable_comp_emb
        (measurableEmbedding_addRight z)).2 ht
      simpa only [Function.comp_def, heatGradientDensity_translate] using ht'
    · simpa only [heatGradientSpaceIntegral_translate] using hx.2
  · intro m n
    have hf := memLp_add_ball_of_subset z hsub (htr m n)
    simpa only [iteratedHeatGradientTruncation_translate] using hf
  · exact memLp_add_ball_of_subset z hsub hG
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) ?_
    intro mn
    simpa only [iteratedHeatGradientTruncation_translate] using
      eLpNorm_add_ball_le
        (fun x => iteratedHeatGradientTruncation g mn.1 mn.2 j k l x - G j k x l)
        z 2 hsub

end QSH
