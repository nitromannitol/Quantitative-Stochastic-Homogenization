import QuantitativeStochasticHomogenization.AppB.DirichletCover
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity

/-!
# Gradient estimate for the variational solution in Proposition B.16

Convert the energy comparison to L² norms, then remove the indicator and
the L² term in the estimate over the finite chart cover.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {g F : Vec d → Vec d} {p : ℝ}

theorem two_le_exponent (hp : 2 ≤ p) : 2 ≤ ENNReal.ofReal p := by
  simpa using ENNReal.ofReal_le_ofReal hp

private theorem energy_norm (hg : MemLp g 2 (volume.restrict U))
    (hF : MemLp F 2 (volume.restrict U))
    (hb : (∫ x in U, euclideanSq (g x)) ≤ ∫ x in U, euclideanSq (F x)) :
    eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict U) ≤
    eLpNorm (fun x => euclideanNorm (F x)) 2 (volume.restrict U) := by
  have hg' := memLp_two_euclideanNorm hg
  have hF' := memLp_two_euclideanNorm hF
  rw [← ENNReal.toReal_le_toReal hg'.eLpNorm_ne_top hF'.eLpNorm_ne_top,
    ← sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg, sq_toReal_eLpNorm_two_eq hg',
    sq_toReal_eLpNorm_two_eq hF']
  simpa only [sq_euclideanNorm] using hb

private theorem norm_extension (hU : MeasurableSet U) (g : Vec d → Vec d) (q : ℝ≥0∞) :
    eLpNorm (fun x => euclideanNorm (U.indicator g x)) q volume =
      eLpNorm (fun x => euclideanNorm (g x)) q (volume.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  simp [indicator_of_notMem hx, euclideanNorm, euclideanSq, dot]

private theorem transfer_equation (hU : MeasurableSet U)
    (he : ∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) :
    ∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (U.indicator F x) (G x) := by
  intro w G hw
  exact (he w G hw).trans (setIntegral_congr_fun hU fun x hx => by rw [indicator_of_mem hx])

theorem gradient_bound_lp [NeZero d] (hp : 2 ≤ p) (hp3 : p < 3)
    (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      MemLp F (ENNReal.ofReal p) (volume.restrict U) → H01 U u g →
      (∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) →
      (∫ x in U, euclideanSq (g x)) ≤ (∫ x in U, euclideanSq (F x)) →
      eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict U) ≤
        K * eLpNorm (fun x => euclideanNorm (F x)) (ENNReal.ofReal p) (volume.restrict U) := by
  rcases hp.eq_or_lt with he|hp'
  · subst p
    norm_num
    exact ⟨1,ENNReal.one_ne_top,fun _ _ _ hF hu _ he => by
      rw [one_mul]; exact energy_norm hu.2.1 hF he⟩
  obtain ⟨D,hD,h⟩ := global_bound hp' hp3 hU hb
  let M := volume U ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)
  have hM : M ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ?_) hb.measure_lt_top.ne
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), ENNReal.toReal_ofNat]
    exact one_div_le_one_div_of_le two_pos hp
  refine ⟨D * (M+1), ENNReal.mul_ne_top hD (ENNReal.add_ne_top.mpr ⟨hM,ENNReal.one_ne_top⟩), ?_⟩
  intro u g F hF hu heq hen
  have hm := hU.1.measurableSet
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hF2 := hF.mono_exponent (two_le_exponent hp)
  have hest := h u g (U.indicator F) ((memLp_indicator_iff_restrict hm).mpr hF2)
    ((memLp_indicator_iff_restrict hm).mpr hF) hu (transfer_equation hm heq)
  rw [norm_extension hm, norm_extension hm, norm_extension hm] at hest
  have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (two_le_exponent hp)
    (memLp_two_euclideanNorm hF2).aestronglyMeasurable
  rw [Measure.restrict_apply_univ, mul_comm] at hc
  rw [mul_assoc, add_mul, one_mul]
  exact hest.trans (mul_le_mul_right
    (add_le_add_left ((energy_norm hu.2.1 hF2 hen).trans hc) _) _)

theorem memLp_gradient (hg : MemLp g 2 (volume.restrict U)) {q : ℝ≥0∞}
    (h : eLpNorm (fun x => euclideanNorm (g x)) q (volume.restrict U) < ⊤) :
    MemLp g q (volume.restrict U) := by
  refine (eLpNorm_mono_real hg.aestronglyMeasurable ?_).trans_lt h
  intro x
  exact (pi_norm_le_iff_of_nonneg (zero_le_euclideanNorm _)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact PDE.abs_apply_le_vecEuclideanNorm _ _

end QSH.Dirichlet
