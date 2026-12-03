import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct

/-!
# The endpoint negative Sobolev norm of an integrable function

The zeroth-order term of the test norm bounds its essential supremum, yielding the
normalized `W⁻²,¹` estimate for integrable functions.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The endpoint pairing is integrable and obeys the normalized zeroth-order estimate. -/
theorem integrable_mul_and_abs_setAverage_le_of_sobolevTwoTestNorm_le_one
    {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {f ψ : Vec d → ℝ} (hf : Integrable f (volume.restrict U))
    (hψ : IsSpatialTest U ψ) (hψ1 : sobolevTwoTestNorm ⊤ U ψ ≤ 1) :
    Integrable (fun x => f x * ψ x) (volume.restrict U) ∧
      |⨍ x in U, f x * ψ x| ≤ (volume U).toReal ^ ((2 : ℝ) / d) *
        (PDE.eLpMeanNormOn U 1 f).toReal := by
  have hV : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hψm : MemLp ψ ⊤ (volume.restrict U) :=
    (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1).restrict U
  have hfm : MemLp f 1 (volume.restrict U) := memLp_one_iff_integrable.mpr hf
  refine ⟨hfm.integrable_mul hψm, ?_⟩
  have hψbound : (PDE.eLpMeanNormOn U ⊤ ψ).toReal ≤
      (volume U).toReal ^ ((2 : ℝ) / d) := by
    have h1 : (volume U).toReal ^ (-(2 : ℝ) / d) *
        (PDE.eLpMeanNormOn U ⊤ ψ).toReal ≤ 1 := by
      refine le_trans ?_ hψ1
      unfold sobolevTwoTestNorm
      have hfirst : 0 ≤ (volume U).toReal ^ (-(1 : ℝ) / d) *
          ∑ i : Fin d, (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative i ψ)).toReal := by
        positivity
      have hsecond : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.Ici i,
          (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative j (coordinateDerivative i ψ))).toReal := by
        positivity
      linarith
    have h2 : (volume U).toReal ^ ((2 : ℝ) / d) *
        (volume U).toReal ^ (-(2 : ℝ) / d) = 1 := by
      rw [← Real.rpow_add hV]
      ring_nf
      exact Real.rpow_zero _
    calc (PDE.eLpMeanNormOn U ⊤ ψ).toReal =
        (volume U).toReal ^ ((2 : ℝ) / d) *
          ((volume U).toReal ^ (-(2 : ℝ) / d) *
            (PDE.eLpMeanNormOn U ⊤ ψ).toReal) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ (volume U).toReal ^ ((2 : ℝ) / d) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  calc |⨍ x in U, f x * ψ x| ≤
      (PDE.eLpMeanNormOn U 1 f).toReal * (PDE.eLpMeanNormOn U ⊤ ψ).toReal :=
        abs_setAverage_mul_le hU0 hUt hfm hψm
    _ ≤ (PDE.eLpMeanNormOn U 1 f).toReal * (volume U).toReal ^ ((2 : ℝ) / d) :=
      mul_le_mul_of_nonneg_left hψbound ENNReal.toReal_nonneg
    _ = _ := mul_comm _ _

/-- An integrable function has bounded normalized endpoint negative Sobolev norm. -/
theorem negativeSobolevTwoNorm_one_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Vec d → ℝ} (hf : Integrable f (volume.restrict U)) :
    negativeSobolevTwoNorm 1 U f ≤ ENNReal.ofReal ((volume U).toReal ^ ((2 : ℝ) / d)) *
      PDE.eLpMeanNormOn U 1 f := by
  have hf' := eLpMeanNormOn_ne_top_of_memLp hU0 hUt (memLp_one_iff_integrable.mpr hf)
  refine negativeSobolevTwoNorm_le fun ψ hψ hψ1 => ?_
  have hψ1' : sobolevTwoTestNorm ⊤ U ψ ≤ 1 := by simpa [ENNReal.conjExponent] using hψ1
  have h := (integrable_mul_and_abs_setAverage_le_of_sobolevTwoTestNorm_le_one
    hU0 hUt hf hψ hψ1').2
  calc ENNReal.ofReal |⨍ x in U, f x * ψ x| ≤
      ENNReal.ofReal ((volume U).toReal ^ ((2 : ℝ) / d) *
        (PDE.eLpMeanNormOn U 1 f).toReal) := ENNReal.ofReal_le_ofReal h
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf']

/-- The negative second-order norm satisfies the triangle inequality for locally integrable data. -/
theorem negativeSobolevTwoNorm_add_le (q : ℝ≥0∞) {U : Set (Vec d)}
    {f g : Vec d → ℝ} (hf : LocallyIntegrableOn f U volume)
    (hg : LocallyIntegrableOn g U volume) :
    negativeSobolevTwoNorm q U (fun x => f x + g x) ≤
      negativeSobolevTwoNorm q U f + negativeSobolevTwoNorm q U g := by
  refine negativeSobolevTwoNorm_le fun ψ hψ hψ1 => ?_
  have hsplit : (fun x => (f x + g x) * ψ x) =
      fun x => f x * ψ x + g x * ψ x := by
    funext x
    exact add_mul _ _ _
  rw [hsplit, setAverage_fun_add (integrableOn_mul_spatialTest hf hψ)
    (integrableOn_mul_spatialTest hg hψ)]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add
    (ofReal_abs_setAverage_le_negativeSobolevTwoNorm (q := q) (f := f) hψ hψ1)
    (ofReal_abs_setAverage_le_negativeSobolevTwoNorm (q := q) (f := g) hψ hψ1)

end QSH
