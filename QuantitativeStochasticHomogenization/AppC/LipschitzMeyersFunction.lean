import QuantitativeStochasticHomogenization.AppC.LipschitzMeyers
import QuantitativeStochasticHomogenization.AppC.ZeroBoundaryGradientUpgrade
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma116

/-!
# Sobolev regularity in the global Meyers estimate

The represented-data global Meyers estimate also upgrades the solution function
itself to the same exponent.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The represented-data global Meyers estimate gives `W¹ˢ` regularity with the same
exponent and gradient estimate. -/
theorem theorem_C_7_isW1p_of_isLipschitzDomain (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) {R : ℝ} (hR : 0 < R)
    (hUR : U ⊆ ball 0 R) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 2 < p → ∀ (a : CoefficientField d Λ)
      (u w : Vec d → ℝ) (g G : Vec d → Vec d) (f : Vec d → ℝ) (F : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal p) w G →
      H01 U (fun x => u x - w x) (fun x => g x - G x) →
      MemLp f 2 (volume.restrict U) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) →
      negativeSobolevOneNorm p U f F ≠ ⊤ →
      HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      IsW1p U (ENNReal.ofReal (min (2 + δ) p)) u g ∧
      PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal C * (PDE.eLpMeanNormOn U (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (G x)) +
          negativeSobolevOneNorm (min (2 + δ) p) U f F) := by
  obtain ⟨δ, C, hδ, hC, hmain⟩ := theorem_C_7_of_isLipschitzDomain hd hΛ hU hR hUR
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro p hp a u w g G f F hw hv hf hF hfin hdiv
  set s := min (2 + δ) p with hs
  have hs2 : 2 < s := lt_min (by linarith) hp
  have hsp : s ≤ p := min_le_right _ _
  have hsp' : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hsp
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  have hUt : volume U ≠ ⊤ := ((isBounded_ball (0 : Vec d) R).subset hUR).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hG : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal s) (volume.restrict U) :=
    fun i => (hw.2.1.eval i).mono_exponent hsp'
  have hg2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => by
    have h := (hv.2.1.eval i).add ((hw.2.1.eval i).mono_exponent hp2)
    have heq : ((fun x => (g x - G x) i) + fun x => G x i) =
        (fun x => g x i) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel]
    rw [heq] at h
    exact h
  have hfinS : negativeSobolevOneNorm s U f F ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (negativeSobolevOneNorm_mono_exponent hU0 hUt
      (by linarith) hsp f F)
  have hest := hmain p hp a u w g G f F hw hv hf hF hfin hdiv
  have hGn : MemLp (fun x => euclideanNorm (G x)) (ENNReal.ofReal s) (volume.restrict U) :=
    memLp_euclideanNorm_of_coord hG
  have hnorm : PDE.eLpMeanNormOn U (ENNReal.ofReal s) (fun x => euclideanNorm (g x)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨eLpMeanNormOn_ne_top hU0 hGn, hfinS⟩)) hest
  have hgn : MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal s) (volume.restrict U) :=
    memLp_of_eLpMeanNormOn_ne_top hU0 hUt hnorm
  have hg : ∀ i, MemLp (fun x => g x i) (ENNReal.ofReal s) (volume.restrict U) := fun i =>
    hgn.of_le (hg2 i).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ euclideanNorm (g x) from Real.sqrt_nonneg _)]
      exact abs_coord_le_euclideanNorm _ i)
  have hvgrad : ∀ i, MemLp (fun x => (g x - G x) i) (ENNReal.ofReal s)
      (volume.restrict U) := fun i => (hg i).sub (hG i)
  have hvLp := hv.memLp_of_gradMemLp (by omega) hU.1 hR hUR hs2.le hvgrad
  have huLp : MemLp u (ENNReal.ofReal s) (volume.restrict U) := by
    have h := hvLp.add (hw.1.mono_exponent hsp')
    have heq : ((fun x => u x - w x) + w) = u := by
      funext x
      simp only [Pi.add_apply, sub_add_cancel]
    rw [heq] at h
    exact h
  have hweak : HasWeakGradient U u g := by
    simpa only [sub_add_cancel] using hasWeakGradient_add hv.2.2.1 hw.2.2
  exact ⟨⟨huLp, memLp_pi_iff.mpr hg, hweak⟩, hest⟩

end QSH
