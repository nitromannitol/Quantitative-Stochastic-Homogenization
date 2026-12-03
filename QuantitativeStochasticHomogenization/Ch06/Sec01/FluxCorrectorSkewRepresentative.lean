import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSkewDivergence

/-!
# A skew representative of a flux corrector

Taking the skew part fixes the symmetric additive constant without changing
the selected weak gradient.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)}
  {e : Vec d} {φ : Corrector P e}

/-- The skew representative of a flux corrector, with the same selected gradient. -/
def FluxCorrector.skew (S : FluxCorrector φ) : FluxCorrector φ where
  potential := fun a x i j => (S.potential a x i j - S.potential a x j i) / 2
  grad := S.grad
  measurable_potential := by
    have hm (i j : Fin d) :
        Measurable (fun p : CoefficientField d K × Vec d => S.potential p.1 p.2 i j) := by
      have hent : Continuous (fun M : Mat d => M i j) := by
        change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact hent.measurable.comp S.measurable_potential
    apply measurable_borel_mat
    exact measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => ((hm i j).sub (hm j i)).div_const _
  measurable_grad := S.measurable_grad
  weak_gradient := by
    filter_upwards [S.weak_gradient, S.heat_selected] with a hw hs
    intro i j
    apply hasWeakGradient_congr_ae isOpen_univ (hasWeakGradient_skew hw i j) (ae_eq_refl _)
    rw [Measure.restrict_univ]
    filter_upwards [hs.ae_antisymm] with x hx
    ext l
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith [hx i j l]
  locally_square_integrable := by
    filter_upwards [S.locally_square_integrable] with a ha
    intro R hR i j
    refine ⟨?_, (ha R hR i j).2⟩
    simpa only [Pi.sub_apply, div_eq_mul_inv, mul_comm] using
      (((ha R hR i j).1.sub (ha R hR j i).1).const_mul (2 : ℝ)⁻¹)
  heat_selected := S.heat_selected

/-- The potential of the skew representative is pointwise skew-symmetric. -/
theorem FluxCorrector.skew_potential_apply_swap (S : FluxCorrector φ)
    (a : CoefficientField d K) (x : Vec d) (i j : Fin d) :
    S.skew.potential a x j i = -S.skew.potential a x i j := by
  simp only [FluxCorrector.skew]
  ring

end QSH
