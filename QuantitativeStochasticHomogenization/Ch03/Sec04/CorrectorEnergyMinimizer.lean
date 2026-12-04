import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyRms

/-!
# Affine minimizers for corrector energy comparison

A single affine minimizer supplies the boundary data, flux equation, and
half-ball gradient bounds needed for the energy comparison.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- An affine minimizer simultaneously controls its own half-ball RMS and that
of any locally square-integrable comparison gradient. -/
theorem exists_affineDirichlet_minimizer_rms {d : ℕ} [NeZero d] {Λ r : ℝ}
    (hr : 0 < r) (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) (e : Vec d)
    (he : euclideanNorm e = 1) (G : Vec d → Vec d)
    (hG : MemLp G 2 (volume.restrict (ball 0 (r / 2)))) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) ∧
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) ∧
      MemLp g 2 (volume.restrict (ball 0 r)) ∧
      vectorRms volume (ball 0 (r / 2)) g ≤ Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt Λ ∧
      vectorRms volume (ball 0 (r / 2)) G ≤
        vectorRms volume (ball 0 (r / 2)) (fun x => g x - G x) +
          Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt Λ := by
  have hU0 := volume_ball_ne_zero' (0 : Vec d) hr
  have hUt := volume_ball_ne_top' (0 : Vec d) r
  obtain ⟨v, g, hv⟩ := exists_isDirichletMinimizer a (isBounded_ball 0 r) hU0 e
  let f : Vec d → Vec d := fun x => e + g x
  have hres : H01 (ball 0 r) (fun x => (dot e x + v x) - dot e x)
      (fun x => f x - e) := by
    simpa only [f, add_sub_cancel_left] using hv.1
  have hdiv : HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (f x)) (fun _ => 0) :=
    hv.hasWeakDivergence hUt
  have hf : MemLp f 2 (volume.restrict (ball 0 r)) :=
    (affine_dirichlet_memLp_gradient hr e (fun x => dot e x + v x) f hres).2.1
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hfhalf := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hbound : vectorRms volume (ball 0 (r / 2)) f ≤
      Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt Λ := by
    calc
      _ ≤ Real.sqrt ((2 : ℝ) ^ d) * vectorRms volume (ball 0 r) f :=
        vectorRms_half_ball_le hr f hf
      _ ≤ Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt Λ := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        simpa only [he, mul_one, f] using hv.vectorRms_affineGradient_le hΛ hU0 hUt
  refine ⟨fun x => dot e x + v x, f, hres, hdiv, hf, hbound, ?_⟩
  exact (corrected_gradient_rms_le hr f G hfhalf hG).trans (add_le_add le_rfl hbound)

end QSH
