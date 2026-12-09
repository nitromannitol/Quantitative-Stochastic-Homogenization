import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizerExt

/-!
# Energy bound for the gradient of an affine Dirichlet minimizer

The affine competitor bounds the normalized gradient mean square of the
Dirichlet minimizer on its whole domain.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- The gradient of an affine Dirichlet minimizer has normalized RMS at most
`√Λ ‖e‖`. -/
theorem IsDirichletMinimizer.vectorRms_affineGradient_le {d : ℕ} {Λ : ℝ}
    {a : CoefficientField d Λ} {U : Set (Vec d)} {e : Vec d}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (h : IsDirichletMinimizer a U e u g)
    (hΛ : 0 ≤ Λ) (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) :
    vectorRms volume U (fun x => e + g x) ≤ Real.sqrt Λ * euclideanNorm e := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp (fun x => e + g x) 2 (volume.restrict U) :=
    (memLp_const e).add h.1.2.1
  have hint := integral_mono (integrable_euclideanSq_of_memLp hg)
    (integrable_dot_mulVec a U hg) (fun x => (a.elliptic x (e + g x)).1)
  have hvol : 0 ≤ volume.real U := measureReal_nonneg
  have havg := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hvol)
  have hupper := h.2.le.trans (dirichletEnergy_le a hU0 hUt hΛ e)
  rw [trialEnergy_eq, integral_const_mul] at hupper
  have henergy : (volume.real U)⁻¹ *
      (∫ x in U, dot (e + g x) ((a x).mulVec (e + g x))) ≤ Λ * euclideanSq e := by
    linear_combination 2 * hupper
  rw [vectorRms, euclideanNorm, ← Real.sqrt_mul hΛ, setAverage_eq, smul_eq_mul]
  exact Real.sqrt_le_sqrt (havg.trans henergy)

end QSH
