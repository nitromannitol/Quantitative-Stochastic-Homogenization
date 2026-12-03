import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitWeakIdentities
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBounds
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedGaussianLimits

/-!
# The homogenized matrix at unit ellipticity

At unit ellipticity the Dirichlet energy on every triadic cube is half the squared slope.
The variational limit therefore identifies the homogenized matrix with the identity, and the
original rows of a flux corrector have divergence given by the flux minus the homogenized flux.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Dirichlet energy on a triadic cube at unit ellipticity. -/
theorem dirichletEnergy_triadicCube_eq_of_unit_ellipticity
    (a : CoefficientField d 1) (n : ℕ) (e : Vec d) :
    dirichletEnergy a (triadicCube d n) e = (1 / 2 : ℝ) * euclideanSq e := by
  apply le_antisymm
  · simpa only [mul_one] using
      (dirichletEnergy_le a (volume_triadicCube_ne_zero d n)
        (volume_triadicCube_ne_top d n) (by norm_num : (0 : ℝ) ≤ 1) e)
  · exact le_dirichletEnergy a (volume_triadicCube_ne_zero d n)
      (volume_triadicCube_ne_top d n) e

variable {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]

/-- The annealed Dirichlet energy at unit ellipticity. -/
theorem integral_dirichletEnergy_triadicCube_eq_of_unit_ellipticity (n : ℕ) (e : Vec d) :
    (∫ a, dirichletEnergy a (triadicCube d n) e ∂P) =
      (1 / 2 : ℝ) * euclideanSq e := by
  simp only [dirichletEnergy_triadicCube_eq_of_unit_ellipticity, integral_const,
    probReal_univ, one_smul]

/-- The homogenized matrix supplied by any homogenization data at unit ellipticity is the
identity. -/
theorem HomogenizationData.homogenized_eq_one_of_unit_ellipticity
    (S : HomogenizationData P) : S.homogenized = 1 := by
  refine eq_of_forall_dot_mulVec_eq S.symmetric Matrix.transpose_one ?_
  intro e
  have hlim : Tendsto (fun n : ℕ => ∫ a, dirichletEnergy a (triadicCube d n) e ∂P)
      atTop (𝓝 ((1 / 2 : ℝ) * euclideanSq e)) := by
    simpa only [integral_dirichletEnergy_triadicCube_eq_of_unit_ellipticity] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ) * euclideanSq e)
        atTop (𝓝 ((1 / 2 : ℝ) * euclideanSq e)))
  have h := tendsto_nhds_unique (S.variational_limit e) hlim
  simp only [Matrix.one_mulVec, euclideanSq] at h ⊢
  linarith

/-- At unit ellipticity, each original row of a flux corrector has divergence equal to the
flux minus the homogenized matrix applied to the slope. -/
theorem FluxCorrector.ae_hasWeakDivergence_homogenized_of_unit_ellipticity
    (hd : 2 ≤ d) (H : HomogenizationData P) {e : Vec d} {φ : Corrector P e}
    (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d,
      HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
        (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) := by
  simpa only [H.homogenized_eq_one_of_unit_ellipticity, Matrix.one_mulVec] using
    S.ae_hasWeakDivergence_of_unit_ellipticity hd

end QSH
