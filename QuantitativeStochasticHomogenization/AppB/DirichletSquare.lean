import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.AppB.InteriorH2
import QuantitativeStochasticHomogenization.AppD.HeatSmoothing
import QuantitativeStochasticHomogenization.AppB.DirichletSubmean

/-!
# Subharmonicity of the square of a locally harmonic zero extension

For Proposition B.16 the extension need not satisfy the harmonic equation
on the exterior. Only the test uψ is used in that equation. All other tests
are global integrations by parts in the Sobolev graph of the extension.
-/

open MeasureTheory Set Filter

namespace QSH.Dirichlet

variable {d : ℕ} {u : Vec d → ℝ} {g : Vec d → Vec d}

/-- Test the weak partial derivative of u with φu. -/
private theorem product_pair (hu : H01 univ u g) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (i : Fin d) :
    let J := fun x => u x * (φ x • g x + u x • gradient φ x) i + g x i * (φ x * u x)
    Integrable J ∧ (∫ x, J x) = 0 := by
  let F := fun x => u x • unitVector i
  have hF : MemLp F 2 (volume.restrict univ) :=
    memLp_pi_iff.mpr fun j => hu.1.mul_const (unitVector i j)
  have hd (x : Vec d) (v : Vec d) : dot (F x) v = u x * v i := by
    simp [F, dot, unitVector, Pi.single_apply]
  have hdiv : HasWeakDivergence univ F (fun x => g x i) := by
    refine ⟨fun j => ?_, (hu.2.2.1 i).2.1, fun ψ hψ => ?_⟩
    · exact locallyIntegrableOn_univ.mpr
        ((show MemLp (fun x => F x j) 2 volume by
          simpa only [Measure.restrict_univ] using hF.eval j).locallyIntegrable (by norm_num))
    · simp only [hd]
      exact (hu.2.2.1 i).2.2 ψ hψ
  have hv := hu.smooth_mul hφ hc
  have h1 := hu.1.integrable_mul (hv.2.1.eval i)
  have h2 := (hu.2.1.eval i).integrable_mul hv.1
  have hi := hdiv.setIntegral_dot_eq_neg_of_H01 hF (hu.2.1.eval i) hv
  simp only [hd, Measure.restrict_univ] at h1 h2 hi
  exact ⟨h1.add h2, (integral_add h1 h2).trans (by simp only [Pi.mul_apply]; rw [hi, neg_add_cancel])⟩

/-- The subharmonic mean comparison for the square, using only localized
multiples of u in the weak equation. -/
theorem square_mean_mono [NeZero d] (hu : H01 univ u g)
    {z : Vec d} {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < R)
    (hh : ∀ ψ : Vec d → ℝ, IsSpatialTest (PDE.euclideanBall z R) ψ →
      (∫ x, dot (g x) (ψ x • g x + u x • gradient ψ x)) = 0) :
    PDE.integralAverage (PDE.euclideanBall z a) (fun x => u x ^ 2) ≤
      PDE.integralAverage (PDE.euclideanBall z b) (fun x => u x ^ 2) := by
  have hu2 : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.1
  refine mean_mono_of_distributional_laplacian hu2.integrable_sq ha hab hb ?_
  intro ψ hψ hp
  let J (i : Fin d) (x : Vec d) :=
    u x * (coordinateDerivative i ψ x • g x +
      u x • gradient (coordinateDerivative i ψ) x) i +
      g x i * (coordinateDerivative i ψ x * u x)
  have hJ (i : Fin d) : Integrable (J i) ∧ (∫ x, J i x) = 0 :=
    product_pair hu (contDiff_top_coordinateDerivative hψ.1 i)
      (hasCompactSupport_coordinateDerivative hψ.2.1 i) i
  let H := fun x => dot (g x) (ψ x • g x + u x • gradient ψ x)
  let W := fun x => ψ x * dot (g x) (g x)
  have hH : Integrable H := by
    simpa only [H, Measure.restrict_univ] using
      integrable_dot_of_memLp_two hu.2.1 (hu.smooth_mul hψ.1 hψ.2.1).2.1
  have hW : Integrable W := by
    obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
    have hi : Integrable (fun x => dot (g x) (g x)) := by
      simpa only [Measure.restrict_univ] using integrable_dot_of_memLp_two hu.2.1 hu.2.1
    exact hi.bdd_mul hψ.1.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have he (x : Vec d) : u x ^ 2 * PDE.euclideanCoordLaplacian ψ x =
      (∑ i, J i x) - 2 * H x + 2 * W x := by
    change u x ^ 2 * (∑ i, coordinateDerivative i (coordinateDerivative i ψ) x) = _
    simp only [H, W, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [J, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradient]
    ring
  simp_rw [he]
  have hI := integrable_finsetSum Finset.univ (fun i _ => (hJ i).1)
  have hJH : Integrable (fun x => (∑ i, J i x) - 2 * H x) := hI.sub (hH.const_mul 2)
  rw [integral_add hJH (hW.const_mul 2),
    integral_sub hI (hH.const_mul 2), integral_finsetSum _ (fun i _ => (hJ i).1),
    integral_const_mul, integral_const_mul, show (∫ x, H x) = 0 from hh ψ hψ]
  simp only [fun i => (hJ i).2, Finset.sum_const_zero, mul_zero, sub_zero, zero_add]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x =>
    mul_nonneg (hp x) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

end QSH.Dirichlet
