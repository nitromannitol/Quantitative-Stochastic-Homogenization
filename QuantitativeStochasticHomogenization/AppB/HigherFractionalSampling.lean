import QuantitativeStochasticHomogenization.AppB.HigherFractionalTranslation
import PDEFoundation.Sobolev.Trace.Model.ExtJensen

/-!
# One-scale difference and derivative estimates

The shifted mollification kernel has integral one, and its first
derivatives have integral zero. The same estimate for a compact sampling
kernel treats both cases, with the size exponent supplied by the kernel.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open PDE.TraceLane
variable {d : ℕ}

/-- Cancellation against a constant, followed by the Lp averaging estimate
on the measurable sampling set. -/
theorem lintegral_kernelDifference_rpow_le {p : ℝ} (hp : 1 < p)
    {S : Set (Vec d)} (hS : MeasurableSet S) {κ g : Vec d → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hκ0 : ∀ y ∉ S, κ y = 0) (hκB : ∀ y ∈ S, |κ y| ≤ M)
    (hκ : Integrable κ) (hκg : Integrable (fun y => κ y*g y))
    (hg : AEMeasurable g (volume.restrict S)) (b : ℝ) :
    ENNReal.ofReal (|(∫ y, κ y*g y)-(∫ y, κ y)*b|^p) ≤
      (ENNReal.ofReal M)^p*(volume S)^(p-1) *
        ∫⁻ y in S, ENNReal.ofReal (|g y-b|^p) := by
  have hp0 : 0 < p := by linarith
  have hEq : (∫ y, κ y*g y)-(∫ y, κ y)*b = ∫ y, κ y*(g y-b) := by
    simp_rw [mul_sub]
    rw [integral_sub hκg (hκ.mul_const b),integral_mul_const]
  have hSet : (∫ y, κ y*(g y-b)) = ∫ y in S, κ y*(g y-b) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hκ0 y hy])).symm
  have h1 : ENNReal.ofReal |∫ y in S, κ y*(g y-b)| ≤
      ENNReal.ofReal M*∫⁻ y in S, ENNReal.ofReal |g y-b| := by
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS fun y hy => ?_
    rw [Real.enorm_eq_ofReal_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hκB y hy)) _
  have hJ : (∫⁻ y in S, ENNReal.ofReal |g y-b|)^p ≤
      (volume S)^(p-1)*∫⁻ y in S, ENNReal.ofReal (|g y-b|^p) := by
    have h := lintegral_rpow_le_mul_measure_univ (volume.restrict S) hp
      ((hg.sub_const b).abs.ennreal_ofReal)
    simpa only [Measure.restrict_apply_univ,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] using h
  rw [hEq,hSet,← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  refine (ENNReal.rpow_le_rpow h1 hp0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]
  exact mul_le_mul_right hJ _

/-- With ball size at most C₀ t^d and kernel size at most C₁ t^(−d−j),
the previous estimate has prefactor C t^(−d−jp). This is the same
prefactor for the value error (j=0) and derivative error (j=1, with the
additional t^p factor in the interpolation argument). -/
theorem scaled_kernelDifference_rpow_le {p t C₀ C₁ : ℝ} (hp : 1 < p) (ht : 0 < t)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (j : ℕ)
    {S : Set (Vec d)} (hS : MeasurableSet S)
    (hSvol : volume S ≤ ENNReal.ofReal (C₀*t^(d : ℝ)))
    {κ g : Vec d → ℝ}
    (hκ0 : ∀ y ∉ S, κ y = 0)
    (hκB : ∀ y ∈ S, |κ y| ≤ C₁*t^(-(d : ℝ)-(j : ℝ)))
    (hκ : Integrable κ) (hκg : Integrable (fun y => κ y*g y))
    (hg : AEMeasurable g (volume.restrict S)) (b : ℝ) :
    ENNReal.ofReal (|(∫ y, κ y*g y)-(∫ y, κ y)*b|^p) ≤
      ENNReal.ofReal (C₁^p*C₀^(p-1)*t^(-(d : ℝ)-(j : ℝ)*p)) *
        ∫⁻ y in S, ENNReal.ofReal (|g y-b|^p) := by
  have hp0 : 0 < p := by linarith
  have h := lintegral_kernelDifference_rpow_le hp hS (mul_nonneg hC₁ (Real.rpow_nonneg ht.le _))
    hκ0 hκB hκ hκg hg b
  refine h.trans ((mul_le_mul_left (mul_le_mul_right
    (ENNReal.rpow_le_rpow hSvol (by linarith)) _) _).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg ht.le _)) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg ht.le _)) (by linarith : 0 ≤ p-1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg ht.le _)) _)]
  congr 2
  rw [Real.mul_rpow hC₁ (Real.rpow_nonneg ht.le _), Real.mul_rpow hC₀ (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
  rw [show C₁^p*t^((-(d : ℝ)-(j : ℝ))*p)*(C₀^(p-1)*t^((d : ℝ)*(p-1))) =
    C₁^p*C₀^(p-1)*(t^((-(d : ℝ)-(j : ℝ))*p)*t^((d : ℝ)*(p-1))) by ring,
    ← Real.rpow_add ht]
  congr 2
  ring

end QSH
