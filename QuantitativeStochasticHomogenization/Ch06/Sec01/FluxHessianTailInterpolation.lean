import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Interpolation of flux Hessian tail bounds

Taking the geometric mean of two bounds on the same random variable averages
the inverse stochastic exponents. A subquadratic exponent sufficiently close
to two can therefore be combined with any strictly superquadratic exponent.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- Choose a subquadratic exponent whose harmonic mean with a prescribed
superquadratic exponent is still greater than two. -/
theorem exists_subquadratic_exponent_for_interpolation {p : ℝ} (hp : 2 < p) :
    ∃ q : ℝ, 1 ≤ q ∧ q < 2 ∧
      2 < (q / (1 / 2)) * (p / (1 / 2)) / (q / (1 / 2) + p / (1 / 2)) := by
  have hden : 0 < p - 1 := by linarith
  have hlow : 1 < p / (p - 1) := by
    apply (lt_div_iff₀ hden).2
    linarith
  have hhigh : p / (p - 1) < 2 := by
    apply (div_lt_iff₀ hden).2
    linarith
  let q : ℝ := (2 + p / (p - 1)) / 2
  have hq₁ : 1 ≤ q := by dsimp [q]; linarith
  have hq₂ : q < 2 := by dsimp [q]; linarith
  have hq : p / (p - 1) < q := by dsimp [q]; linarith
  have hprod : p < q * (p - 1) := (div_lt_iff₀ hden).1 hq
  refine ⟨q, hq₁, hq₂, ?_⟩
  apply (lt_div_iff₀ (show 0 < q / (1 / 2) + p / (1 / 2) by positivity)).2
  norm_num [div_eq_mul_inv]
  nlinarith only [hprod]

/-- Interpolate two tail bounds for the same nonnegative random variable. -/
theorem OsBound.geometric_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {q p A B : ℝ} (hq : OsBound P X q A) (hp : OsBound P X p B)
    (hX : ∀ ω, 0 ≤ X ω) :
    OsBound P X ((q / (1 / 2)) * (p / (1 / 2)) / (q / (1 / 2) + p / (1 / 2)))
      (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
  have hpower : 0 < (1 / 2 : ℝ) := by norm_num
  have hnonneg (ω : Ω) : 0 ≤ X ω ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hX ω) _
  have h := (hq.rpow hX hpower).mul (hp.rpow hX hpower) hnonneg hnonneg
  have heq : (fun ω => X ω ^ (1 / 2 : ℝ) * X ω ^ (1 / 2 : ℝ)) = X := by
    funext ω
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (hX ω)]
  rwa [heq] at h

end QSH
