import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Interpolation for flux-corrector gradients

A weight of three quarters on the sharp Gaussian decay retains a spatial
decay exponent greater than one in dimensions at least three. The other
quarter uses uniform integrability with a stochastic exponent above two.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- A suitably chosen exponent below two has a weighted harmonic mean above
two with a prescribed superquadratic exponent. -/
theorem exists_subquadratic_exponent_for_weighted_interpolation {p : ℝ} (hp : 2 < p) :
    ∃ q : ℝ, 1 ≤ q ∧ q < 2 ∧
      2 < (q / (3 / 4)) * (p / (1 / 4)) / (q / (3 / 4) + p / (1 / 4)) := by
  have hden : 0 < 2 * p - 1 := by linarith
  have hlow : 1 < 3 * p / (2 * p - 1) := by
    apply (lt_div_iff₀ hden).2
    linarith
  have hhigh : 3 * p / (2 * p - 1) < 2 := by
    apply (div_lt_iff₀ hden).2
    linarith
  let q : ℝ := (2 + 3 * p / (2 * p - 1)) / 2
  have hq₁ : 1 ≤ q := by dsimp [q]; linarith
  have hq₂ : q < 2 := by dsimp [q]; linarith
  have hq : 3 * p / (2 * p - 1) < q := by dsimp [q]; linarith
  have hprod : 3 * p < q * (2 * p - 1) := (div_lt_iff₀ hden).1 hq
  refine ⟨q, hq₁, hq₂, ?_⟩
  apply (lt_div_iff₀ (show 0 < q / (3 / 4) + p / (1 / 4) by positivity)).2
  norm_num [div_eq_mul_inv]
  nlinarith only [hprod]

/-- The weighted geometric mean combines two bounds on the same nonnegative
random variable. -/
theorem OsBound.weighted_geometric_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {q p A B t : ℝ} (hq : OsBound P X q A) (hp : OsBound P X p B)
    (hX : ∀ ω, 0 ≤ X ω) (ht : 0 < t) (ht₁ : t < 1) :
    OsBound P X ((q / t) * (p / (1 - t)) / (q / t + p / (1 - t)))
      (A ^ t * B ^ (1 - t)) := by
  have h₁ : 0 < 1 - t := sub_pos.mpr ht₁
  have h := (hq.rpow hX ht).mul (hp.rpow hX h₁)
    (fun ω => Real.rpow_nonneg (hX ω) _) (fun ω => Real.rpow_nonneg (hX ω) _)
  have heq : (fun ω => X ω ^ t * X ω ^ (1 - t)) = X := by
    funext ω
    rw [← Real.rpow_add_of_nonneg (hX ω) ht.le h₁.le, add_sub_cancel, Real.rpow_one]
  rwa [heq] at h

end QSH
