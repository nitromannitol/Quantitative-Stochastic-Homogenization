import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGaussianDecay
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianVectorEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxGradientDecayInterpolation

/-!
# Superquadratic Gaussian decay for flux-corrector gradients

Interpolating the sharp decay and the uniform Gaussian energy estimate
retains decay faster than the inverse radius in dimensions at least three.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- In dimensions at least three the actual Gaussian gradient average decays
with an exponent greater than one and has a stochastic exponent above two. -/
theorem exists_fluxCorrector_gradient_gaussian_decay_above_two (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
          (i j : Fin d) (y : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x • S.grad a i j x)) ∧
            OsBound P (fun a => euclideanNorm (∫ x, heatKernel y r x • S.grad a i j x))
              s (C * r ^ (-(3 * (d : ℝ) / 8))) := by
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨δ, B, hδ, hB, henergy⟩ :=
    exists_fluxCorrector_gradient_gaussian_vector_energy_tail d hd₂ K hK
  let p := 2 + δ
  have hp : 2 < p := by dsimp [p]; linarith
  obtain ⟨q, hq₁, hq₂, hpq⟩ := exists_subquadratic_exponent_for_weighted_interpolation hp
  obtain ⟨A, hA, hsharp⟩ := exists_fluxCorrector_gradient_gaussian_decay d hd₂ K q hK
    (zero_lt_one.trans_le hq₁) hq₂
  let s := (q / (3 / 4)) * (p / (1 / 4)) / (q / (3 / 4) + p / (1 / 4))
  let C := A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)
  have hs : 2 < s := hpq
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨s, C, hs, hC, ?_⟩
  intro P hP e he φ S i j y r hr
  obtain ⟨hi, hsharp⟩ := hsharp P hP e he φ S i j y r hr
  obtain ⟨_, henergy⟩ := henergy P hP e he φ S i j y r hr
  have h := hsharp.weighted_geometric_mean henergy
    (fun _ => euclideanNorm_nonneg _) (show (0 : ℝ) < 3 / 4 by norm_num)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hquarter : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  rw [hquarter] at h
  have hscale : (A * r ^ (-((d : ℝ) / 2))) ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) =
      C * r ^ (-(3 * (d : ℝ) / 8)) := by
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
      show -((d : ℝ) / 2) * (3 / 4) = -(3 * (d : ℝ) / 8) by ring]
    dsimp only [C]
    ring
  rw [hscale] at h
  exact ⟨hi, h⟩

end QSH
