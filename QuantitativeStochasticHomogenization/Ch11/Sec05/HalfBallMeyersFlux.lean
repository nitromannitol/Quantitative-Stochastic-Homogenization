import QuantitativeStochasticHomogenization.Ch11.Sec05.FluxLinearization
import QuantitativeStochasticHomogenization.Ch11.Sec05.SmallBallMeyersDatum
import QuantitativeStochasticHomogenization.Ch11.Sec05.HalfBallCovering

/-!
# The Meyers estimate on the half ball for the nonlinear equation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Proposition 11.14: the estimate (11.79).

A weak solution `u` of `-∇·D_pL(∇u, ·) = 0` in `B_R` solves a linear equation with measurable
uniformly elliptic coefficients and the datum `2 D_pL(0, ·)`, bounded by `2K`
(`Lagrangian.exists_linearization`). The Meyers estimate on small balls with a bounded datum
(`meyers_smallBall_datum`) and the covering of the half ball by small balls
(`exists_eLpMeanNormOn_halfBall_le_of_smallBalls`) give the estimate on `B_{R/2}`.

* `meyers_halfBall_flux`: the Meyers estimate (11.79) on the half ball.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Meyers estimate (11.79) on the half ball**: there are `δ > 0` and `C` depending only on
`d` and `Λ` such that every weak solution of `-∇·D_pL(∇u, ·) = 0` in `B_R` satisfies
`‖∇u‖_{L̲^{2+δ}(B_{R/2})} ≤ C (R⁻¹ ‖u - (u)_{B_R}‖_{L̲²(B_R)} + K)`. -/
theorem meyers_halfBall_flux (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {K : ℝ} (L : Lagrangian d Λ K) (R : ℝ), 0 < R →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball 0 R) u g →
      HasWeakDivergence (ball 0 R) (fun x => L.flux (g x) x) (fun _ => 0) →
      PDE.eLpMeanNormOn (ball 0 (R / 2)) (ENNReal.ofReal (2 + δ))
          (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (C * (R⁻¹ * scalarRms volume (ball 0 R)
          (fun x => u x - ⨍ y in ball 0 R, u y) + K)) := by
  have hΛ₁ : 1 ≤ (2 * max Λ 1 + 1) ^ 2 := by
    have : 1 ≤ max Λ 1 := le_max_right _ _
    nlinarith
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ, C₁, hδ, hC₁, hM⟩ := meyers_smallBall_datum hd hΛ₁
  obtain ⟨N, hN0, hN⟩ := exists_eLpMeanNormOn_halfBall_le_of_smallBalls (d := d)
  refine ⟨δ, 2 * N * C₁, hδ, by positivity, fun {K} L R hR u g hug hdiv => ?_⟩
  obtain ⟨a, hdiv', hbd⟩ := L.exists_linearization (isOpen_ball_zero R)
    hug.2.1.aestronglyMeasurable hdiv
  have hK : 0 ≤ K := by
    obtain ⟨x, hx⟩ := hbd.exists
    exact by linarith [euclideanNorm_nonneg ((2 : ℝ) • L.flux 0 x)]
  have hHm : AEStronglyMeasurable (fun x => (2 : ℝ) • L.flux 0 x) volume :=
    ((L.measurable_flux.comp (measurable_const.prodMk measurable_id)).const_smul
      (2 : ℝ)).aestronglyMeasurable
  have hsm := hM R hR a u g (fun x => (2 : ℝ) • L.flux 0 x) (2 * K) (by linarith) hug.1
    (fun i => hug.2.1.eval i) hug.2.2 hHm hbd hdiv'
  have hr : 0 ≤ R⁻¹ * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) :=
    mul_nonneg (inv_nonneg.2 hR.le) (scalarRms_nonneg _ _)
  have hM0 : 0 ≤ C₁ * (R⁻¹ * scalarRms volume (ball 0 R)
      (fun x => u x - ⨍ y in ball 0 R, u y) + 2 * K) := by positivity
  have h := hN (2 + δ) (by linarith) R hR (fun x => g x) _ hM0 hsm
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_nonneg hN0 hC₁, mul_nonneg (mul_nonneg hN0 hC₁) hr]

end QSH
