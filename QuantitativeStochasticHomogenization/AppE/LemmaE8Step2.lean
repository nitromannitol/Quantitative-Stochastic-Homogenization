import QuantitativeStochasticHomogenization.AppE.LemmaE8Region

/-!
# Appendix E: Lemma E.8, Step 2 — the bound (E.30)

Armstrong–Kuusi–Mourrat, proof of Lemma E.8, Step 2 (AKM.txt 30677-30690): "By (E.35) and the
pointwise convergence, we obtain (E.36) ... Replacing α with α' := ½(α + Λ⁻¹) above, we can find a
small enough ε(α, Λ) > 0 such that ‖u‖_{L²((t−εt,t)×B_{(εt)^{1/2}})} ⩽ C t^{-d/2} exp(−α|x−y|²/4t).
Now, the L^∞–L² estimate provided by Proposition E.3 implies (E.30)."

FILLED GAP (route): the ball case of Proposition E.3 available here is a boundary-value estimate
(it needs `u - ψ ∈ H¹₀` on the ball), which the interior limit `u` does not provide; the same two
ingredients — Proposition E.3 on `Q_r` and (E.35) with `α'` on `Q_{2r}`, `r = (ηt)^{1/2}`, with the
printed convexity `|z|² ⩾ (1 − η')|x|² − |x − z|²/η'·(1 − η')` — are applied to `u_δ`, uniformly in
`δ² ⩽ ηt`, and (E.30) for `u` follows in the pointwise limit (`uDelta_E30`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **Convexity** (AKM.txt 30710-30713): if `X ⩽ p + q` (all `⩾ 0`) and `0 < a < 1`, then
`a X² ⩽ p² + a/(1 − a) q²`. -/
theorem sq_le_convex {p q X a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hX : 0 ≤ X) (h : X ≤ p + q) :
    a * X ^ 2 ≤ p ^ 2 + a / (1 - a) * q ^ 2 := by
  have hb : 0 < 1 - a := by linarith
  have h1 : X ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hX h 2
  have h2 : p ^ 2 + a / (1 - a) * q ^ 2 - a * (p + q) ^ 2 = ((1 - a) * p - a * q) ^ 2 / (1 - a) := by
    field_simp
    ring
  have h3 : 0 ≤ ((1 - a) * p - a * q) ^ 2 / (1 - a) := by positivity
  nlinarith

/-- `|B_r(x)| = rᵈ |B_1|`. -/
theorem volume_ball_eq_pow (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall x hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

/-- **The exponent of the weight on `Q_{2r}(t', x)`**: for `|x − y| < 2r`, `r² = ηt`,
`t/2 ⩽ σ ⩽ (1 + 3η/2)t`, `α'(1 − η') ⩾ (1 + 3η/2)α`, we have
`α'|y|²/(2σ) ⩾ α|x|²/(2t) − 4α'η/η'`. -/
theorem exponent_ge {α α' η η' t σ : ℝ} (hα : 0 < α) (hα' : 0 < α') (hη : 0 < η)
    (hη'0 : 0 < η') (hη'1 : η' < 1) (hcomp : (1 + 3 * η / 2) * α ≤ α' * (1 - η'))
    (ht : 0 < t) (hσ1 : t / 2 ≤ σ) (hσ2 : σ ≤ (1 + 3 * η / 2) * t) {x y : Vec d}
    (hxy : euclideanSq (x - y) ≤ 4 * (η * t)) :
    α * euclideanSq x / (2 * t) - 4 * α' * η / η' ≤ α' * euclideanSq y / (2 * σ) := by
  have hσ : 0 < σ := by linarith
  -- convexity with `a = 1 - η'`
  have hX : euclideanNorm x ≤ euclideanNorm y + euclideanNorm (x - y) := by
    have h := euclideanNorm_add_le y (x - y)
    rwa [add_sub_cancel] at h
  have hc := sq_le_convex (a := 1 - η') (X := euclideanNorm x) (by linarith) (by linarith)
    (Real.sqrt_nonneg _) hX
  have hsq : ∀ v : Vec d, euclideanNorm v ^ 2 = euclideanSq v :=
    fun v => Real.sq_sqrt (euclideanSq_nonneg' v)
  rw [hsq, hsq, hsq, show 1 - (1 - η') = η' by ring] at hc
  -- `|y|² ⩾ (1 − η')|x|² − (1 − η')/η' |x − y|² ⩾ (1 − η')|x|² − 4ηt/η'`
  have hy : (1 - η') * euclideanSq x - 4 * (η * t) / η' ≤ euclideanSq y := by
    have h1 : (1 - η') / η' * euclideanSq (x - y) ≤ 4 * (η * t) / η' := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη'0]
      have := euclideanSq_nonneg' (x - y)
      nlinarith
    linarith
  have hx0 := euclideanSq_nonneg' x
  -- the two terms
  have hA : α * euclideanSq x / (2 * t) ≤ α' * ((1 - η') * euclideanSq x) / (2 * σ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : α * (2 * σ) ≤ α' * (1 - η') * (2 * t) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hx0]
  have hB : α' * (4 * (η * t) / η') / (2 * σ) ≤ 4 * α' * η / η' := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * (η * t) / η' ≤ 4 * η / η' * (2 * σ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη'0]
      nlinarith
    calc α' * (4 * (η * t) / η') ≤ α' * (4 * η / η' * (2 * σ)) :=
          mul_le_mul_of_nonneg_left h1 hα'.le
      _ = 4 * α' * η / η' * (2 * σ) := by ring
  have hC : α' * ((1 - η') * euclideanSq x) / (2 * σ) - α' * (4 * (η * t) / η') / (2 * σ) ≤
      α' * euclideanSq y / (2 * σ) := by
    rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  linarith

end E8

end QSH
