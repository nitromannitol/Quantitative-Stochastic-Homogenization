import QuantitativeStochasticHomogenization.Front.Notation

/-!
# The Hölder term of the two-scale expansion

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Theorem 11.10, Step 5: the term `Σₙ θₙ |∇u - ∇u(ρ n)|²`, where `∇u` has a Hölder
representative at distance `> r` from the boundary, is bounded in `L¹(U)` by `|U|` times the
square of the Hölder bound at distance `√d ρ`.

* `hoelder_term_le`: the lattice points of the active cutoffs are at distance `> r` from `Uᶜ`,
  and the weighted Hölder term is at most `|U| (A (√d ρ / r)^β)²`.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_le_sqrt_mul_of_forall_abs_le {v : Vec d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l, |v l| ≤ M) : euclideanNorm v ≤ Real.sqrt d * M := by
  have hsq : euclideanSq v ≤ d * M ^ 2 := by
    unfold euclideanSq dot
    calc ∑ l, v l * v l ≤ ∑ _l : Fin d, M ^ 2 := Finset.sum_le_sum fun l _ => by
          have := h l
          nlinarith [abs_nonneg (v l), sq_abs (v l)]
      _ = d * M ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * M := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

private theorem euclideanSq_eq_euclideanNorm_sq (v : Vec d) :
    euclideanSq v = euclideanNorm v ^ 2 := by
  have h : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun l _ => mul_self_nonneg (v l)
  rw [euclideanNorm, Real.sq_sqrt h]

/-- **The Hölder term** (Step 5 of the proof of Theorem 11.10): if `G` is a representative of `g`
at distance `> r` from `∂U` with Hölder bound `A (|x - y| / r)^β`, and the cutoffs `θₙ` are
supported in the boxes of half-width `ρ ≤ r/2` around `ρ n` at distance `≥ 2r` from `Uᶜ`, then
the lattice points `ρ n` of the active cutoffs are at distance `> r` from `Uᶜ`, and
`∫_U Σₙ θₙ |g - G(ρ n)|² ≤ |U| (A (√d ρ / r)^β)²`. -/
theorem hoelder_term_le {U : Set (Vec d)} (hUt : volume U ≠ ⊤) {g G : Vec d → Vec d}
    {r A β ρ : ℝ} (hρ : 0 < ρ) (hρr : 2 * ρ ≤ r) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hae : ∀ᵐ x ∂volume, r < Metric.infDist x Uᶜ → G x = g x)
    (hH : ∀ x y, r < Metric.infDist x Uᶜ → r < Metric.infDist y Uᶜ →
      euclideanNorm (G x - G y) ≤ A * (euclideanNorm (x - y) / r) ^ β)
    (S : Finset (Fin d → ℤ)) (θ : (Fin d → ℤ) → Vec d → ℝ) (hθ0 : ∀ n x, 0 ≤ θ n x)
    (hθ1 : ∀ x, ∑ n ∈ S, θ n x ≤ 1)
    (hθs : ∀ n x, θ n x ≠ 0 →
      (∀ i, |x i - ρ * (n i : ℝ)| ≤ ρ) ∧ 2 * r ≤ Metric.infDist x Uᶜ) :
    (∀ n x, θ n x ≠ 0 → r < Metric.infDist (ρ • fun i => (n i : ℝ)) Uᶜ) ∧
      ∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - G (ρ • fun i => (n i : ℝ))) ≤
        volume.real U * (A * (Real.sqrt d * ρ / r) ^ β) ^ 2 := by
  have hr : 0 < r := by linarith
  have hnear : ∀ n x, θ n x ≠ 0 → ∀ i, |x i - (ρ • fun i => (n i : ℝ)) i| ≤ ρ := by
    intro n x hx i
    simpa using (hθs n x hx).1 i
  have hdist : ∀ n x, θ n x ≠ 0 →
      r < Metric.infDist (ρ • fun i => (n i : ℝ)) Uᶜ := by
    intro n x hx
    have hd : dist x (ρ • fun i => (n i : ℝ)) ≤ ρ :=
      (dist_pi_le_iff hρ.le).2 fun i => by simpa [Real.dist_eq] using hnear n x hx i
    have := Metric.infDist_le_infDist_add_dist (x := x) (y := ρ • fun i => (n i : ℝ))
      (s := Uᶜ)
    linarith [(hθs n x hx).2]
  refine ⟨hdist, ?_⟩
  set B : ℝ := A * (Real.sqrt d * ρ / r) ^ β
  have hB0 : 0 ≤ B := by positivity
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUt.lt_top⟩
  have hpt : ∀ x, (r < Metric.infDist x Uᶜ → G x = g x) →
      ∑ n ∈ S, θ n x * euclideanSq (g x - G (ρ • fun i => (n i : ℝ))) ≤ B ^ 2 := by
    intro x hx
    calc ∑ n ∈ S, θ n x * euclideanSq (g x - G (ρ • fun i => (n i : ℝ)))
        ≤ ∑ n ∈ S, θ n x * B ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h0 : θ n x = 0
          · simp [h0]
          refine mul_le_mul_of_nonneg_left ?_ (hθ0 n x)
          have hxr : r < Metric.infDist x Uᶜ := by linarith [(hθs n x h0).2]
          rw [← hx hxr, euclideanSq_eq_euclideanNorm_sq]
          have h1 := hH x _ hxr (hdist n x h0)
          have h2 : euclideanNorm (x - ρ • fun i => (n i : ℝ)) ≤ Real.sqrt d * ρ :=
            euclideanNorm_le_sqrt_mul_of_forall_abs_le hρ.le fun l => by
              simpa using hnear n x h0 l
          have h3 : A * (euclideanNorm (x - ρ • fun i => (n i : ℝ)) / r) ^ β ≤ B :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by
              exact div_nonneg (Real.sqrt_nonneg _) hr.le)
              (div_le_div_of_nonneg_right h2 hr.le) hβ) hA
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h3) 2
      _ = (∑ n ∈ S, θ n x) * B ^ 2 := by rw [Finset.sum_mul]
      _ ≤ 1 * B ^ 2 := mul_le_mul_of_nonneg_right (hθ1 x) (sq_nonneg B)
      _ = B ^ 2 := one_mul _
  calc ∫ x in U, ∑ n ∈ S, θ n x * euclideanSq (g x - G (ρ • fun i => (n i : ℝ)))
      ≤ ∫ _ in U, B ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
          (integrable_const _) (ae_restrict_of_ae (hae.mono fun x hx => hpt x hx))
        refine Finset.sum_nonneg fun n _ => mul_nonneg (hθ0 n x) ?_
        rw [euclideanSq_eq_euclideanNorm_sq]
        positivity
    _ = volume.real U * B ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]

end QSH
