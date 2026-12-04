import QuantitativeStochasticHomogenization.Ch03.Sec04.CoordinateNormBound

/-!
# Differentiability of a limit with uniformly Cauchy gradients

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.3, proof of Proposition 11.8: the derivative of
the limit `L̄ = lim L̄ₙ` is the limit of the derivatives `D L̄ₙ`, which converge locally uniformly.
The book uses this fact without comment; it is the classical theorem on the differentiability of a
pointwise limit of differentiable functions whose derivatives converge locally uniformly.

Here `f n` are differentiable functions on `ℝ^d` converging pointwise to `F`, whose gradients are
uniformly Cauchy on every closed ball, in the sense that `|∇fₘ - ∇fₙ| ≤ εₙ` for `n ≤ m` with
`εₙ → 0`. Then `F` is differentiable and `∇fₙ → ∇F` pointwise.
-/

open Filter Topology

namespace QSH

variable {d : ℕ}

/-- The linear form `v ↦ ∑ᵢ gᵢ vᵢ` on `ℝ^d`, as a continuous linear map. -/
private noncomputable def gradientForm (g : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

private theorem gradientForm_apply (g v : Vec d) : gradientForm g v = ∑ i, g i * v i := by
  simp [gradientForm]

private theorem gradientForm_sub (g h : Vec d) :
    gradientForm g - gradientForm h = gradientForm (g - h) := by
  ext v
  simp [gradientForm_apply, sub_mul, Finset.sum_sub_distrib]

private theorem norm_gradientForm_le (g : Vec d) : ‖gradientForm g‖ ≤ d * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [gradientForm_apply]
  calc ‖∑ i, g i * v i‖ ≤ ∑ i, ‖g i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖g‖ * ‖v‖ :=
      Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm g i) (norm_le_pi_norm v i) (norm_nonneg _)
          (norm_nonneg _)
    _ = d * ‖g‖ * ‖v‖ := by simp [mul_assoc]

private theorem fderiv_eq_gradientForm (f : Vec d → ℝ) (p : Vec d) :
    fderiv ℝ f p = gradientForm (gradient f p) := by
  ext v
  rw [gradientForm_apply]
  conv_lhs => rw [pi_eq_sum_univ v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun j : Fin d => if i = j then (1 : ℝ) else 0) = unitVector i := by
    ext j
    simp [unitVector, Pi.single_apply, eq_comm]
  simp [this, gradient, coordinateDerivative, mul_comm]

private theorem norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact coordinate_abs_le_euclideanNorm v i

/-- If the gradients of `f n` are uniformly Cauchy on balls, they converge pointwise. -/
private theorem exists_tendsto_gradient {f : ℕ → Vec d → ℝ}
    (hG : ∀ R : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n m : ℕ, n ≤ m → ∀ p : Vec d, ‖p‖ ≤ R →
        euclideanNorm (gradient (f m) p - gradient (f n) p) ≤ ε n) (p : Vec d) :
    ∃ g : Vec d, Tendsto (fun n => gradient (f n) p) atTop (𝓝 g) := by
  obtain ⟨ε, hε, h⟩ := hG ‖p‖
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun δ hδ => ?_)
  obtain ⟨N, hN⟩ := (hε.eventually (gt_mem_nhds hδ)).exists
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((norm_le_euclideanNorm _).trans (h N n hn p le_rfl)) hN

/-- **Differentiability of a limit with uniformly Cauchy gradients.** If the differentiable
functions `f n` converge pointwise to `F` and their gradients are uniformly Cauchy on every closed
ball, then `F` is differentiable and `∇ f n → ∇ F` pointwise. -/
theorem differentiable_and_tendsto_gradient_of_uniformCauchy {f : ℕ → Vec d → ℝ}
    {F : Vec d → ℝ} (hf : ∀ n, Differentiable ℝ (f n))
    (hF : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (F p)))
    (hG : ∀ R : ℝ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n m : ℕ, n ≤ m → ∀ p : Vec d, ‖p‖ ≤ R →
        euclideanNorm (gradient (f m) p - gradient (f n) p) ≤ ε n) :
    Differentiable ℝ F ∧
      ∀ p, Tendsto (fun n => gradient (f n) p) atTop (𝓝 (gradient F p)) := by
  choose G hG' using exists_tendsto_gradient hG
  have hderiv : ∀ p, HasFDerivAt F (gradientForm (G p)) p := by
    intro p
    obtain ⟨ε, hε, h⟩ := hG (‖p‖ + 1)
    have hbound : ∀ n, ∀ q ∈ Metric.ball (0 : Vec d) (‖p‖ + 1),
        ‖G q - gradient (f n) q‖ ≤ ε n := by
      intro n q hq
      have hq' : ‖q‖ ≤ ‖p‖ + 1 := (mem_ball_zero_iff.1 hq).le
      have hlim := ((hG' q).sub_const (gradient (f n) q)).norm
      refine le_of_tendsto hlim ((eventually_ge_atTop n).mono fun m hm => ?_)
      exact (norm_le_euclideanNorm _).trans (h n m hm q hq')
    refine hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball
      (f' := fun n q => fderiv ℝ (f n) q) (g' := fun q => gradientForm (G q)) ?_
      (fun n q _ => (hf n q).hasFDerivAt)
      (fun q _ => hF q) (mem_ball_zero_iff.2 (lt_add_one _))
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hd : (0 : ℝ) < d + 1 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds (div_pos hδ hd)))
    refine eventually_atTop.2 ⟨N, fun n hn q hq => ?_⟩
    rw [dist_comm, dist_eq_norm, fderiv_eq_gradientForm, gradientForm_sub]
    have hn' := hN n hn
    calc ‖gradientForm (gradient (f n) q - G q)‖ ≤ d * ‖gradient (f n) q - G q‖ :=
          norm_gradientForm_le _
      _ ≤ d * ε n := by
          gcongr
          rw [norm_sub_rev]
          exact hbound n q hq
      _ ≤ d * (δ / (d + 1)) := by gcongr
      _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ hd]
          nlinarith
  refine ⟨fun p => (hderiv p).differentiableAt, fun p => ?_⟩
  have hgrad : gradient F p = G p := by
    ext i
    simp [gradient, coordinateDerivative, (hderiv p).fderiv, gradientForm_apply, unitVector,
      Pi.single_apply]
  rw [hgrad]
  exact hG' p

end QSH
