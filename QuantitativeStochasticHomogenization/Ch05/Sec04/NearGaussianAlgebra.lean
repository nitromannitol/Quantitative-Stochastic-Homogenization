import QuantitativeStochasticHomogenization.Ch05.Sec04.NearGaussian

/-!
# Section 5.4: the algebra of the notation `X = N(σ², λ₁, c)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.4. Elementary rules for the notation `X = N(σ², λ₁, c)` of (5.79) (`IsNearGaussian`),
used in the proof of Proposition 5.25 and in the proof of Theorem 5.26:

* monotonicity in `λ₁` and `c` (`IsNearGaussian.mono`);
* scaling: `X = N(σ², λ₁, c)` implies `aX = N(a²σ², λ₁/|a|, a²c)`
  (`IsNearGaussian.const_mul`), as in the display after (5.125);
* changing the variance: `X = N(σ² + x, λ₁, c)` implies `X = N(σ², λ₁, c + |x|/2)`
  (`IsNearGaussian.of_add_variance`);
* two variances of the same variable are close: if `X = N(σ², λ₁, c)` and `X = N(σ'², λ₁, c')`
  with `λ₁ > 0`, then `|σ² - σ'²| ≤ 2(c + c')` (`IsNearGaussian.abs_sub_variance_le`); this is
  why the variances `σ²(λ₂, c)` of (5.106) form a Cauchy family as `c → 0`;
* Lemma 5.28 with unequal variances, the "immediate generalization of Lemma 5.28" of the proof of
  Theorem 5.26: if `X_i = N(σ_i², λ₁, c_i)` are independent, then
  `∑ X_i = N(∑ σ_i², λ₁, ∑ c_i)` (`lemma_5_28_sum`).
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- **Monotonicity of `N(σ², λ₁, c)`**: `X = N(σ², λ₁, c)` implies `X = N(σ², λ₁', c')` for
`λ₁' ≤ λ₁` and `c ≤ c'`. -/
theorem IsNearGaussian.mono {v l c l' c' : ℝ} (h : IsNearGaussian P X v l c) (hl : l' ≤ l)
    (hc : c ≤ c') : IsNearGaussian P X v l' c' := by
  intro t ht
  obtain ⟨hi, hb⟩ := h t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg t))⟩

/-- **Scaling**: if `X = N(σ², λ₁, c)`, then `aX = N(a²σ², λ₁/|a|, a²c)` (for `a = 0` the
statement is empty, since `λ₁/|0| = 0`). -/
theorem IsNearGaussian.const_mul {v l c : ℝ} (h : IsNearGaussian P X v l c) (a : ℝ) :
    IsNearGaussian P (fun ω => a * X ω) (a ^ 2 * v) (l / |a|) (a ^ 2 * c) := by
  intro t ht
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [abs_zero, div_zero, neg_zero] at ht
    exact absurd (ht.1.trans ht.2) (lt_irrefl 0)
  have ha0 : 0 < |a| := abs_pos.2 ha
  have hu : t * a ∈ Set.Ioo (-l) l := by
    refine abs_lt.1 ?_
    rw [abs_mul, ← lt_div_iff₀ ha0]
    exact abs_lt.2 ht
  obtain ⟨hi, hb⟩ := h (t * a) hu
  have he : (fun ω => Real.exp (t * (a * X ω))) = fun ω => Real.exp (t * a * X ω) := by
    funext ω
    rw [mul_assoc]
  refine ⟨by rw [he]; exact hi, ?_⟩
  rw [he]
  calc |Real.log (∫ ω, Real.exp (t * a * X ω) ∂P) - a ^ 2 * v * t ^ 2 / 2|
      = |Real.log (∫ ω, Real.exp (t * a * X ω) ∂P) - v * (t * a) ^ 2 / 2| := by ring_nf
    _ ≤ c * (t * a) ^ 2 := hb
    _ = a ^ 2 * c * t ^ 2 := by ring

/-- **Changing the variance**: `X = N(σ² + x, λ₁, c)` implies `X = N(σ², λ₁, c + |x|/2)`. -/
theorem IsNearGaussian.of_add_variance {v x l c : ℝ} (h : IsNearGaussian P X (v + x) l c) :
    IsNearGaussian P X v l (c + |x| / 2) := by
  intro t ht
  obtain ⟨hi, hb⟩ := h t ht
  refine ⟨hi, ?_⟩
  have hx : |x * t ^ 2 / 2| = |x| / 2 * t ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_two]
    ring
  calc |Real.log (∫ ω, Real.exp (t * X ω) ∂P) - v * t ^ 2 / 2|
      = |(Real.log (∫ ω, Real.exp (t * X ω) ∂P) - (v + x) * t ^ 2 / 2) + x * t ^ 2 / 2| := by
        ring_nf
    _ ≤ |Real.log (∫ ω, Real.exp (t * X ω) ∂P) - (v + x) * t ^ 2 / 2| + |x * t ^ 2 / 2| :=
        abs_add_le _ _
    _ ≤ c * t ^ 2 + |x| / 2 * t ^ 2 := by rw [hx]; linarith
    _ = (c + |x| / 2) * t ^ 2 := by ring

/-- **Two variances of the same variable are close**: if `X = N(σ², λ₁, c)` and
`X = N(σ'², λ₁, c')` with `λ₁ > 0`, then `|σ² - σ'²| ≤ 2(c + c')`. -/
theorem IsNearGaussian.abs_sub_variance_le {v v' l c c' : ℝ} (h : IsNearGaussian P X v l c)
    (h' : IsNearGaussian P X v' l c') (hl : 0 < l) : |v - v'| ≤ 2 * (c + c') := by
  have ht : l / 2 ∈ Set.Ioo (-l) l := ⟨by linarith, by linarith⟩
  obtain ⟨-, hb⟩ := h (l / 2) ht
  obtain ⟨-, hb'⟩ := h' (l / 2) ht
  obtain ⟨T, hT⟩ : ∃ T, T = (l / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (∫ ω, Real.exp (l / 2 * X ω) ∂P) := ⟨_, rfl⟩
  rw [← hT, ← hL] at hb hb'
  have hpos : 0 < T := by rw [hT]; positivity
  have key : |v - v'| * (T / 2) ≤ (c + c') * T := by
    calc |v - v'| * (T / 2) = |(L - v' * T / 2) - (L - v * T / 2)| := by
          rw [show (L - v' * T / 2) - (L - v * T / 2) = (v - v') * (T / 2) by ring, abs_mul,
            abs_of_pos (half_pos hpos)]
      _ ≤ |L - v' * T / 2| + |L - v * T / 2| := abs_sub _ _
      _ ≤ c' * T + c * T := add_le_add hb' hb
      _ = (c + c') * T := by ring
  have key2 : |v - v'| * T ≤ 2 * (c + c') * T := by linarith
  exact le_of_mul_le_mul_right key2 hpos

/-- **Lemma 5.28 with unequal variances**: if `X_i`, `i ∈ s`, are independent and
`X_i = N(σ_i², λ₁, c_i)`, then `∑_{i ∈ s} X_i = N(∑ σ_i², λ₁, ∑ c_i)`. -/
theorem lemma_5_28_sum {ι : Type*} {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    (hY : ∀ i, Measurable (Y i)) (s : Finset ι) {v c : ι → ℝ} {l : ℝ}
    (h : ∀ i ∈ s, IsNearGaussian P (Y i) (v i) l (c i)) :
    IsNearGaussian P (fun ω => ∑ i ∈ s, Y i ω) (∑ i ∈ s, v i) l (∑ i ∈ s, c i) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  intro t ht
  have hint : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * Y i ω)) P := fun i hi =>
    (h i hi t ht).1
  have heq : (fun ω => Real.exp (t * ∑ i ∈ s, Y i ω)) =
      fun ω => Real.exp (t * (∑ i ∈ s, Y i) ω) := by
    funext ω
    rw [Finset.sum_apply]
  refine ⟨by rw [heq]; exact hind.integrable_exp_mul_sum hY hint, ?_⟩
  have hlog : Real.log (∫ ω, Real.exp (t * ∑ i ∈ s, Y i ω) ∂P) =
      ∑ i ∈ s, Real.log (∫ ω, Real.exp (t * Y i ω) ∂P) := by
    rw [heq]
    exact hind.cgf_sum hY hint
  rw [hlog]
  calc |∑ i ∈ s, Real.log (∫ ω, Real.exp (t * Y i ω) ∂P) - (∑ i ∈ s, v i) * t ^ 2 / 2|
      = |∑ i ∈ s, (Real.log (∫ ω, Real.exp (t * Y i ω) ∂P) - v i * t ^ 2 / 2)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
    _ ≤ ∑ i ∈ s, |Real.log (∫ ω, Real.exp (t * Y i ω) ∂P) - v i * t ^ 2 / 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, c i * t ^ 2 := Finset.sum_le_sum fun i hi => (h i hi t ht).2
    _ = (∑ i ∈ s, c i) * t ^ 2 := by rw [Finset.sum_mul]

end QSH
