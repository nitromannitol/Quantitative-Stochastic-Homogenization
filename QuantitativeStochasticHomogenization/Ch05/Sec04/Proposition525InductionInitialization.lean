import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Induction

/-!
# Proposition 5.25: the initialization of the induction, Step 2

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Step 2, (5.109)-(5.111), for an abstract family of centered blocks
`Y r z` as in `Proposition525Induction`.

Step 1 gives, for every large `r₀`, a variance `σ²(r₀) ≤ C₀` with every block of scale `r₀` equal
to `N(σ²(r₀), λ₁, Cλ₁ + Cr₀^{-ε})` (5.108). For `r₁ = r₀^γ` (`γ > 1`, (5.110)), every block of a
scale `R ∈ [r₁/2, r₁]` decomposes into independent trimmed blocks of scale about `r₀`
((5.112)-(5.114)); one renormalization step (`isNearGaussian_of_blockDecomposition_le`: Lemmas
5.28 and 5.30) then gives `A(r₁, σ²(r₀), λ₁, Cλ₁ + Cr₁^{-ε})`, which is (5.109), with the same
variance `σ²(r₀)` for all the scales of the window.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `r^{-a} ≤ r^{-b}` for `r ≥ 1` and `b ≤ a`. -/
private lemma rpow_neg_le_rpow_neg {r a b : ℝ} (hr : 1 ≤ r) (hab : b ≤ a) :
    r ^ (-a) ≤ r ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- **Step 2 of the proof of Proposition 5.25, (5.109)**: assume Step 1 (5.108), i.e. for every
large `r₀` there is `σ` with `σ² ≤ C₀` and every block of scale `r₀` equal to
`N(σ², λ₁, Cλ₁ + Cr₀^{-ε})` for small `λ₁`, and the decomposition (5.112)-(5.114) of every block of
a scale `R ∈ [r₀^γ/2, r₀^γ]` into `m ≥ 1` blocks of scale `r₀` with errors `C r₀^{-ε}`. Then for
every large `r₁` there is `σ` with `σ² ≤ C₀` and `A(r₁, σ², λ₁, Cλ₁ + Cr₁^{-ε})` for small `λ₁`. -/
theorem nearGaussianWindow_initialization {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Type v} {Y : ℝ → Z → Ω → ℝ}
    (hY : ∀ r z, Measurable (Y r z))
    (hstep1 : ∃ C ε C₀ l₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < l₀ ∧ ∀ᶠ r in atTop, ∃ σ : ℝ, σ ^ 2 ≤ C₀ ∧
      ∀ l, 0 < l → l ≤ l₀ → ∀ z, IsNearGaussian P (Y r z) (σ ^ 2) l (C * l + C * r ^ (-ε)))
    (hdec : ∃ C ε γ : ℝ, 0 < C ∧ 0 < ε ∧ 1 < γ ∧ ∀ᶠ r₀ in atTop,
      ∀ R ∈ Set.Icc (r₀ ^ γ / 2) (r₀ ^ γ), ∀ z, ∃ m : ℕ, 1 ≤ m ∧
        BlockDecomposition P Y m s (C * r₀ ^ (-ε)) R r₀ z) :
    ∃ C ε C₀ l₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < l₀ ∧ ∀ᶠ r₁ in atTop, ∃ σ : ℝ, σ ^ 2 ≤ C₀ ∧
      ∀ l, 0 < l → l ≤ l₀ → NearGaussianWindow P Y r₁ (σ ^ 2) l (C * l + C * r₁ ^ (-ε)) := by
  obtain ⟨C1, ε1, C₀, l₀, hC1, hε1, hl₀, h1⟩ := hstep1
  obtain ⟨C2, ε2, γ, hC2, hε2, hγ, h2⟩ := hdec
  obtain ⟨K, hK, hK'⟩ := isNearGaussian_of_blockDecomposition_le.{u, v} (Ω := Ω) hs1 hs2 l₀
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max C₀ 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact le_max_right _ _
  have hC₀D : C₀ ≤ D := by rw [hD]; exact le_max_left _ _
  have hγ0 : 0 < γ := by linarith
  -- the exponents and constants of the conclusion
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (ε1 / γ) (ε2 / 2 / γ) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) (by positivity)
  have hεa : ε ≤ ε1 / γ := by rw [hε]; exact min_le_left _ _
  have hεb : ε ≤ ε2 / 2 / γ := by rw [hε]; exact min_le_right _ _
  refine ⟨2 * C1 + K * (5 + 2 * D) * Real.sqrt C2, ε, C₀, min (l₀ / 2) (1 / (4 * C1)),
    by positivity, hε0, lt_min (by positivity) (by positivity), ?_⟩
  -- `r₀ = r₁^{1/γ}`
  have hr₀lim : Tendsto (fun r₁ : ℝ => r₁ ^ γ⁻¹) atTop atTop := tendsto_rpow_atTop (by positivity)
  have hθlim : Tendsto (fun r₀ : ℝ => Real.sqrt (C2 * r₀ ^ (-ε2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r₀ : ℝ => C2 * r₀ ^ (-ε2)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hε2).const_mul C2
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    exact h3
  have hclim : Tendsto (fun r₀ : ℝ => C1 * r₀ ^ (-ε1)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hε1).const_mul C1
  have hev : ∀ᶠ r₀ in atTop, 1 ≤ r₀ ∧ (∃ σ : ℝ, σ ^ 2 ≤ C₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ z,
      IsNearGaussian P (Y r₀ z) (σ ^ 2) l (C1 * l + C1 * r₀ ^ (-ε1))) ∧
      (∀ R ∈ Set.Icc (r₀ ^ γ / 2) (r₀ ^ γ), ∀ z, ∃ m : ℕ, 1 ≤ m ∧
        BlockDecomposition P Y m s (C2 * r₀ ^ (-ε2)) R r₀ z) ∧
      Real.sqrt (C2 * r₀ ^ (-ε2)) ≤ min (1 / 8) (1 / (K * (2 + D))) ∧
      C1 * r₀ ^ (-ε1) ≤ 1 / 2 :=
    (eventually_ge_atTop 1).and (h1.and (h2.and ((hθlim.eventually (Iic_mem_nhds
      (lt_min (by norm_num) (by positivity)))).and
        (hclim.eventually (Iic_mem_nhds (by norm_num))))))
  filter_upwards [eventually_ge_atTop 1, hr₀lim.eventually hev] with r₁ hr₁ hr₀
  obtain ⟨hr₀1, ⟨σ, hσC, hσ⟩, hdecr, hθ, hcr⟩ := hr₀
  refine ⟨σ, hσC, fun l hl hll R hR z => ?_⟩
  have hr₁eq : (r₁ ^ γ⁻¹) ^ γ = r₁ := Real.rpow_inv_rpow (by linarith) hγ0.ne'
  obtain ⟨m, hm, hdecR⟩ := hdecr R (by rw [hr₁eq]; exact hR) z
  have hl2 : l ≤ l₀ / 2 := hll.trans (min_le_left _ _)
  have hlC : C1 * (2 * l) ≤ 1 / 2 := by
    have h4 : l ≤ 1 / (4 * C1) := hll.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  set r₀ := r₁ ^ γ⁻¹ with hr₀
  have hθpos : 0 < C2 * r₀ ^ (-ε2) := by positivity
  have hθ8 : Real.sqrt (C2 * r₀ ^ (-ε2)) ≤ 1 / 8 := hθ.trans (min_le_left _ _)
  have hθK : K * Real.sqrt (C2 * r₀ ^ (-ε2)) * (2 + D) ≤ 1 := by
    have h5 := hθ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h5
    linarith
  have hres := hK' P Y m σ (2 * l) (C1 * (2 * l) + C1 * r₀ ^ (-ε1)) (C2 * r₀ ^ (-ε2)) R r₀ D z
    hY hm (by positivity) (by linarith) (by positivity) (by linarith) (hσC.trans hC₀D) hθpos
    hθ8 hθK hdecR (hσ (2 * l) (by positivity) (by linarith))
  refine hres.mono ?_ ?_
  · -- `λ`: `(7/8) min(λ₀, √m (7/8) 2λ) ≥ λ`
    have hm1 : 1 ≤ Real.sqrt m := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have h6 : 7 / 4 * l ≤ Real.sqrt m * (7 / 8) * (2 * l) := by
      have := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ 7 / 4 * l)
      linarith
    have h7 : 8 / 7 * l ≤ min l₀ (Real.sqrt m * (7 / 8) * (2 * l)) :=
      le_min (by linarith) (by linarith)
    linarith
  · -- `c`
    have hr₁0 : 0 ≤ r₁ := by linarith
    have hr₀γ : r₀ ^ (-ε1) ≤ r₁ ^ (-ε) := by
      rw [hr₀, ← Real.rpow_mul hr₁0, show γ⁻¹ * -ε1 = -(ε1 / γ) by ring]
      exact rpow_neg_le_rpow_neg hr₁ hεa
    have hsq : Real.sqrt (C2 * r₀ ^ (-ε2)) = Real.sqrt C2 * r₁ ^ (-(ε2 / 2 / γ)) := by
      rw [Real.sqrt_mul hC2.le, hr₀, ← Real.rpow_mul hr₁0, Real.sqrt_eq_rpow (r₁ ^ _),
        ← Real.rpow_mul hr₁0]
      congr 2
      ring
    have hr₁b : r₁ ^ (-(ε2 / 2 / γ)) ≤ r₁ ^ (-ε) := rpow_neg_le_rpow_neg hr₁ hεb
    rw [hsq]
    have hK5 : 0 ≤ K * (5 + 2 * D) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hr₀γ hC1.le
    have e2 := mul_le_mul_of_nonneg_left hr₁b (mul_nonneg hK5 (Real.sqrt_nonneg C2))
    have e3 : 0 ≤ C1 * r₁ ^ (-ε) := by positivity
    have e4 : 0 ≤ K * (5 + 2 * D) * Real.sqrt C2 * l := by positivity
    have e5 : 0 ≤ K * (5 + 2 * D) * Real.sqrt C2 * r₁ ^ (-ε) := by positivity
    linarith [e1, e2, e3, e4, e5]

end QSH
