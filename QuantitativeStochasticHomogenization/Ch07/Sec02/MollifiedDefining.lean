import QuantitativeStochasticHomogenization.Ch07.Sec02.DefiningFunction

/-!
# The mollified defining function and a level with a null level set

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15, the choice of the `C^{1,γ}` domain `Ũ` (AKM.txt 18109–18113). Filled gap
(AKM.txt 18109–18113), step 2.3 of the construction of `Ũ`: the defining function `ρ` of
`DefiningFunction.lean` is replaced, near the cut, by a smooth `ρ_ε` that is `C¹`-close to it,
and the push-in level `s` is chosen so that `{ρ_ε = -s}` is Lebesgue-null.

* `ρ = ∑_j ζ_j ρ_j - ζ₀` is defined on all of `ℝ^d`, is `C¹` and has compact support
  (`DefiningData.hasCompactSupport_rho`), so no extension by a cutoff is needed.
* `mollify n f = φ_n ⋆ f`, with `φ_n` a normalized `ContDiffBump` of outer radius `1/(n+1)`
  (in the sup norm of `Vec d`; only its smallness matters). It is `C^∞`
  (`contDiff_mollify`), and for `f ∈ C¹` with compact support,
  `D(φ_n ⋆ f) v = φ_n ⋆ (Df · v)` (`fderiv_mollify_apply`).
* Uniform convergence (`eventually_abs_mollify_sub_le`, by
  `ContDiffBump.dist_normed_convolution_le` and the uniform continuity of `f`), and the same for
  the gradient, component by component (`eventually_euclideanNorm_gradient_mollify_sub_le`).
* `exists_mollified`: for `τ > 0`, a `C^∞` function `g` with `|g - f| ≤ τ` and
  `|∇g - ∇f| ≤ τ` everywhere (Euclidean length).
* `exists_mem_Ioo_null_level`: for a measurable `g` and `a < b`, some `s ∈ (a, b)` has
  `|{g = -s}| = 0`. Only countably many levels have positive measure
  (`Measure.countable_meas_level_set_pos`), and `(a, b)` is not null.
* `exists_mollified_rho`: the three facts for the defining function.
-/

open Set Filter MeasureTheory
open scoped NNReal Topology Convolution

noncomputable section

namespace QSH

namespace DefiningFunction.DefiningData

variable {d : ℕ} {U : Set (Vec d)} {γ : ℝ≥0}

/-- `ρ` has compact support: it vanishes off the supports of the `ζ`. -/
theorem hasCompactSupport_rho (D : DefiningData U γ) : HasCompactSupport D.rho := by
  refine HasCompactSupport.intro ((isCompact_iUnion fun j => (D.compact j).isCompact).union
    D.compact₀.isCompact) fun x hx => ?_
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
  have h0 : D.ζ₀ x = 0 := by
    by_contra h
    exact hx.2 (subset_tsupport _ h)
  have hj : ∀ j, D.ζ j x = 0 := fun j => by
    by_contra h
    exact hx.1 j (subset_tsupport _ h)
  simp [rho, h0, hj]

end DefiningFunction.DefiningData

namespace MollifiedDefining

open DefiningFunction

variable {d : ℕ}

/-- The bump function `φ_n`, with radii `1/(2(n+1))` and `1/(n+1)`. -/
def bump (n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h]
    linarith

/-- The mollification `φ_n ⋆ f`. -/
def mollify (n : ℕ) (f : Vec d → ℝ) : Vec d → ℝ :=
  ((bump n : ContDiffBump (0 : Vec d)).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem contDiff_mollify (n : ℕ) {f : Vec d → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify n f) :=
  (bump n : ContDiffBump (0 : Vec d)).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (bump n : ContDiffBump (0 : Vec d)).contDiff_normed hf

/-- **Uniform convergence** of `φ_n ⋆ f` to a continuous `f` of compact support. -/
theorem eventually_abs_mollify_sub_le {f : Vec d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, ∀ x, |mollify n f x - f x| ≤ τ := by
  obtain ⟨δ, hδ, hfδ⟩ :=
    Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf) τ hτ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop N] with n hn x
  rw [← Real.dist_eq]
  refine ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy => ?_
  have h1 : dist y x < 1 / ((n : ℝ) + 1) := hy
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (hfδ (by linarith)).le

/-- The derivative of the mollification: `D(φ_n ⋆ f) x v = (φ_n ⋆ (Df · v)) x`. -/
theorem fderiv_mollify_apply (n : ℕ) {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x v : Vec d) :
    fderiv ℝ (mollify n f) x v = mollify n (fun y => fderiv ℝ f y v) x := by
  have hloc : LocallyIntegrable ((bump n : ContDiffBump (0 : Vec d)).normed volume) volume :=
    (bump n : ContDiffBump (0 : Vec d)).continuous_normed.locallyIntegrable
  unfold mollify
  rw [(hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc hf x).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hloc (hfc.fderiv ℝ)
    (hf.continuous_fderiv one_ne_zero) x v

/-- A vector with coordinates at most `c` in absolute value has Euclidean length at most
`(d + 1) c`. -/
theorem euclideanNorm_le_of_abs_le {v : Vec d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k, |v k| ≤ c) :
    euclideanNorm v ≤ (d + 1) * c := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : euclideanSq v ≤ ((d + 1) * c) ^ 2 := by
    calc euclideanSq v = ∑ k, v k * v k := rfl
      _ ≤ ∑ _k : Fin d, c ^ 2 := Finset.sum_le_sum fun k _ => by
          have := mul_self_le_mul_self (abs_nonneg (v k)) (h k)
          rw [abs_mul_abs_self] at this
          rw [sq]
          exact this
      _ = d * c ^ 2 := by simp
      _ ≤ ((d + 1) * c) ^ 2 := by
          nlinarith [sq_nonneg c, mul_nonneg (mul_nonneg hd hd) (sq_nonneg c)]
  calc euclideanNorm v = Real.sqrt (euclideanSq v) := rfl
    _ ≤ Real.sqrt (((d + 1) * c) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (d + 1) * c := Real.sqrt_sq (by positivity)

/-- **Uniform convergence of the gradient**, for `f ∈ C¹` of compact support. -/
theorem eventually_euclideanNorm_gradient_mollify_sub_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, ∀ x, euclideanNorm (gradient (mollify n f) x - gradient f x) ≤ τ := by
  have hτ' : 0 < τ / (d + 1) := by positivity
  have hk : ∀ k : Fin d, ∀ᶠ n in atTop, ∀ x,
      |mollify n (fun y => fderiv ℝ f y (unitVector k)) x - fderiv ℝ f x (unitVector k)| ≤
        τ / (d + 1) := fun k =>
    eventually_abs_mollify_sub_le
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hfc.fderiv ℝ).mono fun y hy h0 => hy (by simp [h0])) hτ'
  filter_upwards [eventually_all.2 hk] with n hn x
  have hcomp : ∀ k, |(gradient (mollify n f) x - gradient f x) k| ≤ τ / (d + 1) := fun k => by
    have := hn k x
    rw [← fderiv_mollify_apply n hf hfc x (unitVector k)] at this
    exact this
  have := euclideanNorm_le_of_abs_le hτ'.le hcomp
  have hd : (0 : ℝ) < d + 1 := by positivity
  rwa [mul_div_cancel₀ τ hd.ne'] at this

/-- **A `C^∞` function `C¹`-close to `f`.** -/
theorem exists_mollified {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ g : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, |g x - f x| ≤ τ) ∧
      ∀ x, euclideanNorm (gradient g x - gradient f x) ≤ τ := by
  obtain ⟨n, h1, h2⟩ := ((eventually_abs_mollify_sub_le hf.continuous hfc hτ).and
    (eventually_euclideanNorm_gradient_mollify_sub_le hf hfc hτ)).exists
  exact ⟨mollify n f, contDiff_mollify n hf.continuous.locallyIntegrable, h1, h2⟩

/-- **A level with a null level set.** For a measurable `g` and `a < b`, some `s ∈ (a, b)` has
`|{g = -s}| = 0`: only countably many levels have positive measure. -/
theorem exists_mem_Ioo_null_level {g : Vec d → ℝ} (hg : Measurable g) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, volume {x | g x = -s} = 0 := by
  have hC := Measure.countable_meas_level_set_pos (μ := (volume : Measure (Vec d))) hg
  have hC' : {s : ℝ | 0 < volume {x | g x = -s}}.Countable :=
    hC.preimage neg_injective
  by_contra hall
  push Not at hall
  have hsub : Ioo a b ⊆ {s : ℝ | 0 < volume {x | g x = -s}} := fun s hs =>
    pos_iff_ne_zero.2 (hall s hs)
  have h0 := measure_mono_null hsub (hC'.measure_zero volume)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

variable {U : Set (Vec d)} {γ : ℝ≥0}

/-- **The mollified defining function** (step 2.3): for `τ > 0` a `C^∞` function `ρ_ε` with
`|ρ_ε - ρ| ≤ τ` and `|∇ρ_ε - ∇ρ| ≤ τ` everywhere, and in every interval `(a, b)` a level `s` with
`|{ρ_ε = -s}| = 0`. -/
theorem exists_mollified_rho (D : DefiningData U γ) (hγ : γ ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρε : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρε ∧ (∀ x, |ρε x - D.rho x| ≤ τ) ∧
      (∀ x, euclideanNorm (gradient ρε x - gradient D.rho x) ≤ τ) ∧
      ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, volume {x | ρε x = -s} = 0 := by
  obtain ⟨ρε, hsm, h1, h2⟩ := exists_mollified (D.contDiff_rho hγ) D.hasCompactSupport_rho hτ
  exact ⟨ρε, hsm, h1, h2, fun a b hab =>
    exists_mem_Ioo_null_level (hsm.continuous.measurable) hab⟩

end MollifiedDefining

end QSH
