import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound

/-!
# Appendix A: sums of `O_s` bounds for `s ≤ 1`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix A, (A.1)–(A.2). For `s ≥ 1` the triangle inequality `X + Y ≤ O_s(θ₁ + θ₂)` holds
(`AEOsBound.add`); for `s ∈ (0, 1)` it does not. In its place, for `s ∈ (0, 1]`,

  `X ≤ O_s(θ₁)`, `Y ≤ O_s(θ₂)` ⟹ `X + Y ≤ O_s((θ₁^s + θ₂^s)^{1/s})`,

by `(u + v)^s ≤ u^s + v^s` and the convexity of `exp`, with weights `θᵢ^s / (θ₁^s + θ₂^s)`.
This is the sum rule of the closing step of the induction (9.73) for `σ < 1` (erratum candidate
E-9.73-sum, pending). A helper of the library: no printed statement.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The `s`-triangle inequality for `s ∈ (0, 1]`**: `X ≤ O_s(θ₁)` and `Y ≤ O_s(θ₂)` give
`X + Y ≤ O_s((θ₁^s + θ₂^s)^{1/s})`. -/
theorem AEOsBound.add_rpow {X Y : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hX : AEOsBound P X s θ₁)
    (hY : AEOsBound P Y s θ₂) (hs1 : s ≤ 1) :
    AEOsBound P (fun ω => X ω + Y ω) s ((θ₁ ^ s + θ₂ ^ s) ^ s⁻¹) := by
  obtain ⟨hXm, hs0, hθ₁, hXi⟩ := hX
  obtain ⟨hYm, -, hθ₂, hYi⟩ := hY
  have h₁ : 0 < θ₁ ^ s := Real.rpow_pos_of_pos hθ₁ s
  have h₂ : 0 < θ₂ ^ s := Real.rpow_pos_of_pos hθ₂ s
  set S : ℝ := θ₁ ^ s + θ₂ ^ s with hSdef
  have hS : 0 < S := add_pos h₁ h₂
  set θ : ℝ := S ^ s⁻¹ with hθdef
  have hθ : 0 < θ := Real.rpow_pos_of_pos hS _
  have hθs : θ ^ s = S := Real.rpow_inv_rpow hS.le hs0.ne'
  set l₁ : ℝ := θ₁ ^ s / S
  set l₂ : ℝ := θ₂ ^ s / S
  have hl₁ : 0 ≤ l₁ := (div_pos h₁ hS).le
  have hl₂ : 0 ≤ l₂ := (div_pos h₂ hS).le
  have hl : l₁ + l₂ = 1 := by
    simp only [l₁, l₂, ← add_div]
    exact div_self hS.ne'
  -- the pointwise inequality
  have hpt : ∀ ω, Real.exp ((θ⁻¹ * max (X ω + Y ω) 0) ^ s) ≤
      l₁ * Real.exp ((θ₁⁻¹ * max (X ω) 0) ^ s) + l₂ * Real.exp ((θ₂⁻¹ * max (Y ω) 0) ^ s) := by
    intro ω
    set u : ℝ := θ₁⁻¹ * max (X ω) 0
    set v : ℝ := θ₂⁻¹ * max (Y ω) 0
    have hu : 0 ≤ u := mul_nonneg (inv_pos.2 hθ₁).le (le_max_right _ _)
    have hv : 0 ≤ v := mul_nonneg (inv_pos.2 hθ₂).le (le_max_right _ _)
    have hmax : max (X ω + Y ω) 0 ≤ θ₁ * u + θ₂ * v := by
      simp only [u, v, ← mul_assoc, mul_inv_cancel₀ hθ₁.ne', mul_inv_cancel₀ hθ₂.ne', one_mul]
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hA : 0 ≤ θ⁻¹ * (θ₁ * u) := by positivity
    have hB : 0 ≤ θ⁻¹ * (θ₂ * v) := by positivity
    have hpow : (θ⁻¹ * max (X ω + Y ω) 0) ^ s ≤ l₁ * u ^ s + l₂ * v ^ s := by
      calc (θ⁻¹ * max (X ω + Y ω) 0) ^ s
          ≤ (θ⁻¹ * (θ₁ * u) + θ⁻¹ * (θ₂ * v)) ^ s := by
            rw [← mul_add]
            exact Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hmax (inv_pos.2 hθ).le) hs0.le
        _ ≤ (θ⁻¹ * (θ₁ * u)) ^ s + (θ⁻¹ * (θ₂ * v)) ^ s :=
            Real.rpow_add_le_add_rpow hA hB hs0.le hs1
        _ = l₁ * u ^ s + l₂ * v ^ s := by
            simp only [l₁, l₂]
            rw [Real.mul_rpow (inv_pos.2 hθ).le (by positivity),
              Real.mul_rpow hθ₁.le hu, Real.mul_rpow (inv_pos.2 hθ).le (by positivity),
              Real.mul_rpow hθ₂.le hv, Real.inv_rpow hθ.le, hθs]
            ring
    calc Real.exp ((θ⁻¹ * max (X ω + Y ω) 0) ^ s)
        ≤ Real.exp (l₁ * u ^ s + l₂ * v ^ s) := Real.exp_le_exp.2 hpow
      _ ≤ l₁ * Real.exp (u ^ s) + l₂ * Real.exp (v ^ s) := by
          have := convexOn_exp.2 (Set.mem_univ (u ^ s)) (Set.mem_univ (v ^ s)) hl₁ hl₂ hl
          simpa [smul_eq_mul] using this
  refine ⟨hXm.add hYm, hs0, hθ, ?_⟩
  have hfm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((θ₁⁻¹ * max (X ω) 0) ^ s))) P := by
    fun_prop
  calc (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω + Y ω) 0) ^ s)) ∂P)
      ≤ ∫⁻ ω, (ENNReal.ofReal l₁ * ENNReal.ofReal (Real.exp ((θ₁⁻¹ * max (X ω) 0) ^ s)) +
          ENNReal.ofReal l₂ * ENNReal.ofReal (Real.exp ((θ₂⁻¹ * max (Y ω) 0) ^ s))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul hl₁, ← ENNReal.ofReal_mul hl₂,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal l₁ * ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ₁⁻¹ * max (X ω) 0) ^ s)) ∂P +
          ENNReal.ofReal l₂ * ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ₂⁻¹ * max (Y ω) 0) ^ s)) ∂P := by
        rw [lintegral_add_left' (hfm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal l₁ * 2 + ENNReal.ofReal l₂ * 2 := by gcongr
    _ = 2 := by
        rw [← add_mul, ← ENNReal.ofReal_add hl₁ hl₂, hl, ENNReal.ofReal_one, one_mul]

/-- **Finite sums for `s ∈ (0, 1]`**: if `Xᵢ ≤ O_s(θᵢ)` for every `i ∈ I`, then
`∑_{i∈I} Xᵢ ≤ O_s((∑_{i∈I} θᵢ^s)^{1/s})`. -/
theorem aeOsBound_finset_sum_rpow {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    {X : ι → Ω → ℝ} {s : ℝ} {θ : ι → ℝ} (hs1 : s ≤ 1) (hX : ∀ i ∈ I, AEOsBound P (X i) s (θ i)) :
    AEOsBound P (fun ω => ∑ i ∈ I, X i ω) s ((∑ i ∈ I, θ i ^ s) ^ s⁻¹) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
      have ha := hX a (Finset.mem_singleton_self a)
      simp only [Finset.sum_singleton]
      rw [Real.rpow_rpow_inv ha.2.2.1.le ha.2.1.ne']
      exact ha
  | cons a J haJ hJ ih =>
      have ha := hX a (Finset.mem_cons_self a J)
      have hJ' := ih fun i hi => hX i (Finset.mem_cons_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ J, θ i ^ s := Finset.sum_nonneg fun i hi =>
        (Real.rpow_pos_of_pos (hX i (Finset.mem_cons_of_mem hi)).2.2.1 s).le
      have h := ha.add_rpow hJ' hs1
      rw [Real.rpow_inv_rpow hsum ha.2.1.ne'] at h
      simpa only [Finset.sum_cons] using h

end QSH
