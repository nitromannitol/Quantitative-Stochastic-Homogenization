import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Square roots of `O₁` deviations

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Step 3.

If `X ≥ 0` and `X - a ≤ O₁(θ)` with `a ≥ 0`, then `√X - √a ≤ O₂(√θ)`, because
`(√X - √a)₊ ≤ √((X - a)₊)`.  Passing to the exponent `1` costs the factor `2e - 1`
(`OsBound.mono_exponent`), and the triangle inequality for `O₁` gives the statement for finite sums
of such square roots.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem max_sqrt_sub_sqrt_le_sqrt_max {x y : ℝ} (hy : 0 ≤ y) :
    max (Real.sqrt x - Real.sqrt y) 0 ≤ Real.sqrt (max (x - y) 0) := by
  refine max_le ?_ (Real.sqrt_nonneg _)
  have hM : 0 ≤ max (x - y) 0 := le_max_right _ _
  have h1 : Real.sqrt x ≤ Real.sqrt (y + max (x - y) 0) :=
    Real.sqrt_le_sqrt (by linarith [le_max_left (x - y) 0])
  have h2 : Real.sqrt (y + max (x - y) 0) ≤ Real.sqrt y + Real.sqrt (max (x - y) 0) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hy
    have e2 := Real.sq_sqrt hM
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg (max (x - y) 0))]
  linarith

/-- **Square roots of `O₁` deviations**: if `X ≥ 0` and `X - a ≤ O₁(θ)` with `a ≥ 0`, then
`√X - √a ≤ O₂(√θ)`. -/
theorem OsBound.sqrt_sub {X : Ω → ℝ} {a θ : ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (ha : 0 ≤ a)
    (h : OsBound P (fun ω => X ω - a) 1 θ) :
    OsBound P (fun ω => Real.sqrt (X ω) - Real.sqrt a) 2 (Real.sqrt θ) := by
  have _ := hX0
  obtain ⟨hm, -, hθ, hint⟩ := h
  have hXm : Measurable X := by simpa using hm.add_const a
  refine ⟨(Measurable.sqrt hXm).sub_const _, two_pos, Real.sqrt_pos.2 hθ, ?_⟩
  refine le_trans (lintegral_mono fun ω => ?_) hint
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hM : 0 ≤ max (X ω - a) 0 := le_max_right _ _
  have hle := max_sqrt_sub_sqrt_le_sqrt_max (x := X ω) ha
  have hsq : max (Real.sqrt (X ω) - Real.sqrt a) 0 ^ 2 ≤ max (X ω - a) 0 := by
    calc max (Real.sqrt (X ω) - Real.sqrt a) 0 ^ 2 ≤ Real.sqrt (max (X ω - a) 0) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) hle 2
      _ = max (X ω - a) 0 := Real.sq_sqrt hM
  rw [Real.rpow_one, Real.rpow_two, mul_pow, inv_pow, Real.sq_sqrt hθ.le]
  exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hθ.le)

/-- **Finite sums of square roots of `O₁` deviations**: if `Xᵢ ≥ 0` and `Xᵢ - aᵢ ≤ O₁(θᵢ)` with
`aᵢ ≥ 0`, then `Σᵢ √Xᵢ - Σᵢ √aᵢ ≤ O₁((2e - 1) Σᵢ √θᵢ)`. -/
theorem osBound_finset_sum_sqrt_sub [IsProbabilityMeasure P] {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) {X : ι → Ω → ℝ} {a θ : ι → ℝ} (hX0 : ∀ i ∈ I, ∀ ω, 0 ≤ X i ω)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hX : ∀ i ∈ I, OsBound P (fun ω => X i ω - a i) 1 (θ i)) :
    OsBound P (fun ω => ∑ i ∈ I, Real.sqrt (X i ω) - ∑ i ∈ I, Real.sqrt (a i)) 1
      ((2 * Real.exp 1 - 1) * ∑ i ∈ I, Real.sqrt (θ i)) := by
  have h1 : ∀ i ∈ I, OsBound P (fun ω => Real.sqrt (X i ω) - Real.sqrt (a i)) 1
      ((2 * Real.exp 1 - 1) * Real.sqrt (θ i)) := by
    intro i hi
    have := ((OsBound.sqrt_sub (hX0 i hi) (ha i hi) (hX i hi)).mono_exponent one_pos
      (by norm_num : (1 : ℝ) ≤ 2))
    simpa using this
  have h2 := osBound_finset_sum I hI le_rfl h1
  rw [← Finset.mul_sum] at h2
  simpa [Finset.sum_sub_distrib] using h2

end QSH
