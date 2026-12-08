import QuantitativeStochasticHomogenization.Ch10.Sec04.DirichletBound

/-!
# Theorem 10.20: quantitative homogenization of the Dirichlet problem for a nonsymmetric field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, Theorem 10.20 (`theorem_10_20`): for `d ≥ 2`, a Lipschitz domain
`U ⊆ □_0` and `δ > 0` there is `β > 0` such that for every `s ∈ (0, d)` there is `C < ∞` with, for
every law satisfying (0.10)-(0.11) and the matrix `ā` of Lemma 10.17, a random variable
`0 ≤ X ≤ O₁(C)` such that for almost every field `a`, every `ε ∈ (0, 1]`, every
`f ∈ W^{1,2+δ}(U)` and the solutions `u^ε, u ∈ f + H¹₀(U)` of (10.72),
`‖u^ε - u‖²_{L̲²(U)} + ‖∇u^ε - ∇u‖²_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖²_{Ĥ̲⁻¹(U)}
≤ C ‖∇f‖²_{L̲^{2+δ}(U)} (ε^{β(d-s)} + X ε^s)`.

The proof is that of Theorem 2.18 (`theorem_2_18_of_theorem_1_17`, `theorem_2_18_of_isLipschitzDomain`):
the correctors of Section 10.4 for the scale `m(ε)` (`exists_generalTwoScaleDeviation_le`) bound
`E'(ε)`; the deterministic bound of `exists_dirichlet_bound_general` holds for every `r ∈ (0, 1)`;
and the random variable `X` of `exists_random_rate_general`, built from the countably many random
variables `3^{-m} Y_m`, gives `r` at each scale. There is no energy density term, so the div-curl
lemma is not used.

If `Λ < 1` the space of fields is empty, so that no law satisfies the assumptions and the
statement holds trivially.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- `((3^m)⁻¹)^x = 3^{-mx}`. -/
theorem inv_three_pow_rpow_eq (m : ℕ) (x : ℝ) :
    ((3 : ℝ) ^ m)⁻¹ ^ x = (3 : ℝ) ^ (-((m : ℝ) * x)) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    Real.rpow_neg (by norm_num)]

/-- `3^{-m} · 3^{m - mx} = 3^{-mx}`. -/
theorem inv_three_pow_mul_rpow_sub_eq_rpow_neg (m : ℕ) (x : ℝ) :
    ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ ((m : ℝ) - m * x) = (3 : ℝ) ^ (-((m : ℝ) * x)) := by
  rw [TwoScale.inv_three_pow_mul_rpow_sub_eq, inv_three_pow_rpow_eq]

/-- `(b^x)² = b^{2x}` for `b ≥ 0`. -/
theorem rpow_sq_eq_rpow_two_mul (b x : ℝ) (hb : 0 ≤ b) : (b ^ x) ^ 2 = b ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  congr 1
  push_cast
  ring

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the bookkeeping of Theorem 2.18 with `E(m) ≤ C(d, Λ)` (AKM 4967-4983) replaced by the linearization `min(x², c) ≤ √c·x` with an energy bound of the left side (`exists_dirichlet_bound_general`); the printed step is correct.

**Theorem 10.20**, (10.71)-(10.73): quantitative homogenization of the Dirichlet problem for a
nonsymmetric field, for `d ≥ 2`, a Lipschitz domain `U ⊆ □_0` and `δ > 0`; see
`theorem_10_20_statement`. -/
theorem theorem_10_20 (d : ℕ) (Λ : ℝ) : theorem_10_20_statement d Λ := by
  unfold theorem_10_20_statement
  intro hd U hUL hU δ hδ
  by_cases hΛ : 1 ≤ Λ
  swap
  · -- no law satisfies the assumptions: the space of fields is empty
    refine ⟨1, one_pos, fun s hs hsd => ⟨1, one_pos, fun P hP => ?_⟩⟩
    exfalso
    have : IsProbabilityMeasure P := hP.1
    obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure P
    rcases a.one_le_or_forall_euclideanSq_eq_zero with h | h
    · exact hΛ h
    · have h0 := h (unitVector ⟨0, by omega⟩)
      rw [euclideanSq_unitVector] at h0
      exact one_ne_zero h0
  obtain ⟨β₁, K, hβ₁, hβ₁1, hK, hdet⟩ :=
    TwoScale.exists_dirichlet_bound_general hd hΛ hUL hU hδ
  obtain ⟨α, hα, hα1, h8⟩ := TwoScale.exists_generalTwoScaleDeviation_le (Λ := Λ) hd
  obtain ⟨β, hβ, hrate⟩ := TwoScale.exists_random_rate_general (Λ := Λ) hd hα hα1 hβ₁ hβ₁1
  refine ⟨β, hβ, fun s hs hsd => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C₈, hC₈, h8s⟩ := h8 ((s + d) / 2) (by linarith) (by linarith)
  obtain ⟨C, hC, hCrate⟩ := hrate s hs hsd C₈ K (K * Real.sqrt C₈) hC₈ hK
    (mul_nonneg hK (Real.sqrt_nonneg _))
  refine ⟨C, hC, fun P hP abar hrep => ?_⟩
  have hrep' : IsEffectiveMatrix P abar := hrep
  choose Y hYos hY0 hcor using h8s P hP abar hrep'
  have hVos : ∀ m : ℕ, OsBound P (fun a => ((3 : ℝ) ^ m)⁻¹ * Y m a) 1
      (C₈ * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2)))) := fun m => by
    have h := (hYos m).const_mul (show (0 : ℝ) < ((3 : ℝ) ^ m)⁻¹ by positivity)
    refine h.mono_scale (le_of_eq ?_)
    rw [mul_left_comm, inv_three_pow_mul_rpow_sub_eq_rpow_neg]
  have hV0 : ∀ (m : ℕ) a, 0 ≤ ((3 : ℝ) ^ m)⁻¹ * Y m a := fun m a =>
    mul_nonneg (by positivity) (hY0 m a)
  obtain ⟨X, hX, hX0, hae⟩ := hCrate P hP.1 (fun m a => ((3 : ℝ) ^ m)⁻¹ * Y m a) hVos hV0
  refine ⟨X, hX, hX0, ?_⟩
  filter_upwards [hae] with a ha
  intro ε hε hε1 f F hf uε u gε g h1 h2 h3 h4
  obtain ⟨r, hr0, hr1, hrb⟩ := ha (triadicScale ε)
  obtain ⟨φ, Dφ, hH1, hdiv, hE⟩ := hcor (triadicScale ε) a ε hε hε1 rfl
  -- the bound of `E'(ε)^{1/2}`
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ((3 : ℝ) ^ triadicScale ε)⁻¹ * Y (triadicScale ε) a := ⟨_, rfl⟩
  have hV0' : 0 ≤ V := by rw [hV]; exact hV0 _ _
  obtain ⟨Tm, hTm⟩ : ∃ T : ℝ, T = ((3 : ℝ) ^ triadicScale ε)⁻¹ ^
      (α * ((d : ℝ) - (s + d) / 2)) := ⟨_, rfl⟩
  have hTm0 : 0 ≤ Tm := by rw [hTm]; positivity
  have hT2 : Tm ^ 2 = ((3 : ℝ) ^ triadicScale ε)⁻¹ ^ (2 * α * ((d : ℝ) - (s + d) / 2)) := by
    rw [hTm, rpow_sq_eq_rpow_two_mul _ _ (by positivity)]
    congr 1
    ring
  rw [← hT2, ← hV] at hE
  have hZ0 : 0 ≤ C₈ * (Tm ^ 2 + V ^ 2) := by positivity
  have hw0 : 0 ≤ Real.sqrt C₈ * (Tm + V) := by positivity
  have hEw : TwoScale.generalTwoScaleDeviation a abar ε φ Dφ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt C₈ * (Tm + V)) := by
    calc _ ≤ (ENNReal.ofReal (C₈ * (Tm ^ 2 + V ^ 2))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hE (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (C₈ * (Tm ^ 2 + V ^ 2))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hZ0 (by norm_num), Real.sqrt_eq_rpow]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.sqrt (C₈ * (Tm ^ 2 + V ^ 2))
              ≤ Real.sqrt ((Real.sqrt C₈ * (Tm + V)) ^ 2) := by
                refine Real.sqrt_le_sqrt ?_
                rw [mul_pow, Real.sq_sqrt hC₈.le]
                nlinarith [mul_nonneg hTm0 hV0']
            _ = _ := Real.sqrt_sq hw0
  have hmain := hdet P hP abar hrep' a ε hε hε1 φ Dφ hH1 hdiv _ hw0 hEw f F hf uε u gε g h1 h2 h3
    h4 r hr0 hr1
  refine hmain.trans ?_
  -- the real inequality
  have hTm' : Tm = (3 : ℝ) ^ (-((triadicScale ε : ℝ) * (α * ((d : ℝ) - (s + d) / 2)))) := by
    rw [hTm, inv_three_pow_rpow_eq]
  have hR : r ^ (-(2 + (d : ℝ) / 2)) ≤ r ^ (-(4 + (d : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
  have hR0 : 0 ≤ r ^ (-(2 + (d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
  have hrb' : K * r ^ β₁ + K * Real.sqrt C₈ * r ^ (-(4 + (d : ℝ))) * (Tm + V) ≤
      C * ((3 : ℝ) ^ (-((triadicScale ε : ℝ) * (β * ((d : ℝ) - s)))) +
        (3 : ℝ) ^ (-((triadicScale ε : ℝ) * s)) * X a) := by
    rw [hTm', hV]
    exact hrb
  have hK1 : K * (r ^ β₁ + r ^ (-(2 + (d : ℝ) / 2)) * (Real.sqrt C₈ * (Tm + V))) ≤
      K * r ^ β₁ + K * Real.sqrt C₈ * r ^ (-(4 + (d : ℝ))) * (Tm + V) := by
    have h0 : 0 ≤ K * Real.sqrt C₈ * (Tm + V) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hR h0]
  have hds : 0 ≤ β * ((d : ℝ) - s) := mul_nonneg hβ.le (by linarith)
  have hb1 := three_rpow_neg_triadicScale_le hε hε1 hds
  have hb2 := three_rpow_neg_triadicScale_le hε hε1 hs.le
  have hreal : K * (r ^ β₁ + r ^ (-(2 + (d : ℝ) / 2)) * (Real.sqrt C₈ * (Tm + V))) ≤
      C * (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s) := by
    refine hK1.trans (hrb'.trans (mul_le_mul_of_nonneg_left (add_le_add hb1 ?_) hC.le))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hb2 (hX0 a)
  refine le_of_le_of_eq (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hreal)) ?_
  rw [ENNReal.ofReal_mul hC.le]
  ring

end QSH
