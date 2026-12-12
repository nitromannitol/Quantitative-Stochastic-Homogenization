import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Local

/-!
# Proposition 4.27, Step 6 of the gap erratum: (4.163^ā)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (AKM 11642-12095), `d = 2`, Step 6 (AKM 11950-12030), replaced by the
gap erratum E-4.27-S6 (drafts qa-244, §3 items 8-9; conditions N1, N2, N4).

ROUTE DEVIATION (erratum E-4.27-S6): the printed Step 6 compares `S_k` with
`∫ η_k ∇G · ∇φ_e` through (4.165) = (4.140), which fails. The replacement compares
`S_k = −∫ ∇Ψ_k · S(T_k, ·)e` with the commutator form `−∫ ∇Ψ_k · Ξ_e` of the `k`-th term
(item 4), through Step 5 for `Ξ_e` (item 5) and the localized commutator average `S(T, x)` of
items 7-8 (`Proposition427Local.lean`).

Defined and proved here:
* item 8, last two points: `|Φ(T) ∗ Ξ_e(x) − S(T, x)e| = O_s(C T^{-(1+δ₄)/2})` entrywise, with
  `δ₄ = 3δ/2 ≤ δ₃` (`p427_step6_pointwise`).

Open (item 9): Lemma A.4 over `x`, the definition of `S_k` with its `F(Ã_k)`-measurability, and
(4.163^ā).
-/

open MeasureTheory Matrix

noncomputable section

namespace QSH

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 8, last two points (gap §3 item 8): for
`1 ≤ s < 2` there are `δ > 0` with `1 + 2δ ≤ 2/s`, `C` and the localized energies `J₁^{(δ)}`
such that for every law, every `x` and `T ≥ 1`, `S(T, x)` at `ā` (`p427LocalS`) is
`F(B_{T^{(1+δ)/2}}(x))`-measurable and the commutator average `𝕏 = Φ(T) ∗ Ξ(x)` of the
correctors of `S.doubleHalf` satisfies `|𝕏 − S(T, x)|_{ij} = O_s(C T^{-(1+δ₄)/2})`, with
`δ₄ = 3δ/2 = min(δ₃, 3δ/2)` since `δ ≤ δ₃/2`. The proof is the triangle inequality on
`p427_step6_quadratic` (item 7) and `p427_step6_localization` (item 8, at `A = Λ`). Since
`Φ(T) ∗ Ξ_e(x) = 𝕏(x)e` (`p427_ae_xi_doubleHalf_eq_sum`), this is
`|Φ(T) ∗ Ξ_e(x) − S(T, x)e| = O_s(C T^{-(1+δ₄)/2})` for `|e| ≤ 1`. The joint clause of
`p427_step6_localization` is kept. -/
theorem p427_step6_pointwise {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (x : Vec 2) (T : ℝ), 1 ≤ T → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ) ℝ (localSigma (ball x (T ^ ((1 + δ) / 2))))
          inferInstance (fun a => p427LocalS Jδ S.homogenized a x T i j) ∧
        AEOsBound P (fun a => |p427XiAvg S.doubleHalf a x (Real.sqrt T) i j -
          p427LocalS Jδ S.homogenized a x T i j|) s (C * T ^ (-(1 + 3 * δ / 2) / 2))) ∧
      ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨Cq, δ₃, hCq, hδ₃, hq⟩ := p427_step6_quadratic hΛ hs0 hs2
  have h2s : 1 < 2 / s := by rw [lt_div_iff₀ hs0]; linarith
  set δ : ℝ := min (δ₃ / 2) ((2 / s - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδs : 1 + 2 * δ ≤ 2 / s := by
    have := min_le_right (δ₃ / 2) ((2 / s - 1) / 2)
    linarith
  have hδ3 : 3 * δ / 2 ≤ δ₃ := by
    have := min_le_left (δ₃ / 2) ((2 / s - 1) / 2)
    linarith
  obtain ⟨CL, hCL, Jδ, hL, hLm⟩ := p427_step6_localization hΛ hs1 hs2 hδ0 hδs Λ
  refine ⟨δ, Cq + CL, hδ0, hδs, by positivity, Jδ, fun P hP S x T hT i j => ?_, hLm⟩
  have := hP.1
  have hΛ0 : 0 < Λ := by linarith
  have hA : ∀ k l, |S.homogenized k l| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  obtain ⟨hm, hloc⟩ := hL P hP S.homogenized hA x T hT i j
  refine ⟨hm, ?_⟩
  have hpow : T ^ (-(1 + δ₃) / 2) ≤ T ^ (-(1 + 3 * δ / 2) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hsum := ((hq P hP S x T hT i j).mono_scale
    (mul_le_mul_of_nonneg_left hpow hCq.le)).add hloc hs1
  have hXm : Measurable fun a => p427XiAvg S.doubleHalf a x (Real.sqrt T) i j :=
    measurable_integral_heatKernel_mul_p427Xi S.doubleHalf (unitVector j) x (Real.sqrt T) i
  refine (hsum.of_le_ae (hXm.sub (hm.mono (localSigma_le _) le_rfl)).aemeasurable.abs
    (Filter.Eventually.of_forall fun a => abs_sub_le _ _ _)).mono_scale (le_of_eq ?_)
  ring

end QSH
