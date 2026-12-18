import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Step7
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Change
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorGradAeEq

/-!
# Proposition 4.27, Steps 1-4 in the metric of `ā`, random part I: (4.154^ā) per term

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Steps 2-3 (pp. 183–185), `d = 2`, in the coordinates `x = Q y` of
the gap erratum E-4.27-S6 (items 2-3) and the kernels of E-4.156.

Departure from the printed proof (erratum E-4.27-S6), items 2-3: the `k`-th term of (4.159) in the metric of `ā`,
`Y_ρ = ∫ η_ρ^ā ā∇G^ā · ∇φ_e` at the scale `ρ = r2^k`, is bounded as in Step 2: "By (4.149) it
suffices to check" an `H²` bound of the test field, which "follows from straightforward
computations". The test field is `g = ā(η_ρ^ā ∇G^ā) = ā∇Ψ_ρ` (`gradient_p427Psi_eq`), with
`Ψ_ρ = |det Q|⁻¹ Ψ₁(ρ⁻¹Q⁻¹ ·)` (`p427Psi_scale_eq`), so that
`‖∇^n g_j‖ ≤ 2Λ ‖∇^{n+1}Ψ_ρ‖ ≤ C ρ^{-1-n}` (`p427_testField_props`,
`p427_norm_iteratedFDeriv_psi_le`) on its support in `B_{κρ}`, `κ = |K| b^{1/2} + 1`
(`p427_testField_props`). The normalized norm (0.26) is then `‖g_j‖_{H²(B_{κρ})} ≤ C ρ^{-3}`
(`p427_integerSobolevTestNorm_le`), and (4.149) (`negativeSobolevCorrectorRescaled_holds`, `m = 2`,
at `L = κρ`) gives `|Y_ρ| ≤ O_s(C L³ ρ^{-3}) = O_s(C)` (`p427_step2_term`), for every real
`ρ ≥ 1`, the input `hY` of `p427_step7_sum` (`p427_step7_sum_of_step2`).

(4.149) enters through the general-field form of Step 2 (`p427_step2_field`). For (6.16)
the Steps 2-3 lemmas also come in field-parametric forms `…_of_field`: a random field `F` with the
conclusion of `p427_step2_field` as hypothesis in place of the corrector gradient.

Filled gap (the printed (4.154) is the bound for `H`; Step 7 uses it for the `G` term, "(4.154)
and (4.163) also imply"): the same computation with `G^ā` in place of `H^ā`, since
`‖∇^{n+1}Ψ_ρ‖ ≤ C ρ^{-1-n}` (`p427_norm_iteratedFDeriv_psi_le`, through the scaling
`p427Psi_scale_eq`), i.e. `|∇^m G^ā| ≤ C ρ^{-m}` on the support of `η_ρ^ā`.

(4.149) is stated for one datum (`∃ S`, the data `S'.doubleHalf` of (4.126)); it passes to the
correctors of every datum by `Corrector.ae_grad_eq` (first-order correctors of the same slope
have almost surely the same gradient).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The test field `ā∇Ψ` -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the `j`-th component of the test field `A∇Ψ`
of Step 2, `(A∇Ψ)_j = Σ_i A_{ji} ∂_iΨ` (`A = ā`, `∇Ψ = η^ā ∇G^ā`). -/
def p427TestField (A : Mat d) (Ψ : Vec d → ℝ) (j : Fin d) (x : Vec d) : ℝ :=
  ∑ i, A j i * coordinateDerivative i Ψ x

/-- The row functional `L ↦ Σ_i A_{ji} L(e_i)`. -/
private def p427RowCLM (A : Mat d) (j : Fin d) : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, A j i • ContinuousLinearMap.apply ℝ ℝ (unitVector i)

private theorem p427TestField_eq (A : Mat d) (Ψ : Vec d → ℝ) (j : Fin d) :
    p427TestField A Ψ j = p427RowCLM A j ∘ fderiv ℝ Ψ := by
  funext x
  simp [p427TestField, p427RowCLM, coordinateDerivative]

private theorem p427_norm_rowCLM_le [NeZero d] {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ i j, |A i j| ≤ Λ) (j : Fin d) : ‖p427RowCLM A j‖ ≤ d * Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
  have hu : ∀ i : Fin d, ‖(unitVector i : Vec d)‖ ≤ 1 := fun i => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hki : k = i <;> simp [unitVector, hki]
  have h : p427RowCLM A j L = ∑ i, A j i * L (unitVector i) := by
    simp [p427RowCLM]
  rw [h, Real.norm_eq_abs]
  calc |∑ i, A j i * L (unitVector i)| ≤ ∑ i, |A j i * L (unitVector i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, Λ * ‖L‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        refine mul_le_mul (hA j i) ?_ (abs_nonneg _) hΛ
        rw [← Real.norm_eq_abs]
        exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu i))
    _ = d * Λ * ‖L‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the test field `A∇Ψ` of a test function `Ψ` is
smooth, vanishes off the support of `Ψ`, and `‖∇^n (A∇Ψ)_j‖ ≤ dΛ ‖∇^{n+1}Ψ‖` for `|A_{ij}| ≤ Λ`
(Step 2, "straightforward computations"). -/
theorem p427_testField_props [NeZero d] {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ i j, |A i j| ≤ Λ) {Ψ : Vec d → ℝ} (hΨ : IsSpatialTest univ Ψ) (j : Fin d) :
    ContDiff ℝ ∞ (p427TestField A Ψ j) ∧ HasCompactSupport (p427TestField A Ψ j) ∧
      tsupport (p427TestField A Ψ j) ⊆ tsupport Ψ ∧
      ∀ (n : ℕ) (y : Vec d), ‖iteratedFDeriv ℝ n (p427TestField A Ψ j) y‖ ≤
        d * Λ * ‖iteratedFDeriv ℝ (n + 1) Ψ y‖ := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ Ψ) := hΨ.1.fderiv_right (m := ∞) le_rfl
  rw [p427TestField_eq]
  refine ⟨(p427RowCLM A j).contDiff.comp hf,
    (hΨ.2.1.fderiv (𝕜 := ℝ)).comp_left (p427RowCLM A j).map_zero,
    (tsupport_comp_subset (p427RowCLM A j).map_zero _).trans (tsupport_fderiv_subset ℝ),
    fun n y => ?_⟩
  refine ((p427RowCLM A j).norm_iteratedFDeriv_comp_left (x := y) (n := n) hf.contDiffAt
    (WithTop.coe_le_coe.mpr le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right (p427_norm_rowCLM_le hΛ hA j) (norm_nonneg _)

/-! ## The derivatives of `Ψ_ρ` -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: the derivatives of the potential `Ψ_ρ` of the
profile `η̂(v/ρ²)`: `‖∇^nΨ_ρ‖ ≤ B (ρ⁻¹(|K| + 1))^n` for `n ≤ N`, `|det Q| ≥ 1` and
`‖Q⁻¹‖ ≤ K` (`Ψ_ρ = |det Q|⁻¹Ψ₁(ρ⁻¹Q⁻¹ ·)`, `p427Psi_scale_eq`); the printed
`|∇^m G| ≤ C|x|^{-m}` on `A_k` with (4.152). -/
theorem p427_norm_iteratedFDeriv_psi_le {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ)
    (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Mat 2), 1 ≤ |Q.det| → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ ρ : ℝ, 0 < ρ → ∀ n ≤ N, ∀ y : Vec 2,
        ‖iteratedFDeriv ℝ n (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) y‖ ≤
          B * (ρ⁻¹ * (|K| + 1)) ^ n := by
  have hT := isSpatialTest_p427Psi (Q := (1 : Mat 2)) (by simp) ha hη h0 h1
  have hbd : ∀ n : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ n (p427Psi 1 η b) y‖ ≤ C := fun n =>
    ((contDiff_infty.mp hT.1 n).continuous_iteratedFDeriv le_rfl
      ).bounded_above_of_compact_support (hT.2.1.iteratedFDeriv n)
  choose Bf hBf using hbd
  refine ⟨∑ n ∈ Finset.range (N + 1), |Bf n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro Q hQ1 hQiK ρ hρ n hn y
  obtain ⟨A, hA⟩ : ∃ A : Mat 2, A = ρ⁻¹ • Q⁻¹ := ⟨_, rfl⟩
  have he : p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b) =
      fun y => |Q.det|⁻¹ • p427Psi 1 η b (A *ᵥ y) :=
    funext fun y => by rw [p427Psi_scale_eq Q η b hρ y, smul_eq_mul, hA]
  have hg : ContDiff ℝ ∞ fun y => p427Psi 1 η b (A *ᵥ y) :=
    hT.1.comp (p427MulVecCLM A).contDiff
  have hAn : ‖p427MulVecCLM A‖ ≤ ρ⁻¹ * (|K| + 1) := by
    have hs : p427MulVecCLM A = ρ⁻¹ • p427MulVecCLM Q⁻¹ := by
      ext x
      simp [hA, p427MulVecCLM_apply, Matrix.smul_mulVec]
    rw [hs, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (hQiK.trans ((le_abs_self K).trans (by linarith)))
      (by positivity)
  rw [he, iteratedFDeriv_const_smul_apply' (contDiff_infty.mp hg n).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_abs]
  have h3 := norm_iteratedFDeriv_comp_mulVec_le A hT.1 n y
  have hB : ‖iteratedFDeriv ℝ n (p427Psi 1 η b) (A *ᵥ y)‖ ≤
      ∑ n ∈ Finset.range (N + 1), |Bf n| :=
    (hBf n _).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun n => |Bf n|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))))
  have hD : |Q.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
  calc |Q.det|⁻¹ * ‖iteratedFDeriv ℝ n (fun y => p427Psi 1 η b (A *ᵥ y)) y‖
      ≤ 1 * ((∑ n ∈ Finset.range (N + 1), |Bf n|) * (ρ⁻¹ * (|K| + 1)) ^ n) :=
        mul_le_mul hD (h3.trans (mul_le_mul hB (pow_le_pow_left₀ (norm_nonneg _) hAn n)
          (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
          (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ## Step 2 for a general test field -/

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **Step 2 for a general test field** ("By
(4.149) it suffices to check" the `H²` bound, p. 183, at the scale `L` of the support).
For `s ∈ (0, 2)` there is `C₀(s, Λ)` such that for every law, datum `S`, `|e| ≤ 1`, `L ≥ 1` and
every field `g` whose components are test functions in `B_L` with `‖g_j‖_{H²(B_L)} ≤ N`,
`|∫ g · ∇φ_e| = O_s(C₀ L³ N)` (correctors of `S.doubleHalf`): (4.149) at `L` (`m = 2`,
`negativeSobolevCorrectorRescaled_holds`), one random factor per component
(`p427_abs_sum_integral_le_of_rescaled`), transferred to `S` by `Corrector.ae_grad_eq`. -/
theorem p427_step2_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ L : ℝ, 1 ≤ L →
        ∀ g : Vec 2 → Vec 2, (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) →
        ∀ N : ℝ, 0 < N →
        (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * (S.doubleHalf.corrector e).grad w x j|) s
            (C₀ * L ^ 3 * N) := by
  obtain ⟨C₀, hC₀, h149⟩ :=
    negativeSobolevCorrectorRescaled_holds 2 le_rfl Λ s hΛ hs0 hs2 2 (by norm_num)
  set c₂ : ℝ := (2 * (2 : ℝ) ^ s⁻¹) ^ 2 with hc₂
  refine ⟨c₂ * C₀, by positivity, ?_⟩
  intro P hP S e he L hL g hg N hN hnorm
  have : IsProbabilityMeasure P := hP.1
  have hL0 : 0 < L := one_pos.trans_le hL
  obtain ⟨S₀, hS₀⟩ := h149 P hP
  choose Z hZm hZos hZae using fun j : Fin 2 => hS₀ e he L hL j
  set X : CoefficientField 2 Λ → ℝ := fun w => ∑ j, N * max (Z j w) 0 with hX
  have hXos : OsBound P X s (c₂ * C₀ * L ^ 3 * N) := by
    have hpow : L ^ (((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ)) = L ^ 3 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 2)), OsBound P
        (fun w => N * max (Z j w) 0) s (N * (C₀ * L ^ 3)) := fun j _ => by
      have h := (hZos j).max_zero.const_mul hN
      rwa [hpow] at h
    have h := osBound_finset_sum_of_pos Finset.univ hs0 (by positivity) hj
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono_scale (le_of_eq (by rw [hc₂]; ring))
  have hres := p427_abs_sum_integral_le_of_rescaled (S := S₀) (e := e) (L := L) (m := 2) Z hZae
    g hg hnorm
  have hcorr := Corrector.ae_grad_eq le_rfl hΛ.le hP (S.doubleHalf.corrector e) (S₀.corrector e)
  have hle : ∀ᵐ w ∂P, |∫ x, ∑ j, g x j * (S.doubleHalf.corrector e).grad w x j| ≤ X w := by
    filter_upwards [hcorr, hres, (S.doubleHalf.corrector e).weak_gradient] with w hw hr hwg
    have hint : ∀ j, Integrable fun x => g x j * (S.doubleHalf.corrector e).grad w x j :=
      fun j => by
        have hloc : LocallyIntegrable fun x => (S.doubleHalf.corrector e).grad w x j := by
          have := (hwg j).2.1
          rwa [locallyIntegrableOn_univ] at this
        refine (hloc.integrable_smul_right_of_hasCompactSupport (hg j).1.continuous
          (hg j).2.1).congr (Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul]
        ring
    rw [integral_finsetSum _ fun j _ => hint j]
    have hsw : ∑ j, ∫ x, g x j * (S.doubleHalf.corrector e).grad w x j =
        ∑ j, ∫ x, g x j * (S₀.corrector e).grad w x j :=
      Finset.sum_congr rfl fun j _ => integral_congr_ae (by
        filter_upwards [hw] with x hx
        rw [hx])
    rw [hsw]
    refine hr.trans (le_of_eq ?_)
    rw [hX, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hYm : Measurable fun w =>
      |∫ x, ∑ j, g x j * (S.doubleHalf.corrector e).grad w x j| := by
    have hF : Measurable fun p : CoefficientField 2 Λ × Vec 2 =>
        ∑ j, g p.2 j * (S.doubleHalf.corrector e).grad p.1 p.2 j :=
      Finset.measurable_sum _ fun j _ =>
        ((hg j).1.continuous.measurable.comp measurable_snd).mul
          ((measurable_pi_apply j).comp (S.doubleHalf.corrector e).measurable_grad)
    exact (hF.stronglyMeasurable.integral_prod_right').measurable.abs
  exact (hXos.aeOsBound_of_ae_eq EventuallyEq.rfl).of_le_ae hYm.aemeasurable hle

/-! ## (4.154^ā) per term -/

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.154^ā) per term** (Step 2, for the `G^ā` term of (4.159^ā); Filled gap: the printed (4.154) is for `H`, and
Step 7 uses the same bound for `G`). Let `s ∈ (0, 2)` and `η̂` a smooth profile vanishing on
`(-∞, a)` and `[b, ∞)`, `a > 0`. There is `θ(s, Λ, η̂, K)` such that for every law, every datum
`S`, `|e| ≤ 1`, `Q` with `|det Q| ≥ 1`, `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, and every real `ρ ≥ 1`, the
term `Y_ρ = ∫ η̂(|Q⁻¹x|²/ρ²) ā∇G^ā · ∇φ_e` (correctors of `S.doubleHalf`) is `O_s(θ)`.
Proof: `Y_ρ = Σ_j ∫ (ā∇Ψ_ρ)_j ∂_jφ_e`, the test field is supported in `B_{κρ}` with
`‖(ā∇Ψ_ρ)_j‖_{H²(B_{κρ})} ≤ c ρ^{-3}`, and (4.149) at `L = κρ` (`m = 2`) gives
`|Y_ρ| ≤ Σ_j c ρ^{-3} Z_j⁺` with `Z_j = O_s(C₀ L³)`; (4.149) passes from its datum to `S` by
`Corrector.ae_grad_eq`.

Field-parametric form (for (6.16)): the correctors of `S.doubleHalf` are replaced by a
random field `F` with the conclusion of `p427_step2_field` (constant `C₀`) as hypothesis;
`p427_step2_term` is the case `F = ∇φ_e`. -/
theorem p427_step2_term_of_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ}
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (F : CoefficientField 2 Λ → Vec 2 → Vec 2),
        (∀ L : ℝ, 1 ≤ L → ∀ g : Vec 2 → Vec 2,
          (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) → ∀ N : ℝ, 0 < N →
          (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * F w x j|) s (C₀ * L ^ 3 * N)) →
        ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ ρ : ℝ, 1 ≤ ρ →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              (F w x)|) s θ := by
  obtain ⟨B, hB0, hB⟩ := p427_norm_iteratedFDeriv_psi_le ha hη h0 h1 K 3
  have hΛ0 : 0 < Λ := by linarith
  set κ : ℝ := |K| * Real.sqrt b + 1 with hκ
  have hκ1 : 1 ≤ κ := by
    have := mul_nonneg (abs_nonneg K) (Real.sqrt_nonneg b)
    linarith
  set c : ℝ := p427TestConst 2 2 * (2 * Λ * B * (|K| + 1) ^ 3) + 1 with hc
  have hc0 : 0 < c := by
    have := p427TestConst_nonneg 2 2
    positivity
  refine ⟨c * (C₀ * κ ^ 3), by positivity, ?_⟩
  intro P hP S Fw hFw Q hQ hQ1 hQK hQiK ρ hρ
  have : IsProbabilityMeasure P := hP.1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set L : ℝ := κ * ρ with hL
  have hρL : ρ ≤ L := by nlinarith
  -- the potential `Ψ_ρ` and the test field `ā∇Ψ_ρ`
  set ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2) with hηρ
  have hηρs : ContDiff ℝ ∞ ηρ := hη.comp (contDiff_id.div_const _)
  have h0ρ : ∀ v, v < ρ ^ 2 * a → ηρ v = 0 := fun v hv =>
    h0 _ (by rw [div_lt_iff₀ hρ2]; linarith)
  have h1ρ : ∀ v, ρ ^ 2 * b ≤ v → ηρ v = 0 := fun v hv =>
    h1 _ (by rw [le_div_iff₀ hρ2]; linarith)
  have hΨ := isSpatialTest_p427Psi hQ (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ h1ρ
  set Ψ := p427Psi Q ηρ (ρ ^ 2 * b) with hΨdef
  have hA : ∀ i j, |S.homogenized i j| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  set g : Vec 2 → Vec 2 := fun x j => p427TestField S.homogenized Ψ j x with hg
  have hprops := fun j => p427_testField_props hΛ0.le hA hΨ j
  -- the support lies in `B_L`
  have hdc : Continuous (p427RadialDensity ηρ) :=
    (contDiff_p427RadialDensity (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ).continuous
  have hsuppΨ : tsupport Ψ ⊆ originBall 2 L := by
    have h : tsupport Ψ ⊆ {x | p427Quad Q x ≤ ρ ^ 2 * b} := closure_minimal (fun x hx => by
        by_contra hlt
        exact hx (p427Psi_eq_zero Q hdc h1ρ (le_of_lt (not_le.mp hlt))))
      (isClosed_le (contDiff_p427Quad Q).continuous continuous_const)
    refine h.trans fun z (hzq : p427Quad Q z ≤ ρ ^ 2 * b) => ?_
    have hzQ : z = Q *ᵥ (Q⁻¹ *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec]
    have hn : euclideanNorm (Q⁻¹ *ᵥ z) ≤ ρ * Real.sqrt b := by
      unfold euclideanNorm
      calc Real.sqrt (euclideanSq (Q⁻¹ *ᵥ z)) ≤ Real.sqrt (ρ ^ 2 * b) := Real.sqrt_le_sqrt hzq
        _ = ρ * Real.sqrt b := by rw [Real.sqrt_mul hρ2.le, Real.sqrt_sq hρ0.le]
    have hn0 := BaseExponent.euclideanNorm_nonneg (Q⁻¹ *ᵥ z)
    show euclideanNorm z < κ * ρ
    rw [hzQ]
    calc euclideanNorm (Q *ᵥ (Q⁻¹ *ᵥ z)) ≤ K * euclideanNorm (Q⁻¹ *ᵥ z) := hQK _
      _ ≤ |K| * (ρ * Real.sqrt b) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K) hn0).trans
            (mul_le_mul_of_nonneg_left hn (abs_nonneg K))
      _ < κ * ρ := by rw [hκ]; nlinarith [Real.sqrt_nonneg b, abs_nonneg K]
  have htest : ∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j) := fun j =>
    ⟨(hprops j).1, (hprops j).2.1, (hprops j).2.2.1.trans hsuppΨ⟩
  -- the `H²` bound of the test field
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hnorm : ∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤
      c * ρ⁻¹ ^ 3 := by
    intro j
    have hK0 : 0 ≤ 2 * Λ * B * (|K| + 1) ^ 3 * ρ⁻¹ := by positivity
    have hd : ∀ n ≤ 2, ∀ y, ‖iteratedFDeriv ℝ n (fun x => g x j) y‖ ≤
        2 * Λ * B * (|K| + 1) ^ 3 * ρ⁻¹ * ρ⁻¹ ^ n := by
      intro n hn y
      have h3 := (hprops j).2.2.2 n y
      rw [e2] at h3
      have h4 := hB Q hQ1 hQiK ρ hρ0 (n + 1) (by omega) y
      have hp : (|K| + 1) ^ (n + 1) ≤ (|K| + 1) ^ 3 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg K]) (by omega)
      calc ‖iteratedFDeriv ℝ n (fun x => g x j) y‖
          ≤ 2 * Λ * (B * (ρ⁻¹ * (|K| + 1)) ^ (n + 1)) :=
            h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
        _ = 2 * Λ * B * ρ⁻¹ * ρ⁻¹ ^ n * (|K| + 1) ^ (n + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ 2 * Λ * B * ρ⁻¹ * ρ⁻¹ ^ n * (|K| + 1) ^ 3 :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring
    have h := p427_integerSobolevTestNorm_le (d := 2) 2 hρ0 hρL hK0 (hprops j).1 hd
    calc integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j)
        ≤ p427TestConst 2 2 * (2 * Λ * B * (|K| + 1) ^ 3 * ρ⁻¹) * ρ⁻¹ ^ 2 := h
      _ = p427TestConst 2 2 * (2 * Λ * B * (|K| + 1) ^ 3) * ρ⁻¹ ^ 3 := by ring
      _ ≤ c * ρ⁻¹ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  have hmain := hFw L (hρ.trans hρL) g htest (c * ρ⁻¹ ^ 3) (by positivity) hnorm
  have hθ : C₀ * L ^ 3 * (c * ρ⁻¹ ^ 3) = c * (C₀ * κ ^ 3) := by
    rw [hL]
    field_simp
  rw [hθ] at hmain
  have hpt : ∀ w, (∫ x, p427Cutoff Q ηρ x * dot (S.homogenized *ᵥ gradient (p427Green Q) x)
      (Fw w x)) = ∫ x, ∑ j, g x j * Fw w x j := fun w =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hg, p427TestField, hΨdef, coordinateDerivative_p427Psi_eq Q
        (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ, dot, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul, gradient]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  simp only [hpt]
  exact hmain

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: the `k`-th term of (4.159^ā),
`Y_ρ = O_s(θ)` for every real `ρ ≥ 1`: `p427_step2_term_of_field` for the correctors of
`S.doubleHalf` (the hypothesis on the field from `p427_step2_field`). -/
theorem p427_step2_term {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ ρ : ℝ, 1 ≤ ρ →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              ((S.doubleHalf.corrector e).grad w x)|) s θ := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step2_term_of_field hΛ ha hη h0 h1 K hC₀
  exact ⟨θ, hθ, fun P hP S e he => h P hP S _ (hF P hP S e he)⟩

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: `p427_step7_sum_of_step2` for given
`δ, C_k, J₁^{(δ)}` of (4.163^ā) (`hJ`, `hsk` as in `p427_step7_sum_of_sk`), so that the assembly
uses one family `S_k` in every Step 7 bound: `p427_step7_sum_of_sk` with its input `hY`
given by `p427_step2_term` at every real `ρ ≥ 2^m`. -/
theorem p427_step7_sum_of_step2_of_sk {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a)
    (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) {δ Ck : ℝ} (hδ : 0 < δ) (hCk : 0 < Ck)
    {Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ}
    (hJ : ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
      (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
      @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
        (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
        (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2))
    (hsk : ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
      (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ ρ : ℝ, 2 ^ m ≤ ρ →
      AEOsBound P (fun w => |p427Sk Jδ S.homogenized
          (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
        ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
          dot (S.homogenized *ᵥ gradient (p427Green Q) x)
            ((S.doubleHalf.corrector e).grad w x)|) s
        (Ck * ρ ^ (-(δ / 2) / (1 + δ)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r R : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 * r ≤ R → 2 ^ m ≤ r * 2 ^ k₀ → 0 < n →
        (2 : ℝ) ^ (n - 1) * r ≤ R →
        OsBound P (fun w => ∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * Real.sqrt (Real.log (R / r) / Real.log 2)) ∧
        OsBound P (fun w => -∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * Real.sqrt (Real.log (R / r) / Real.log 2)) := by
  obtain ⟨θ, hθ, hY⟩ := p427_step2_term hΛ (by linarith) hs2 ha hη h0 h1 K
  obtain ⟨C, hC, h7⟩ := p427_step7_sum_of_sk hs1 hs2 hη h0 h1 K m ham hbm hδ hCk hJ hsk
  refine ⟨C * (θ + 1), by positivity, ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK hQc r R k₀ n hr hrR hk₀ hn hnR
  exact h7 P hP S e he Q hQ hQ1 hQK hQiK hQc θ hθ
    (fun ρ hρ => hY P hP S e he Q hQ hQ1 hQK hQiK ρ ((one_le_pow₀ one_le_two).trans hρ))
    r R k₀ n hr hrR hk₀ hn hnR

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: **Step 7, (4.168), for the local terms, with
(4.154^ā)** (pp. 187–188, "(4.154) and (4.163) also imply `S_k = O_s(C)`"): `p427_step7_sum`
with its input `hY` given by `p427_step2_term` at every real `ρ ≥ 2^m`. For `s ∈ (1, 2)` and the
profile and `m` of `p427_step7_sum`, for `r ≥ 1`, `2r ≤ R`, any index `k₀` with `r2^{k₀} ≥ 2^m`
and `n` scales with `2^{n−1}r ≤ R`,
`±Σ_{k<n} (S_{k₀+k} − E S_{k₀+k}) = O_s(C (log(R/r)/log 2)^{1/2})`. -/
theorem p427_step7_sum_of_step2 {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a)
    (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) →
        ∀ (r R : ℝ) (k₀ n : ℕ), 1 ≤ r → 2 * r ≤ R → 2 ^ m ≤ r * 2 ^ k₀ → 0 < n →
        (2 : ℝ) ^ (n - 1) * r ≤ R →
        OsBound P (fun w => ∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * Real.sqrt (Real.log (R / r) / Real.log 2)) ∧
        OsBound P (fun w => -∑ k ∈ Finset.range n,
            (p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w -
              ∫ w', p427StepS Jδ S.homogenized Q η b δ m e r (k₀ + k) w' ∂P)) s
          (C * Real.sqrt (Real.log (R / r) / Real.log 2)) := by
  obtain ⟨δ, Ck, hδ, -, hCk, Jδ, hJ, hsk⟩ :=
    p427_step6_sk_term hΛ hs1.le hs2 ha hη h0 h1 K m
  obtain ⟨C, hC, h⟩ :=
    p427_step7_sum_of_step2_of_sk hΛ hs1 hs2 ha hη h0 h1 K m ham hbm hδ hCk hJ hsk
  exact ⟨δ, C, hδ, hC, Jδ, h⟩

end QSH
