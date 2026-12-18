import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandom2
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandom3

/-!
# Proposition 4.27, Steps 2-3 in the metric of `ā`, random part IV: the ball term and Step 3

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Steps 2-3 (pp. 183–185), `d = 2`, in the coordinates `x = Q y` of
the gap erratum E-4.27-S6 (items 2-3) and the kernels of E-4.156, with the partition of
`Proposition427StepsRandom2.lean` (the printed `A_k`: `a = 1/16`, `b = 1`).

* (4.154^ā) at `k = 0`, the ball piece (p. 183, as printed with `exp(…) ≤ 1`):
  `∫ η_0^ā ā∇H^ā · ∇φ_e = O_s(C)` (`p427_step2_ball_term`), from (4.155^ā) with `ρ' = 0`
  (`estimate_4_155_adapted`) and (4.149) at `L = κr` (`p427_step2_field`).
* (4.157^ā) per term (pp. 184–185): for `ρ = r2^k` with `r² ≤ 4aρ²` and `ρ ≤ 2R`,
  `∫ η_ρ^ā ā(∇G^ā − ∇H^ā) · ∇φ_e = O_s(C((ρ/r)³ exp(−(a/16)(ρ/r)²) + ρ/R))`
  (`p427_step3_term`), from (4.158^ā) on `|Q⁻¹x| ⩾ r/2` (`estimate_4_158_half_adapted`),
  (4.152^ā)
  (`p427_norm_iteratedFDeriv_cutoff_le`), Leibniz' rule on the open set `|Q⁻¹x|² > aρ²/2`
  (`p427_norm_iteratedFDeriv_mul_le_on`), and (4.149) at `L = κρ` (`p427_step2_field`).
* The sum of Step 3 over `k ∈ {1, …, k*}` (p. 185) by Lemma A.4 (`p427_step3_sum`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Helpers -/

/-- `|M_{ij}| ≤ ‖x ↦ Mx‖` (sup norms). -/
theorem p427_abs_entry_le_norm_mulVecCLM (M : Mat d) (i j : Fin d) :
    |M i j| ≤ ‖p427MulVecCLM M‖ := by
  have hu : ‖(unitVector j : Vec d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hkj : k = j <;> simp [unitVector, hkj]
  have he : (M *ᵥ unitVector j) i = M i j := by
    simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]
  calc |M i j| = ‖(M *ᵥ unitVector j) i‖ := by rw [he, Real.norm_eq_abs]
    _ ≤ ‖M *ᵥ unitVector j‖ := norm_le_pi_norm _ i
    _ = ‖p427MulVecCLM M (unitVector j)‖ := rfl
    _ ≤ ‖p427MulVecCLM M‖ * ‖(unitVector j : Vec d)‖ := (p427MulVecCLM M).le_opNorm _
    _ ≤ ‖p427MulVecCLM M‖ := mul_le_of_le_one_right (norm_nonneg _) hu

/-- The factor `‖D⁻¹Q⁻ᵀ‖` of (4.155^ā): `‖x ↦ D⁻¹Q⁻ᵀx‖ ≤ d ‖x ↦ Q⁻¹x‖` for `|det Q| ≥ 1`. -/
theorem p427_norm_mulVecCLM_detInvTranspose_le (Q : Mat d) (hQ1 : 1 ≤ |Q.det|) :
    ‖p427MulVecCLM (|Q.det|⁻¹ • (Q⁻¹).transpose)‖ ≤ d * ‖p427MulVecCLM Q⁻¹‖ := by
  have hc0 : 0 ≤ |Q.det|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hc1 : |Q.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h : (p427MulVecCLM (|Q.det|⁻¹ • (Q⁻¹).transpose) v) i =
      |Q.det|⁻¹ * ∑ j, Q⁻¹ j i * v j := by
    simp [p427MulVecCLM_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum,
      mul_assoc]
  rw [h, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
  have hs : |∑ j, Q⁻¹ j i * v j| ≤ d * ‖p427MulVecCLM Q⁻¹‖ * ‖v‖ := by
    calc |∑ j, Q⁻¹ j i * v j| ≤ ∑ j, |Q⁻¹ j i * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ‖p427MulVecCLM Q⁻¹‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (p427_abs_entry_le_norm_mulVecCLM _ j i)
            (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j) (abs_nonneg _)
            (norm_nonneg _)
      _ = d * ‖p427MulVecCLM Q⁻¹‖ * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc |Q.det|⁻¹ * |∑ j, Q⁻¹ j i * v j| ≤ 1 * (d * ‖p427MulVecCLM Q⁻¹‖ * ‖v‖) :=
        mul_le_mul hc1 hs (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- **Leibniz' rule for a cutoff times a field smooth near its support** (filled gap): if `p` is smooth
with `tsupport p ⊆ U`, `U` open, and `K` is smooth on `U`, then `pK` is smooth, and the bounds
`‖∇^n p‖ ≤ B_p ρ^{-n}` everywhere and `‖∇^n K‖ ≤ B_K ρ^{-n}` on `tsupport p` (`n ≤ M`) give
`‖∇^n(pK)‖ ≤ 2^n B_p B_K ρ^{-n}` everywhere (the form `p427_norm_iteratedFDeriv_mul_le` for a
`K` singular off `U`, here `∇G^ā` at the origin). -/
theorem p427_norm_iteratedFDeriv_mul_le_on {p K : Vec d → ℝ} {U : Set (Vec d)} (hU : IsOpen U)
    (hp : ContDiff ℝ ∞ p) (hpU : tsupport p ⊆ U) (hK : ContDiffOn ℝ ∞ K U) :
    ContDiff ℝ ∞ (fun y => p y * K y) ∧
      ∀ {M : ℕ} {Bp BK ρ : ℝ}, 0 ≤ Bp → 0 ≤ BK → 0 < ρ →
        (∀ n ≤ M, ∀ y, ‖iteratedFDeriv ℝ n p y‖ ≤ Bp * ρ⁻¹ ^ n) →
        (∀ n ≤ M, ∀ y ∈ tsupport p, ‖iteratedFDeriv ℝ n K y‖ ≤ BK * ρ⁻¹ ^ n) →
        ∀ n ≤ M, ∀ y, ‖iteratedFDeriv ℝ n (fun y => p y * K y) y‖ ≤
          2 ^ n * Bp * BK * ρ⁻¹ ^ n := by
  have hzero : ∀ y, y ∉ tsupport p → (fun y => p y * K y) =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq).mp hy] with z hz
    simp [hz]
  have hsmooth : ContDiff ℝ ∞ (fun y => p y * K y) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ U
    · exact hp.contDiffAt.mul (hK.contDiffAt (hU.mem_nhds hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero y fun h => hy (hpU h))
  refine ⟨hsmooth, fun {M Bp BK ρ} hBp hBK hρ hpb hKb n hn y => ?_⟩
  by_cases hy : y ∈ tsupport p
  · have hyU := hpU hy
    have hpU' : ContDiffOn ℝ ∞ p U := hp.contDiffOn
    rw [← iteratedFDerivWithin_of_isOpen n hU hyU]
    refine (norm_iteratedFDerivWithin_mul_le hpU' hK hU.uniqueDiffOn hyU
      (by exact_mod_cast le_top)).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i p U y‖ * ‖iteratedFDerivWithin ℝ (n - i) K U y‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Bp * BK * ρ⁻¹ ^ n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hU hyU,
            iteratedFDerivWithin_of_isOpen (n - i) hU hyU]
          have h1 := hpb i (hin.trans hn) y
          have h2 := hKb (n - i) ((Nat.sub_le n i).trans hn) y hy
          have hpow : ρ⁻¹ ^ i * ρ⁻¹ ^ (n - i) = ρ⁻¹ ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' hin]
          calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i p y‖ * ‖iteratedFDeriv ℝ (n - i) K y‖
              ≤ (n.choose i : ℝ) * (Bp * ρ⁻¹ ^ i) * (BK * ρ⁻¹ ^ (n - i)) := by gcongr
            _ = (n.choose i : ℝ) * (Bp * BK * (ρ⁻¹ ^ i * ρ⁻¹ ^ (n - i))) := by ring
            _ = _ := by rw [hpow]
      _ = 2 ^ n * Bp * BK * ρ⁻¹ ^ n := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          ring
  · rw [(hzero y hy).iteratedFDeriv ℝ n |>.eq_of_nhds, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- The norm of the identity map `x ↦ 1⁻¹x`. -/
theorem p427_norm_mulVecCLM_inv_one_le : ‖p427MulVecCLM ((1 : Mat d)⁻¹)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [p427MulVecCLM_apply]

/-- The ball `B_L` is bounded, so a closed subset of it is compact. -/
theorem p427_isCompact_of_subset_originBall {L : ℝ} {A : Set (Vec 2)} (hA : IsClosed A)
    (hAL : A ⊆ originBall 2 L) : IsCompact A :=
  Metric.isCompact_of_isClosed_isBounded hA ((isBounded_iff_forall_norm_le.mpr ⟨L, fun x hx =>
    (p427_norm_le_euclideanNorm x).trans (le_of_lt hx)⟩).subset hAL)

/-! ## (4.154^ā) at `k = 0` -/

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.154^ā) at `k = 0`, the ball piece**
(p. 183, as printed: the factor `exp(−(r2^k)²/(CR²))` is `≤ 1` at `k = 0`). Let
`s ∈ (0, 2)`. There is `θ(s, Λ, K)` such that for every law, datum `S`, `|e| ≤ 1`, `Q` with
`|det Q| ≥ 1`, `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, and `1 ≤ r ≤ R`, the term
`∫ η_0^ā ā∇H^ā · ∇φ_e`, `η_0^ā = χ(|Q⁻¹x|²/r²)` (`p427PartCutoff r 0`), is `O_s(θ)` (correctors
of `S.doubleHalf`). Proof: (4.155^ā) with `A = ℝ²`, `ρ = r`, `ρ' = 0`
(`estimate_4_155_adapted`) and (4.152) for `χ(|y|²/r²)` (`p427_norm_iteratedFDeriv_cutoff_le` at
`Q = 1`) give `‖∇^n (ā η_0^ā∇H^ā)_j‖ ≤ c r^{-1-n}` for `n ≤ 2`, the field is supported in
`B_{κr}`, `κ = |K|√2 + 1` (`p427_quad_le_mem_originBall`, `b = 2`), so
`‖g_j‖_{H²(B_{κr})} ≤ C r^{-3}` (`p427_integerSobolevTestNorm_le`), and (4.149) at `L = κr`
(`p427_step2_field`) gives `O_s(C₀ L³ C r^{-3}) = O_s(C)`.

Field-parametric form (for (6.16)): the correctors of `S.doubleHalf` are replaced by a
random field `F` with the conclusion of `p427_step2_field` (constant `C₀`) as hypothesis;
`p427_step2_ball_term` is the case `F = ∇φ_e`. -/
theorem p427_step2_ball_term_of_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ}
    (K : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (F : CoefficientField 2 Λ → Vec 2 → Vec 2),
        (∀ L : ℝ, 1 ≤ L → ∀ g : Vec 2 → Vec 2,
          (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) → ∀ N : ℝ, 0 < N →
          (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * F w x j|) s (C₀ * L ^ 3 * N)) →
        ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R : ℝ, 1 ≤ r → r ≤ R →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (p427PartCutoff r 0) x *
            dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
              (F w x)|) s θ := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨B, hB0, hB⟩ := p427_norm_iteratedFDeriv_cutoff_le contDiff_p427PartChi
    (fun v hv => p427PartChi_eq_zero hv) 1 2
  choose Cm hCm0 hCm using fun m : ℕ => estimate_4_155_adapted m (4 * B)
  set κ : ℝ := |K| * Real.sqrt 2 + 1 with hκ
  have hκ1 : 1 ≤ κ := by
    have := mul_nonneg (abs_nonneg K) (Real.sqrt_nonneg 2)
    linarith
  set K₁ : ℝ := |K| + 1 with hK₁
  have hK₁ : 1 ≤ K₁ := by linarith [abs_nonneg K]
  set c : ℝ := 2 * Λ * (2 * K₁) * (Cm 0 + Cm 1 + Cm 2) * K₁ ^ 2 + 1 with hc
  have hCs : 0 ≤ Cm 0 + Cm 1 + Cm 2 := by linarith [hCm0 0, hCm0 1, hCm0 2]
  have hc0 : 0 < c := by positivity
  have hT0 := p427TestConst_nonneg 2 2
  refine ⟨C₀ * κ ^ 3 * (p427TestConst 2 2 * c + 1), by positivity, ?_⟩
  intro P hP S Fw hFw Q hQ hQ1 hQK hQiK r R hr hrR
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  set L : ℝ := κ * r with hL
  have hrL : r ≤ L := by nlinarith
  have hL1 : 1 ≤ L := hr.trans hrL
  set χr : ℝ → ℝ := fun v => p427PartChi (v / r ^ 2) with hχr
  have hχs : ContDiff ℝ ∞ χr := contDiff_p427PartChi.comp (contDiff_id.div_const _)
  have hcut : p427Cutoff Q (p427PartCutoff r 0) = p427Cutoff Q χr := rfl
  have hA : ∀ i j, |S.homogenized i j| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  -- the field `η_0^ā ∇H^ā` and its derivatives, (4.155^ā) with `ρ' = 0`
  set η : Vec 2 → ℝ := p427Cutoff 1 χr with hη
  have hηs : ContDiff ℝ ∞ η := hχs.comp (contDiff_p427Quad 1)
  have hstep : p427StepCutoff Q η = p427Cutoff Q χr := funext fun x => by
    simp [p427StepCutoff, hη, p427Cutoff, p427Quad]
  have hηb : ∀ j ≤ 2, ∀ y ∈ (univ : Set (Vec 2)), ‖iteratedFDeriv ℝ j η y‖ ≤
      4 * B * r⁻¹ ^ j := fun j hj y _ => by
    have h := hB 1 (p427_norm_mulVecCLM_inv_one_le.trans (by norm_num)) r hr0 j hj y
    have h2 : (2 : ℝ) ^ j ≤ 4 := by
      calc (2 : ℝ) ^ j ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hj
        _ = 4 := by norm_num
    calc ‖iteratedFDeriv ℝ j η y‖ ≤ B * (r⁻¹ * (|(1 : ℝ)| + 1)) ^ j := h
      _ = B * 2 ^ j * r⁻¹ ^ j := by rw [mul_pow]; norm_num; ring
      _ ≤ B * 4 * r⁻¹ ^ j := by gcongr
      _ = 4 * B * r⁻¹ ^ j := by ring
  have hH := p427_contDiff_heatPotential (d := 2) hr0 hrR
  have hHa : ContDiff ℝ ∞ (p427AdaptedHeatPotential Q r R) := by
    have e : p427AdaptedHeatPotential Q r R =
        fun z => |Q.det|⁻¹ * p427HeatPotential r R (Q⁻¹ *ᵥ z) :=
      funext fun z => p427AdaptedHeatPotential_eq Q r R z
    rw [e]
    exact contDiff_const.mul (hH.comp (p427MulVecCLM Q⁻¹).contDiff)
  have hgH : ContDiff ℝ ∞ (gradient (p427AdaptedHeatPotential Q r R)) := by
    rw [p427_gradient_eq]
    exact (p427GradEval 2).contDiff.comp (hHa.fderiv_right (m := ∞) le_rfl)
  set F : Vec 2 → Vec 2 := fun y => p427StepCutoff Q η y •
    gradient (p427AdaptedHeatPotential Q r R) y with hFdef
  have hFs : ContDiff ℝ ∞ F := by
    rw [hFdef, hstep]
    exact (hχs.comp (contDiff_p427Quad Q)).smul hgH
  have hM : ‖p427MulVecCLM (|Q.det|⁻¹ • (Q⁻¹).transpose)‖ ≤ 2 * K₁ := by
    have h := p427_norm_mulVecCLM_detInvTranspose_le Q hQ1
    have hk : ‖p427MulVecCLM Q⁻¹‖ ≤ K₁ := hQiK.trans ((le_abs_self K).trans (by linarith))
    calc _ ≤ ((2 : ℕ) : ℝ) * ‖p427MulVecCLM Q⁻¹‖ := h
      _ ≤ 2 * K₁ := by push_cast; linarith
  have hFb : ∀ n ≤ 2, ∀ y, ‖iteratedFDeriv ℝ n F y‖ ≤
      2 * K₁ * (Cm 0 + Cm 1 + Cm 2) * K₁ ^ 2 * r⁻¹ * r⁻¹ ^ n := by
    intro n hn y
    have h := hCm n Q r R r 0 hr0 hrR le_rfl η hηs univ (fun j hj y hy => hηb j (hj.trans hn)
      y hy) (fun y _ => by rw [sq, zero_mul]; exact p427_euclideanSq_nonneg y) y (mem_univ _)
    have hk : ‖p427MulVecCLM Q⁻¹‖ ≤ K₁ := hQiK.trans ((le_abs_self K).trans (by linarith))
    have hkn : ‖p427MulVecCLM Q⁻¹‖ ^ n ≤ K₁ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hk n).trans (pow_le_pow_right₀ hK₁ hn)
    have hCn : Cm n ≤ Cm 0 + Cm 1 + Cm 2 := by
      interval_cases n <;> linarith [hCm0 0, hCm0 1, hCm0 2]
    have hexp : Real.exp (-(0 : ℝ) ^ 2 / (8 * R ^ 2)) = 1 := by simp
    rw [hexp, mul_one] at h
    refine h.trans ?_
    calc ‖p427MulVecCLM (|Q.det|⁻¹ • (Q⁻¹).transpose)‖ *
          (Cm n * r⁻¹ ^ (n + 1) * ‖p427MulVecCLM Q⁻¹‖ ^ n)
        ≤ (2 * K₁) * ((Cm 0 + Cm 1 + Cm 2) * r⁻¹ ^ (n + 1) * K₁ ^ 2) :=
          mul_le_mul hM (mul_le_mul (mul_le_mul_of_nonneg_right hCn (by positivity)) hkn
            (by positivity) (mul_nonneg hCs (by positivity))) (mul_nonneg (mul_nonneg (hCm0 n)
            (by positivity)) (by positivity)) (by linarith)
      _ = _ := by ring
  -- the test field `ā(η_0^ā ∇H^ā)`
  set g : Vec 2 → Vec 2 := fun x j => p427FieldTest S.homogenized F j x with hg
  have hprops := fun j => p427_fieldTest_props hΛ0.le hA hFs j
  have hsuppF : ∀ x, p427Cutoff Q χr x = 0 → ∀ j, g x j = 0 := fun x hx j => by
    simp [hg, p427FieldTest, hFdef, hstep, hx]
  have hsuppC : tsupport (p427Cutoff Q χr) ⊆ originBall 2 L := by
    have h : tsupport (p427Cutoff Q χr) ⊆ {x | p427Quad Q x ≤ r ^ 2 * 2} :=
      closure_minimal (fun x hx => by
          by_contra hlt
          have hlt' : ¬ p427Quad Q x ≤ r ^ 2 * 2 := hlt
          refine hx (p427PartChi_eq_zero ?_)
          rw [le_div_iff₀ (by positivity)]
          linarith [not_le.mp hlt', pow_pos hr0 2])
        (isClosed_le (contDiff_p427Quad Q).continuous continuous_const)
    exact h.trans fun z hz => p427_quad_le_mem_originBall hQ hQK hr0 hz
  have htsupp : ∀ j, tsupport (fun x => g x j) ⊆ originBall 2 L := fun j =>
    (closure_mono (s := Function.support fun x => g x j)
      (t := Function.support (p427Cutoff Q χr)) fun x hx h0 =>
        (Function.mem_support.mp hx) (hsuppF x h0 j)).trans hsuppC
  have htest : ∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j) := fun j =>
    ⟨(hprops j).1, p427_isCompact_of_subset_originBall (isClosed_tsupport _) (htsupp j),
      htsupp j⟩
  -- the `H²` bound
  set N : ℝ := (p427TestConst 2 2 * c + 1) * r⁻¹ ^ 3 with hN
  have hN0 : 0 < N := by positivity
  have hnorm : ∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N := by
    intro j
    have hd : ∀ n ≤ 2, ∀ y, ‖iteratedFDeriv ℝ n (fun x => g x j) y‖ ≤ c * r⁻¹ * r⁻¹ ^ n := by
      intro n hn y
      have h1 := (hprops j).2 n y
      have h2 := hFb n hn y
      calc ‖iteratedFDeriv ℝ n (fun x => g x j) y‖
          ≤ ((2 : ℕ) : ℝ) * Λ * ‖iteratedFDeriv ℝ n F y‖ := h1
        _ ≤ 2 * Λ * (2 * K₁ * (Cm 0 + Cm 1 + Cm 2) * K₁ ^ 2 * r⁻¹ * r⁻¹ ^ n) := by
            push_cast
            gcongr
        _ = (c - 1) * r⁻¹ * r⁻¹ ^ n := by rw [hc]; ring
        _ ≤ c * r⁻¹ * r⁻¹ ^ n := by gcongr; linarith
    have h := p427_integerSobolevTestNorm_le (d := 2) 2 hr0 hrL (by positivity : 0 ≤ c * r⁻¹)
      (hprops j).1 hd
    refine h.trans ?_
    calc p427TestConst 2 2 * (c * r⁻¹) * r⁻¹ ^ 2 = (p427TestConst 2 2 * c) * r⁻¹ ^ 3 := by
          ring
      _ ≤ N := by rw [hN]; gcongr; linarith
  have hmain := hFw L hL1 g htest N hN0 hnorm
  have hθ : C₀ * L ^ 3 * N = C₀ * κ ^ 3 * (p427TestConst 2 2 * c + 1) := by
    rw [hL, hN]
    field_simp
  rw [hθ] at hmain
  have hpt : ∀ w, (∫ x, p427Cutoff Q (p427PartCutoff r 0) x *
      dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
        (Fw w x)) =
      ∫ x, ∑ j, g x j * Fw w x j := fun w =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hcut, hg, p427FieldTest, hFdef, hstep, dot, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  simp only [hpt]
  exact hmain

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.154^ā) at `k = 0`, the ball piece:
`p427_step2_ball_term_of_field` for the correctors of `S.doubleHalf` (the hypothesis on the field
from `p427_step2_field`). -/
theorem p427_step2_ball_term {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R : ℝ, 1 ≤ r → r ≤ R →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (p427PartCutoff r 0) x *
            dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
              ((S.doubleHalf.corrector e).grad w x)|) s θ := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step2_ball_term_of_field hΛ K hC₀
  exact ⟨θ, hθ, fun P hP S e he => h P hP S _ (hF P hP S e he)⟩

/-! ## (4.157^ā) per term -/

/-- The row functional `L ↦ Σ_i A_{ji} L(e_i)` of the test field `A∇f`. -/
private def p427StepRowCLM (A : Mat d) (j : Fin d) : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, A j i • ContinuousLinearMap.apply ℝ ℝ (unitVector i)

private theorem p427TestField_eq_rowCLM (A : Mat d) (f : Vec d → ℝ) (j : Fin d) :
    p427TestField A f j = p427StepRowCLM A j ∘ fderiv ℝ f := by
  funext x
  simp [p427TestField, p427StepRowCLM, coordinateDerivative]

private theorem p427_norm_stepRowCLM_le {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ i j, |A i j| ≤ Λ) (j : Fin d) : ‖p427StepRowCLM A j‖ ≤ d * Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
  have hu : ∀ i : Fin d, ‖(unitVector i : Vec d)‖ ≤ 1 := fun i => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hki : k = i <;> simp [unitVector, hki]
  have h : p427StepRowCLM A j L = ∑ i, A j i * L (unitVector i) := by
    simp [p427StepRowCLM]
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

/-- `G^ā` is smooth where `|Q⁻¹x|² > 0`. -/
theorem p427_contDiffAt_green (Q : Mat 2) {x : Vec 2} (hx : 0 < p427Quad Q x) :
    ContDiffAt ℝ ∞ (p427Green Q) x := by
  unfold p427Green
  exact contDiffAt_const.mul ((contDiff_p427Quad Q).contDiffAt.log hx.ne')

/-- `H^ā` is smooth. -/
theorem p427_contDiff_adaptedHeatPotential (Q : Mat 2) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ContDiff ℝ ∞ (p427AdaptedHeatPotential Q r R) := by
  have e : p427AdaptedHeatPotential Q r R =
      fun z => |Q.det|⁻¹ * p427HeatPotential r R (Q⁻¹ *ᵥ z) :=
    funext fun z => p427AdaptedHeatPotential_eq Q r R z
  rw [e]
  exact contDiff_const.mul ((p427_contDiff_heatPotential hr hrR).comp
    (p427MulVecCLM Q⁻¹).contDiff)

/-- Departure from the printed proof (erratum E-4.27-S6), item 3: **the field of Step 3**
(pp. 184–185, in the metric of `ā`): for a smooth profile `η̂` vanishing on `(-∞, a)` and
`[b, ∞)`, `a > 0`, the components `g_j = η_ρ^ā (A∇(G^ā − H^ā))_j` are smooth and, for `n ≤ 2`,
`r² ≤ 4aρ²`, `r ≤ ρ ≤ 2R`,
`‖∇^n g_j‖ ≤ c ((ρ/r)² r^{-1} exp(−(a/16)(ρ/r)²) + 4R^{-1}) ρ^{-n}`: Leibniz' rule
(`p427_norm_iteratedFDeriv_mul_le_on`, on `|Q⁻¹x|² > aρ²/2`), (4.152^ā) at the scale `ρ`
(`p427_norm_iteratedFDeriv_cutoff_le`) and (4.158^ā) on `|Q⁻¹x| ⩾ r/2`
(`estimate_4_158_half_adapted`) on the support `|Q⁻¹x|² ≥ aρ² ≥ r²/4`; this is the printed
`‖∇^m(η_k(∇G − ∇H))‖ ≤ C r^{-(m+1)} exp(−c2^{2k}) + C R^{-1}(r2^k)^{-m}` with `c = a/16`. -/
theorem estimate_4_157_field {Λ : ℝ} (hΛ : 0 ≤ Λ) {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q : Mat 2), 1 ≤ |Q.det| → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ A : Mat 2, (∀ i j, |A i j| ≤ Λ) → ∀ r R ρ : ℝ, 0 < r → r ≤ R → r ≤ ρ →
        r ^ 2 ≤ 4 * (ρ ^ 2 * a) → ρ ≤ 2 * R → ∀ j : Fin 2,
          ContDiff ℝ ∞ (fun x => p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            p427TestField A (p427Green Q - p427AdaptedHeatPotential Q r R) j x) ∧
          ∀ n ≤ 2, ∀ y : Vec 2,
            ‖iteratedFDeriv ℝ n (fun x => p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
              p427TestField A (p427Green Q - p427AdaptedHeatPotential Q r R) j x) y‖ ≤
              c * ((ρ / r) ^ 2 * r⁻¹ * Real.exp (-(a / 16) * (ρ / r) ^ 2) + 4 * R⁻¹) *
                ρ⁻¹ ^ n := by
  obtain ⟨B, hB0, hB⟩ := p427_norm_iteratedFDeriv_cutoff_le hη h1 K 2
  choose C8 hC80 hC8 using fun n : ℕ => estimate_4_158_half_adapted (n + 1) (by omega)
  set K₁ : ℝ := |K| + 1 with hK₁def
  have hK₁ : 1 ≤ K₁ := by linarith [abs_nonneg K]
  have hCs : 0 ≤ C8 0 + C8 1 + C8 2 := by linarith [hC80 0, hC80 1, hC80 2]
  have hK₁0 : 0 < K₁ := by linarith
  set Cs : ℝ := C8 0 + C8 1 + C8 2 with hCsdef
  set c₁ : ℝ := 2 * Λ * Cs * K₁ ^ 3 + 1 with hc₁
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  refine ⟨4 * (B * K₁ ^ 2 + 1) * c₁, by positivity, ?_⟩
  intro Q hQ1 hQiK A hA r R ρ hr hrR hrρ hra hρR j
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hR0 : 0 < R := hr.trans_le hrR
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hk : ‖p427MulVecCLM Q⁻¹‖ ≤ K₁ := hQiK.trans ((le_abs_self K).trans (by linarith))
  set p : Vec 2 → ℝ := p427Cutoff Q (fun v => η (v / ρ ^ 2)) with hp
  set Gd : Vec 2 → ℝ := p427Green Q - p427AdaptedHeatPotential Q r R with hGd
  set U : Set (Vec 2) := {x | ρ ^ 2 * a / 2 < p427Quad Q x} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (contDiff_p427Quad Q).continuous
  have hHa := p427_contDiff_adaptedHeatPotential Q hr hrR
  have hGdAt : ∀ x ∈ U, ContDiffAt ℝ ∞ Gd x := fun x hx =>
    (p427_contDiffAt_green Q (lt_of_le_of_lt (by positivity) hx)).sub hHa.contDiffAt
  have hps : ContDiff ℝ ∞ p := (hη.comp (contDiff_id.div_const _)).comp (contDiff_p427Quad Q)
  have hsupp := p427_tsupport_cutoff_subset h0 h1 Q hρ
  have hpU : tsupport p ⊆ U := fun x hx => by
    have : ρ ^ 2 * a ≤ p427Quad Q x := (hsupp hx).1
    have hpos : 0 < ρ ^ 2 * a := by positivity
    show ρ ^ 2 * a / 2 < p427Quad Q x
    linarith
  have hrow := p427TestField_eq_rowCLM A Gd j
  have hKU : ContDiffOn ℝ ∞ (p427TestField A Gd j) U := fun x hx => by
    rw [hrow]
    exact ((p427StepRowCLM A j).contDiff.contDiffAt.comp x
      ((hGdAt x hx).fderiv_right (m := ∞) le_rfl)).contDiffWithinAt
  obtain ⟨hsm, hbd⟩ := p427_norm_iteratedFDeriv_mul_le_on hUo hps hpU hKU
  refine ⟨hsm, fun n hn y => ?_⟩
  set E : ℝ := Real.exp (-(a / 16) * (ρ / r) ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set BK : ℝ := c₁ * ((ρ / r) ^ 2 * r⁻¹ * E + 4 * R⁻¹) with hBK
  have hpb : ∀ n ≤ 2, ∀ y, ‖iteratedFDeriv ℝ n p y‖ ≤ B * K₁ ^ 2 * ρ⁻¹ ^ n := fun n hn y => by
    refine (hB Q hQiK ρ hρ n hn y).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ hn) (by positivity)
  have hKb : ∀ n ≤ 2, ∀ y ∈ tsupport p, ‖iteratedFDeriv ℝ n (p427TestField A Gd j) y‖ ≤
      BK * ρ⁻¹ ^ n := by
    intro n hn y hy
    have hyq : ρ ^ 2 * a ≤ p427Quad Q y := (hsupp hy).1
    have hyU : y ∈ U := hpU hy
    have hGy := hGdAt y hyU
    have hry : r ^ 2 ≤ 4 * p427Quad Q y := by linarith
    have h1' : ‖iteratedFDeriv ℝ n (p427TestField A Gd j) y‖ ≤
        2 * Λ * ‖iteratedFDeriv ℝ (n + 1) Gd y‖ := by
      rw [hrow]
      refine ((p427StepRowCLM A j).norm_iteratedFDeriv_comp_left (x := y) (n := n)
        (hGy.fderiv_right (m := ∞) le_rfl) (WithTop.coe_le_coe.mpr le_top)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      have := p427_norm_stepRowCLM_le hΛ hA j
      push_cast at this
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have hsub : iteratedFDeriv ℝ (n + 1) Gd y = iteratedFDeriv ℝ (n + 1) (p427Green Q) y -
        iteratedFDeriv ℝ (n + 1) (p427AdaptedHeatPotential Q r R) y :=
      iteratedFDeriv_sub_apply (i := n + 1)
        ((p427_contDiffAt_green Q (lt_of_lt_of_le (by positivity) hyq)).of_le
          (WithTop.coe_le_coe.mpr le_top))
        (hHa.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have h158 := hC8 n Q r R hr hrR y hry
    rw [← hsub] at h158
    have hD : |Q.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
    have hexp : Real.exp (-p427Quad Q y / (16 * r ^ 2)) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.mpr ?_
      have h16 : a / 16 * (ρ / r) ^ 2 = ρ ^ 2 * a / (16 * r ^ 2) := by
        rw [div_pow, div_mul_div_comm, mul_comm a]
      have hd : ρ ^ 2 * a / (16 * r ^ 2) ≤ p427Quad Q y / (16 * r ^ 2) :=
        div_le_div_of_nonneg_right hyq (by positivity)
      rw [neg_div, neg_mul, h16]
      linarith
    have hCn : C8 n ≤ Cs := by
      rw [hCsdef]
      interval_cases n <;> linarith [hC80 0, hC80 1, hC80 2]
    have hkn : ‖p427MulVecCLM Q⁻¹‖ ^ (n + 1) ≤ K₁ ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) hk _).trans (pow_le_pow_right₀ hK₁ (by omega))
    -- the two scale conversions
    have hR : R⁻¹ ≤ 2 * ρ⁻¹ := by
      rw [show (2 : ℝ) * ρ⁻¹ = (ρ / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    have hRn : R⁻¹ ^ (n + 1) ≤ 4 * R⁻¹ * ρ⁻¹ ^ n := by
      have h2 : R⁻¹ ^ n ≤ (2 * ρ⁻¹) ^ n := pow_le_pow_left₀ (by positivity) hR n
      have h4 : (2 : ℝ) ^ n ≤ 4 := by
        calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
          _ = 4 := by norm_num
      calc R⁻¹ ^ (n + 1) = R⁻¹ ^ n * R⁻¹ := pow_succ _ _
        _ ≤ (2 * ρ⁻¹) ^ n * R⁻¹ := by gcongr
        _ = 2 ^ n * ρ⁻¹ ^ n * R⁻¹ := by rw [mul_pow]
        _ ≤ 4 * ρ⁻¹ ^ n * R⁻¹ := by gcongr
        _ = _ := by ring
    have hrn : r⁻¹ ^ (n + 1) ≤ (ρ / r) ^ 2 * r⁻¹ * ρ⁻¹ ^ n := by
      have hq : 1 ≤ ρ / r := by rw [le_div_iff₀ hr]; linarith
      have e : (ρ / r) ^ n * r⁻¹ * ρ⁻¹ ^ n = r⁻¹ ^ (n + 1) := by
        rw [div_eq_mul_inv, mul_pow, pow_succ]
        have h1 : ρ ^ n * ρ⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow]
        linear_combination (r⁻¹ ^ n * r⁻¹) * h1
      rw [← e]
      gcongr
    have hmain : ‖iteratedFDeriv ℝ (n + 1) Gd y‖ ≤
        Cs * K₁ ^ 3 * ((ρ / r) ^ 2 * r⁻¹ * E + 4 * R⁻¹) * ρ⁻¹ ^ n := by
      refine h158.trans ?_
      have hin : C8 n * r⁻¹ ^ (n + 1) * Real.exp (-p427Quad Q y / (16 * r ^ 2)) +
          C8 n * R⁻¹ ^ (n + 1) ≤
            Cs * ((ρ / r) ^ 2 * r⁻¹ * ρ⁻¹ ^ n) * E + Cs * (4 * R⁻¹ * ρ⁻¹ ^ n) :=
        add_le_add (mul_le_mul (mul_le_mul hCn hrn (by positivity) hCs) hexp
          (by positivity) (by positivity)) (mul_le_mul hCn hRn (by positivity) hCs)
      have hin0 : 0 ≤ C8 n * r⁻¹ ^ (n + 1) * Real.exp (-p427Quad Q y / (16 * r ^ 2)) +
          C8 n * R⁻¹ ^ (n + 1) :=
        add_nonneg (mul_nonneg (mul_nonneg (hC80 n) (by positivity)) (Real.exp_pos _).le)
          (mul_nonneg (hC80 n) (by positivity))
      calc |Q.det|⁻¹ * ((C8 n * r⁻¹ ^ (n + 1) * Real.exp (-p427Quad Q y / (16 * r ^ 2)) +
            C8 n * R⁻¹ ^ (n + 1)) * ‖p427MulVecCLM Q⁻¹‖ ^ (n + 1))
          ≤ 1 * ((Cs * ((ρ / r) ^ 2 * r⁻¹ * ρ⁻¹ ^ n) * E + Cs * (4 * R⁻¹ * ρ⁻¹ ^ n)) *
            K₁ ^ 3) :=
            mul_le_mul hD (mul_le_mul hin hkn (by positivity) (by positivity))
              (mul_nonneg hin0 (by positivity)) zero_le_one
        _ = _ := by ring
    refine h1'.trans ?_
    calc 2 * Λ * ‖iteratedFDeriv ℝ (n + 1) Gd y‖
        ≤ 2 * Λ * (Cs * K₁ ^ 3 *
            ((ρ / r) ^ 2 * r⁻¹ * E + 4 * R⁻¹) * ρ⁻¹ ^ n) := by gcongr
      _ ≤ BK * ρ⁻¹ ^ n := by
          rw [hBK, hc₁]
          have hX : 0 ≤ ((ρ / r) ^ 2 * r⁻¹ * E + 4 * R⁻¹) * ρ⁻¹ ^ n := by positivity
          nlinarith
  have hBK0 : 0 ≤ BK := by rw [hBK]; positivity
  refine (hbd (M := 2) (Bp := B * K₁ ^ 2) (BK := BK) (by positivity) hBK0 hρ hpb hKb n hn
    y).trans ?_
  have h4 : (2 : ℝ) ^ n ≤ 4 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
      _ = 4 := by norm_num
  have hρn : 0 ≤ ρ⁻¹ ^ n := by positivity
  calc 2 ^ n * (B * K₁ ^ 2) * BK * ρ⁻¹ ^ n
      ≤ 4 * (B * K₁ ^ 2 + 1) * BK * ρ⁻¹ ^ n := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hBK0) hρn
        exact mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = _ := by rw [hBK]; ring

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.157^ā) per term** (Step 3): for `s ∈ (0, 2)` and a smooth profile `η̂` vanishing on `(-∞, a)` and `[b, ∞)`,
`a > 0`, there is `θ(s, Λ, η̂, K)` such that for every law, datum `S`, `|e| ≤ 1`, `Q` with
`|det Q| ≥ 1`, `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, `1 ≤ r ≤ R` and every scale `ρ` with `r ≤ ρ ≤ 2R`
and `r² ≤ 4aρ²` (`ρ = r2^k`, `1 ≤ k ≤ k*`),
`∫ η_ρ^ā ā(∇G^ā − ∇H^ā) · ∇φ_e = O_s(θ ((ρ/r)³ exp(−(a/16)(ρ/r)²) + ρ/R))`, the printed
`O_s(C 2^{3k} exp(−c2^{2k}) + C R^{-1} r2^k)` with `c = a/16`. Proof: the test field is
supported in `B_{κρ}` (`p427_quad_le_mem_originBall`), `‖g_j‖_{H²(B_{κρ})} ≤ C r^{-3}
exp(−(a/16)(ρ/r)²) + C R^{-1}ρ^{-2}` (`estimate_4_157_field`, `p427_integerSobolevTestNorm_le`),
and (4.149) at `L = κρ` (`p427_step2_field`) multiplies by `C L³`: the factor `(ρ/r)³ = 2^{3k}`
of the print.

Field-parametric form (for (6.16)): the correctors of `S.doubleHalf` are replaced by a
random field `F` with the conclusion of `p427_step2_field` (constant `C₀`) as hypothesis;
`p427_step3_term` is the case `F = ∇φ_e`. -/
theorem p427_step3_term_of_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ}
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
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R ρ : ℝ, 1 ≤ r → r ≤ R → r ≤ ρ →
          r ^ 2 ≤ 4 * (ρ ^ 2 * a) →
          ρ ≤ 2 * R →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
              gradient (p427AdaptedHeatPotential Q r R) x))
              (F w x)|) s
            (θ * ((ρ / r) ^ 3 * Real.exp (-(a / 16) * (ρ / r) ^ 2) + ρ / R)) := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨c, hc, h157⟩ := estimate_4_157_field hΛ0.le ha hη h0 h1 K
  set κ : ℝ := |K| * Real.sqrt b + 1 with hκ
  have hκ1 : 1 ≤ κ := by
    have := mul_nonneg (abs_nonneg K) (Real.sqrt_nonneg b)
    linarith
  have hT0 := p427TestConst_nonneg 2 2
  set Θ : ℝ := C₀ * κ ^ 3 * ((p427TestConst 2 2 + 1) * c) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  refine ⟨4 * Θ, by positivity, ?_⟩
  intro P hP S Fw hFw Q hQ hQ1 hQK hQiK r R ρ hr hrR hrρ hra hρR
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  have hρ0 : 0 < ρ := hr0.trans_le hrρ
  have hR0 : 0 < R := hr0.trans_le hrR
  set L : ℝ := κ * ρ with hL
  have hρL : ρ ≤ L := by nlinarith
  have hL1 : 1 ≤ L := hr.trans (hrρ.trans hρL)
  set ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2) with hηρ
  have hA : ∀ i j, |S.homogenized i j| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  set Gd : Vec 2 → ℝ := p427Green Q - p427AdaptedHeatPotential Q r R with hGd
  set E : ℝ := Real.exp (-(a / 16) * (ρ / r) ^ 2) with hE
  set g : Vec 2 → Vec 2 := fun x j => p427Cutoff Q ηρ x * p427TestField S.homogenized Gd j x
    with hg
  have hprops := fun j => h157 Q hQ1 hQiK S.homogenized hA r R ρ hr0 hrR hrρ hra hρR j
  have hsupp : tsupport (p427Cutoff Q ηρ) ⊆ originBall 2 L := fun z hz =>
    p427_quad_le_mem_originBall hQ hQK hρ0 (p427_tsupport_cutoff_subset h0 h1 Q hρ0 hz).2
  have htest : ∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j) := fun j => by
    have hs : tsupport (fun x => g x j) ⊆ originBall 2 L :=
      (tsupport_mul_subset_left).trans hsupp
    exact ⟨(hprops j).1, p427_isCompact_of_subset_originBall (isClosed_tsupport _) hs, hs⟩
  set X : ℝ := (ρ / r) ^ 2 * r⁻¹ * E + 4 * R⁻¹ with hX
  have hX0 : 0 < X := by positivity
  set N : ℝ := (p427TestConst 2 2 + 1) * (c * X) * ρ⁻¹ ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hnorm : ∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N := by
    intro j
    have h := p427_integerSobolevTestNorm_le (d := 2) 2 hρ0 hρL (by positivity : 0 ≤ c * X)
      (hprops j).1 (hprops j).2
    refine h.trans ?_
    rw [hN]
    gcongr
    linarith
  have hmain := hFw L hL1 g htest N hN0 hnorm
  have hθ : C₀ * L ^ 3 * N = Θ * ((ρ / r) ^ 3 * E + 4 * (ρ / R)) := by
    rw [hL, hN, hX, hΘ]
    field_simp
  have hle : Θ * ((ρ / r) ^ 3 * E + 4 * (ρ / R)) ≤
      4 * Θ * ((ρ / r) ^ 3 * E + ρ / R) := by
    have h3 : 0 ≤ (ρ / r) ^ 3 * E := by positivity
    have h4 : 0 ≤ ρ / R := by positivity
    nlinarith
  rw [hθ] at hmain
  have hpt : ∀ w, (∫ x, p427Cutoff Q ηρ x *
      dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
        gradient (p427AdaptedHeatPotential Q r R) x)) (Fw w x)) =
      ∫ x, ∑ j, g x j * Fw w x j := fun w =>
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : p427Cutoff Q ηρ x = 0
      · simp [hg, hx]
      have hq : 0 < p427Quad Q x := by
        by_contra hq
        exact hx (h0 _ (by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [not_lt.mp hq]))
      have hGx : DifferentiableAt ℝ (p427Green Q) x :=
        (p427_contDiffAt_green Q hq).differentiableAt (by simp)
      have hHx : DifferentiableAt ℝ (p427AdaptedHeatPotential Q r R) x :=
        (p427_contDiff_adaptedHeatPotential Q hr0 hrR).differentiable (by simp) x
      have hfd : fderiv ℝ Gd x = fderiv ℝ (p427Green Q) x -
          fderiv ℝ (p427AdaptedHeatPotential Q r R) x := fderiv_sub hGx hHx
      simp only [hg, p427TestField, coordinateDerivative, hfd, gradient, dot, Matrix.mulVec,
        dotProduct, Pi.sub_apply, FunLike.coe_sub, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  simp only [hpt]
  exact hmain.mono_scale hle

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.157^ā) for one term:
`p427_step3_term_of_field` for the correctors of `S.doubleHalf` (the hypothesis on the field
from `p427_step2_field`). -/
theorem p427_step3_term {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R ρ : ℝ, 1 ≤ r → r ≤ R → r ≤ ρ →
          r ^ 2 ≤ 4 * (ρ ^ 2 * a) →
          ρ ≤ 2 * R →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
              gradient (p427AdaptedHeatPotential Q r R) x))
              ((S.doubleHalf.corrector e).grad w x)|) s
            (θ * ((ρ / r) ^ 3 * Real.exp (-(a / 16) * (ρ / r) ^ 2) + ρ / R)) := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step3_term_of_field hΛ ha hη h0 h1 K hC₀
  exact ⟨θ, hθ, fun P hP S e he => h P hP S _ (hF P hP S e he)⟩

/-! ## The sum of Step 3 -/

/-- The two elementary sums of Step 3: `Σ_{k<n} (2^{k+1})³ exp(−2^{2(k+1)}/256) ≤ 6·256³` (from
`e^x ≥ x³/6`) and `Σ_{k<n} 2^{k+1} ≤ 2^{n+1}`. -/
theorem p427_step3_geom_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (k + 1)) ^ 3 *
        Real.exp (-(1 / 16 / 16) * ((2 : ℝ) ^ (k + 1)) ^ 2) ≤ 6 * 256 ^ 3 ∧
      ∑ k ∈ Finset.range n, (2 : ℝ) ^ (k + 1) ≤ 2 * 2 ^ n := by
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1)) ^ 3 *
      Real.exp (-(1 / 16 / 16) * ((2 : ℝ) ^ (k + 1)) ^ 2) ≤ 6 * 256 ^ 3 * (1 / 8) ^ (k + 1) := by
    intro k
    set t : ℝ := (2 : ℝ) ^ (k + 1) with ht
    have ht0 : 0 < t := by positivity
    have hx : 0 ≤ t ^ 2 / 256 := by positivity
    have he := Real.pow_div_factorial_le_exp (x := t ^ 2 / 256) hx 3
    have h8 : (1 / 8 : ℝ) ^ (k + 1) = (t ^ 3)⁻¹ := by
      rw [ht, ← pow_mul, show (1 / 8 : ℝ) = (2 ^ 3)⁻¹ by norm_num, inv_pow, ← pow_mul,
        mul_comm]
    rw [h8, show -(1 / 16 / 16) * t ^ 2 = -(t ^ 2 / 256) by ring, Real.exp_neg]
    have hE := Real.exp_pos (t ^ 2 / 256)
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    have e3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [e3] at he
    have : t ^ 3 * (t ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    calc t ^ 3 = 6 * 256 ^ 3 * (t ^ 3)⁻¹ * ((t ^ 2 / 256) ^ 3 / 6) := by
          field_simp
      _ ≤ 6 * 256 ^ 3 * (t ^ 3)⁻¹ * Real.exp (t ^ 2 / 256) := by gcongr
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 8 : ℝ) ^ (k + 1) ≤ 1 := by
    intro n
    have e : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 8 : ℝ) ^ (k + 1) = (1 - (1 / 8) ^ n) / 7 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [e]
    have : 0 ≤ (1 / 8 : ℝ) ^ n := by positivity
    linarith
  have hpow : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 : ℝ) ^ (k + 1) = 2 * 2 ^ n - 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  refine ⟨?_, by rw [hpow]; linarith⟩
  calc _ ≤ ∑ k ∈ Finset.range n, 6 * 256 ^ 3 * (1 / 8 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 6 * 256 ^ 3 * ∑ k ∈ Finset.range n, (1 / 8 : ℝ) ^ (k + 1) := by rw [Finset.mul_sum]
    _ ≤ 6 * 256 ^ 3 * 1 := by gcongr; exact hgeom n
    _ = 6 * 256 ^ 3 := mul_one _

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.157^ā)**, the sum of Step 3 over
`k ∈ {1, …, k*}` (p. 185), for the partition of `p427PartCutoff` (`η_k = η̂(·/(r2^k)²)`,
support parameter `a = 1/16` (the printed `A_k`), so `c = a/16 = 1/256` and
`|Q⁻¹x|² ≥ a(r2^k)² ≥ r²/4` for every `k ≥ 1`): for `s ∈ [1, 2)` there is `θ(s, Λ, K)` such that for
`1 ≤ r ≤ R` and `r2^{k*} ≤ 2R`,
`Σ_{k=1}^{k*} |∫ η_k^ā ā(∇G^ā − ∇H^ā) · ∇φ_e| = O_s(θ)`.

Filled gap (Proposition 4.27, Step 3, pp. 184–185): the print
sums the bound `O_s(C 2^{3k} exp(−c2^{2k}) + C R^{−1} r2^k)` over `k ∈ {1, …, k*}` by Lemma A.4
without the two sums: `2^{3k} exp(−c4^k) ⩽ (6/c³) 8^{−k}` (`e^x ⩾ x³/6`) and
`Σ_{k⩽k*} r2^k/R ⩽ 4` (`r2^{k*} ⩽ 2R`). In the metric of `ā` (erratum
E-4.27-S6), `c = a/16` with the cutoff support `|Q⁻¹x|² ⩾ a(r2^k)²`, `a = 1/16`.

Filled gap: AKM applies (4.158), stated for |x| ⩾ r, on A₁, which reaches |x| = r/2; the bound
holds there with a larger constant. It is `estimate_4_158_half_adapted`, used for every `k ≥ 1`.

Proof: `p427_step3_term` at `ρ = r2^{k+1}`, Lemma A.4 (`AEOsBound.add`, `s ≥ 1`) and the two sums
(`p427_step3_geom_sum`).

Field-parametric form (for (6.16)): the correctors of `S.doubleHalf` are replaced by a
random field `F` with the conclusion of `p427_step2_field` (constant `C₀`) as hypothesis;
`p427_step3_sum` is the case `F = ∇φ_e`. -/
theorem p427_step3_sum_of_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (K : ℝ) {C₀ : ℝ}
    (hC₀ : 0 < C₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (F : CoefficientField 2 Λ → Vec 2 → Vec 2),
        (∀ L : ℝ, 1 ≤ L → ∀ g : Vec 2 → Vec 2,
          (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) → ∀ N : ℝ, 0 < N →
          (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * F w x j|) s (C₀ * L ^ 3 * N)) →
        ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R →
          r * 2 ^ kstar ≤ 2 * R →
          AEOsBound P (fun w => ∑ k ∈ Finset.range kstar,
            |∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
              dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
                gradient (p427AdaptedHeatPotential Q r R) x))
                (F w x)|) s θ := by
  obtain ⟨hη, h0, h1, -, -, -, -⟩ := p427PartProfile_props
  obtain ⟨θ₁, hθ₁, hT⟩ := p427_step3_term_of_field hΛ (by norm_num : (0 : ℝ) < 1 / 16)
    hη h0 h1 K hC₀
  refine ⟨1 + θ₁ * (6 * 256 ^ 3 + 4), by positivity, ?_⟩
  intro P hP S Fw hFw Q hQ hQ1 hQK hQiK r R kstar hr hrR hk
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := one_pos.trans_le hr
  have hR0 : 0 < R := hr0.trans_le hrR
  set Y : ℕ → CoefficientField 2 Λ → ℝ := fun k w =>
    |∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
      dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
        gradient (p427AdaptedHeatPotential Q r R) x))
        (Fw w x)| with hY
  set θk : ℕ → ℝ := fun k => θ₁ * (((2 : ℝ) ^ (k + 1)) ^ 3 *
    Real.exp (-(1 / 16 / 16) * ((2 : ℝ) ^ (k + 1)) ^ 2) + r * 2 ^ (k + 1) / R) with hθk
  have hYk : ∀ k < kstar, AEOsBound P (Y k) s (θk k) := by
    intro k hk'
    set ρ : ℝ := r * 2 ^ (k + 1) with hρ
    have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2r : 2 * r ≤ ρ := by
      rw [hρ]
      linarith [mul_le_mul_of_nonneg_left h2 hr0.le]
    have hrρ : r ≤ ρ := by linarith
    have hra : r ^ 2 ≤ 4 * (ρ ^ 2 * (1 / 16)) := by
      nlinarith [mul_le_mul h2r h2r (by linarith) (by linarith)]
    have hρR : ρ ≤ 2 * R := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by omega : k + 1 ≤ kstar)) hr0.le).trans hk
    have h := hT P hP S Fw hFw Q hQ hQ1 hQK hQiK r R ρ hr hrR hrρ hra hρR
    have hq : ρ / r = 2 ^ (k + 1) := by rw [hρ]; field_simp
    rw [hq] at h
    exact h
  -- Lemma A.4 over `k < n`
  have hsum : ∀ n ≤ kstar, AEOsBound P (fun w => ∑ k ∈ Finset.range n, Y k w) s
      (1 + ∑ k ∈ Finset.range n, θk k) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact (osBound_zero (P := P) (by linarith) one_pos).aeOsBound_of_ae_eq EventuallyEq.rfl
    | succ n ih =>
      intro hn
      have h := (ih (by omega)).add (hYk n (by omega)) hs1
      simp only [Finset.sum_range_succ]
      rw [← add_assoc]
      exact h
  refine (hsum kstar le_rfl).mono_scale ?_
  obtain ⟨hA, hB⟩ := p427_step3_geom_sum kstar
  have hB' : ∑ k ∈ Finset.range kstar, r * 2 ^ (k + 1) / R ≤ 4 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hR0]
    nlinarith [mul_le_mul_of_nonneg_left hB hr0.le]
  have e : ∑ k ∈ Finset.range kstar, θk k = θ₁ * (∑ k ∈ Finset.range kstar,
      ((2 : ℝ) ^ (k + 1)) ^ 3 * Real.exp (-(1 / 16 / 16) * ((2 : ℝ) ^ (k + 1)) ^ 2) +
      ∑ k ∈ Finset.range kstar, r * 2 ^ (k + 1) / R) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  have : θ₁ * (∑ k ∈ Finset.range kstar,
      ((2 : ℝ) ^ (k + 1)) ^ 3 * Real.exp (-(1 / 16 / 16) * ((2 : ℝ) ^ (k + 1)) ^ 2) +
      ∑ k ∈ Finset.range kstar, r * 2 ^ (k + 1) / R) ≤ θ₁ * (6 * 256 ^ 3 + 4) :=
    mul_le_mul_of_nonneg_left (add_le_add hA hB') hθ₁.le
  linarith

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: the sum of Step 3, (4.157^ā) over
`k ∈ {1, …, k*}`: `p427_step3_sum_of_field` for the correctors of `S.doubleHalf` (the hypothesis on
the field from `p427_step2_field`). -/
theorem p427_step3_sum {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R →
          r * 2 ^ kstar ≤ 2 * R →
          AEOsBound P (fun w => ∑ k ∈ Finset.range kstar,
            |∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
              dot (S.homogenized *ᵥ (gradient (p427Green Q) x -
                gradient (p427AdaptedHeatPotential Q r R) x))
                ((S.doubleHalf.corrector e).grad w x)|) s θ := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ (by linarith) hs2
  obtain ⟨θ, hθ, h⟩ := p427_step3_sum_of_field hΛ hs1 K hC₀
  exact ⟨θ, hθ, fun P hP S e he => h P hP S _ (hF P hP S e he)⟩

end QSH
