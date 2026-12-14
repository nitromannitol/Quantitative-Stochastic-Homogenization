import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Green
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandom

/-!
# Proposition 4.27, Step 2 in the metric of `ā`, random part III: (4.154^ā) for the `H^ā` terms

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 2 (AKM 11759-11798), `d = 2`, for the `H^ā` terms at the scales
`r2^k`, `k ≥ 1`, in the coordinates `x = Q y` of the gap erratum E-4.27-S6 (items 2-3) and the
kernels of E-4.156.

ROUTE DEVIATION (erratum E-4.154-scale): Proposition 4.27, Step 2 (AKM 11768-11798). The printed
reduction "by (4.149) it suffices that `‖η_k∇H‖_{H²(B_r)} ⩽ C r^{−3} exp(−(r2^k)²/(CR²))`" fails
for k ⩾ 1: `η_k∇H` is supported in `B_{r2^k}`, not `B_r`, and (4.149) at `L = r2^k` turns the
bound `r^{−3}` into `O_s(C 2^{3k} exp(…))`, which does not give (4.154) or the tail k > k* of
Step 4. Same steps at the scale `r2^k`: on `A_k`, `|∇^m H| ⩽ C (r2^k)^{−m} exp(−(r2^k)²/(CR²))`
(the printed time integral, bounded with `|x| ⩾ r2^{k−2}` over `(0, ∞)`), hence (4.155) with
`(r2^k)^{−(m+1)}`, `‖η_k∇H‖_{H̲²(B_{r2^k})} ⩽ C (r2^k)^{−3} exp(…)`, and (4.154) as printed.
k = 0 is as printed.

* The middle display (AKM 11777-11787) at the scale `ρ`: for `m ≥ 1` and `|x| ≥ ρ`,
  `‖∇^m H(x)‖ ≤ C ρ^{-m} exp(-ρ²/(16R²))` (`p427_norm_iteratedFDeriv_heatPotential_le_scale`),
  and for the kernel class of (4.154^ā), `H^ā = D⁻¹H(Q⁻¹ ·)`
  (`p427_norm_iteratedFDeriv_adaptedHeatPotential_le_scale`).
* (4.155) at the scale `ρ` and the `H²` bound (AKM 11789-11798): the components of the test field
  `ā(η_ρ^ā∇H^ā)` have `‖∇^n g_j‖ ≤ C ρ^{-1-n} exp(-aρ²/(16R²))` and
  `‖g_j‖_{H²(B_L)} ≤ C ρ^{-3} exp(-aρ²/(16R²))` for `ρ ≤ L` (`estimate_4_155_scale`).
* (4.154^ā) for the `H^ā` terms (`p427_step2_heat_term`), by (4.149) at `L = κρ` through the
  general-field form of Step 2 (`p427_step2_field`).

The estimates `estimate_4_155` and `estimate_4_155_adapted` (the printed `r^{-(m+1)}`) are not
used here.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The middle display at the scale `ρ` -/

/-- ROUTE DEVIATION (erratum E-4.154-scale): Proposition 4.27, Step 2 (AKM 11768-11798). The
printed reduction "by (4.149) it suffices that `‖η_k∇H‖_{H²(B_r)} ⩽ C r^{−3}
exp(−(r2^k)²/(CR²))`" fails for k ⩾ 1: `η_k∇H` is supported in `B_{r2^k}`, not `B_r`, and (4.149)
at `L = r2^k` turns the bound `r^{−3}` into `O_s(C 2^{3k} exp(…))`, which does not give (4.154)
or the tail k > k* of Step 4. Same steps at the scale `r2^k`: on `A_k`,
`|∇^m H| ⩽ C (r2^k)^{−m} exp(−(r2^k)²/(CR²))` (the printed time integral, bounded with
`|x| ⩾ r2^{k−2}` over `(0, ∞)`), hence (4.155) with `(r2^k)^{−(m+1)}`,
`‖η_k∇H‖_{H̲²(B_{r2^k})} ⩽ C (r2^k)^{−3} exp(…)`, and (4.154) as printed. k = 0 is as printed.

ROUTE DEVIATION (erratum E-4.154-scale): **the middle display of Step 2 at the scale `ρ`**
(AKM 11777-11787, `d = 2`): for `m ≥ 1`, `0 < r ≤ R`, `ρ > 0` and `|x| ≥ ρ`,
`‖∇^m H(x)‖ ≤ ∫_{r²}^{R²} ‖∇^mΦ(t, x)‖ dt ≤ C ∫_0^∞ t^{-m/2-1} exp(-ρ²/(16t)) dt · e
= C ρ^{-m} e`, `e = exp(-ρ²/(16R²))`, by `exp(-|x|²/(8t)) ≤ e · exp(-ρ²/(16t))` for `t ≤ R²`
and the substitution `t = ρ²u` (`p427_integral_rpow_mul_exp_scale`). -/
theorem p427_norm_iteratedFDeriv_heatPotential_le_scale (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r R : ℝ, 0 < r → r ≤ R → ∀ ρ : ℝ, 0 < ρ → ∀ x : Vec 2,
      ρ ^ 2 ≤ euclideanSq x →
        ‖iteratedFDeriv ℝ m (p427HeatPotential r R) x‖ ≤
          C * ρ⁻¹ ^ m * Real.exp (-ρ ^ 2 / (16 * R ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := 2) m
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (((2 : ℕ) : ℝ) + m) / 2 := ⟨_, rfl⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp1 : 1 < p := by
    rw [hp]
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-(1 / 16) / u) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
  refine ⟨C * K, mul_nonneg hC hK0, fun r R hr hrR ρ hρ x hx => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hR2 : 0 < R ^ 2 := hr2.trans_le hle
  set E := Real.exp (-ρ ^ 2 / (16 * R ^ 2)) with hE
  have hpt : ∀ t ∈ Ioc (r ^ 2) (R ^ 2), ‖iteratedFDeriv ℝ m (euclideanHeatKernel t) x‖ ≤
      C * E * (t ^ (-p) * Real.exp (-(ρ ^ 2 / 16) / t)) := by
    intro t ht
    have ht0 : 0 < t := hr2.trans ht.1
    refine (hb t ht0 x).trans ?_
    have a1 : ρ ^ 2 / (16 * R ^ 2) ≤ ρ ^ 2 / (16 * t) :=
      div_le_div_of_nonneg_left hρ2.le (by linarith) (by linarith [ht.2])
    have a2 : ρ ^ 2 / (16 * t) ≤ euclideanSq x / (16 * t) :=
      div_le_div_of_nonneg_right hx (by linarith)
    have hexp : Real.exp (-euclideanSq x / (8 * t)) ≤ E * Real.exp (-(ρ ^ 2 / 16) / t) := by
      rw [hE, ← Real.exp_add, Real.exp_le_exp]
      have e1 : -euclideanSq x / (8 * t) =
          -(euclideanSq x / (16 * t)) - euclideanSq x / (16 * t) := by ring
      have e2 : -ρ ^ 2 / (16 * R ^ 2) = -(ρ ^ 2 / (16 * R ^ 2)) := by ring
      have e3 : -(ρ ^ 2 / 16) / t = -(ρ ^ 2 / (16 * t)) := by ring
      rw [e1, e2, e3]
      linarith
    have e0 : t ^ (-(((2 : ℕ) : ℝ) + m) / 2) = t ^ (-p) := by rw [hp, neg_div]
    rw [e0]
    calc C * t ^ (-p) * Real.exp (-euclideanSq x / (8 * t))
        ≤ C * t ^ (-p) * (E * Real.exp (-(ρ ^ 2 / 16) / t)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
      _ = _ := by ring
  have hIb : IntegrableOn (fun t : ℝ => t ^ (-p) * Real.exp (-(ρ ^ 2 / 16) / t)) (Ioi 0) :=
    p427_integrableOn_rpow_mul_exp_neg_div hp1 (div_pos hρ2 (by norm_num))
  have hsub : Ioc (r ^ 2) (R ^ 2) ⊆ Ioi 0 := fun t ht => hr2.trans ht.1
  have hρp : (ρ ^ 2) ^ (-p) = ρ⁻¹ ^ (m + 2) := by
    rw [hp, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le,
      show ((2 : ℕ) : ℝ) * -((((2 : ℕ) : ℝ) + m) / 2) = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hρ.le, Real.rpow_natCast, inv_pow]
  have hρr : ρ ^ 2 * ρ⁻¹ ^ (m + 2) = ρ⁻¹ ^ m := by
    rw [pow_add ρ⁻¹ m 2, ← mul_assoc, mul_comm (ρ ^ 2) (ρ⁻¹ ^ m), mul_assoc, ← mul_pow ρ ρ⁻¹ 2,
      mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
  have hmono : ∫ t in Ioc (r ^ 2) (R ^ 2), t ^ (-p) * Real.exp (-(ρ ^ 2 / 16) / t) ≤
      ρ⁻¹ ^ m * K := by
    refine (setIntegral_mono_set hIb (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
      hsub.eventuallyLE).trans (le_of_eq ?_)
    rw [p427_integral_rpow_mul_exp_scale hρ2, ← hK, hρp, hρr]
  rw [p427_iteratedFDeriv_heatPotential hr hrR m]
  refine (norm_integral_le_of_norm_le ((hIb.mono_set hsub).integrable.const_mul (C * E))
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt)).trans ?_
  rw [integral_const_mul]
  calc C * E * ∫ t in Ioc (r ^ 2) (R ^ 2), t ^ (-p) * Real.exp (-(ρ ^ 2 / 16) / t)
      ≤ C * E * (ρ⁻¹ ^ m * K) :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * K * ρ⁻¹ ^ m * E := by ring

/-- ROUTE DEVIATION (erratum E-4.154-scale): Proposition 4.27, Step 2 (AKM 11768-11798). The
printed reduction "by (4.149) it suffices that `‖η_k∇H‖_{H²(B_r)} ⩽ C r^{−3}
exp(−(r2^k)²/(CR²))`" fails for k ⩾ 1: `η_k∇H` is supported in `B_{r2^k}`, not `B_r`, and (4.149)
at `L = r2^k` turns the bound `r^{−3}` into `O_s(C 2^{3k} exp(…))`, which does not give (4.154)
or the tail k > k* of Step 4. Same steps at the scale `r2^k`: on `A_k`,
`|∇^m H| ⩽ C (r2^k)^{−m} exp(−(r2^k)²/(CR²))` (the printed time integral, bounded with
`|x| ⩾ r2^{k−2}` over `(0, ∞)`), hence (4.155) with `(r2^k)^{−(m+1)}`,
`‖η_k∇H‖_{H̲²(B_{r2^k})} ⩽ C (r2^k)^{−3} exp(…)`, and (4.154) as printed. k = 0 is as printed.

ROUTE DEVIATION (erratum E-4.154-scale): **the middle display at the scale `ρ` for the kernel
class of (4.154^ā)**, `H^ā = D⁻¹H(Q⁻¹ ·)` (constant `ā`, `Q = ā^{1/2}`, `D = det Q`): for `m ≥ 1`
and `|Q⁻¹x| ≥ ρ`, `‖∇^m H^ā(x)‖ ≤ D⁻¹ C ρ^{-m} exp(-ρ²/(16R²)) ‖Q⁻¹‖^m` (change of variables
`x = Q y`, `norm_iteratedFDeriv_comp_mulVec_le`). -/
theorem p427_norm_iteratedFDeriv_adaptedHeatPotential_le_scale (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Mat 2) (r R : ℝ), 0 < r → r ≤ R → ∀ ρ : ℝ, 0 < ρ → ∀ x : Vec 2,
      ρ ^ 2 ≤ euclideanSq (Q⁻¹ *ᵥ x) →
        ‖iteratedFDeriv ℝ m (p427AdaptedHeatPotential Q r R) x‖ ≤
          |Q.det|⁻¹ * (C * ρ⁻¹ ^ m * Real.exp (-ρ ^ 2 / (16 * R ^ 2)) *
            ‖p427MulVecCLM Q⁻¹‖ ^ m) := by
  obtain ⟨C, hC, hb⟩ := p427_norm_iteratedFDeriv_heatPotential_le_scale m hm
  refine ⟨C, hC, fun Q r R hr hrR ρ hρ x hx => ?_⟩
  have hH := p427_contDiff_heatPotential (d := 2) hr hrR
  have e : p427AdaptedHeatPotential Q r R =
      fun y => |Q.det|⁻¹ • p427HeatPotential r R (Q⁻¹ *ᵥ y) :=
    funext fun y => by rw [p427AdaptedHeatPotential_eq, smul_eq_mul]
  have hg : ContDiff ℝ ∞ fun y => p427HeatPotential (d := 2) r R (Q⁻¹ *ᵥ y) :=
    hH.comp (p427MulVecCLM Q⁻¹).contDiff
  rw [e, iteratedFDeriv_const_smul_apply' (contDiff_infty.mp hg m).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_abs]
  refine mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_comp_mulVec_le Q⁻¹ hH m x).trans ?_)
    (by positivity)
  exact mul_le_mul_of_nonneg_right (hb r R hr hrR ρ hρ _ hx) (pow_nonneg (norm_nonneg _) _)

/-! ## The general-field test field -/

/-- ROUTE DEVIATION (erratum E-4.27-S6), items 2-3: the `j`-th component of the test field `A F`
of Step 2 for a general field `F`, `(A F)_j = Σ_i A_{ji} F_i` (here `A = ā`,
`F = ∇H^ā`); `p427TestField A Ψ` is the case `F = ∇Ψ` (`p427TestField_eq_fieldTest`). -/
def p427FieldTest (A : Mat d) (F : Vec d → Vec d) (j : Fin d) (x : Vec d) : ℝ :=
  ∑ i, A j i * F x i

theorem p427TestField_eq_fieldTest (A : Mat d) (Ψ : Vec d → ℝ) (j : Fin d) :
    p427TestField A Ψ j = p427FieldTest A (gradient Ψ) j := rfl

/-- The row functional `v ↦ Σ_i A_{ji} v_i`. -/
private def p427FieldRowCLM (A : Mat d) (j : Fin d) : Vec d →L[ℝ] ℝ :=
  ∑ i, A j i • ContinuousLinearMap.proj i

private theorem p427FieldTest_eq (A : Mat d) (F : Vec d → Vec d) (j : Fin d) :
    p427FieldTest A F j = p427FieldRowCLM A j ∘ F := by
  funext x
  simp [p427FieldTest, p427FieldRowCLM]

private theorem p427_norm_fieldRowCLM_le {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ i j, |A i j| ≤ Λ) (j : Fin d) : ‖p427FieldRowCLM A j‖ ≤ d * Λ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h : p427FieldRowCLM A j v = ∑ i, A j i * v i := by simp [p427FieldRowCLM]
  rw [h, Real.norm_eq_abs]
  calc |∑ i, A j i * v i| ≤ ∑ i, |A j i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, Λ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hA j i) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i)
          (abs_nonneg _) hΛ
    _ = d * Λ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- ROUTE DEVIATION (erratum E-4.27-S6), items 2-3: the general-field test field `A F` is smooth
for a smooth `F`, and `‖∇^n (A F)_j‖ ≤ dΛ ‖∇^n F‖` for `|A_{ij}| ≤ Λ`. -/
theorem p427_fieldTest_props {A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA : ∀ i j, |A i j| ≤ Λ)
    {F : Vec d → Vec d} (hF : ContDiff ℝ ∞ F) (j : Fin d) :
    ContDiff ℝ ∞ (p427FieldTest A F j) ∧ ∀ (n : ℕ) (y : Vec d),
      ‖iteratedFDeriv ℝ n (p427FieldTest A F j) y‖ ≤ d * Λ * ‖iteratedFDeriv ℝ n F y‖ := by
  rw [p427FieldTest_eq]
  refine ⟨(p427FieldRowCLM A j).contDiff.comp hF, fun n y => ?_⟩
  refine ((p427FieldRowCLM A j).norm_iteratedFDeriv_comp_left (x := y) (n := n) hF.contDiffAt
    (WithTop.coe_le_coe.mpr le_top)).trans ?_
  exact mul_le_mul_of_nonneg_right (p427_norm_fieldRowCLM_le hΛ hA j) (norm_nonneg _)

/-! ## The cutoff `η_ρ^ā` at the scale `ρ` -/

private theorem p427_euclideanSq_smul_r369h (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  unfold euclideanSq dot
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- ROUTE DEVIATION (erratum E-4.27-S6): the cutoff of the profile `η̂(v/ρ²)` is the unit cutoff
(`Q = 1`) composed with `x ↦ ρ⁻¹Q⁻¹x`. -/
theorem p427Cutoff_scale_eq (Q : Mat d) (η : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : Vec d) :
    p427Cutoff Q (fun v => η (v / ρ ^ 2)) x = p427Cutoff 1 η ((ρ⁻¹ • Q⁻¹) *ᵥ x) := by
  simp only [p427Cutoff, p427Quad, inv_one, Matrix.one_mulVec, Matrix.smul_mulVec,
    p427_euclideanSq_smul_r369h]
  congr 1
  field_simp

private theorem p427_hasCompactSupport_cutoff_one {η : ℝ → ℝ} {b : ℝ}
    (h1 : ∀ v, b ≤ v → η v = 0) : HasCompactSupport (p427Cutoff (1 : Mat d) η) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (Real.sqrt b)) fun x hx => ?_
  have hlt : Real.sqrt b < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hxe : ‖x‖ ≤ Real.sqrt (euclideanSq x) := p427_norm_le_euclideanNorm x
  simp only [p427Cutoff, p427Quad, inv_one, Matrix.one_mulVec]
  refine h1 _ ?_
  by_contra h
  have := Real.sqrt_le_sqrt (le_of_lt (not_le.mp h))
  linarith

/-- ROUTE DEVIATION (erratum E-4.27-S6), (4.152^ā) at the scale `ρ`: for a smooth profile `η̂`
vanishing on `[b, ∞)` and `‖Q⁻¹‖ ≤ K`, `‖∇^n η̂(|Q⁻¹ ·|²/ρ²)‖ ≤ B (ρ⁻¹(|K| + 1))^n` for
`n ≤ N`. -/
theorem p427_norm_iteratedFDeriv_cutoff_le {η : ℝ → ℝ} {b : ℝ} (hη : ContDiff ℝ ∞ η)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Mat 2),
      ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ ρ : ℝ, 0 < ρ → ∀ n ≤ N, ∀ y : Vec 2,
        ‖iteratedFDeriv ℝ n (p427Cutoff Q (fun v => η (v / ρ ^ 2))) y‖ ≤
          B * (ρ⁻¹ * (|K| + 1)) ^ n := by
  have hT : ContDiff ℝ ∞ (p427Cutoff (1 : Mat 2) η) := hη.comp (contDiff_p427Quad 1)
  have hc := p427_hasCompactSupport_cutoff_one (d := 2) h1
  have hbd : ∀ n : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ n (p427Cutoff (1 : Mat 2) η) y‖ ≤ C :=
    fun n => ((contDiff_infty.mp hT n).continuous_iteratedFDeriv le_rfl
      ).bounded_above_of_compact_support (hc.iteratedFDeriv n)
  choose Bf hBf using hbd
  refine ⟨∑ n ∈ Finset.range (N + 1), |Bf n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro Q hQiK ρ hρ n hn y
  obtain ⟨A, hA⟩ : ∃ A : Mat 2, A = ρ⁻¹ • Q⁻¹ := ⟨_, rfl⟩
  have he : p427Cutoff Q (fun v => η (v / ρ ^ 2)) = fun y => p427Cutoff 1 η (A *ᵥ y) :=
    funext fun y => by rw [p427Cutoff_scale_eq Q η hρ y, hA]
  have hAn : ‖p427MulVecCLM A‖ ≤ ρ⁻¹ * (|K| + 1) := by
    have hs : p427MulVecCLM A = ρ⁻¹ • p427MulVecCLM Q⁻¹ := by
      ext x
      simp [hA, p427MulVecCLM_apply, Matrix.smul_mulVec]
    rw [hs, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (hQiK.trans ((le_abs_self K).trans (by linarith)))
      (by positivity)
  have hB : ‖iteratedFDeriv ℝ n (p427Cutoff (1 : Mat 2) η) (A *ᵥ y)‖ ≤
      ∑ n ∈ Finset.range (N + 1), |Bf n| :=
    (hBf n _).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun n => |Bf n|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))))
  rw [he]
  exact (norm_iteratedFDeriv_comp_mulVec_le A hT n y).trans (mul_le_mul hB
    (pow_le_pow_left₀ (norm_nonneg _) hAn n) (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- ROUTE DEVIATION (erratum E-4.27-S6): the support of `η_ρ^ā` for a profile vanishing on
`(-∞, a)` and `[b, ∞)` lies in the shell `ρ²a ≤ |Q⁻¹x|² ≤ ρ²b`. -/
theorem p427_tsupport_cutoff_subset {η : ℝ → ℝ} {a b : ℝ} (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (Q : Mat d) {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (p427Cutoff Q (fun v => η (v / ρ ^ 2))) ⊆
      {x | ρ ^ 2 * a ≤ p427Quad Q x} ∩ {x | p427Quad Q x ≤ ρ ^ 2 * b} := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  refine closure_minimal (fun x hx => ⟨?_, ?_⟩) ((isClosed_le continuous_const
    (contDiff_p427Quad Q).continuous).inter (isClosed_le (contDiff_p427Quad Q).continuous
      continuous_const))
  · by_contra h
    have h' : ¬ ρ ^ 2 * a ≤ p427Quad Q x := h
    exact hx (h0 _ (by rw [div_lt_iff₀ hρ2]; linarith [not_le.mp h']))
  · by_contra h
    have h' : ¬ p427Quad Q x ≤ ρ ^ 2 * b := h
    exact hx (h1 _ (by rw [le_div_iff₀ hρ2]; linarith [not_le.mp h']))

/-- ROUTE DEVIATION (erratum E-4.27-S6): the ellipse `|Q⁻¹z|² ≤ ρ²b` lies in the ball
`B_{κρ}`, `κ = |K| b^{1/2} + 1`, when `|Qv| ≤ K|v|`. -/
theorem p427_quad_le_mem_originBall {Q : Mat 2} (hQ : IsUnit Q.det) {K : ℝ}
    (hQK : ∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) {ρ b : ℝ} (hρ : 0 < ρ) {z : Vec 2}
    (hz : p427Quad Q z ≤ ρ ^ 2 * b) : z ∈ originBall 2 ((|K| * Real.sqrt b + 1) * ρ) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hzQ : z = Q *ᵥ (Q⁻¹ *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec]
  have hn : euclideanNorm (Q⁻¹ *ᵥ z) ≤ ρ * Real.sqrt b := by
    unfold euclideanNorm
    calc Real.sqrt (euclideanSq (Q⁻¹ *ᵥ z)) ≤ Real.sqrt (ρ ^ 2 * b) := Real.sqrt_le_sqrt hz
      _ = ρ * Real.sqrt b := by rw [Real.sqrt_mul hρ2.le, Real.sqrt_sq hρ.le]
  have hn0 := BaseExponent.euclideanNorm_nonneg (Q⁻¹ *ᵥ z)
  show euclideanNorm z < (|K| * Real.sqrt b + 1) * ρ
  rw [hzQ]
  calc euclideanNorm (Q *ᵥ (Q⁻¹ *ᵥ z)) ≤ K * euclideanNorm (Q⁻¹ *ᵥ z) := hQK _
    _ ≤ |K| * (ρ * Real.sqrt b) :=
        (mul_le_mul_of_nonneg_right (le_abs_self K) hn0).trans
          (mul_le_mul_of_nonneg_left hn (abs_nonneg K))
    _ < (|K| * Real.sqrt b + 1) * ρ := by nlinarith [Real.sqrt_nonneg b, abs_nonneg K]

/-! ## (4.155) at the scale `ρ` -/

/-- ROUTE DEVIATION (erratum E-4.154-scale): **(4.155) at the scale `ρ`** (AKM 11789-11793, in the
metric of `ā`). For a smooth profile `η̂` vanishing on `(-∞, a)` and `[b, ∞)`, `a > 0`, the
components of the test field `A(η_ρ^ā ∇H^ā)`, `g_j = η_ρ^ā (A∇H^ā)_j` with
`η_ρ^ā = η̂(|Q⁻¹ ·|²/ρ²)`, are smooth and, for `n ≤ 2`,
`‖∇^n g_j‖ ≤ c exp(-(a/16)(ρ/R)²) ρ^{-(n+1)}`, uniformly in `|det Q| ≥ 1`, `‖Q⁻¹‖ ≤ K`,
`|A_{ij}| ≤ Λ`, `0 < r ≤ R` and `ρ > 0`. Proof: Leibniz' rule (`p427_norm_iteratedFDeriv_mul_le`)
with (4.152^ā) at the scale `ρ` (`p427_norm_iteratedFDeriv_cutoff_le`) and, on the support
`|Q⁻¹x| ≥ ρa^{1/2}` of `η_ρ^ā`, the middle display at the scale `ρa^{1/2}`
(`p427_norm_iteratedFDeriv_adaptedHeatPotential_le_scale`). -/
theorem estimate_4_155_scale {Λ : ℝ} (hΛ : 0 ≤ Λ) {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q : Mat 2), 1 ≤ |Q.det| → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ A : Mat 2, (∀ i j, |A i j| ≤ Λ) → ∀ r R : ℝ, 0 < r → r ≤ R → ∀ ρ : ℝ, 0 < ρ →
        ∀ j : Fin 2,
          ContDiff ℝ ∞ (fun x => p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            p427FieldTest A (gradient (p427AdaptedHeatPotential Q r R)) j x) ∧
          ∀ n ≤ 2, ∀ y : Vec 2,
            ‖iteratedFDeriv ℝ n (fun x => p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
              p427FieldTest A (gradient (p427AdaptedHeatPotential Q r R)) j x) y‖ ≤
              c * Real.exp (-(a / 16) * (ρ / R) ^ 2) * ρ⁻¹ * ρ⁻¹ ^ n := by
  choose Ck hCk0 hCk using fun n : ℕ =>
    p427_norm_iteratedFDeriv_adaptedHeatPotential_le_scale (n + 1) (by omega)
  obtain ⟨B, hB0, hB⟩ := p427_norm_iteratedFDeriv_cutoff_le hη h1 K 2
  set κ₁ : ℝ := |K| + 1 with hκ₁
  have hκ₁1 : 1 ≤ κ₁ := by have := abs_nonneg K; linarith
  set s₁ : ℝ := (Real.sqrt a)⁻¹ + 1 with hs₁
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs₁1 : 1 ≤ s₁ := by have := inv_nonneg.mpr hsa.le; linarith
  set Cs : ℝ := ∑ n ∈ Finset.range 3, Ck n with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun n _ => hCk0 n
  set G : ℝ := ‖p427GradEval 2‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg (p427GradEval 2)
  set c₀ : ℝ := 2 * Λ * G * Cs * s₁ ^ 3 * κ₁ ^ 3 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨4 * (B * κ₁ ^ 2) * c₀ + 1, by positivity, ?_⟩
  intro Q hQ1 hQiK A hA r R hr hrR ρ hρ j
  have hR : 0 < R := hr.trans_le hrR
  set ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2) with hηρ
  set e : ℝ := Real.exp (-(a / 16) * (ρ / R) ^ 2) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  -- smoothness
  have hH := p427_contDiff_heatPotential (d := 2) hr hrR
  have hHa : ContDiff ℝ ∞ (p427AdaptedHeatPotential Q r R) := by
    have e1 : p427AdaptedHeatPotential Q r R =
        fun y => |Q.det|⁻¹ * p427HeatPotential r R (Q⁻¹ *ᵥ y) :=
      funext fun y => p427AdaptedHeatPotential_eq Q r R y
    rw [e1]
    exact contDiff_const.mul (hH.comp (p427MulVecCLM Q⁻¹).contDiff)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (p427AdaptedHeatPotential Q r R)) :=
    hHa.fderiv_right (m := ∞) le_rfl
  have hgr : ContDiff ℝ ∞ (gradient (p427AdaptedHeatPotential Q r R)) := by
    rw [p427_gradient_eq]
    exact (p427GradEval 2).contDiff.comp hfd
  have hKp := p427_fieldTest_props hΛ hA hgr j
  have hcut : ContDiff ℝ ∞ (p427Cutoff Q ηρ) :=
    (hη.comp (contDiff_id.div_const _)).comp (contDiff_p427Quad Q)
  refine ⟨hcut.mul hKp.1, ?_⟩
  -- the cutoff
  have hpb : ∀ n ≤ 2, ∀ y, ‖iteratedFDeriv ℝ n (p427Cutoff Q ηρ) y‖ ≤
      B * κ₁ ^ 2 * ρ⁻¹ ^ n := by
    intro n hn y
    refine (hB Q hQiK ρ hρ n hn y).trans ?_
    rw [mul_pow, mul_comm (ρ⁻¹ ^ n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hκ₁1 hn) hB0) (by positivity)
  -- the kernel on the support of the cutoff
  have hKb : ∀ n ≤ 2, ∀ y ∈ tsupport (p427Cutoff Q ηρ),
      ‖iteratedFDeriv ℝ n (p427FieldTest A (gradient (p427AdaptedHeatPotential Q r R)) j) y‖ ≤
        c₀ * e * ρ⁻¹ * ρ⁻¹ ^ n := by
    intro n hn y hy
    have hq := (p427_tsupport_cutoff_subset h0 h1 Q hρ hy).1
    set ρ' : ℝ := ρ * Real.sqrt a with hρ'
    have hρ'0 : 0 < ρ' := by positivity
    have hρ'2 : ρ' ^ 2 = ρ ^ 2 * a := by rw [hρ', mul_pow, Real.sq_sqrt ha.le]
    have hy' : ρ' ^ 2 ≤ euclideanSq (Q⁻¹ *ᵥ y) := by rw [hρ'2]; exact hq
    have hk := hCk n Q r R hr hrR ρ' hρ'0 y hy'
    have hexp : Real.exp (-ρ' ^ 2 / (16 * R ^ 2)) = e := by
      rw [he, hρ'2]
      congr 1
      field_simp
    rw [hexp] at hk
    have hD : |Q.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
    have hρ'i : ρ'⁻¹ ^ (n + 1) ≤ s₁ ^ 3 * ρ⁻¹ ^ (n + 1) := by
      rw [hρ', mul_inv, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (Real.sqrt a)⁻¹ ^ (n + 1) ≤ s₁ ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) (by rw [hs₁]; linarith) _
        _ ≤ s₁ ^ 3 := pow_le_pow_right₀ hs₁1 (by omega)
    have hQi : ‖p427MulVecCLM Q⁻¹‖ ^ (n + 1) ≤ κ₁ ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hQiK.trans (by rw [hκ₁]; linarith [le_abs_self K]))
        _).trans (pow_le_pow_right₀ hκ₁1 (by omega))
    have hCn : Ck n ≤ Cs := Finset.single_le_sum (f := Ck) (fun n _ => hCk0 n)
      (Finset.mem_range.mpr (by omega))
    have hk' : ‖iteratedFDeriv ℝ (n + 1) (p427AdaptedHeatPotential Q r R) y‖ ≤
        Cs * s₁ ^ 3 * κ₁ ^ 3 * e * ρ⁻¹ ^ (n + 1) := by
      refine hk.trans ?_
      calc |Q.det|⁻¹ * (Ck n * ρ'⁻¹ ^ (n + 1) * e * ‖p427MulVecCLM Q⁻¹‖ ^ (n + 1))
          ≤ 1 * (Cs * (s₁ ^ 3 * ρ⁻¹ ^ (n + 1)) * e * κ₁ ^ 3) := by
            gcongr
            exact mul_nonneg (mul_nonneg (mul_nonneg (hCk0 n)
              (pow_nonneg (inv_nonneg.mpr hρ'0.le) _)) he0) (pow_nonneg (norm_nonneg _) _)
        _ = _ := by ring
    have hgn : ‖iteratedFDeriv ℝ n (gradient (p427AdaptedHeatPotential Q r R)) y‖ ≤
        G * ‖iteratedFDeriv ℝ (n + 1) (p427AdaptedHeatPotential Q r R) y‖ := by
      rw [p427_gradient_eq]
      refine ((p427GradEval 2).norm_iteratedFDeriv_comp_left (x := y) (n := n)
        hfd.contDiffAt (WithTop.coe_le_coe.mpr le_top)).trans (le_of_eq ?_)
      rw [norm_iteratedFDeriv_fderiv]
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hf := hKp.2 n y
    rw [h2] at hf
    calc ‖iteratedFDeriv ℝ n (p427FieldTest A (gradient (p427AdaptedHeatPotential Q r R)) j) y‖
        ≤ 2 * Λ * (G * (Cs * s₁ ^ 3 * κ₁ ^ 3 * e * ρ⁻¹ ^ (n + 1))) :=
          hf.trans (mul_le_mul_of_nonneg_left (hgn.trans (mul_le_mul_of_nonneg_left hk' hG0))
            (by positivity))
      _ = c₀ * e * ρ⁻¹ * ρ⁻¹ ^ n := by rw [hc₀, pow_succ]; ring
  intro n hn y
  have hρi : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  refine (p427_norm_iteratedFDeriv_mul_le hcut hKp.1 (by positivity)
    (by positivity : 0 ≤ c₀ * e * ρ⁻¹) hρ hpb hKb n hn y).trans ?_
  have h4 : (2 : ℝ) ^ n ≤ 4 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
      _ = 4 := by norm_num
  calc 2 ^ n * (B * κ₁ ^ 2) * (c₀ * e * ρ⁻¹) * ρ⁻¹ ^ n
      ≤ 4 * (B * κ₁ ^ 2) * (c₀ * e * ρ⁻¹) * ρ⁻¹ ^ n := by gcongr
    _ = (4 * (B * κ₁ ^ 2) * c₀) * e * ρ⁻¹ * ρ⁻¹ ^ n := by ring
    _ ≤ (4 * (B * κ₁ ^ 2) * c₀ + 1) * e * ρ⁻¹ * ρ⁻¹ ^ n := by gcongr; linarith

/-! ## Step 2 for a general test field -/

/-- ROUTE DEVIATION (erratum E-4.27-S6), items 2-3: **Step 2 for a general test field** ("By
(4.149) it suffices to check" the `H²` bound, AKM 11768-11772, at the scale `L` of the support).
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

/-! ## (4.154^ā) for the `H^ā` terms -/

/-- ROUTE DEVIATION (erratum E-4.154-scale): Proposition 4.27, Step 2 (AKM 11768-11798). The
printed reduction "by (4.149) it suffices that `‖η_k∇H‖_{H²(B_r)} ⩽ C r^{−3}
exp(−(r2^k)²/(CR²))`" fails for k ⩾ 1: `η_k∇H` is supported in `B_{r2^k}`, not `B_r`, and (4.149)
at `L = r2^k` turns the bound `r^{−3}` into `O_s(C 2^{3k} exp(…))`, which does not give (4.154)
or the tail k > k* of Step 4. Same steps at the scale `r2^k`: on `A_k`,
`|∇^m H| ⩽ C (r2^k)^{−m} exp(−(r2^k)²/(CR²))` (the printed time integral, bounded with
`|x| ⩾ r2^{k−2}` over `(0, ∞)`), hence (4.155) with `(r2^k)^{−(m+1)}`,
`‖η_k∇H‖_{H̲²(B_{r2^k})} ⩽ C (r2^k)^{−3} exp(…)`, and (4.154) as printed. k = 0 is as printed.

ROUTE DEVIATION (erratum E-4.27-S6), items 2-3: **(4.154^ā) for the `H^ā` terms**, in the metric
of `ā`. Let `s ∈ (0, 2)` and `η̂` a smooth profile vanishing on `(-∞, a)` and `[b, ∞)`, `a > 0`
(the annular pieces `η_k`, `k ≥ 1`, at `ρ = r2^k`). There are `θ, c > 0` such that for every law,
datum `S`, `|e| ≤ 1`, `Q` with `|det Q| ≥ 1`, `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, `0 < r ≤ R` and real
`ρ ≥ 1`, `∫ η̂(|Q⁻¹x|²/ρ²) ā∇H^ā · ∇φ_e = O_s(θ exp(-c(ρ/R)²))` (correctors of `S.doubleHalf`).
Proof: the test field `ā(η_ρ^ā∇H^ā)` is supported in `B_{κρ}`, `κ = |K| b^{1/2} + 1`
(`p427_quad_le_mem_originBall`), its components have
`‖g_j‖_{H²(B_{κρ})} ≤ C ρ^{-3} exp(-c(ρ/R)²)` ((4.155) at the scale `ρ`, `estimate_4_155_scale`,
and `p427_integerSobolevTestNorm_le`), and (4.149) at `L = κρ` (`p427_step2_field`) gives
`O_s(C₀ L³ · C ρ^{-3} exp(-c(ρ/R)²))`. -/
theorem p427_step2_heat_term {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R : ℝ, 0 < r → r ≤ R → ∀ ρ : ℝ, 1 ≤ ρ →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
              ((S.doubleHalf.corrector e).grad w x)|) s
            (θ * Real.exp (-c * (ρ / R) ^ 2)) := by
  obtain ⟨C₀, hC₀, hF⟩ := p427_step2_field hΛ hs0 hs2
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨c, hc, h155⟩ := estimate_4_155_scale hΛ0.le ha hη h0 h1 K
  set κ : ℝ := |K| * Real.sqrt b + 1 with hκ
  have hκ1 : 1 ≤ κ := by
    have := mul_nonneg (abs_nonneg K) (Real.sqrt_nonneg b)
    linarith
  have hT0 := p427TestConst_nonneg 2 2
  refine ⟨C₀ * κ ^ 3 * (p427TestConst 2 2 * c + 1), a / 16, by positivity, by positivity, ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK r R hr hrR ρ hρ
  have : IsProbabilityMeasure P := hP.1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  set L : ℝ := κ * ρ with hL
  have hρL : ρ ≤ L := by nlinarith
  have hL1 : 1 ≤ L := hρ.trans hρL
  set ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2) with hηρ
  have hA : ∀ i j, |S.homogenized i j| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  set E : ℝ := Real.exp (-(a / 16) * (ρ / R) ^ 2) with hE
  set g : Vec 2 → Vec 2 := fun x j => p427Cutoff Q ηρ x *
    p427FieldTest S.homogenized (gradient (p427AdaptedHeatPotential Q r R)) j x with hg
  have hprops := fun j => h155 Q hQ1 hQiK S.homogenized hA r R hr hrR ρ hρ0 j
  -- the support lies in `B_L`
  have hsupp : tsupport (p427Cutoff Q ηρ) ⊆ originBall 2 L := fun z hz =>
    p427_quad_le_mem_originBall hQ hQK hρ0 (p427_tsupport_cutoff_subset h0 h1 Q hρ0 hz).2
  have hbdd : Bornology.IsBounded (originBall 2 L) :=
    isBounded_iff_forall_norm_le.mpr ⟨L, fun x hx =>
      (p427_norm_le_euclideanNorm x).trans (le_of_lt hx)⟩
  have htest : ∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j) := fun j => by
    have hs : tsupport (fun x => g x j) ⊆ originBall 2 L :=
      (tsupport_mul_subset_left).trans hsupp
    exact ⟨(hprops j).1, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (hbdd.subset hs), hs⟩
  -- the `H²` bound of the test field
  set N : ℝ := (p427TestConst 2 2 * c + 1) * E * ρ⁻¹ ^ 3 with hN
  have hN0 : 0 < N := by positivity
  have hnorm : ∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N := by
    intro j
    have h := p427_integerSobolevTestNorm_le (d := 2) 2 hρ0 hρL (by positivity : 0 ≤ c * E * ρ⁻¹)
      (hprops j).1 (hprops j).2
    refine h.trans ?_
    calc p427TestConst 2 2 * (c * E * ρ⁻¹) * ρ⁻¹ ^ 2
        = (p427TestConst 2 2 * c) * E * ρ⁻¹ ^ 3 := by ring
      _ ≤ N := by rw [hN]; gcongr; linarith
  have hmain := hF P hP S e he L hL1 g htest N hN0 hnorm
  have hθ : C₀ * L ^ 3 * N = C₀ * κ ^ 3 * (p427TestConst 2 2 * c + 1) * E := by
    rw [hL, hN]
    field_simp
  rw [hθ] at hmain
  have hpt : ∀ w, (∫ x, p427Cutoff Q ηρ x *
      dot (S.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
        ((S.doubleHalf.corrector e).grad w x)) =
      ∫ x, ∑ j, g x j * (S.doubleHalf.corrector e).grad w x j := fun w =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hg, p427FieldTest, dot, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  simp only [hpt]
  exact hmain

end QSH
