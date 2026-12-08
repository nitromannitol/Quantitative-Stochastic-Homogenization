import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Flux
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Joint
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Lemma 5.36: the flux term vanishes, (5.133)

Armstrong–Kuusi–Mourrat, Section 5.5, proof of Lemma 5.36, (5.133): for `u ∈ A₁` and `ψ ∈ C¹`
with the decay (5.129) away from the origin, `∫ ∇ψ(x) · ∫ Φ_{x,r} a∇u dx = 0`, provided the heat
average of the flux is integrable against the weight `(1 + |x|)^{-(d+1)}` (`lemma536Weight`).

The proof is the book's: the identity holds for the compactly supported cut-off `χ(·/R) ψ`
(`HarmonicA1.integral_dot_heat_average_flux_eq_zero`); `∇(χ(·/R)ψ) = χ(·/R)∇ψ + R⁻¹ ψ ∇χ(·/R)`,
and the second term is supported in `R ≤ |x| ≤ 2R`, where `R⁻¹|ψ| ≤ 2K|x|^{-d-1}`; both terms
pass to the limit `R → ∞` by dominated convergence.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The weight -/

/-- The weight `(1 + ‖x‖)^{-(d+1)}`, with the sup norm of `ℝ^d`. -/
def lemma536Weight (x : Vec d) : ℝ := (1 + ‖x‖) ^ (-((d : ℝ) + 1))

theorem integrable_lemma536Weight : Integrable (lemma536Weight (d := d)) := by
  unfold lemma536Weight
  refine integrable_one_add_norm ?_
  rw [Module.finrank_fin_fun]
  linarith

theorem lemma536Weight_eq (x : Vec d) : lemma536Weight x = ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
  unfold lemma536Weight
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  push_cast
  rfl

theorem lemma536Weight_pos (x : Vec d) : 0 < lemma536Weight x := by
  rw [lemma536Weight_eq]
  positivity

/-- `1 ≤ 2^{d+1} (1 + ‖x‖)^{-(d+1)}` for `‖x‖ ≤ 1`. -/
theorem one_le_lemma536Weight_of_le {x : Vec d} (hx : ‖x‖ ≤ 1) :
    1 ≤ 2 ^ (d + 1) * lemma536Weight x := by
  rw [lemma536Weight_eq, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-- `1 ≤ 2^{d+1} ‖x‖^{d+1} (1 + ‖x‖)^{-(d+1)}` for `‖x‖ ≥ 1`. -/
theorem one_le_lemma536Weight_of_ge {x : Vec d} (hx : 1 ≤ ‖x‖) :
    1 ≤ 2 ^ (d + 1) * ‖x‖ ^ (d + 1) * lemma536Weight x := by
  rw [lemma536Weight_eq, ← div_eq_mul_inv, one_le_div (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-! ## The decay of `ψ` and `∇ψ` -/

/-- `‖x‖^d |ψ(x)| ≤ K` for `‖x‖ ≥ 1`. -/
theorem DecaysAtInfinity.pow_mul_abs_le {ψ : Vec d → ℝ} {K : ℝ} (hK : DecaysAtInfinity ψ K)
    {x : Vec d} (hx : 1 ≤ ‖x‖) : ‖x‖ ^ d * |ψ x| ≤ K := by
  have hxe := norm_le_euclideanNorm x
  have h := hK x (hx.trans hxe)
  have h1 : ‖x‖ ^ d * |ψ x| ≤ euclideanNorm x ^ d * |ψ x| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxe _) (abs_nonneg _)
  have h2 : 0 ≤ euclideanNorm x ^ (d + 1) * euclideanNorm (gradient ψ x) :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
  linarith

/-- `‖x‖^{d+1} |∇ψ(x)| ≤ K` for `‖x‖ ≥ 1`. -/
theorem DecaysAtInfinity.pow_mul_gradient_le {ψ : Vec d → ℝ} {K : ℝ} (hK : DecaysAtInfinity ψ K)
    {x : Vec d} (hx : 1 ≤ ‖x‖) : ‖x‖ ^ (d + 1) * euclideanNorm (gradient ψ x) ≤ K := by
  have hxe := norm_le_euclideanNorm x
  have h := hK x (hx.trans hxe)
  have h1 : ‖x‖ ^ (d + 1) * euclideanNorm (gradient ψ x) ≤
      euclideanNorm x ^ (d + 1) * euclideanNorm (gradient ψ x) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxe _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ euclideanNorm x ^ d * |ψ x| :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (abs_nonneg _)
  linarith

/-- **`|∇ψ| ≤ B (1 + ‖x‖)^{-(d+1)}`** for `ψ ∈ C¹` with the decay (5.129). -/
theorem DecaysAtInfinity.exists_gradient_le {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ}
    (hK : DecaysAtInfinity ψ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, euclideanNorm (gradient ψ x) ≤ B * lemma536Weight x := by
  have hc : Continuous fun x => euclideanNorm (gradient ψ x) :=
    (Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
      (continuous_gradient_of_contDiff hψ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨2 ^ (d + 1) * (|M| + |K|), by positivity, fun x => ?_⟩
  have hw := lemma536Weight_pos x
  have hg0 : 0 ≤ euclideanNorm (gradient ψ x) := Real.sqrt_nonneg _
  rcases le_total ‖x‖ 1 with hx | hx
  · have h1 := hM x (by rwa [Metric.mem_closedBall, dist_zero_right])
    rw [Real.norm_eq_abs, abs_of_nonneg hg0] at h1
    have h2 := one_le_lemma536Weight_of_le hx
    have h3 : euclideanNorm (gradient ψ x) ≤ |M| + |K| := by
      have := le_abs_self M
      have := abs_nonneg K
      linarith
    calc euclideanNorm (gradient ψ x) ≤ (|M| + |K|) * (2 ^ (d + 1) * lemma536Weight x) := by
          nlinarith [abs_nonneg M, abs_nonneg K]
      _ = _ := by ring
  · have h1 := hK.pow_mul_gradient_le hx
    have h2 := one_le_lemma536Weight_of_ge hx
    have hK' : K ≤ |M| + |K| := by
      have := le_abs_self K
      have := abs_nonneg M
      linarith
    calc euclideanNorm (gradient ψ x)
        ≤ euclideanNorm (gradient ψ x) * (2 ^ (d + 1) * ‖x‖ ^ (d + 1) * lemma536Weight x) := by
          nlinarith
      _ = 2 ^ (d + 1) * lemma536Weight x * (‖x‖ ^ (d + 1) * euclideanNorm (gradient ψ x)) := by
          ring
      _ ≤ 2 ^ (d + 1) * lemma536Weight x * (|M| + |K|) :=
          mul_le_mul_of_nonneg_left (h1.trans hK') (by positivity)
      _ = _ := by ring

/-! ## (5.133) -/

/-- **(5.133)**: for `u ∈ A₁` and `ψ ∈ C¹` with the decay (5.129) away from the origin,
`∫ ∇ψ(x) · ∫ Φ_{x,r} a∇u dx = 0`, if `(1 + ‖x‖)^{-(d+1)} |∫ Φ_{x,r} a∇u|` is integrable. -/
theorem HarmonicA1.integral_dot_gradient_heat_average_flux_eq_zero (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} (u : HarmonicA1 a) {r : ℝ} (hr : 0 < r) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {K : ℝ} (hK : DecaysAtInfinity ψ K)
    (hF : Integrable fun x => lemma536Weight x *
      euclideanNorm (∫ y, heatKernel x r y • (a y).mulVec (u.grad y))) :
    Integrable (fun x => dot (gradient ψ x) (∫ y, heatKernel x r y • (a y).mulVec (u.grad y))) ∧
      ∫ x, dot (gradient ψ x) (∫ y, heatKernel x r y • (a y).mulVec (u.grad y)) = 0 := by
  set F : Vec d → Vec d := fun x => ∫ y, heatKernel x r y • (a y).mulVec (u.grad y) with hFdef
  have hFm : AEStronglyMeasurable F volume := by
    have h1 : AEStronglyMeasurable (fun p : Vec d × Vec d =>
        heatKernel p.1 r p.2 • (a p.2).mulVec (u.grad p.2)) (volume.prod volume) := by
      have hK : AEStronglyMeasurable (fun p : Vec d × Vec d => heatKernel p.1 r p.2)
          (volume.prod volume) :=
        ((measurable_heatKernel_center_radius (d := d)).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : Vec d × Vec d => (a p.2).mulVec (u.grad p.2))
          (volume.prod volume) :=
        (aemeasurable_mulVec a u.aemeasurable_grad).aestronglyMeasurable.comp_snd
      exact hK.smul h2
    exact h1.integral_prod_right'
  have hFk : ∀ k, AEStronglyMeasurable (fun y => F y k) volume := fun k =>
    (continuous_apply k).comp_aestronglyMeasurable hFm
  have hgc := continuous_gradient_of_contDiff hψ
  obtain ⟨B, hB0, hB⟩ := hK.exists_gradient_le hψ
  have hdotm : AEStronglyMeasurable (fun y => dot (gradient ψ y) (F y)) volume := by
    unfold dot
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      ((continuous_apply k).comp hgc).aestronglyMeasurable.mul (hFk k)
  have hdotb : ∀ y, |dot (gradient ψ y) (F y)| ≤ B * (lemma536Weight y * euclideanNorm (F y)) :=
    fun y => by
      refine (abs_dot_le _ _).trans ?_
      calc euclideanNorm (gradient ψ y) * euclideanNorm (F y)
          ≤ B * lemma536Weight y * euclideanNorm (F y) :=
            mul_le_mul_of_nonneg_right (hB y) (Real.sqrt_nonneg _)
        _ = _ := by ring
  have hdotint : Integrable fun y => dot (gradient ψ y) (F y) :=
    (hF.const_mul B).mono' hdotm
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hdotb y)
  refine ⟨hdotint, ?_⟩
  -- the cut-off
  let χb : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (χb : Vec d → ℝ) := χb.contDiff
  have hχd : Differentiable ℝ (χb : Vec d → ℝ) :=
    (χb.contDiff (n := 1)).differentiable one_ne_zero
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hψc : Continuous ψ := hψ.continuous
  obtain ⟨A, hA0, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ k y, |coordinateDerivative k (χb : Vec d → ℝ) y| ≤ A := by
    have h := fun k : Fin d =>
      (contDiff_coordinateDerivative_top hχ k).continuous.bounded_above_of_compact_support
        ((χb.hasCompactSupport).fderiv_apply ℝ (unitVector k))
    choose A hA using h
    refine ⟨∑ k, |A k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k y => ?_⟩
    have h1 := hA k y
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |A k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  -- `∇χ` vanishes in `‖z‖ < 1` and in `‖z‖ > 2`
  have hχ0 : ∀ k (z : Vec d), (‖z‖ < 1 ∨ 2 < ‖z‖) →
      coordinateDerivative k (χb : Vec d → ℝ) z = 0 := by
    intro k z hz
    have hev : ∃ c : ℝ, (χb : Vec d → ℝ) =ᶠ[𝓝 z] fun _ => c := by
      rcases hz with hz | hz
      · refine ⟨1, ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
        exact χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
      · refine ⟨0, ?_⟩
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        by_contra h
        have hm : w ∈ Function.support (χb : Vec d → ℝ) := h
        rw [χb.support_eq, mem_ball_zero_iff] at hm
        exact absurd hm (not_lt.mpr (le_of_lt hw))
    obtain ⟨c, hc⟩ := hev
    simp only [coordinateDerivative]
    rw [hc.fderiv_eq]
    simp
  -- the bound on the second term of `∇(χ(c·)ψ)`
  set Bt : ℝ := 2 * 2 ^ (d + 1) * |K| * (A * d) with hBt
  have hBt0 : 0 ≤ Bt := by positivity
  have htail : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ y,
      |ψ y * ∑ k, F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y))| ≤
        Bt * (lemma536Weight y * euclideanNorm (F y)) := by
    intro c hc0 hc1 y
    have hw0 := lemma536Weight_pos y
    have hF0 : 0 ≤ euclideanNorm (F y) := Real.sqrt_nonneg _
    by_cases hy : ‖c • y‖ < 1 ∨ 2 < ‖c • y‖
    · have h0 : ∑ k, F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hχ0 k _ hy]; ring
      rw [h0, mul_zero, abs_zero]
      positivity
    · rw [not_or, not_lt, not_lt] at hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at hy1 hy2
      have hy0 : 1 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
      have hψy := hK.pow_mul_abs_le hy0
      have hw := one_le_lemma536Weight_of_ge hy0
      have hsum : |∑ k, F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y))| ≤
          c * (A * (d * euclideanNorm (F y))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k, |F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y))|
            ≤ ∑ _k : Fin d, c * (A * euclideanNorm (F y)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, abs_mul, abs_of_pos hc0]
              have h1 := abs_component_le_euclideanNorm (F y) k
              have h2 := hA k (c • y)
              calc |F y k| * (c * |coordinateDerivative k (χb : Vec d → ℝ) (c • y)|)
                  ≤ euclideanNorm (F y) * (c * A) :=
                    mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hc0.le) (by positivity) hF0
                _ = c * (A * euclideanNorm (F y)) := by ring
          _ = c * (A * (d * euclideanNorm (F y))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hψc : |ψ y| * c ≤ 2 * 2 ^ (d + 1) * |K| * lemma536Weight y := by
        have h1 : |ψ y| * c * ‖y‖ ^ (d + 1) ≤ 2 * |K| := by
          have h2 : |ψ y| * c * ‖y‖ ^ (d + 1) = (‖y‖ ^ d * |ψ y|) * (c * ‖y‖) := by ring
          rw [h2]
          have h3 : 0 ≤ ‖y‖ ^ d * |ψ y| := by positivity
          calc (‖y‖ ^ d * |ψ y|) * (c * ‖y‖) ≤ |K| * 2 :=
                mul_le_mul (hψy.trans (le_abs_self K)) hy2 (by positivity) (abs_nonneg K)
            _ = 2 * |K| := by ring
        have h4 : 0 ≤ |ψ y| * c := by positivity
        calc |ψ y| * c ≤ |ψ y| * c * (2 ^ (d + 1) * ‖y‖ ^ (d + 1) * lemma536Weight y) :=
              le_mul_of_one_le_right h4 hw
          _ = 2 ^ (d + 1) * lemma536Weight y * (|ψ y| * c * ‖y‖ ^ (d + 1)) := by ring
          _ ≤ 2 ^ (d + 1) * lemma536Weight y * (2 * |K|) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      rw [abs_mul]
      calc |ψ y| * |∑ k, F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y))|
          ≤ |ψ y| * (c * (A * (d * euclideanNorm (F y)))) :=
            mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = (|ψ y| * c) * (A * d * euclideanNorm (F y)) := by ring
        _ ≤ (2 * 2 ^ (d + 1) * |K| * lemma536Weight y) * (A * d * euclideanNorm (F y)) :=
            mul_le_mul_of_nonneg_right hψc (by positivity)
        _ = Bt * (lemma536Weight y * euclideanNorm (F y)) := by rw [hBt]; ring
  have htailm : ∀ c : ℝ, AEStronglyMeasurable (fun y => ψ y * ∑ k, F y k *
      (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y))) volume := fun c =>
    hψc.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hFk k).mul (continuous_const.mul ((contDiff_coordinateDerivative_top hχ k).continuous.comp
        (continuous_const_smul c))).aestronglyMeasurable)
  -- the identity for the cut-off `χ(c·)ψ`
  have hcut : ∀ c : ℝ, 0 < c → c ≤ 1 →
      (∫ y, χb (c • y) * dot (gradient ψ y) (F y)) +
        ∫ y, ψ y * ∑ k, F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y)) = 0 := by
    intro c hc0 hc1
    have hχc1 : ContDiff ℝ 1 (fun y => χb (c • y)) :=
      (χb.contDiff (n := 1)).comp (contDiff_const_smul c)
    have hψc1 : ContDiff ℝ 1 (fun y => χb (c • y) * ψ y) := hχc1.mul hψ
    have hχcd : Differentiable ℝ (fun y => χb (c • y)) :=
      hχd.comp (differentiable_id.const_smul c)
    have hsupp : HasCompactSupport (fun y => χb (c • y) * ψ y) :=
      (χb.hasCompactSupport.comp_smul hc0.ne').mul_right
    have hgc := continuous_gradient_of_contDiff hψc1
    have hgs : ∀ i, HasCompactSupport (fun y => gradient (fun y => χb (c • y) * ψ y) y i) :=
      fun i => hsupp.fderiv_apply ℝ (unitVector i)
    have h : ∫ x, dot (gradient (fun y => χb (c • y) * ψ y) x) (F x) = 0 :=
      (u.integral_dot_heat_average_flux_eq_zero
      (fun z r' hr' => u.integrable_heatKernel_mul_euclideanSq_grad hΛ z hr') hr
      (hψc1.continuous.memLp_of_hasCompactSupport hsupp)
      (fun i => ((continuous_apply i).comp hgc).memLp_of_hasCompactSupport (hgs i))
      (Lemma415Approx.hasWeakGradient_gradient_of_differentiable
        (hψc1.differentiable one_ne_zero) hgc Set.univ) hsupp).2
    have hgr : ∀ y, dot (gradient (fun y => χb (c • y) * ψ y) y) (F y) =
        χb (c • y) * dot (gradient ψ y) (F y) +
          ψ y * ∑ k, F y k * (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y)) := by
      intro y
      unfold dot gradient
      simp only [coordinateDerivative_mul_apply hχcd hψd]
      have hder : ∀ k, coordinateDerivative k (fun y => χb (c • y)) y =
          c * coordinateDerivative k (χb : Vec d → ℝ) (c • y) := fun k => by
        simp only [coordinateDerivative]
        exact fderiv_comp_smul_apply hχd c y (unitVector k)
      simp only [hder, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hi1 : Integrable fun y => χb (c • y) * dot (gradient ψ y) (F y) := by
      refine hdotint.norm.mono' ((hχ.continuous.comp
        (continuous_const_smul c)).aestronglyMeasurable.mul hdotm)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg χb.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) χb.le_one
    have hi2 : Integrable fun y => ψ y * ∑ k, F y k *
        (c * coordinateDerivative k (χb : Vec d → ℝ) (c • y)) :=
      (hF.const_mul Bt).mono' (htailm c) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact htail c hc0 hc1 y)
    simp only [hgr] at h
    rwa [integral_add hi1 hi2] at h
  -- the limits `c = 1/(n+1) → 0`
  have hsmall : ∀ y : Vec d, ∀ᶠ n : ℕ in atTop, ‖((n : ℝ) + 1)⁻¹ • y‖ < 1 := by
    intro y
    obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_lt_iff₀ hpos]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ ∧ ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n =>
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hlim1 : Tendsto (fun n : ℕ => ∫ y, χb (((n : ℝ) + 1)⁻¹ • y) * dot (gradient ψ y) (F y))
      atTop (𝓝 (∫ y, dot (gradient ψ y) (F y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |dot (gradient ψ y) (F y)|)
      (fun n => (hχ.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul hdotm)
      hdotint.abs (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg χb.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) χb.le_one
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsmall y] with n hn
      rw [χb.one_of_mem_closedBall (Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr hn)),
        one_mul]
  have hlim2 : Tendsto (fun n : ℕ => ∫ y, ψ y * ∑ k, F y k * (((n : ℝ) + 1)⁻¹ *
      coordinateDerivative k (χb : Vec d → ℝ) (((n : ℝ) + 1)⁻¹ • y))) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (fun y => Bt * (lemma536Weight y * euclideanNorm (F y))) (fun n => htailm _)
      (hF.const_mul Bt) (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact htail _ (hc n).1 (hc n).2 y)
      (Eventually.of_forall fun y => (tendsto_const_nhds (x := (0 : ℝ))).congr' (by
        filter_upwards [hsmall y] with n hn
        have h0 : ∑ k, F y k * (((n : ℝ) + 1)⁻¹ *
            coordinateDerivative k (χb : Vec d → ℝ) (((n : ℝ) + 1)⁻¹ • y)) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hχ0 k _ (Or.inl hn)]; ring
        rw [h0, mul_zero]))
    simpa using h
  have h3 : Tendsto (fun n : ℕ => ∫ y, χb (((n : ℝ) + 1)⁻¹ • y) * dot (gradient ψ y) (F y))
      atTop (𝓝 0) := by
    have := hlim2.neg
    rw [neg_zero] at this
    refine this.congr fun n => ?_
    have := hcut _ (hc n).1 (hc n).2
    linarith
  exact tendsto_nhds_unique hlim1 h3

end QSH
