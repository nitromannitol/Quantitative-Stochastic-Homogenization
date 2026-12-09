import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Weight
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianCauchy
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity

/-!
# `r^{-d} ∫ g²(·, r) → ‖f‖²_{L²}` in the proof of Theorem 5.26

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26 (AKM 14745-14751): "and, for `r` sufficiently large,
`|r^{-d} ∫_{ℝ^d} g²(·, r) - ‖f‖²_{L²(ℝ^d)}| ≤ c`."

The book gives no argument. By the change of variables `x = r x'`, `y = r y'`, the weight
`g(y, r) = ∫ f(x/r) Φ(t, x - y) dx` is the heat flow of `f` at time `t/r²`:
`g(r y', r) = (Φ(t/r², ·) * f)(y')` (`weight526_smul_eq_heatConv`), so
`r^{-d} ∫ g²(·, r) = ‖Φ(t/r², ·) * f‖²_{L²}`. Here `t = r^{2η} - r^{2η₁}`, so `t/r² → 0` since
`η < 1` (`tendsto_heatTime526`), and the heat flow is continuous at time `0` on `L²`
(`tendsto_eLpNorm_heatConv_sub`).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_smul' (r : ℝ) (w : Vec d) :
    euclideanSq (r • w) = r ^ 2 * euclideanSq w := by
  unfold euclideanSq dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem euclideanSq_sub_comm'' (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- **Parabolic scaling of the heat kernel**: `r^d Φ(t, r w) = Φ(t / r², w)`. -/
theorem euclideanHeatKernel_smul_mul_pow {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (w : Vec d) :
    euclideanHeatKernel t (r • w) * r ^ d = euclideanHeatKernel (t / r ^ 2) w := by
  unfold euclideanHeatKernel
  have hA : 0 < 4 * Real.pi * t := by positivity
  have hr2 : (r ^ 2) ^ ((d : ℝ) / 2) = r ^ d := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r d]
    congr 1
    push_cast
    ring
  have hpre : (4 * Real.pi * (t / r ^ 2)) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * r ^ d := by
    have hneg : (r ^ 2) ^ (-(d : ℝ) / 2) = (r ^ d)⁻¹ := by
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity), hr2]
    rw [show 4 * Real.pi * (t / r ^ 2) = 4 * Real.pi * t / r ^ 2 by ring,
      Real.div_rpow hA.le (by positivity), hneg, div_inv_eq_mul]
  rw [hpre, euclideanSq_smul']
  have hexp : -(r ^ 2 * euclideanSq w) / (4 * t) = -euclideanSq w / (4 * (t / r ^ 2)) := by
    field_simp
  rw [hexp]
  ring

/-- **The weight is the heat flow of `f`** after the scaling `y = r y'`:
`g(r y', r) = ∫ Φ(t/r², y' - u) f(u) du`. -/
theorem weight526_smul_eq_heatConv (f : Vec d → ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (y : Vec d) : weight526 f r t (r • y) = heatConv (t / r ^ 2) f y := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec d))
    (fun x => f (r⁻¹ • x) * euclideanHeatKernel t (x - r • y)) r (hR := hr.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h
  have hrd : (r ^ d : ℝ) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [weight526, heatConv, show (∫ x, f (r⁻¹ • x) * euclideanHeatKernel t (x - r • y)) =
    r ^ d * ∫ x, f (r⁻¹ • (r • x)) * euclideanHeatKernel t (r • x - r • y) by
      rw [h]; field_simp]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  have he : euclideanHeatKernel (t / r ^ 2) (y - u) = euclideanHeatKernel (t / r ^ 2) (u - y) := by
    unfold euclideanHeatKernel
    rw [euclideanSq_sub_comm'']
  rw [inv_smul_smul₀ hr.ne', ← smul_sub, he, ← euclideanHeatKernel_smul_mul_pow hr ht]
  ring

/-- `|‖h‖₂ - ‖f‖₂| ≤ ‖h - f‖₂` for `h, f ∈ L²`. -/
private theorem abs_toReal_eLpNorm_sub_le {h f : Vec d → ℝ} (hh : MemLp h 2 volume)
    (hf : MemLp f 2 volume) :
    |(eLpNorm h 2 volume).toReal - (eLpNorm f 2 volume).toReal| ≤
      (eLpNorm (fun x => h x - f x) 2 volume).toReal := by
  have := abs_norm_sub_norm_le (hh.toLp h) (hf.toLp f)
  rwa [Lp.norm_toLp, Lp.norm_toLp, ← MemLp.toLp_sub, Lp.norm_toLp] at this

/-- **The heat flow is continuous at time `0` on `L²`, in squared norm**:
`∫ (Φ(ε, ·) * f)² → ∫ f²` as `ε → 0⁺`. -/
theorem tendsto_integral_sq_heatConv {f : Vec d → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 volume) :
    Tendsto (fun ε => ∫ x, heatConv ε f x ^ 2) (𝓝[>] 0) (𝓝 (∫ x, f x ^ 2)) := by
  have h0 := tendsto_eLpNorm_heatConv_sub hfm hf
  have h1 : Tendsto (fun ε => (eLpNorm (fun x => heatConv ε f x - f x) 2 volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa only [Function.comp_def, ENNReal.toReal_zero] using this
  have h2 : Tendsto (fun ε => (eLpNorm (heatConv ε f) 2 volume).toReal) (𝓝[>] 0)
      (𝓝 (eLpNorm f 2 volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.norm_eq_abs]
    exact abs_toReal_eLpNorm_sub_le (memLp_heatConv hε hfm hf) hf
  rw [← sq_toReal_eLpNorm_two_eq hf]
  refine (h2.pow 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact sq_toReal_eLpNorm_two_eq (memLp_heatConv hε hfm hf)

/-- **`r^{-d} ∫ g²(·, r) → ‖f‖²_{L²}`** (AKM 14745-14751), for any heat times `t(r)` with
`t(r)/r² → 0⁺`. -/
theorem tendsto_integral_sq_weight526 {f : Vec d → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 volume) {τ : ℝ → ℝ} (hτ : Tendsto (fun r => τ r / r ^ 2) atTop (𝓝[>] 0)) :
    Tendsto (fun r => (r ^ d)⁻¹ * ∫ y, weight526 f r (τ r) y ^ 2) atTop
      (𝓝 (∫ x, f x ^ 2)) := by
  refine ((tendsto_integral_sq_heatConv hfm hf).comp hτ).congr' ?_
  have hpos : ∀ᶠ r in atTop, 0 < τ r / r ^ 2 := hτ (self_mem_nhdsWithin)
  filter_upwards [hpos, eventually_gt_atTop 0] with r hτr hr
  have ht : 0 < τ r := by
    have := mul_pos hτr (pow_pos hr 2)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')] at this
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec d))
    (fun y => weight526 f r (τ r) y ^ 2) r (hR := hr.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h
  simp only [Function.comp_apply]
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [weight526_smul_eq_heatConv f hr ht]

/-- The heat time of the proof: `t(r) = r^{2η} - r^{2η₁}` with `η₁ < η < 1` satisfies
`t(r)/r² → 0⁺`. -/
theorem tendsto_heatTime526 {η η₁ : ℝ} (hη₁ : η₁ < η) (hη : η < 1) :
    Tendsto (fun r : ℝ => (r ^ (2 * η) - r ^ (2 * η₁)) / r ^ 2) atTop (𝓝[>] 0) := by
  have e : ∀ r : ℝ, 0 < r → (r ^ (2 * η) - r ^ (2 * η₁)) / r ^ 2 =
      r ^ (2 * η - 2) - r ^ (2 * η₁ - 2) := fun r hr => by
    rw [sub_div, Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_two]
  have hA : Tendsto (fun r : ℝ => r ^ (2 * η - 2)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 2 - 2 * η) (by linarith)
    simpa [neg_sub] using this
  have hB : Tendsto (fun r : ℝ => r ^ (2 * η₁ - 2)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 2 - 2 * η₁) (by linarith)
    simpa [neg_sub] using this
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := hA.sub hB
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (e r hr).symm
  · filter_upwards [eventually_gt_atTop 1] with r hr
    have hr0 : 0 < r := by linarith
    rw [Set.mem_Ioi, e r hr0, sub_pos]
    exact Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)

end QSH
