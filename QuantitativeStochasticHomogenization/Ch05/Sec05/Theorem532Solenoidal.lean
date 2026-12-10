import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532ZeroMean

/-!
# Theorem 5.32, step 6: the solenoidal part `g` does not see `∇(φ_e ∗ Φ_{r^η})`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, proof of Theorem 5.32, AKM 15119-15124: "it suffices to verify that
`∫ g·∇(φ_e ∗ Φ_{r^η}) = 0`. This follows from the fact that `g ∈ L²_sol(ℝᵈ)`, (5.140) and
Theorem 4.1, by arguments similar to those used for (5.133)."

As for (5.133) (`HarmonicA1.integral_dot_gradient_heat_average_flux_eq_zero`), the argument is a
cut-off `χ(·/R)`: for `u = (φ_e ∗ Φ_ρ)(r·)`, which is `C¹` (`HeatCalculusData`),
`∫ χ(·/R) g·∇u = -∫ (u - u(0)) g·∇[χ(·/R)]` since `∇·g = 0` (`integral_cutoff_dot_gradient`);
the left side tends to `∫ g·∇u` (`|g| ≤ K(1 + |x|)^{-(d+1)}` by (5.140), and
`(1 + |x|)^{-(d+1)} |∇u|` is integrable by Theorem 4.1), and the right side is supported in the
annulus `R ≤ |x| ≤ 2R`, where `|g| ≤ K R^{-(d+1)}`, `|∇χ(·/R)| ≤ C/R` and
`|u(x) - u(0)| ≤ |x| ∫₀¹ |∇u(tx)| dt`. Theorem 4.1 gives `E|∇u| ≤ C` at every point, so the
expectation of the right side is `O(1/R)` (`lintegral_annulusBound_le`), and Fatou's lemma gives
`∫ g·∇u = 0` almost surely (`ae_integral_dot_correctorHeatGradient_smul_eq_zero`).

The divergence of `g` vanishes almost everywhere because `g` is `C¹` and weakly solenoidal
(`ae_divergence_eq_zero`). For the Helmholtz part `g = F - ā∇h` of (5.139):
`theorem_5_32_solenoidal_helmholtz`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Integration by parts against a weakly solenoidal `C¹` field -/

section Deterministic

variable {g : Vec d → Vec d} (hg : ∀ k, ContDiff ℝ 1 fun y => g y k)
include hg

/-- `(∂ₖ gₖ)` is continuous. -/
private theorem continuous_coordinateDerivative_component (k : Fin d) :
    Continuous fun x => coordinateDerivative k (fun y => g y k) x :=
  ((hg k).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `∫ (∇·g) φ = -∫ g·∇φ` for `φ ∈ C¹_c`. -/
theorem integral_divergence_mul_eq_neg {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, (∑ k, coordinateDerivative k (fun y => g y k) x) * φ x =
      -∫ x, dot (g x) (gradient φ x) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hφg : ∀ k, Continuous fun x => coordinateDerivative k φ x := fun k =>
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hk : ∀ k, ∫ x, coordinateDerivative k (fun y => g y k) x * φ x =
      -∫ x, g x k * coordinateDerivative k φ x := fun k => by
    have hgd : Differentiable ℝ fun y => g y k := (hg k).differentiable one_ne_zero
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => g y k) (g := φ) (v := unitVector k)
      ((continuous_coordinateDerivative_component hg k).mul hφ.continuous
        |>.integrable_of_hasCompactSupport hφc.mul_left)
      (((hg k).continuous.mul (hφg k)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply ℝ (unitVector k)).mul_left)
      (((hg k).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => hgd x) (fun x _ => hφd x)
    simp only [coordinateDerivative] at h ⊢
    rw [h, neg_neg]
  have hi1 : ∀ k ∈ Finset.univ, Integrable fun x =>
      coordinateDerivative k (fun y => g y k) x * φ x := fun k _ =>
    ((continuous_coordinateDerivative_component hg k).mul
      hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have hi2 : ∀ k ∈ Finset.univ, Integrable fun x => g x k * coordinateDerivative k φ x :=
    fun k _ => ((hg k).continuous.mul (hφg k)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (unitVector k)).mul_left
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hi1]
  simp only [dot, gradient]
  rw [integral_finsetSum _ hi2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => hk k

/-- **A weakly solenoidal `C¹` field has divergence zero almost everywhere.** -/
theorem ae_divergence_eq_zero (hdiv : HasWeakDivergence univ g fun _ => 0) :
    ∀ᵐ x, ∑ k, coordinateDerivative k (fun y => g y k) x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (continuous_finsetSum _ fun k _ => continuous_coordinateDerivative_component hg k
      ).locallyIntegrable fun φ hφ hφc => ?_
  have h := hdiv.2.2 φ ⟨hφ, hφc, subset_univ _⟩
  simp only [Measure.restrict_univ, zero_mul, integral_zero] at h
  simp only [smul_eq_mul]
  simp_rw [mul_comm (φ _)]
  rw [integral_divergence_mul_eq_neg hg (hφ.of_le (by norm_num)) hφc, h]
  simp

/-- **The cut-off identity**: for `∇·g = 0` a.e., `χ ∈ C¹_c` and `v ∈ C¹`,
`∫ χ g·∇v = -∫ v g·∇χ`. -/
theorem integral_cutoff_dot_gradient
    (hdiv0 : ∀ᵐ x, ∑ k, coordinateDerivative k (fun y => g y k) x = 0)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {v : Vec d → ℝ}
    (hv : Differentiable ℝ v) (hvg : Continuous (gradient v)) :
    ∫ x, χ x * dot (g x) (gradient v x) =
      -∫ x, v x * ∑ k, g x k * coordinateDerivative k χ x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hχg : ∀ k, Continuous fun x => coordinateDerivative k χ x := fun k =>
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvk : ∀ k, Continuous fun x => coordinateDerivative k v x := fun k =>
    (continuous_apply k).comp hvg
  have hgd : ∀ k, Differentiable ℝ fun y => g y k := fun k => (hg k).differentiable one_ne_zero
  have hgc : ∀ k, Continuous fun y => g y k := fun k => (hg k).continuous
  -- per coordinate
  have hk : ∀ k, ∫ x, χ x * g x k * coordinateDerivative k v x =
      -((∫ x, v x * (χ x * coordinateDerivative k (fun y => g y k) x)) +
        ∫ x, v x * (g x k * coordinateDerivative k χ x)) := fun k => by
    have hfd : Differentiable ℝ fun y => χ y * g y k := hχd.mul (hgd k)
    have hfc : HasCompactSupport fun y => χ y * g y k := hχc.mul_right
    have hder : ∀ x, coordinateDerivative k (fun y => χ y * g y k) x =
        χ x * coordinateDerivative k (fun y => g y k) x + g x k * coordinateDerivative k χ x :=
      fun x => coordinateDerivative_mul_apply hχd (hgd k) k x
    have hdc : Continuous fun x => coordinateDerivative k (fun y => χ y * g y k) x := by
      simp only [hder]
      exact (hχ.continuous.mul (continuous_coordinateDerivative_component hg k)).add
        ((hgc k).mul (hχg k))
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => χ y * g y k) (g := v) (v := unitVector k)
      ((hdc.mul hv.continuous).integrable_of_hasCompactSupport
        (hfc.fderiv_apply ℝ (unitVector k)).mul_right)
      (((hχ.continuous.mul (hgc k)).mul (hvk k)).integrable_of_hasCompactSupport hfc.mul_right)
      (((hχ.continuous.mul (hgc k)).mul hv.continuous).integrable_of_hasCompactSupport
        hfc.mul_right)
      (fun x _ => hfd x) (fun x _ => hv x)
    change ∫ x, χ x * g x k * coordinateDerivative k v x =
      -∫ x, coordinateDerivative k (fun y => χ y * g y k) x * v x at h
    rw [h]
    simp only [hder]
    have i1 : Integrable fun x => v x * (χ x * coordinateDerivative k (fun y => g y k) x) :=
      (hv.continuous.mul (hχ.continuous.mul (continuous_coordinateDerivative_component hg k))
        ).integrable_of_hasCompactSupport (hχc.mul_right.mul_left)
    have i2 : Integrable fun x => v x * (g x k * coordinateDerivative k χ x) :=
      (hv.continuous.mul ((hgc k).mul (hχg k))).integrable_of_hasCompactSupport
        ((hχc.fderiv_apply ℝ (unitVector k)).mul_left.mul_left)
    rw [← integral_add i1 i2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hzero : ∫ x, ∑ k, v x * (χ x * coordinateDerivative k (fun y => g y k) x) = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hdiv0] with x hx
    rw [← Finset.mul_sum, ← Finset.mul_sum, hx, mul_zero, mul_zero]
    rfl
  have j1 : ∀ k ∈ Finset.univ, Integrable fun x =>
      v x * (χ x * coordinateDerivative k (fun y => g y k) x) := fun k _ =>
    (hv.continuous.mul (hχ.continuous.mul (continuous_coordinateDerivative_component hg k))
      ).integrable_of_hasCompactSupport (hχc.mul_right.mul_left)
  have j2 : ∀ k ∈ Finset.univ, Integrable fun x => v x * (g x k * coordinateDerivative k χ x) :=
    fun k _ => (hv.continuous.mul ((hgc k).mul (hχg k))).integrable_of_hasCompactSupport
      ((hχc.fderiv_apply ℝ (unitVector k)).mul_left.mul_left)
  have j3 : ∀ k ∈ Finset.univ, Integrable fun x => χ x * g x k * coordinateDerivative k v x :=
    fun k _ => ((hχ.continuous.mul (hgc k)).mul (hvk k)).integrable_of_hasCompactSupport
      hχc.mul_right.mul_right
  have e1 : (fun x => χ x * dot (g x) (gradient v x)) =
      fun x => ∑ k, χ x * g x k * coordinateDerivative k v x := by
    funext x
    simp only [dot, gradient, Finset.mul_sum, mul_assoc]
  have e2 : (fun x => v x * ∑ k, g x k * coordinateDerivative k χ x) =
      fun x => ∑ k, v x * (g x k * coordinateDerivative k χ x) := by
    funext x
    rw [Finset.mul_sum]
  rw [e1, e2, integral_finsetSum _ j3, integral_finsetSum _ j2]
  rw [integral_finsetSum _ j1] at hzero
  simp only [hk, Finset.sum_neg_distrib, Finset.sum_add_distrib, hzero, zero_add]

end Deterministic

/-! ## The cut-off `χ(·/R)` and the limit `R → ∞` -/

/-- The cut-off of step 6: `χ = 1` on `{‖x‖ ≤ 1}`, `χ = 0` off `{‖x‖ < 2}` (sup norm). -/
def solenoidalCutoff (d : ℕ) : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A bound `A` on the partial derivatives of the cut-off. -/
theorem exists_coordinateDerivative_solenoidalCutoff_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : Fin d) (y : Vec d),
      |coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ) y| ≤ A := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (solenoidalCutoff d : Vec d → ℝ) := (solenoidalCutoff d).contDiff
  have h := fun k : Fin d =>
    (contDiff_coordinateDerivative_top hχ k).continuous.bounded_above_of_compact_support
      (((solenoidalCutoff d).hasCompactSupport).fderiv_apply ℝ (unitVector k))
  choose A hA using h
  refine ⟨∑ k, |A k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k y => ?_⟩
  have h1 := hA k y
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |A k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))

/-- `∇χ` vanishes in `‖z‖ < 1` and in `‖z‖ > 2`. -/
theorem coordinateDerivative_solenoidalCutoff_eq_zero (k : Fin d) {z : Vec d}
    (hz : ‖z‖ < 1 ∨ 2 < ‖z‖) :
    coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ) z = 0 := by
  set χb := solenoidalCutoff d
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

/-- `∂ₖ[χ(c·)](x) = c ∂ₖχ(cx)`. -/
theorem coordinateDerivative_solenoidalCutoff_comp_smul (k : Fin d) (c : ℝ) (x : Vec d) :
    coordinateDerivative k (fun y => (solenoidalCutoff d) (c • y)) x =
      c * coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ) (c • x) := by
  simp only [coordinateDerivative]
  exact fderiv_comp_smul_apply (((solenoidalCutoff d).contDiff (n := 1)).differentiable (by simp))
    c x (unitVector k)

section Limit

variable {g : Vec d → Vec d} (hg : ∀ k, ContDiff ℝ 1 fun y => g y k)
  (hdiv0 : ∀ᵐ x, ∑ k, coordinateDerivative k (fun y => g y k) x = 0)
  {K : ℝ} (hK : ∀ x, euclideanNorm (g x) ≤ K * lemma536Weight x)
include hg hdiv0 hK

/-- **The limit of the cut-off identity**: with `c = 1/(n+1)`,
`∫ (u - u(0)) g·∇[χ(c·)] → -∫ g·∇u`, if `(1 + ‖x‖)^{-(d+1)} |∇u|` is integrable. -/
theorem tendsto_integral_cutoff_sub {u : Vec d → ℝ} (hu : Differentiable ℝ u)
    (hug : Continuous (gradient u))
    (hint : Integrable fun x => lemma536Weight x * euclideanNorm (gradient u x)) :
    Tendsto (fun n : ℕ => ∫ x, (u x - u 0) * ∑ k, g x k *
        coordinateDerivative k (fun y => (solenoidalCutoff d) (((n : ℝ) + 1)⁻¹ • y)) x)
      atTop (𝓝 (-∫ x, dot (g x) (gradient u x))) := by
  set χb := solenoidalCutoff d
  have hχ1 : ∀ c : ℝ, ContDiff ℝ 1 (fun y => χb (c • y)) := fun c =>
    (χb.contDiff (n := 1)).comp (contDiff_const_smul c)
  have hgu : ∀ c : ℝ, gradient (fun x => u x - u 0) = gradient u := fun _ => by
    funext x i
    simp only [gradient, coordinateDerivative]
    rw [fderiv_sub_const]
  have hvd : Differentiable ℝ fun x => u x - u 0 := hu.sub_const _
  have hid : ∀ n : ℕ, ∫ x, (u x - u 0) * ∑ k, g x k *
      coordinateDerivative k (fun y => χb (((n : ℝ) + 1)⁻¹ • y)) x =
      -∫ x, χb (((n : ℝ) + 1)⁻¹ • x) * dot (g x) (gradient u x) := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := integral_cutoff_dot_gradient hg hdiv0 (hχ1 (((n : ℝ) + 1)⁻¹))
      (χb.hasCompactSupport.comp_smul (inv_pos.mpr hpos).ne') hvd
      (by rw [hgu 0]; exact hug)
    rw [hgu 0] at h
    rw [h, neg_neg]
  simp only [hid]
  refine Tendsto.neg ?_
  -- dominated convergence
  have hgcont : Continuous g := continuous_pi fun k => (hg k).continuous
  have hdm : AEStronglyMeasurable (fun x => dot (g x) (gradient u x)) volume := by
    unfold dot
    exact (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp hgcont).mul ((continuous_apply k).comp hug)).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence
    (fun x => K * (lemma536Weight x * euclideanNorm (gradient u x)))
    (fun n => ((χb.contDiff (n := 0)).continuous.comp
      (continuous_const_smul _)).aestronglyMeasurable.mul hdm)
    (hint.const_mul K) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (χb.nonneg)]
    calc χb (((n : ℝ) + 1)⁻¹ • x) * |dot (g x) (gradient u x)|
        ≤ 1 * (euclideanNorm (g x) * euclideanNorm (gradient u x)) :=
          mul_le_mul χb.le_one (abs_dot_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ K * lemma536Weight x * euclideanNorm (gradient u x) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (hK x) (Real.sqrt_nonneg _)
      _ = _ := by ring
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsm : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [χb.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hsm), one_mul]

omit hg hdiv0 in
/-- **The bound on the annulus**: with `c = 1/(n+1)`,
`|(u(x) - u(0)) g(x)·∇[χ(c·)](x)| ≤ 1_{‖x‖ ≤ 2/c} L c^{d+1} ∫₀¹ |∇u(tx)| dt`,
`L = 2 (d + 1) d A K`. -/
theorem abs_cutoff_term_le {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ (k : Fin d) (y : Vec d),
      |coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ) y| ≤ A)
    {u : Vec d → ℝ} (hu : Differentiable ℝ u) (hug : Continuous (gradient u)) (n : ℕ)
    (x : Vec d) :
    |(u x - u 0) * ∑ k, g x k *
        coordinateDerivative k (fun y => (solenoidalCutoff d) (((n : ℝ) + 1)⁻¹ • y)) x| ≤
      (Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1))).indicator
        (fun x => 2 * ((d : ℝ) + 1) * d * A * K * (((n : ℝ) + 1)⁻¹) ^ (d + 1) *
          ∫ t in (0 : ℝ)..1, euclideanNorm (gradient u (t • x))) x := by
  set c : ℝ := ((n : ℝ) + 1)⁻¹ with hc
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc0 : 0 < c := inv_pos.mpr hpos
  have hK0 : 0 ≤ K := by
    have h := hK 0
    have hw := lemma536Weight_pos (0 : Vec d)
    by_contra hneg
    have : K * lemma536Weight 0 < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hw
    linarith [Real.sqrt_nonneg (euclideanSq (g 0)), show euclideanNorm (g 0) =
      Real.sqrt (euclideanSq (g 0)) from rfl]
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..1, euclideanNorm (gradient u (t • x)) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  simp only [coordinateDerivative_solenoidalCutoff_comp_smul]
  by_cases hy : ‖c • x‖ < 1 ∨ 2 < ‖c • x‖
  · have h0 : ∑ k, g x k * (c * coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ)
        (c • x)) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [coordinateDerivative_solenoidalCutoff_eq_zero k hy]; ring
    rw [h0, mul_zero, abs_zero]
    exact Set.indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (by positivity)) (Nat.cast_nonneg d)) hA0) hK0)
      (pow_nonneg hc0.le _)) (intervalIntegral.integral_nonneg zero_le_one
        fun _ _ => Real.sqrt_nonneg _)) _
  rw [not_or, not_lt, not_lt] at hy
  obtain ⟨hy1, hy2⟩ := hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at hy1 hy2
  have hxc : c⁻¹ ≤ ‖x‖ := by rw [inv_le_iff_one_le_mul₀ hc0]; linarith
  have hxc2 : ‖x‖ ≤ 2 * c⁻¹ := by rw [le_mul_inv_iff₀ hc0]; linarith
  have hcinv : c⁻¹ = (n : ℝ) + 1 := by rw [hc, inv_inv]
  have hxm : x ∈ Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)) := by
    rw [mem_closedBall_zero_iff, ← hcinv]; exact hxc2
  rw [Set.indicator_of_mem hxm]
  -- the three factors
  have hg0 : 0 ≤ euclideanNorm (g x) := Real.sqrt_nonneg _
  have hsum : |∑ k, g x k * (c * coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ)
      (c • x))| ≤ c * (A * (d * euclideanNorm (g x))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |g x k * (c * coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ) (c • x))|
        ≤ ∑ _k : Fin d, c * (A * euclideanNorm (g x)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hc0]
          have h1 := abs_component_le_euclideanNorm (g x) k
          have h2 := hA k (c • x)
          calc |g x k| * (c * |coordinateDerivative k (solenoidalCutoff d : Vec d → ℝ) (c • x)|)
              ≤ euclideanNorm (g x) * (c * A) :=
                mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hc0.le) (by positivity) hg0
            _ = c * (A * euclideanNorm (g x)) := by ring
      _ = c * (A * (d * euclideanNorm (g x))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hgx : euclideanNorm (g x) ≤ K * c ^ (d + 1) := by
    refine (hK x).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [lemma536Weight_eq]
    have hcp : c ^ (d + 1) = ((c⁻¹) ^ (d + 1))⁻¹ := by rw [inv_pow, inv_inv]
    rw [hcp]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hseg := abs_sub_le_integral_segment hu hug 0 x
  simp only [smul_zero, add_zero, sub_zero] at hseg
  have hex : euclideanNorm x ≤ ((d : ℝ) + 1) * (2 * c⁻¹) :=
    (euclideanNorm_le_dimension_mul_norm x).trans
      (mul_le_mul_of_nonneg_left hxc2 (by positivity))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [abs_mul]
  calc |u x - u 0| * |∑ k, g x k * (c * coordinateDerivative k
        (solenoidalCutoff d : Vec d → ℝ) (c • x))|
      ≤ (((d : ℝ) + 1) * (2 * c⁻¹) * ∫ t in (0 : ℝ)..1, euclideanNorm (gradient u (t • x))) *
          (c * (A * (d * (K * c ^ (d + 1))))) := by
        refine mul_le_mul (hseg.trans (mul_le_mul_of_nonneg_right hex hI0)) (hsum.trans ?_)
          (abs_nonneg _) (by positivity)
        gcongr
    _ = 2 * ((d : ℝ) + 1) * d * A * K * c ^ (d + 1) *
          ∫ t in (0 : ℝ)..1, euclideanNorm (gradient u (t • x)) := by
        field_simp

end Limit

/-! ## Almost surely: Theorem 4.1 and Fatou's lemma -/

/-- `|∇(φ_e ∗ Φ_ρ)|` through the jointly measurable version: `|∑ eᵢ ∫ Φ_{y,ρ} Wᵢ - e|`. -/
def heatGradientNormVersion {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (ρ : ℝ) (w : CoefficientField d Λ × Vec d) : ℝ :=
  euclideanNorm (lemma536AverageVersion S e ρ w.2 w.1 - e)

theorem measurable_heatGradientNormVersion {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (ρ : ℝ) :
    Measurable (heatGradientNormVersion S e ρ) :=
  measurable_euclideanNorm_lemma536AverageVersion_sub_uncurry S e ρ

/-- **Theorem 4.1 in expectation**: `E|∇(φ_e ∗ Φ_ρ)(y)| ≤ M` for every `y`, `M = 2 C ρ^{-d/2}`
(the mean of an `O_1` bound, `OsBound.integrable_and_integral_le`). -/
theorem exists_lintegral_heatGradientNormVersion_le (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ y : Vec d,
        ∫⁻ a, ENNReal.ofReal (heatGradientNormVersion S e ρ (a, y)) ∂P ≤
          ENNReal.ofReal (2 * (C * ρ ^ (-(d : ℝ) / 2))) := by
  obtain ⟨C, hC, hgb⟩ := osBound_lemma536AverageVersion_sub hd hΛ one_pos one_lt_two
  refine ⟨C, hC, fun P hP S e he ρ hρ y => ?_⟩
  have := hP.1
  obtain ⟨hi, hle⟩ := (hgb P hP S e he y ρ hρ).integrable_and_integral_le le_rfl
    (fun _ => Real.sqrt_nonneg _)
  have h := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  unfold heatGradientNormVersion
  rw [← h]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Almost surely `(1 + |x|)^{-(d+1)} r |∇(φ_e ∗ Φ_ρ)(rx)|` is integrable** (the version
`heatGradientNormVersion`): Theorem 4.1 in expectation and Tonelli. -/
private theorem ae_integrable_weight_mul_heatGradientNormVersion (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ a ∂P, Integrable fun x =>
      lemma536Weight x * (r * heatGradientNormVersion S e ρ (a, r • x)) := by
  have := hP.1
  obtain ⟨Cg, -, hE0⟩ := exists_lintegral_heatGradientNormVersion_le hd hΛ
  set M : ℝ := 2 * (Cg * ρ ^ (-(d : ℝ) / 2)) with hM
  have hE := hE0 P hP S e he ρ hρ
  set V := heatGradientNormVersion S e ρ with hVdef
  have hVm : Measurable V := measurable_heatGradientNormVersion S e ρ
  have hV0 : ∀ w, 0 ≤ V w := fun _ => Real.sqrt_nonneg _
  have hm : Measurable fun p : CoefficientField d Λ × Vec d =>
      ENNReal.ofReal (lemma536Weight p.2 * (r * V (p.1, r • p.2))) :=
    ENNReal.measurable_ofReal.comp ((measurable_lemma536Weight.comp measurable_snd).mul
      (measurable_const.mul (hVm.comp (measurable_fst.prodMk
        (measurable_snd.const_smul r)))))
  have hlt : ∫⁻ a, (∫⁻ x, ENNReal.ofReal (lemma536Weight x * (r * V (a, r • x)))) ∂P ≠ ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine (lt_of_le_of_lt (b := ∫⁻ x : Vec d,
      ENNReal.ofReal (lemma536Weight x * r) * ENNReal.ofReal M) ?_ ?_).ne
    · refine lintegral_mono fun x => ?_
      have hw := (lemma536Weight_pos x).le
      simp only [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hw hr.le)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hE (r • x)
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top (integrable_lemma536Weight.mul_const r).lintegral_lt_top
        ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hm.lintegral_prod_right' hlt] with a ha
  refine ⟨(measurable_lemma536Weight.mul (measurable_const.mul
    (hVm.comp (measurable_const.prodMk (measurable_const_smul r))))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ?_).mpr ha⟩
  exact Eventually.of_forall fun x =>
    mul_nonneg (lemma536Weight_pos x).le (mul_nonneg hr.le (hV0 _))

/-- **The annulus bound of step 6 vanishes along a subsequence**: for `L ≥ 0` and
`U_n = L (n+1)^{-(d+1)} ∫_{B_{2(n+1)}} ∫_0^1 r |∇(φ_e ∗ Φ_ρ)(rtx)| dt dx`, `E U_n → 0`
(Theorem 4.1 in expectation and Tonelli), so `liminf U_n = 0` almost surely (Fatou). -/
private theorem ae_liminf_annulusBound_eq_zero (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r) {L : ℝ}
    (hL0 : 0 ≤ L) :
    ∀ᵐ a ∂P, liminf (fun n : ℕ => ENNReal.ofReal (L * ((n : ℝ) + 1)⁻¹ ^ (d + 1)) *
      ∫⁻ x in Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)),
        ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r * heatGradientNormVersion S e ρ (a, r • (t • x)))) atTop = 0 := by
  have := hP.1
  obtain ⟨Cg, hCg, hE0⟩ := exists_lintegral_heatGradientNormVersion_le hd hΛ
  set M : ℝ := 2 * (Cg * ρ ^ (-(d : ℝ) / 2)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hE := hE0 P hP S e he ρ hρ
  set V := heatGradientNormVersion S e ρ with hVdef
  have hVm : Measurable V := measurable_heatGradientNormVersion S e ρ
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hcdef
  set G : CoefficientField d Λ × Vec d × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (r * V (p.1, r • (p.2.2 • p.2.1))) with hGdef
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (measurable_const.mul
    (hVm.comp (measurable_fst.prodMk (((measurable_snd.comp measurable_snd).smul
      (measurable_fst.comp measurable_snd)).const_smul r))))
  set U : ℕ → CoefficientField d Λ → ℝ≥0∞ := fun n a =>
    ENNReal.ofReal (L * c n ^ (d + 1)) *
      ∫⁻ x in Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)),
        ∫⁻ t in Ioc (0 : ℝ) 1, G (a, x, t) with hUdef
  have hGin : Measurable fun q : (CoefficientField d Λ × Vec d) =>
      ∫⁻ t in Ioc (0 : ℝ) 1, G (q.1, q.2, t) := by
    have : Measurable fun q : (CoefficientField d Λ × Vec d) × ℝ => G (q.1.1, q.1.2, q.2) :=
      hGm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact this.lintegral_prod_right'
  have hUm : ∀ n, Measurable (U n) := fun n =>
    (hGin.lintegral_prod_right' (ν := volume.restrict
      (Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1))))).const_mul _
  -- `E U_n ≤ ofReal (L c^{d+1}) (4(n+1))^d r M`
  have hEU : ∀ n, ∫⁻ a, U n a ∂P ≤ ENNReal.ofReal (L * c n ^ (d + 1)) *
      (ENNReal.ofReal (2 * (2 * ((n : ℝ) + 1))) ^ d * ENNReal.ofReal (r * M)) := fun n => by
    rw [lintegral_const_mul _ (hGin.lintegral_prod_right' (ν := volume.restrict
      (Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)))))]
    refine mul_le_mul_of_nonneg_left ?_ (by simp)
    have hGin' : Measurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
        ∫⁻ t in Ioc (0 : ℝ) 1, G (a, x, t)) := hGin
    rw [lintegral_lintegral_swap hGin'.aemeasurable]
    calc ∫⁻ x in Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)),
          ∫⁻ a, (∫⁻ t in Ioc (0 : ℝ) 1, G (a, x, t)) ∂P
        ≤ ∫⁻ _x in Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)),
            ENNReal.ofReal (r * M) := by
          refine lintegral_mono fun x => ?_
          have hm2 : Measurable fun q : CoefficientField d Λ × ℝ => G (q.1, x, q.2) :=
            hGm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
          have hm2' : Measurable (Function.uncurry fun (a : CoefficientField d Λ) (t : ℝ) =>
              G (a, x, t)) := hm2
          rw [lintegral_lintegral_swap hm2'.aemeasurable]
          calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ a, G (a, x, t) ∂P
              ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal (r * M) := by
                refine lintegral_mono fun t => ?_
                simp only [hGdef, ENNReal.ofReal_mul hr.le]
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                gcongr
                exact hE _
            _ = ENNReal.ofReal (r * M) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ = ENNReal.ofReal (2 * (2 * ((n : ℝ) + 1))) ^ d * ENNReal.ofReal (r * M) := by
          rw [setLIntegral_const, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
            mul_comm, ENNReal.ofReal_pow (by positivity)]
  have hEU0 : Tendsto (fun n : ℕ => ENNReal.ofReal (L * c n ^ (d + 1)) *
      (ENNReal.ofReal (2 * (2 * ((n : ℝ) + 1))) ^ d * ENNReal.ofReal (r * M))) atTop (𝓝 0) := by
    have he : ∀ n : ℕ, ENNReal.ofReal (L * c n ^ (d + 1)) *
        (ENNReal.ofReal (2 * (2 * ((n : ℝ) + 1))) ^ d * ENNReal.ofReal (r * M)) =
        ENNReal.ofReal (L * 4 ^ d * (r * M) * (1 / ((n : ℝ) + 1))) := fun n => by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hq : ((n : ℝ) + 1) ^ d ≠ 0 := pow_ne_zero _ hpos.ne'
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hcdef]
      have h4 : (2 * (2 * ((n : ℝ) + 1))) ^ d = 4 ^ d * ((n : ℝ) + 1) ^ d := by
        rw [← mul_pow, ← mul_assoc]; norm_num
      have hc1 : (((n : ℝ) + 1) ^ d)⁻¹ * ((n : ℝ) + 1) ^ d = 1 := inv_mul_cancel₀ hq
      rw [h4, pow_succ, inv_pow]
      calc L * ((((n : ℝ) + 1) ^ d)⁻¹ * ((n : ℝ) + 1)⁻¹) * (4 ^ d * ((n : ℝ) + 1) ^ d * (r * M))
          = L * 4 ^ d * (r * M) * ((n : ℝ) + 1)⁻¹ *
              ((((n : ℝ) + 1) ^ d)⁻¹ * ((n : ℝ) + 1) ^ d) := by ring
        _ = _ := by rw [hc1, one_div, mul_one]
    simp only [he]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (L * 4 ^ d * (r * M))
  -- Fatou: `liminf U_n = 0` almost surely
  have hle : ∫⁻ a, liminf (fun n => U n a) atTop ∂P = 0 := by
    refine le_antisymm ((lintegral_liminf_le hUm).trans ?_) (by simp)
    refine (liminf_le_liminf (Eventually.of_forall hEU)).trans ?_
    rw [hEU0.liminf_eq]
  exact (lintegral_eq_zero_iff (Measurable.liminf hUm)).mp hle

/-- **Step 6 for a weakly solenoidal `C¹` field with the decay (5.140)**: for `e ∈ B₁`, `ρ ≥ 1`,
`r > 0`, almost surely `∫ g(x)·∇(φ_e ∗ Φ_ρ)(rx) dx = 0`. -/
theorem ae_integral_dot_correctorHeatGradient_smul_eq_zero (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {r : ℝ} (hr : 0 < r)
    {g : Vec d → Vec d} (hg : ∀ k, ContDiff ℝ 1 fun y => g y k)
    (hdiv : HasWeakDivergence univ g fun _ => 0) {K : ℝ}
    (hK : ∀ x, euclideanNorm (g x) ≤ K * lemma536Weight x) :
    ∀ᵐ a ∂P, ∫ x, dot (g x) (correctorHeatGradient S e ρ a (r • x)) = 0 := by
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  have hdiv0 := ae_divergence_eq_zero hg hdiv
  obtain ⟨A, hA0, hA⟩ := exists_coordinateDerivative_solenoidalCutoff_le (d := d)
  set V := heatGradientNormVersion S e ρ with hVdef
  have hev := ae_lemma536Event S e hd hΛ hP
  have hK0 : 0 ≤ K := by
    have h := hK 0
    have hw := lemma536Weight_pos (0 : Vec d)
    by_contra hneg
    have : K * lemma536Weight 0 < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hw
    linarith [Real.sqrt_nonneg (euclideanSq (g 0)), show euclideanNorm (g 0) =
      Real.sqrt (euclideanSq (g 0)) from rfl]
  -- the function `u_a(x) = (φ_e ∗ Φ_ρ)(rx)` on the event
  set W : CoefficientField d Λ → Vec d → ℝ := fun a x' =>
    ∫ y, heatKernel x' ρ y * (S.corrector e).potential a y with hWdef
  have hWprop : ∀ a, Lemma536Event S e a →
      Differentiable ℝ (W a) ∧ Continuous (gradient (W a)) ∧
        ∀ y, gradient (W a) y = lemma536AverageVersion S e ρ y a - e := fun a ha => by
    have hWs : W a = heatSmooth (ρ ^ 2) ((S.corrector e).potential a) :=
      funext fun x' => integral_heatKernel_mul_eq_heatSmooth x' ρ _
    have hρ2 : 0 < ρ ^ 2 := by positivity
    refine ⟨hWs ▸ ha.heat.differentiable_heatSmooth hρ2,
      hWs ▸ ha.heat.continuous_gradient_heatSmooth hρ2, fun y => ?_⟩
    exact ha.correctorHeatGradient_eq hρ0 y
  set u : CoefficientField d Λ → Vec d → ℝ := fun a x => W a (r • x) with hudef
  have huprop : ∀ a, Lemma536Event S e a →
      Differentiable ℝ (u a) ∧ Continuous (gradient (u a)) ∧
        ∀ x, gradient (u a) x = r • (lemma536AverageVersion S e ρ (r • x) a - e) :=
    fun a ha => by
      obtain ⟨hWd, hWg, hWe⟩ := hWprop a ha
      have hgr : ∀ x, gradient (u a) x = r • gradient (W a) (r • x) := fun x => by
        funext i
        simp only [hudef, gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul]
        exact fderiv_comp_smul_apply hWd r x (unitVector i)
      refine ⟨hWd.comp (differentiable_id.const_smul r), ?_, fun x => by rw [hgr, hWe]⟩
      have : gradient (u a) = fun x => r • gradient (W a) (r • x) := funext hgr
      rw [this]
      exact (hWg.comp (continuous_const_smul r)).const_smul r
  have hnorm : ∀ a, Lemma536Event S e a → ∀ x,
      euclideanNorm (gradient (u a) x) = r * V (a, r • x) := fun a ha x => by
    rw [(huprop a ha).2.2 x, euclideanNorm_smul_eq_abs_mul, abs_of_pos hr]
    rfl
  -- the weighted integrability of `∇u`, almost surely
  have hint := ae_integrable_weight_mul_heatGradientNormVersion hd hΛ hP S he hρ hr
  -- the annulus bound `U_n`, with `liminf U_n = 0` almost surely (Fatou)
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hcdef
  set L : ℝ := 2 * ((d : ℝ) + 1) * d * A * K with hL
  have hL0 : 0 ≤ L := by positivity
  set G : CoefficientField d Λ × Vec d × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (r * V (p.1, r • (p.2.2 • p.2.1))) with hGdef
  set U : ℕ → CoefficientField d Λ → ℝ≥0∞ := fun n a =>
    ENNReal.ofReal (L * c n ^ (d + 1)) *
      ∫⁻ x in Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1)),
        ∫⁻ t in Ioc (0 : ℝ) 1, G (a, x, t) with hUdef
  have hliminf : ∀ᵐ a ∂P, liminf (fun n => U n a) atTop = 0 :=
    ae_liminf_annulusBound_eq_zero hd hΛ hP S he hρ hr hL0
  -- the conclusion
  filter_upwards [hev, hint, hliminf] with a ha hia hla
  obtain ⟨hud, hug, hgu⟩ := huprop a ha
  have hintu : Integrable fun x => lemma536Weight x * euclideanNorm (gradient (u a) x) := by
    simp only [hnorm a ha]
    exact hia
  have hT := tendsto_integral_cutoff_sub hg hdiv0 hK hud hug hintu
  -- the bound `|B_n| ≤ U_n`
  have hB : ∀ n : ℕ, ENNReal.ofReal |∫ x, (u a x - u a 0) * ∑ k, g x k *
      coordinateDerivative k (fun y => (solenoidalCutoff d) (((n : ℝ) + 1)⁻¹ • y)) x| ≤
      U n a := fun n => by
    rw [← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [Real.enorm_eq_ofReal_abs]
    calc ∫⁻ x, ENNReal.ofReal |(u a x - u a 0) * ∑ k, g x k *
          coordinateDerivative k (fun y => (solenoidalCutoff d) (((n : ℝ) + 1)⁻¹ • y)) x|
        ≤ ∫⁻ x, (Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1))).indicator
            (fun x => ENNReal.ofReal (L * c n ^ (d + 1)) *
              ∫⁻ t in Ioc (0 : ℝ) 1, G (a, x, t)) x := by
          refine lintegral_mono fun x => ?_
          have h1 := abs_cutoff_term_le hK hA0 hA hud hug n x
          by_cases hx : x ∈ Metric.closedBall (0 : Vec d) (2 * ((n : ℝ) + 1))
          · rw [Set.indicator_of_mem hx] at h1 ⊢
            refine (ENNReal.ofReal_le_ofReal h1).trans ?_
            rw [ENNReal.ofReal_mul (by positivity)]
            gcongr
            rw [intervalIntegral.integral_of_le zero_le_one]
            refine (ofReal_integral_le_lintegral_ofReal' fun _ => Real.sqrt_nonneg _).trans
              (le_of_eq ?_)
            refine lintegral_congr fun t => ?_
            show ENNReal.ofReal (euclideanNorm (gradient (u a) (t • x))) = G (a, x, t)
            rw [hnorm a ha, hGdef]
          · rw [Set.indicator_of_notMem hx] at h1 ⊢
            exact (ENNReal.ofReal_of_nonpos h1).le
      _ = U n a := by
          rw [lintegral_indicator measurableSet_closedBall,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal |∫ x, (u a x - u a 0) * ∑ k, g x k *
      coordinateDerivative k (fun y => (solenoidalCutoff d) (((n : ℝ) + 1)⁻¹ • y)) x|) atTop
      (𝓝 (ENNReal.ofReal |-∫ x, dot (g x) (gradient (u a) x)|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp hT)
  have h0 : ENNReal.ofReal |∫ x, dot (g x) (gradient (u a) x)| = 0 := by
    refine le_antisymm ?_ (by simp)
    rw [← abs_neg, ← hlim.liminf_eq, ← hla]
    exact liminf_le_liminf (Eventually.of_forall hB)
  have hI : ∫ x, dot (g x) (gradient (u a) x) = 0 :=
    abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (abs_nonneg _))
  have hsc : ∀ x, dot (g x) (gradient (u a) x) =
      r * dot (g x) (correctorHeatGradient S e ρ a (r • x)) := fun x => by
    rw [hgu x, ← ha.correctorHeatGradient_eq hρ0 (r • x)]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hsc, integral_const_mul] at hI
  exact (mul_eq_zero.mp hI).resolve_left hr.ne'


/-! ## The Helmholtz part `g = F - ā∇h` of (5.139) -/

section Helmholtz

variable {a : Mat d} (hd0 : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
  {F : Vec d → Vec d} (hF : HasGaussianTail F)
include hd0 hsym ha hF

/-- The components of `g = F - ā∇h` are smooth. -/
theorem contDiff_helmholtzSolenoidalPart_apply (k : Fin d) :
    ContDiff ℝ 1 fun y => helmholtzSolenoidalPart a F y k := by
  have hh := contDiff_constantCoefficientPotential_of_hasGaussianTail hd0 hsym ha hF
  have hFk : ContDiff ℝ (⊤ : ℕ∞) fun y => F y k := contDiff_pi.mp hF.contDiff k
  have hgk : ContDiff ℝ (⊤ : ℕ∞) fun y =>
      a.mulVec (gradient (WhiteNoise.constantCoefficientPotential a F) y) k := by
    simp only [Matrix.mulVec, dotProduct, gradient]
    exact ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_coordinateDerivative_top hh j)
  exact (hFk.sub hgk).of_le (by norm_num)

omit hd0 hsym ha hF in
/-- A compactly supported continuous field is bounded by `K (1 + ‖x‖)^{-(d+1)}`. -/
theorem exists_euclideanNorm_le_lemma536Weight_of_hasCompactSupport (hFc : HasCompactSupport F)
    (hFcont : Continuous F) :
    ∃ K : ℝ, ∀ x, euclideanNorm (F x) ≤ K * lemma536Weight x := by
  obtain ⟨R, hR1, hFR⟩ := exists_one_le_radius_of_hasCompactSupport hFc
  have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have hc : Continuous fun x => euclideanNorm (F x) := continuous_euclideanNorm.comp hFcont
  have hcs : HasCompactSupport fun x => euclideanNorm (F x) := hFc.comp_left h0
  obtain ⟨MF, hMF⟩ := hc.bounded_above_of_compact_support hcs
  refine ⟨|MF| * (1 + R) ^ (d + 1), fun x => ?_⟩
  have hw : 0 < lemma536Weight x := lemma536Weight_pos x
  by_cases hx : F x = 0
  · rw [hx, h0]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)) hw.le
  · have hxR : ‖x‖ ≤ R := (norm_le_euclideanNorm x).trans (hFR x hx)
    have hwR : 1 ≤ (1 + R) ^ (d + 1) * lemma536Weight x := by
      rw [lemma536Weight_eq, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hb : euclideanNorm (F x) ≤ MF := by
      have h := hMF x
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    calc euclideanNorm (F x) ≤ |MF| * 1 := by rw [mul_one]; exact hb.trans (le_abs_self _)
      _ ≤ |MF| * ((1 + R) ^ (d + 1) * lemma536Weight x) :=
          mul_le_mul_of_nonneg_left hwR (abs_nonneg _)
      _ = |MF| * (1 + R) ^ (d + 1) * lemma536Weight x := by ring

omit hd0 hsym ha in
/-- A field with Gaussian tails is bounded by `K (1 + ‖x‖)^{-(d+1)}`: `|F_i(x)| ≤ C e^{-|x|²/C}`
and `e^{-t²/(8C)} ≤ (d + 1)! (8C)^{d+1} t^{-(d+1)}` for `t = 1 + |x| ≥ 1`. -/
theorem HasGaussianTail.exists_euclideanNorm_le_lemma536Weight :
    ∃ K : ℝ, ∀ x, euclideanNorm (F x) ≤ K * lemma536Weight x := by
  choose C hC hb using fun i => (hF i).exists_abs_le
  set C₀ : ℝ := 1 + ∑ i, C i with hC₀def
  have hC₀ : 0 < C₀ := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hC i).le
    linarith
  have hCi : ∀ i, C i ≤ C₀ := fun i => by
    have := Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)
    linarith
  set B : ℝ := ((Nat.factorial (d + 1) : ℕ) : ℝ) * (8 * C₀) ^ (d + 1) with hBdef
  refine ⟨Real.sqrt d * (C₀ * (Real.exp (1 / (4 * C₀)) * B)), fun x => ?_⟩
  set t : ℝ := 1 + euclideanNorm x with htdef
  have hx0 := euclideanNorm_nonneg x
  have ht1 : 1 ≤ t := by linarith
  have hsq : euclideanSq x = euclideanNorm x ^ 2 := (euclideanSq_eq_euclideanNorm_sq x)
  -- the Gaussian against `t^{-(d+1)}`
  have h1 : Real.exp (-euclideanSq x / C₀) ≤
      Real.exp (1 / (4 * C₀)) * Real.exp (-(t ^ 2 / (8 * C₀))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hsq, htdef]
    have : (1 + euclideanNorm x) ^ 2 ≤ 2 + 2 * euclideanNorm x ^ 2 := by
      nlinarith [sq_nonneg (euclideanNorm x - 1)]
    have e : 1 / (4 * C₀) + euclideanNorm x ^ 2 / C₀ =
        (2 + 8 * euclideanNorm x ^ 2) / (8 * C₀) := by
      field_simp
      ring
    have h : (1 + euclideanNorm x) ^ 2 / (8 * C₀) ≤ (2 + 8 * euclideanNorm x ^ 2) / (8 * C₀) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (euclideanNorm x)]) (by positivity)
    rw [neg_div]
    linarith
  have h2 := exp_neg_sq_div_le_rpow (d := d) hC₀ ht1 (β := -((d : ℝ) + 1)) (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)
  have h3 : t ^ (-((d : ℝ) + 1)) ≤ lemma536Weight x := by
    unfold lemma536Weight
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [norm_le_euclideanNorm x]) (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
  have hw : 0 ≤ lemma536Weight x := (lemma536Weight_pos x).le
  refine (euclideanNorm_le_sqrt_mul_of_abs_le
    (M := C₀ * (Real.exp (1 / (4 * C₀)) * B) * lemma536Weight x) fun i => ?_).trans
    (le_of_eq (by ring))
  calc |F x i| ≤ C i * Real.exp (-euclideanSq x / C i) := hb i x
    _ ≤ C₀ * Real.exp (-euclideanSq x / C₀) := gaussianBound_mono (hC i) (hCi i) x
    _ ≤ C₀ * (Real.exp (1 / (4 * C₀)) * (B * t ^ (-((d : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
          hC₀.le
    _ ≤ C₀ * (Real.exp (1 / (4 * C₀)) * (B * lemma536Weight x)) := by
        gcongr
    _ = C₀ * (Real.exp (1 / (4 * C₀)) * B) * lemma536Weight x := by ring

/-- `|∇h(x)| ≤ K (1 + ‖x‖)^{-(d+1)}` for `F` of mean zero, from (5.140). -/
theorem exists_euclideanNorm_gradient_helmholtzPotential_le (hmean : ∀ i, ∫ y, F y i = 0) :
    ∃ K : ℝ, ∀ x, euclideanNorm (gradient (WhiteNoise.constantCoefficientPotential a F) x) ≤
      K * lemma536Weight x := by
  obtain ⟨K₀, hK₀⟩ := exists_helmholtzPotential_decay hd0 hsym ha hF hmean
  refine ⟨|K₀|, fun x => ?_⟩
  set G := euclideanNorm (gradient (WhiteNoise.constantCoefficientPotential a F) x) with hG
  set H := |WhiteNoise.constantCoefficientPotential a F x| with hH
  have hk : (1 + euclideanNorm x) ^ d * H + (1 + euclideanNorm x) ^ (d + 1) * G ≤ K₀ := hK₀ x
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hp0 : 0 ≤ (1 + euclideanNorm x) ^ d * H :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)
      (abs_nonneg _)
  have h2 : (1 + euclideanNorm x) ^ (d + 1) * G ≤ |K₀| := by linarith [le_abs_self K₀]
  have hnx : ‖x‖ ≤ euclideanNorm x := norm_le_euclideanNorm x
  rw [lemma536Weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc G * (1 + ‖x‖) ^ (d + 1) ≤ G * (1 + euclideanNorm x) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hG0
    _ ≤ |K₀| := by rw [mul_comm]; exact h2

/-- **(5.140) for `g`**: for `F` of mean zero, `|g(x)| ≤ K (1 + ‖x‖)^{-(d+1)}`: `F` has Gaussian
tails and `|∇h(x)| ≤ K (1 + |x|)^{-(d+1)}` (`exists_helmholtzPotential_decay`). -/
theorem exists_euclideanNorm_helmholtzSolenoidalPart_le (hmean : ∀ i, ∫ y, F y i = 0) :
    ∃ K : ℝ, ∀ x, euclideanNorm (helmholtzSolenoidalPart a F x) ≤ K * lemma536Weight x := by
  obtain ⟨K₁, hK₁⟩ := hF.exists_euclideanNorm_le_lemma536Weight
  obtain ⟨K₂, hK₂⟩ := exists_euclideanNorm_gradient_helmholtzPotential_le hd0 hsym ha hF hmean
  refine ⟨K₁ + matrixSize a * K₂, fun x => ?_⟩
  have h3 : euclideanNorm (a.mulVec (gradient (WhiteNoise.constantCoefficientPotential a F) x)) ≤
      matrixSize a * (K₂ * lemma536Weight x) := by
    refine (euclideanNorm_mulVec_le a _).trans ?_
    exact mul_le_mul_of_nonneg_left (hK₂ x) (Real.sqrt_nonneg _)
  calc euclideanNorm (helmholtzSolenoidalPart a F x)
      ≤ euclideanNorm (F x) +
          euclideanNorm (a.mulVec (gradient (WhiteNoise.constantCoefficientPotential a F) x)) :=
        euclideanNorm_sub_le _ _
    _ ≤ K₁ * lemma536Weight x + matrixSize a * (K₂ * lemma536Weight x) := add_le_add (hK₁ x) h3
    _ = (K₁ + matrixSize a * K₂) * lemma536Weight x := by ring

end Helmholtz

/-- **Step 6 of the proof of Theorem 5.32** (AKM 15119-15124): for `F` of mean zero with Gaussian
tails (`C_c^∞`, and `F_m` of AKM 15134-15137) and
`g = F - ā∇h` its solenoidal Helmholtz part (5.139), almost surely
`r^{d/2} ∫ g(x)·∇(φ_e ∗ Φ_{r^η})(rx) dx = 0`. -/
theorem theorem_5_32_solenoidal_helmholtz (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ))
    {e : Vec d} (he : euclideanNorm e < 1) {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : 1 ≤ r)
    {F : Vec d → Vec d} (hF : HasGaussianTail F) (hmean : ∀ i, ∫ y, F y i = 0) :
    ∀ᵐ a ∂P, r ^ ((d : ℝ) / 2) * ∫ x, dot (helmholtzSolenoidalPart S.homogenized F x)
      (correctorHeatGradient S e (r ^ η) a (r • x)) = 0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨K, hK⟩ := exists_euclideanNorm_helmholtzSolenoidalPart_le hd0 S.symmetric ha hF hmean
  filter_upwards [ae_integral_dot_correctorHeatGradient_smul_eq_zero hd hΛ hP S he
    (Real.one_le_rpow hr hη.le) (by linarith : (0 : ℝ) < r)
    (contDiff_helmholtzSolenoidalPart_apply hd0 S.symmetric ha hF)
    (hasWeakDivergence_helmholtzSolenoidalPart hd0 S.symmetric ha hF) hK] with a h
  rw [h, mul_zero]

end QSH
