import QuantitativeStochasticHomogenization.AppD.LemmaD3
import QuantitativeStochasticHomogenization.AppD.HeatKernelMajorant
import QuantitativeStochasticHomogenization.AppC.GehringLevelSet
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight

/-!
# Appendix D: Proposition D.2 for fractional orders

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.2, (D.4): for `α ∈ (0, ∞) \ ℕ` and `k ∈ ℕ ∩ (α, ∞)` there is
`C(k, α, d)` such that, for every `q ∈ (1, ∞)`,
`(∫_0^∞ (t^{(k-α)/2} ‖∇^k Φ(t, ·) ∗ u‖_{L^q(ℝ^d)})^q dt/t)^{1/q} ≤ C [u]_{W^{α,q}(ℝ^d)}`.

This file proves it as `propositionD2_fractional`, with the seminorm (B.2)–(B.3) on `ℝ^d`
(`fractionalSeminorm`, `fractionalSobolevSeminorm`) and `u ∈ W^{m,q}(ℝ^d)` given with its weak
derivatives (`IsSobolevFamilyLp`), `α = m + β`, `β ∈ (0, 1)`. The proof is the book's:
* R1, the reduction from `k` to `m + 1` by the semigroup property
  `∂_j ∂^l Φ(t) ∗ u = ∂_j Φ(t/2) ∗ (∂^l Φ(t/2) ∗ u)` (`kconv_heatKernelDeriv_cons_eq_kconv`) and
  Young's inequality with `‖∂_j Φ(t/2)‖_{L¹} = C t^{-1/2}` (`timeIntegral_succ_le`,
  `timeIntegral_le`);
* R2, the reduction to `∇^m u`: the `m` derivatives are moved from the heat kernel onto `u` by the
  weak derivative identity (`kconv_heatKernelDeriv_append_eq_of_memLp`), so that
  `|∇^{m+1} Φ(t, ·) ∗ u|² = ∑_{|w| = m} |∇Φ(t, ·) ∗ ∂_w u|²` (`heatGradSq_add_eq_of_memLp`,
  `timeIntegral_add_one_le`);
* (D.7) for `k = 1` (`lintegral_heatGradSq_one_le_fractional`): the explicit gradient
  `∇Φ(t, z) = -z/(2t) Φ(t, z)` and the zero mean of `∇Φ(t, ·)`
  (`ofReal_sqrt_mul_sqrt_heatGradSq_one_le`), the annuli of radii `2^k √t`
  (`lintegral_gradWeight_mul_le`), Jensen's inequality (`tsum_annulus_rpow_le`), the sum bounded
  by an integral in `s` (`tsum_le_lintegral_sigmaWeight`), Tonelli's theorem, the change of
  variables `r = s √t` (`lintegral_Ioi_inv_mul_comp_mul_sqrt`) and the integral in `r`
  (`lintegral_Ioi_ballAvg_le`).
Departure from the printed proof (erratum D.2-frac): the annulus weights are `2^{k(d+1)} e^{-4^{k-2}}`, the weight
of the integral in `s` is `s^d e^{-s²/64}`, and Jensen's inequality takes the weights
`2^{k(d+1+α)} e^{-4^{k-2}}`; with these the constant depends only on `k`, `α` and `d`, as printed.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫_0^∞ t^{-c-1} e^{-b/t} dt = Γ(c) b^{-c}`, with the integrand integrable. -/
theorem integrableOn_rpow_neg_mul_exp_neg_div {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (-c - 1) * Real.exp (-(b / t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-c - 1) * Real.exp (-(b / t)) = Real.Gamma c * b ^ (-c) := by
  set g : ℝ → ℝ := fun y => y ^ (c - 1) * Real.exp (-(b * y)) with hg
  have heq : EqOn (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)))
      (fun t : ℝ => t ^ (-c - 1) * Real.exp (-(b / t))) (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    simp only [hg, smul_eq_mul, abs_neg, abs_one, one_mul]
    rw [Real.rpow_neg_one, ← Real.rpow_neg_one x, ← Real.rpow_mul hx0.le, div_eq_mul_inv b x,
      ← Real.rpow_neg_one x, ← mul_assoc, ← Real.rpow_add hx0]
    congr 2
    ring
  have hgi : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := c - 1) (b := b)
      (by linarith) one_pos hb
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hg, Real.rpow_one, neg_mul]
  have hint := (integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).mpr hgi
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_comp_rpow_Ioi g (by norm_num),
    hg, Real.integral_rpow_mul_exp_neg_mul_Ioi hc hb, Real.div_rpow zero_le_one hb.le,
    Real.one_rpow, Real.rpow_neg hb.le]
  ring

/-- Jensen's inequality for a weighted lower integral: `(∫ w f)^q ≤ (∫ w)^{q-1} ∫ w f^q`. -/
theorem lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    (hq : 1 < q) {w f : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hf : AEMeasurable f μ) :
    (∫⁻ a, w a * f a ∂μ) ^ q ≤ (∫⁻ a, w a ∂μ) ^ (q - 1) * ∫⁻ a, w a * f a ^ q ∂μ := by
  have hq0 : 0 < q := by linarith
  set q' := q / (q - 1) with hq'
  have hq'0 : 0 < q' := div_pos hq0 (by linarith)
  have hpq : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hsplit : ∀ a, w a * f a = w a ^ (1 / q') * (w a ^ (1 / q) * f a) := fun a => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hq'0.le)
      (one_div_nonneg.mpr hq0.le)]
    rw [show 1 / q' + 1 / q = 1 by rw [hq']; field_simp; ring, ENNReal.rpow_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hw.pow_const (1 / q'))
    ((hw.pow_const (1 / q)).mul hf)
  simp only [Pi.mul_apply] at hH
  simp_rw [← hsplit] at hH
  have e1 : ∀ a, (w a ^ (1 / q')) ^ q' = w a := fun a => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
  have e2 : ∀ a, (w a ^ (1 / q) * f a) ^ q = w a * f a ^ q := fun a => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  simp_rw [e1, e2] at hH
  calc (∫⁻ a, w a * f a ∂μ) ^ q
      ≤ ((∫⁻ a, w a ∂μ) ^ (1 / q') * (∫⁻ a, w a * f a ^ q ∂μ) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow hH hq0.le
    _ = (∫⁻ a, w a ∂μ) ^ (q - 1) * ∫⁻ a, w a * f a ^ q ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        congr 2
        rw [hq']
        field_simp

/-- `|a| ≤ 1 + |a|^q` for `q ≥ 1`. -/
theorem abs_le_one_add_abs_rpow {q : ℝ} (hq : 1 ≤ q) (a : ℝ) : |a| ≤ 1 + |a| ^ q := by
  rcases le_or_gt |a| 1 with h | h
  · have := Real.rpow_nonneg (abs_nonneg a) q
    linarith
  · have := Real.self_le_rpow_of_one_le h.le hq
    linarith

/-- A bounded integrable continuous kernel times an `L^q` function is integrable. -/
theorem integrable_mul_of_bound_of_memLp {K v : Vec d → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hK : Integrable K) (hKc : Continuous K) {C : ℝ} (hKC : ∀ z, |K z| ≤ C)
    (hv : MemLp v (ENNReal.ofReal q) volume) :
    Integrable (fun y => K y * v y) := by
  have hvq : Integrable (fun y => ‖v y‖ ^ q) := by
    have h := hv.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  refine (hK.abs.add (hvq.const_mul C)).mono'
    (hKc.aestronglyMeasurable.mul hv.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hKC y)
  have h1 := abs_le_one_add_abs_rpow hq (v y)
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  calc |K y| * |v y| ≤ |K y| * (1 + |v y| ^ q) := by gcongr
    _ = |K y| + |K y| * |v y| ^ q := by ring
    _ ≤ |K y| + C * |v y| ^ q := by gcongr; exact hKC y

/-- The fractional seminorm (B.2) on `ℝ^d`:
`[v]_{W^{β,q}(ℝ^d)} = ((1 - β) ∫∫ |v(x) - v(y)|^q / |x - y|^{d+βq} dx dy)^{1/q}`. -/
def fractionalSeminorm (β q : ℝ) (v : Vec d → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - β) * ∫⁻ x, ∫⁻ y,
    ENNReal.ofReal (|v x - v y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))) ^ (1 / q)

/-- **The weak derivative identity against a smooth function**: if `g` is the weak `i`-th
derivative of `f` on `ℝ^d` and `f ∂ᵢφ`, `f φ`, `g φ` are integrable, then `∫ f ∂ᵢφ = -∫ g φ`. -/
theorem integral_mul_coordinateDerivative_of_hasWeakPartialDerivative_of_integrable {i : Fin d}
    {f g : Vec d → ℝ} (hw : HasWeakPartialDerivative univ i f g)
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hfdφi : Integrable (fun x => f x * coordinateDerivative i φ x))
    (hfφi : Integrable (fun x => f x * φ x)) (hgφi : Integrable (fun x => g x * φ x)) :
    ∫ x, f x * coordinateDerivative i φ x = -∫ x, g x * φ x := by
  obtain ⟨M, hM⟩ := PDE.exists_abs_coord_deriv_wholeSpaceCutoff_le (d := d) i
  set χ : ℕ → Vec d → ℝ := fun n => PDE.wholeSpaceCutoff ((n : ℝ) + 1) with hχ
  have hχs : ∀ n, ContDiff ℝ ∞ (χ n) := fun n => PDE.contDiff_wholeSpaceCutoff _
  have hχc : ∀ n, HasCompactSupport (χ n) := fun n =>
    PDE.hasCompactSupport_wholeSpaceCutoff (by positivity)
  have hdχ : ∀ (n : ℕ) x, |coordinateDerivative i (χ n) x| ≤ M / ((n : ℝ) + 1) := fun n x =>
    hM _ (by positivity) x
  have hM0 : 0 ≤ M := by
    have := (abs_nonneg _).trans (hdχ 0 0)
    simpa using this
  have hχ01 : ∀ n x, |χ n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (PDE.wholeSpaceCutoff_nonneg _ _)]
    exact PDE.wholeSpaceCutoff_le_one _ _
  have hprod : ∀ n x, coordinateDerivative i (fun y => χ n y * φ y) x =
      χ n x * coordinateDerivative i φ x + coordinateDerivative i (χ n) x * φ x := by
    intro n x
    unfold coordinateDerivative
    rw [fderiv_fun_mul ((hχs n).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    change χ n x * fderiv ℝ φ x (unitVector i) + φ x * fderiv ℝ (χ n) x (unitVector i) = _
    ring
  have htest : ∀ n, ∫ x, f x * coordinateDerivative i (fun y => χ n y * φ y) x =
      -∫ x, g x * (χ n x * φ x) := by
    intro n
    have h := hw.2.2 (fun y => χ n y * φ y) ⟨(hχs n).mul hφ, (hχc n).mul_right, subset_univ _⟩
    simpa only [Measure.restrict_univ] using h
  have hχ1 : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖x‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (PDE.wholeSpaceCutoff_eq_one (by positivity) ?_).symm
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdχ0 : ∀ x, Tendsto (fun n => coordinateDerivative i (χ n) x) atTop (𝓝 0) := by
    intro x
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (Real.norm_eq_abs _).trans_le
      (hdχ n x)) ?_
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have hfdφ : Integrable (fun x => |f x| * |coordinateDerivative i φ x|) := by
    simpa only [abs_mul] using hfdφi.abs
  have hfφ : Integrable (fun x => |f x| * |φ x|) := by
    simpa only [abs_mul] using hfφi.abs
  have hgφ : Integrable (fun x => |g x| * |φ x|) := by
    simpa only [abs_mul] using hgφi.abs
  have hL : Tendsto (fun n => ∫ x, f x * coordinateDerivative i (fun y => χ n y * φ y) x) atTop
      (𝓝 (∫ x, f x * coordinateDerivative i φ x)) := by
    simp_rw [hprod]
    refine tendsto_integral_of_dominated_convergence
      (fun x => |f x| * |coordinateDerivative i φ x| + M * (|f x| * |φ x|)) (fun n => ?_)
      (hfdφ.add (hfφ.const_mul M)) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have hc : Continuous fun x => χ n x * coordinateDerivative i φ x +
          coordinateDerivative i (χ n) x * φ x :=
        ((hχs n).continuous.mul (contDiff_coordinateDerivative hφ i).continuous).add
          ((contDiff_coordinateDerivative (hχs n) i).continuous.mul hφ.continuous)
      exact hfm.mul hc.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |χ n x * coordinateDerivative i φ x + coordinateDerivative i (χ n) x * φ x| ≤
          |coordinateDerivative i φ x| + M * |φ x| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 n x)
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ((hdχ n x).trans ?_) (abs_nonneg _)
          exact div_le_self hM0 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      calc |f x| * |χ n x * coordinateDerivative i φ x + coordinateDerivative i (χ n) x * φ x|
          ≤ |f x| * (|coordinateDerivative i φ x| + M * |φ x|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := by ring
    · have h := ((hχ1 x).mul_const (coordinateDerivative i φ x)).add
        ((hdχ0 x).mul_const (φ x))
      rw [one_mul, zero_mul, add_zero] at h
      exact h.const_mul (f x)
  have hR : Tendsto (fun n => ∫ x, g x * (χ n x * φ x)) atTop (𝓝 (∫ x, g x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |g x| * |φ x|) (fun n => ?_) hgφ
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact hgm.mul ((hχs n).continuous.mul hφ.continuous).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hχ01 n x))
        (abs_nonneg _)
    · have h := (hχ1 x).mul_const (φ x)
      rw [one_mul] at h
      exact h.const_mul (g x)
  have heq : (fun n => ∫ x, f x * coordinateDerivative i (fun y => χ n y * φ y) x) =
      fun n => -∫ x, g x * (χ n x * φ x) := funext htest
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR.neg

/-! ## Derivatives of every order -/

/-- `∫ ∂^β Φ(t, ·) = 0` for `|β| ≥ 1`. -/
theorem integral_multiIndexDerivative_euclideanHeatKernel_eq_zero {m : ℕ} {t : ℝ} (ht : 0 < t)
    (β : Fin d → Fin (m + 1)) (hβ : ∃ i, (β i).val ≠ 0) :
    ∫ z, multiIndexDerivative β (euclideanHeatKernel (d := d) t) z = 0 := by
  rw [euclideanHeatKernel_eq_prodFun ht, multiIndexDerivative_prodFun
    (fun _ => contDiff_heatKernel1 t)]
  simp only [prodFun]
  rw [integral_fintype_prod_volume_eq_prod (fun i y => iteratedDeriv (β i).val (heatKernel1 t) y)]
  obtain ⟨i, hi⟩ := hβ
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [hc]
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := iteratedDeriv c (heatKernel1 t))
    (fun y => ?_) (integrable_iteratedDeriv_heatKernel1 ht (c + 1))
    (integrable_iteratedDeriv_heatKernel1 ht c)
  rw [iteratedDeriv_succ]
  have hdiff : Differentiable ℝ (iteratedDeriv c (heatKernel1 t)) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((contDiff_heatKernel1 t).iterate_deriv c).differentiable (by simp)
  exact (hdiff y).hasDerivAt

/-- A derivative of positive order of the heat kernel has integral zero. -/
theorem integral_heatKernelDeriv_ofFn_eq_zero {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t)
    (w : Fin k → Fin d) :
    ∫ z, heatKernelDeriv t (List.ofFn w) z = 0 := by
  rw [heatKernelDeriv_ofFn_eq]
  refine integral_multiIndexDerivative_euclideanHeatKernel_eq_zero ht _ ?_
  by_contra h
  push Not at h
  have := sum_countIndex w
  simp [h] at this
  omega

/-- **The Gaussian majorant along a list**: `|∂_w Φ(t, z)| ≤ C_w (2t)^{-k/2} Φ(2t, z)`. -/
theorem abs_heatKernelDeriv_ofFn_le {k : ℕ} (w : Fin k → Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ z : Vec d,
      |heatKernelDeriv t (List.ofFn w) z| ≤
        C * (Real.sqrt (2 * t))⁻¹ ^ k * euclideanHeatKernel (2 * t) z := by
  obtain ⟨C, hC, h⟩ := abs_multiIndexDerivative_euclideanHeatKernel_le (d := d) (countIndex w)
  refine ⟨C, hC, fun t ht z => ?_⟩
  rw [heatKernelDeriv_ofFn_eq]
  have := h t ht z
  rwa [sum_countIndex] at this

/-- `K ∗ v (x) = ∫ K(x - y) (v y - v x) dy` for a kernel of integral zero. -/
theorem kconv_eq_integral_sub_of_integral_eq_zero {K v : Vec d → ℝ} (hK : Integrable K)
    (hK0 : ∫ z, K z = 0) (x : Vec d) (hv : Integrable (fun y => K (x - y) * v y)) :
    kconv K v x = ∫ y, K (x - y) * (v y - v x) := by
  have hKx : Integrable (fun y => K (x - y)) := hK.comp_sub_left x
  have hK0' : ∫ y, K (x - y) = 0 := by rw [integral_sub_left_eq_self K volume x]; exact hK0
  rw [kconv_apply]
  simp_rw [mul_sub]
  rw [integral_sub hv (hKx.mul_const _), integral_mul_const, hK0', zero_mul, sub_zero]

/-- `(∑ a_i²)^{1/2} ≤ ∑ |a_i|`. -/
theorem sqrt_sum_sq_le_sum_abs {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ ∑ i ∈ s, |a i| := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  calc ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, |a i| ^ 2 := by simp_rw [sq_abs]
    _ ≤ (∑ i ∈ s, |a i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- **The pointwise bound for `k ≥ 1` derivatives**:
`|∇^k Φ(t, ·) ∗ v|(x) ≤ C (2t)^{-k/2} ∫ Φ(2t, x - y) |v y - v x| dy`, when the products
`∂_w Φ(t, x - ·) v` are integrable. -/
theorem ofReal_sqrt_heatGradSq_le {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ (v : Vec d → ℝ) (x : Vec d),
      (∀ w : Fin k → Fin d, Integrable (fun y => heatKernelDeriv t (List.ofFn w) (x - y) * v y)) →
      ENNReal.ofReal (Real.sqrt (heatGradSq k t v x)) ≤
        ENNReal.ofReal (C * (Real.sqrt (2 * t))⁻¹ ^ k) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ENNReal.ofReal |v y - v x| := by
  have hb := fun w : Fin k → Fin d => abs_heatKernelDeriv_ofFn_le (d := d) w
  choose Cw hCw hCwb using hb
  refine ⟨∑ w, Cw w, Finset.sum_nonneg fun w _ => hCw w, fun t ht v x hv => ?_⟩
  set A := ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
    ENNReal.ofReal |v y - v x| with hA
  set s := (Real.sqrt (2 * t))⁻¹ ^ k with hs
  have hs0 : 0 ≤ s := by positivity
  have hcoord : ∀ w : Fin k → Fin d,
      ENNReal.ofReal |kconv (heatKernelDeriv t (List.ofFn w)) v x| ≤
        ENNReal.ofReal (Cw w * s) * A := by
    intro w
    have hK0 := integral_heatKernelDeriv_ofFn_eq_zero hk ht w
    rw [kconv_eq_integral_sub_of_integral_eq_zero (integrable_heatKernelDeriv ht _) hK0 x (hv w),
      ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (hCw w) hs0),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hCw w) hs0)
        (euclideanHeatKernel_nonneg (by linarith) _))]
    gcongr
    exact hCwb w t ht (x - y)
  calc ENNReal.ofReal (Real.sqrt (heatGradSq k t v x))
      ≤ ENNReal.ofReal (∑ w : Fin k → Fin d, |kconv (heatKernelDeriv t (List.ofFn w)) v x|) :=
        ENNReal.ofReal_le_ofReal (sqrt_sum_sq_le_sum_abs _ _)
    _ = ∑ w : Fin k → Fin d, ENNReal.ofReal |kconv (heatKernelDeriv t (List.ofFn w)) v x| :=
        ENNReal.ofReal_sum_of_nonneg fun w _ => abs_nonneg _
    _ ≤ ∑ w : Fin k → Fin d, ENNReal.ofReal (Cw w * s) * A := Finset.sum_le_sum fun w _ => hcoord w
    _ = ENNReal.ofReal ((∑ w, Cw w) * s) * A := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hCw w) hs0,
          Finset.sum_mul]

/-- The Euclidean norm of a nonzero vector is positive. -/
theorem euclideanNorm_pos_of_ne_zero {z : Vec d} (hz : z ≠ 0) : 0 < euclideanNorm z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have h1 : 0 < z i * z i := mul_self_pos.mpr hi
  have h2 : z i * z i ≤ euclideanSq z := by
    unfold euclideanSq dot
    exact Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le h1 h2)

/-- `∫ Φ(2t, x - y) dy = 1` as a lower integral. -/
theorem lintegral_euclideanHeatKernel_sub_left {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (euclideanHeatKernel t z)) x,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel ht)
      (Eventually.of_forall fun z => euclideanHeatKernel_nonneg ht.le z),
    integral_euclideanHeatKernel ht, ENNReal.ofReal_one]

/-- `(∑ h_i)^{1/2} ≤ ∑ h_i^{1/2}` for `h_i ≥ 0`. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {h : ι → ℝ} (hh : ∀ i ∈ s, 0 ≤ h i) :
    Real.sqrt (∑ i ∈ s, h i) ≤ ∑ i ∈ s, Real.sqrt (h i) := by
  have h1 := sqrt_sum_sq_le_sum_abs s (fun i => Real.sqrt (h i))
  simp only [abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  calc Real.sqrt (∑ i ∈ s, h i) = Real.sqrt (∑ i ∈ s, Real.sqrt (h i) ^ 2) := by
        congr 1
        exact Finset.sum_congr rfl fun i hi => (Real.sq_sqrt (hh i hi)).symm
    _ ≤ _ := h1

/-! ## Balls -/

private theorem volume_ball_eq_ofReal_pow_mul_unit (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [volume_ball_eq_unit x hr, volume_ball_eq_unit (0 : Vec d) one_pos, one_pow,
    ENNReal.ofReal_one, one_mul]

private theorem volume_ball_unit_ne_zero' : volume (ball (0 : Vec d) 1) ≠ 0 :=
  volume_ball_ne_zero' 0 one_pos

private theorem volume_ball_unit_ne_top' : volume (ball (0 : Vec d) 1) ≠ ⊤ :=
  volume_ball_ne_top' 0 1

/-- The average `⨍_{B_r(x)} h` of a nonnegative function, with `|B_r| = r^d |B_1|`. -/
private def ballAvg (x : Vec d) (r : ℝ) (h : Vec d → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1))⁻¹ *
    ∫⁻ y, (ball x r).indicator h y

private theorem measurableSet_ball' (x : Vec d) (r : ℝ) : MeasurableSet (ball x r) := by
  have hm : Measurable (fun y : Vec d => euclideanNorm (y - x)) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact measurableSet_lt hm measurable_const

private theorem ballAvg_eq (x : Vec d) {r : ℝ} (hr : 0 < r) (h : Vec d → ℝ≥0∞) :
    ballAvg x r h = (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, h y := by
  rw [ballAvg, volume_ball_eq_ofReal_pow_mul_unit x hr,
    lintegral_indicator (measurableSet_ball' x r)]

/-- **Jensen's inequality on a ball**: `(⨍_{B_r(x)} h)^q ≤ ⨍_{B_r(x)} h^q`. -/
private theorem ballAvg_rpow_le {q : ℝ} (hq : 1 < q) (x : Vec d) {r : ℝ} (hr : 0 < r)
    {h : Vec d → ℝ≥0∞} (hh : Measurable h) :
    ballAvg x r h ^ q ≤ ballAvg x r (fun y => h y ^ q) := by
  rw [ballAvg_eq x hr, ballAvg_eq x hr]
  set c := (volume (ball x r))⁻¹ with hc
  have hv0 : volume (ball x r) ≠ 0 := volume_ball_ne_zero' x hr
  have hvt : volume (ball x r) ≠ ⊤ := volume_ball_ne_top' x r
  have hJ := lintegral_mul_rpow_le (μ := volume.restrict (ball x r)) hq
    (w := fun _ => c) (f := h) aemeasurable_const hh.aemeasurable
  rw [lintegral_const, Measure.restrict_apply_univ, hc, ENNReal.inv_mul_cancel hv0 hvt,
    ENNReal.one_rpow, one_mul] at hJ
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hv0),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hv0)]
  exact hJ

/-- `⨍_{B_ρ(x)} h ≤ 2^d ⨍_{B_r(x)} h` for `ρ ≤ r ≤ 2ρ`. -/
private theorem ballAvg_le_two_pow_mul (x : Vec d) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hr2 : r ≤ 2 * ρ) (h : Vec d → ℝ≥0∞) :
    ballAvg x ρ h ≤ ENNReal.ofReal (2 ^ d) * ballAvg x r h := by
  have hr : 0 < r := hρ.trans_le hρr
  have hω0 := volume_ball_unit_ne_zero' (d := d)
  have hωt := volume_ball_unit_ne_top' (d := d)
  have hsub : ball x ρ ⊆ ball x r := fun y hy => lt_of_lt_of_le hy hρr
  have hI : ∫⁻ y, (ball x ρ).indicator h y ≤ ∫⁻ y, (ball x r).indicator h y :=
    lintegral_mono fun y => indicator_le_indicator_of_subset hsub (fun _ => zero_le) y
  have hinv : (ENNReal.ofReal (ρ ^ d) * volume (ball (0 : Vec d) 1))⁻¹ ≤
      ENNReal.ofReal (2 ^ d) * (ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1))⁻¹ := by
    rw [ENNReal.mul_inv (Or.inr hωt) (Or.inr hω0), ENNReal.mul_inv (Or.inr hωt) (Or.inr hω0),
      ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (pow_pos hρ d),
      ← ENNReal.ofReal_inv_of_pos (pow_pos hr d), ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hρ d) (pow_pos hr d), one_mul,
      ← mul_pow]
    exact pow_le_pow_left₀ hr.le hr2 d
  unfold ballAvg
  calc (ENNReal.ofReal (ρ ^ d) * volume (ball (0 : Vec d) 1))⁻¹ * ∫⁻ y, (ball x ρ).indicator h y
      ≤ (ENNReal.ofReal (2 ^ d) * (ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1))⁻¹) *
          ∫⁻ y, (ball x r).indicator h y := mul_le_mul' hinv hI
    _ = _ := mul_assoc _ _ _

/-! ## (D.7), first display: the explicit gradient of the heat kernel -/

/-- The weight `(|z|²/(4t))^{1/2} Φ(t, z)` of the first display of the proof of (D.7). -/
private def gradWeight (t : ℝ) (z : Vec d) : ℝ :=
  Real.sqrt (euclideanSq z / (4 * t)) * euclideanHeatKernel t z

private theorem gradWeight_nonneg {t : ℝ} (ht : 0 < t) (z : Vec d) : 0 ≤ gradWeight t z :=
  mul_nonneg (Real.sqrt_nonneg _) (euclideanHeatKernel_nonneg ht.le z)

private theorem euclideanSq_nonneg' (z : Vec d) : 0 ≤ euclideanSq z := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

private theorem abs_apply_le_sqrt_euclideanSq (z : Vec d) (j : Fin d) :
    |z j| ≤ Real.sqrt (euclideanSq z) := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  unfold euclideanSq dot
  exact Finset.single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ j)

/-- `t^{1/2} |∂_j Φ(t, z)| ≤ (|z|²/(4t))^{1/2} Φ(t, z)`, from `∂_j Φ(t, z) = -z_j/(2t) Φ(t, z)`. -/
private theorem sqrt_mul_abs_heatKernelDeriv_one_le {t : ℝ} (ht : 0 < t) (w : Fin 1 → Fin d)
    (z : Vec d) :
    Real.sqrt t * |heatKernelDeriv t (List.ofFn w) z| ≤ gradWeight t z := by
  have hw : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
  rw [hw]
  change Real.sqrt t * |coordinateDerivative (w 0) (euclideanHeatKernel t) z| ≤ _
  rw [coordinateDerivative_euclideanHeatKernel_weight]
  have hΦ := euclideanHeatKernel_nonneg ht.le z
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hzj := abs_apply_le_sqrt_euclideanSq z (w 0)
  have e1 : Real.sqrt (euclideanSq z / (4 * t)) =
      Real.sqrt (euclideanSq z) / (2 * Real.sqrt t) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ ht.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have e2 : Real.sqrt t * |euclideanHeatKernel t z * (-(1 / (2 * t)) * z (w 0))| =
      euclideanHeatKernel t z * |z (w 0)| / (2 * Real.sqrt t) := by
    rw [abs_mul, abs_of_nonneg hΦ, abs_mul, abs_neg,
      abs_of_pos (one_div_pos.2 (by linarith) : (0 : ℝ) < 1 / (2 * t)),
      show (2 * t) = 2 * (Real.sqrt t * Real.sqrt t) by rw [h2]]
    field_simp
  rw [e2, gradWeight, e1]
  calc euclideanHeatKernel t z * |z (w 0)| / (2 * Real.sqrt t)
      ≤ euclideanHeatKernel t z * Real.sqrt (euclideanSq z) / (2 * Real.sqrt t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzj hΦ) (by positivity)
    _ = Real.sqrt (euclideanSq z) / (2 * Real.sqrt t) * euclideanHeatKernel t z := by ring

/-- **The first display of the proof of (D.7)**, with the zero mean of `∇Φ(t, ·)`:
`t^{1/2} |∇Φ(t, ·) ∗ v|(x) ≤ d ∫ (|x - y|²/(4t))^{1/2} Φ(t, x - y) |v(y) - v(x)| dy`
(filled gap: the Euclidean length of `∇Φ(t, ·) ∗ v` is bounded by the sum of its `d` components). -/
private theorem ofReal_sqrt_mul_sqrt_heatGradSq_one_le {t : ℝ} (ht : 0 < t) (v : Vec d → ℝ)
    (x : Vec d)
    (hv : ∀ w : Fin 1 → Fin d,
      Integrable (fun y => heatKernelDeriv t (List.ofFn w) (x - y) * v y)) :
    ENNReal.ofReal (Real.sqrt t * Real.sqrt (heatGradSq 1 t v x)) ≤
      ENNReal.ofReal (d : ℝ) *
        ∫⁻ y, ENNReal.ofReal (gradWeight t (x - y)) * ENNReal.ofReal |v y - v x| := by
  set A := ∫⁻ y, ENNReal.ofReal (gradWeight t (x - y)) * ENNReal.ofReal |v y - v x| with hA
  have hcoord : ∀ w : Fin 1 → Fin d,
      ENNReal.ofReal (Real.sqrt t * |kconv (heatKernelDeriv t (List.ofFn w)) v x|) ≤ A := by
    intro w
    have hK0 := integral_heatKernelDeriv_ofFn_eq_zero one_pos ht w
    rw [kconv_eq_integral_sub_of_integral_eq_zero (integrable_heatKernelDeriv ht _) hK0 x (hv w),
      ← abs_of_nonneg (Real.sqrt_nonneg t), ← abs_mul, ← integral_const_mul,
      ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (gradWeight_nonneg ht _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |Real.sqrt t * (heatKernelDeriv t (List.ofFn w) (x - y) * (v y - v x))|
        = (Real.sqrt t * |heatKernelDeriv t (List.ofFn w) (x - y)|) * |v y - v x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t), mul_assoc]
      _ ≤ gradWeight t (x - y) * |v y - v x| :=
          mul_le_mul_of_nonneg_right (sqrt_mul_abs_heatKernelDeriv_one_le ht w (x - y))
            (abs_nonneg _)
  have hsum : Real.sqrt t * Real.sqrt (heatGradSq 1 t v x) ≤
      ∑ w : Fin 1 → Fin d, Real.sqrt t * |kconv (heatKernelDeriv t (List.ofFn w)) v x| := by
    rw [← Finset.mul_sum]
    unfold heatGradSq
    exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs _ _) (Real.sqrt_nonneg t)
  calc ENNReal.ofReal (Real.sqrt t * Real.sqrt (heatGradSq 1 t v x))
      ≤ ENNReal.ofReal (∑ w : Fin 1 → Fin d,
          Real.sqrt t * |kconv (heatKernelDeriv t (List.ofFn w)) v x|) :=
        ENNReal.ofReal_le_ofReal hsum
    _ = ∑ w : Fin 1 → Fin d,
          ENNReal.ofReal (Real.sqrt t * |kconv (heatKernelDeriv t (List.ofFn w)) v x|) :=
        ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    _ ≤ ∑ _w : Fin 1 → Fin d, A := Finset.sum_le_sum fun w _ => hcoord w
    _ = ENNReal.ofReal (d : ℝ) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, pow_one, ENNReal.ofReal_natCast]

/-! ## (D.7), second display: the annuli -/

/-- The weights `2^{k(d+1)} e^{-4^{k-2}}` of the annuli (erratum D.2-frac (a)). -/
private def annulusWeight (d k : ℕ) : ℝ :=
  2 ^ (k * (d + 1)) * Real.exp (-((4 : ℝ) ^ k / 16))

private theorem annulusWeight_nonneg (d k : ℕ) : 0 ≤ annulusWeight d k := by
  unfold annulusWeight
  positivity

private theorem half_le_exp_neg_sixteenth : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 16)) := by
  have := Real.add_one_le_exp (-(1 / 16 : ℝ))
  linarith

/-- On the annulus `2^{k-1}√t ≤ |z| < 2^k √t`:
`(|z|²/(4t))^{1/2} Φ(t, z) ≤ (4πt)^{-d/2} 2^k e^{-4^{k-2}}`. -/
private theorem exists_gradWeight_le {t : ℝ} (ht : 0 < t) (z : Vec d) :
    ∃ k : ℕ, euclideanNorm z < 2 ^ k * Real.sqrt t ∧
      gradWeight t z ≤
        (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (2 ^ k * Real.exp (-((4 : ℝ) ^ k / 16))) := by
  have hP : 0 ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hW : gradWeight t z = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      (euclideanNorm z / (2 * Real.sqrt t) *
        Real.exp (-(euclideanNorm z * euclideanNorm z / (4 * t)))) := by
    have hNN : euclideanNorm z * euclideanNorm z = euclideanSq z :=
      Real.mul_self_sqrt (euclideanSq_nonneg' z)
    rw [hNN]
    unfold gradWeight euclideanHeatKernel euclideanNorm
    rw [Real.sqrt_div' _ (by linarith), Real.sqrt_mul' _ ht.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      neg_div]
    ring_nf
  rw [hW]
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hN0 : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  rcases lt_or_ge (euclideanNorm z) (Real.sqrt t) with hlt | hge
  · refine ⟨0, by simpa using hlt, mul_le_mul_of_nonneg_left ?_ hP⟩
    have h1 : euclideanNorm z / (2 * Real.sqrt t) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : Real.exp (-(euclideanNorm z * euclideanNorm z / (4 * t))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    calc euclideanNorm z / (2 * Real.sqrt t) *
          Real.exp (-(euclideanNorm z * euclideanNorm z / (4 * t)))
        ≤ 1 / 2 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ ≤ 2 ^ 0 * Real.exp (-((4 : ℝ) ^ 0 / 16)) := by
          rw [mul_one, pow_zero, pow_zero, one_mul]
          exact half_le_exp_neg_sixteenth
  · have h1 : 1 ≤ euclideanNorm z / Real.sqrt t := by rw [le_div_iff₀ hs0]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    have hn2' : euclideanNorm z < 2 ^ (n + 1) * Real.sqrt t := (div_lt_iff₀ hs0).1 hn2
    have hn1' : 2 ^ n * Real.sqrt t ≤ euclideanNorm z := (le_div_iff₀ hs0).1 hn1
    refine ⟨n + 1, hn2', mul_le_mul_of_nonneg_left ?_ hP⟩
    have hb1 : euclideanNorm z / (2 * Real.sqrt t) ≤ 2 ^ (n + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have h22 : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
      nlinarith
    have hb2 : Real.exp (-(euclideanNorm z * euclideanNorm z / (4 * t))) ≤
        Real.exp (-((4 : ℝ) ^ (n + 1) / 16)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have hsq : (2 ^ n * Real.sqrt t) * (2 ^ n * Real.sqrt t) ≤
          euclideanNorm z * euclideanNorm z :=
        mul_self_le_mul_self (by positivity) hn1'
      have h4 : (4 : ℝ) ^ (n + 1) = 4 * (2 ^ n * 2 ^ n) := by
        rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        ring
      have e : (4 : ℝ) ^ (n + 1) / 16 * (4 * t) =
          (2 ^ n * Real.sqrt t) * (2 ^ n * Real.sqrt t) := by
        rw [h4, show (2 ^ n * Real.sqrt t) * (2 ^ n * Real.sqrt t) =
          2 ^ n * 2 ^ n * (Real.sqrt t * Real.sqrt t) by ring, hss]
        ring
      linarith
    exact mul_le_mul hb1 hb2 (Real.exp_pos _).le (by positivity)

private theorem euclideanNorm_sub_swap (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- **The annular decomposition** (second display of the proof of (D.7), with the weights of
erratum D.2-frac (a)): `∫ (|x - y|²/(4t))^{1/2} Φ(t, x - y) h(y) dy
≤ (4π)^{-d/2} |B_1| ∑_k 2^{k(d+1)} e^{-4^{k-2}} ⨍_{B_{2^k √t}(x)} h`. -/
private theorem lintegral_gradWeight_mul_le {t : ℝ} (ht : 0 < t) (x : Vec d)
    {h : Vec d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, ENNReal.ofReal (gradWeight t (x - y)) * h y ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) * volume (ball (0 : Vec d) 1) *
        ∑' k : ℕ, ENNReal.ofReal (annulusWeight d k) * ballAvg x (2 ^ k * Real.sqrt t) h := by
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  set c : ℕ → ℝ := fun k => (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    (2 ^ k * Real.exp (-((4 : ℝ) ^ k / 16))) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  have hpt : ∀ y, ENNReal.ofReal (gradWeight t (x - y)) * h y ≤
      ∑' k : ℕ, ENNReal.ofReal (c k) * (ball x (2 ^ k * s)).indicator h y := by
    intro y
    obtain ⟨k, hk1, hk2⟩ := exists_gradWeight_le ht (x - y)
    have hy : y ∈ ball x (2 ^ k * s) := by
      change euclideanNorm (y - x) < _
      rw [← euclideanNorm_sub_swap]
      exact hk1
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [indicator_of_mem hy]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hk2) le_rfl
  have hmeas : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (c k) *
      (ball x (2 ^ k * s)).indicator h y) volume := fun k =>
    ((hh.indicator (measurableSet_ball' x _)).const_mul _).aemeasurable
  have hterm : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (c k) * (ball x (2 ^ k * s)).indicator h y =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) * volume (ball (0 : Vec d) 1) *
        (ENNReal.ofReal (annulusWeight d k) * ballAvg x (2 ^ k * s) h) := by
    intro k
    have hr : 0 < 2 ^ k * s := by positivity
    have hω0 := volume_ball_unit_ne_zero' (d := d)
    have hωt := volume_ball_unit_ne_top' (d := d)
    rw [lintegral_const_mul _ (hh.indicator (measurableSet_ball' x _)), ballAvg,
      ← mul_assoc (ENNReal.ofReal (annulusWeight d k)), ← mul_assoc]
    congr 1
    set V := ENNReal.ofReal ((2 ^ k * s) ^ d) * volume (ball (0 : Vec d) 1) with hV
    have hR0 : V ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne' hω0
    have hRt : V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt
    have hinv : ENNReal.ofReal ((2 ^ k * s) ^ d) * V⁻¹ * volume (ball (0 : Vec d) 1) = 1 := by
      rw [show ENNReal.ofReal ((2 ^ k * s) ^ d) * V⁻¹ * volume (ball (0 : Vec d) 1) = V * V⁻¹ by
        rw [hV]; ring]
      exact ENNReal.mul_inv_cancel hR0 hRt
    have hreal : c k * (2 ^ k * s) ^ d =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) * annulusWeight d k := by
      have hsd : s ^ d = t ^ ((d : ℝ) / 2) := by
        rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1
        ring
      have ht' : t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add ht, neg_div, neg_add_cancel, Real.rpow_zero]
      simp only [hc, annulusWeight]
      rw [Real.mul_rpow (by positivity) ht.le, mul_pow, hsd, pow_mul, pow_succ]
      calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
            (2 ^ k * Real.exp (-((4 : ℝ) ^ k / 16))) * ((2 ^ k) ^ d * t ^ ((d : ℝ) / 2))
          = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 ^ k) ^ d * 2 ^ k *
              Real.exp (-((4 : ℝ) ^ k / 16))) * (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) := by
            ring
        _ = _ := by rw [ht', mul_one]
    calc ENNReal.ofReal (c k)
        = ENNReal.ofReal (c k) *
            (ENNReal.ofReal ((2 ^ k * s) ^ d) * V⁻¹ * volume (ball (0 : Vec d) 1)) := by
          rw [hinv, mul_one]
      _ = ENNReal.ofReal (c k * (2 ^ k * s) ^ d) * V⁻¹ * volume (ball (0 : Vec d) 1) := by
          rw [ENNReal.ofReal_mul (hc0 k)]
          ring
      _ = ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2) * annulusWeight d k) * V⁻¹ *
            volume (ball (0 : Vec d) 1) := by rw [hreal]
      _ = _ := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          ring
  calc ∫⁻ y, ENNReal.ofReal (gradWeight t (x - y)) * h y
      ≤ ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (c k) * (ball x (2 ^ k * s)).indicator h y :=
        lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (c k) * (ball x (2 ^ k * s)).indicator h y :=
        lintegral_tsum hmeas
    _ = _ := by
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_left]

/-! ## (D.7), third display: Jensen's inequality with the weights `2^{k(d+1+α)} e^{-4^{k-2}}` -/

/-- Jensen's inequality for a weighted series: `(∑ b_k X_k)^q ≤ (∑ b_k)^{q-1} ∑ b_k X_k^q`. -/
private theorem tsum_mul_rpow_le {q : ℝ} (hq : 1 < q) (b X : ℕ → ℝ≥0∞) :
    (∑' k, b k * X k) ^ q ≤ (∑' k, b k) ^ (q - 1) * ∑' k, b k * X k ^ q := by
  have h := lintegral_mul_rpow_le (μ := Measure.count) hq (w := b) (f := X)
    (measurable_of_countable b).aemeasurable (measurable_of_countable X).aemeasurable
  simp only [lintegral_count] at h
  exact h

/-- The Jensen weights `2^{k(d+1+α)} e^{-4^{k-2}}` (erratum D.2-frac (b)). -/
private def jensenWeight (d k : ℕ) (β : ℝ) : ℝ :=
  annulusWeight d k * (2 : ℝ) ^ ((k : ℝ) * β)

/-- A bound `∑_k 2^{k(d+1+α)} e^{-4^{k-2}} ≤ C(d)` independent of `α ∈ (0, 1)`. -/
private def jensenBound (d : ℕ) : ℝ := 2 * (Nat.factorial (d + 3) * 16 ^ (d + 3) : ℝ)

private theorem jensenWeight_le {β : ℝ} (hβ1 : β ≤ 1) (k : ℕ) :
    jensenWeight d k β ≤ jensenBound d / 2 * (1 / 2) ^ k := by
  unfold jensenWeight annulusWeight jensenBound
  set n := d + 3 with hn
  set X : ℝ := (4 : ℝ) ^ k / 16 with hX
  have hX0 : 0 < X := by positivity
  have hfac : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hexp : Real.exp (-X) ≤ Nat.factorial n / X ^ n := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have := Real.pow_div_factorial_le_exp _ hX0.le n
    rw [div_le_iff₀ hfac] at this
    linarith
  have h2β : (2 : ℝ) ^ ((k : ℝ) * β) ≤ 2 ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_of_le_one_right (Nat.cast_nonneg k) hβ1)
  have hXn : X ^ n = (2 : ℝ) ^ (2 * k * n) / 16 ^ n := by
    rw [hX, div_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_assoc]
  have hkey : (2 : ℝ) ^ (k * (d + 1)) * 2 ^ k * 2 ^ k ≤ 2 ^ (2 * k * n) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by rw [hn]; nlinarith [Nat.zero_le (k * d)])
  have hfrac : (2 : ℝ) ^ (k * (d + 1)) * 2 ^ k / 2 ^ (2 * k * n) ≤ (1 / 2) ^ k := by
    rw [div_le_iff₀ (by positivity), one_div_pow, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    exact hkey
  calc (2 : ℝ) ^ (k * (d + 1)) * Real.exp (-X) * 2 ^ ((k : ℝ) * β)
      ≤ 2 ^ (k * (d + 1)) * (Nat.factorial n / X ^ n) * 2 ^ k := by gcongr
    _ = Nat.factorial n * 16 ^ n * ((2 : ℝ) ^ (k * (d + 1)) * 2 ^ k / 2 ^ (2 * k * n)) := by
        rw [hXn, div_div_eq_mul_div]
        ring
    _ ≤ Nat.factorial n * 16 ^ n * (1 / 2) ^ k :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 2 * (Nat.factorial n * 16 ^ n : ℝ) / 2 * (1 / 2) ^ k := by ring

private theorem tsum_jensenWeight_le {β : ℝ} (hβ1 : β ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (jensenWeight d k β) ≤ ENNReal.ofReal (jensenBound d) := by
  have hB : 0 ≤ jensenBound d := by unfold jensenBound; positivity
  calc ∑' k : ℕ, ENNReal.ofReal (jensenWeight d k β)
      ≤ ∑' k : ℕ, ENNReal.ofReal (jensenBound d / 2) * 2⁻¹ ^ k := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        refine (ENNReal.ofReal_le_ofReal (jensenWeight_le hβ1 k)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (div_nonneg hB (by norm_num)), ENNReal.ofReal_pow (by norm_num),
          one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (jensenBound d) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (div_nonneg hB (by norm_num))]
        congr 1
        ring

/-- **Jensen's inequality** (third display of the proof of (D.7), with the weights of erratum
D.2-frac (b)): `(∑_k 2^{k(d+1)} e^{-4^{k-2}} ⨍_{B_{2^k√t}(x)} h)^q ≤
C(d)^{q-1} ∑_k 2^{k(d+1+α)} e^{-4^{k-2}} 2^{-kqα} ⨍_{B_{2^k√t}(x)} h^q`. -/
private theorem tsum_annulus_rpow_le {q β : ℝ} (hq : 1 < q) (hβ1 : β ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Vec d) {h : Vec d → ℝ≥0∞} (hh : Measurable h) :
    (∑' k : ℕ, ENNReal.ofReal (annulusWeight d k) * ballAvg x (2 ^ k * Real.sqrt t) h) ^ q ≤
      ENNReal.ofReal (jensenBound d) ^ (q - 1) *
        ∑' k : ℕ, ENNReal.ofReal (jensenWeight d k β) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * β * q))) *
            ballAvg x (2 ^ k * Real.sqrt t) (fun y => h y ^ q)) := by
  have hq0 : 0 < q := by linarith
  have hsplit : ∀ k : ℕ, ENNReal.ofReal (annulusWeight d k) * ballAvg x (2 ^ k * Real.sqrt t) h =
      ENNReal.ofReal (jensenWeight d k β) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * β))) * ballAvg x (2 ^ k * Real.sqrt t) h) := by
    intro k
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by unfold jensenWeight annulusWeight; positivity)]
    congr 2
    unfold jensenWeight
    rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
  simp_rw [hsplit]
  refine (tsum_mul_rpow_le hq _ _).trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (tsum_jensenWeight_le hβ1) (by linarith))
    (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hq0.le,
    ← Real.rpow_mul (by norm_num), show -((k : ℝ) * β) * q = -((k : ℝ) * β * q) by ring]
  exact mul_le_mul' le_rfl (ballAvg_rpow_le hq x (by positivity) hh)


/-! ## Measurability of the ball averages -/

private theorem measurable_euclideanNorm' : Measurable (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem measurable_indicator_ball {α : Type*} [MeasurableSpace α] {a : α → Vec d}
    {r : α → ℝ} {y : α → Vec d} {G : α → Vec d → ℝ≥0∞} (ha : Measurable a) (hr : Measurable r)
    (hy : Measurable y) (hG : Measurable fun p => G p (y p)) :
    Measurable fun p => (ball (a p) (r p)).indicator (G p) (y p) := by
  have hS : MeasurableSet {p | euclideanNorm (y p - a p) < r p} :=
    measurableSet_lt (measurable_euclideanNorm'.comp (hy.sub ha)) hr
  have he : (fun p => (ball (a p) (r p)).indicator (G p) (y p)) =
      {p | euclideanNorm (y p - a p) < r p}.indicator (fun p => G p (y p)) := by
    funext p
    by_cases h : y p ∈ ball (a p) (r p)
    · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p | euclideanNorm (y p - a p) < r p}
        from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p | euclideanNorm (y p - a p) < r p}
        from h)]
  rw [he]
  exact hG.indicator hS

private theorem measurable_ballAvg {α : Type*} [MeasurableSpace α] {a : α → Vec d} {r : α → ℝ}
    {G : α → Vec d → ℝ≥0∞} (ha : Measurable a) (hr : Measurable r)
    (hG : Measurable fun p : α × Vec d => G p.1 p.2) :
    Measurable fun p => ballAvg (a p) (r p) (G p) := by
  unfold ballAvg
  refine Measurable.mul ?_ ?_
  · exact (((hr.pow_const d).ennreal_ofReal).mul_const _).inv
  · exact (measurable_indicator_ball (a := fun p : α × Vec d => a p.1)
      (r := fun p : α × Vec d => r p.1) (y := fun p : α × Vec d => p.2)
      (G := fun p : α × Vec d => G p.1) (ha.comp measurable_fst) (hr.comp measurable_fst)
      measurable_snd hG).lintegral_prod_right'

/-! ## (D.7), fourth display: from the sum over the annuli to an integral in `s` -/

/-- The weight `s^d e^{-s²/64}` of the fourth display of the proof of (D.7) (erratum D.2-frac (a)),
written with the measure `ds` (that is, `s^{d-1} e^{-s²/64} ds = s^d e^{-s²/64} ds/s`). -/
private def sigmaWeight (d : ℕ) (σ : ℝ) : ℝ :=
  σ ^ ((d : ℝ) - 1) * Real.exp (-(1 / 64) * σ ^ (2 : ℝ))

private theorem measurable_sigmaWeight : Measurable (sigmaWeight d) := by
  unfold sigmaWeight
  fun_prop

/-- `Y e^{-7Y/256} ≤ 32` for `Y ≥ 0`, from `e^z ≥ (1 + z/2)² ≥ 2z`. -/
private theorem mul_exp_neg_le_thirtytwo {Y : ℝ} (hY : 0 ≤ Y) :
    Y * Real.exp (-(7 / 256 * Y)) ≤ 32 := by
  have h1 := Real.add_one_le_exp (7 / 512 * Y)
  have h2 : Real.exp (7 / 256 * Y) = Real.exp (7 / 512 * Y) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : 2 * (7 / 256 * Y) ≤ Real.exp (7 / 256 * Y) := by
    rw [h2]
    have hz : 0 ≤ 7 / 512 * Y + 1 := by positivity
    nlinarith [mul_le_mul h1 h1 hz (hz.trans h1), sq_nonneg (1 - 7 / 512 * Y)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.exp_pos (7 / 256 * Y)]

/-- On `σ ∈ [2^k, (3/2) 2^k)`: `2^{k(d+1+α)} e^{-4^{k-2}} ≤ 32 σ^d e^{-σ²/64}` (erratum D.2-frac,
the line of the integral in `s`). -/
private theorem jensenWeight_le_mul_sigmaWeight {β : ℝ} (hβ1 : β ≤ 1) {k : ℕ} {σ : ℝ}
    (hσ : σ ∈ Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k)) :
    jensenWeight d k β ≤ 32 * (σ * sigmaWeight d σ) := by
  obtain ⟨h1, h2⟩ := hσ
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hσ0 : 0 < σ := hk0.trans_le h1
  have h2β : (2 : ℝ) ^ ((k : ℝ) * β) ≤ 2 ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_of_le_one_right (Nat.cast_nonneg k) hβ1)
  have hpow : ((2 : ℝ) ^ k) ^ d ≤ σ ^ d := pow_le_pow_left₀ hk0.le h1 _
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]; norm_num
  have hsq : σ ^ (2 : ℝ) ≤ 9 / 4 * 4 ^ k := by
    rw [Real.rpow_two, h4]
    nlinarith
  have hexp : (4 : ℝ) ^ k * Real.exp (-((4 : ℝ) ^ k / 16)) ≤
      32 * Real.exp (-(1 / 64) * σ ^ (2 : ℝ)) := by
    have hY := mul_exp_neg_le_thirtytwo (Y := (4 : ℝ) ^ k) (by positivity)
    have e : Real.exp (-((4 : ℝ) ^ k / 16)) =
        Real.exp (-(7 / 256 * 4 ^ k)) * Real.exp (-(9 / 256 * 4 ^ k)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle : Real.exp (-(9 / 256 * (4 : ℝ) ^ k)) ≤ Real.exp (-(1 / 64) * σ ^ (2 : ℝ)) := by
      rw [Real.exp_le_exp]; linarith
    rw [e, ← mul_assoc]
    exact mul_le_mul hY hle (Real.exp_pos _).le (by norm_num)
  have hsw : σ * sigmaWeight d σ = σ ^ d * Real.exp (-(1 / 64) * σ ^ (2 : ℝ)) := by
    unfold sigmaWeight
    rw [← mul_assoc, show σ * σ ^ ((d : ℝ) - 1) = σ ^ d by
      rw [← Real.rpow_natCast, mul_comm, ← Real.rpow_add_one hσ0.ne']; congr 1; ring]
  have h2k : (2 : ℝ) ^ (k * (d + 1)) * 2 ^ k = (2 ^ k) ^ d * 4 ^ k := by
    rw [h4, ← pow_mul, show k * (d + 1) = k * d + k by ring, pow_add, pow_mul']
    ring
  rw [hsw]
  unfold jensenWeight annulusWeight
  calc (2 : ℝ) ^ (k * (d + 1)) * Real.exp (-((4 : ℝ) ^ k / 16)) * 2 ^ ((k : ℝ) * β)
      ≤ 2 ^ (k * (d + 1)) * Real.exp (-((4 : ℝ) ^ k / 16)) * 2 ^ k :=
        mul_le_mul_of_nonneg_left h2β (by positivity)
    _ = (2 ^ k) ^ d * (4 ^ k * Real.exp (-((4 : ℝ) ^ k / 16))) := by rw [← mul_assoc, ← h2k]; ring
    _ ≤ σ ^ d * (32 * Real.exp (-(1 / 64) * σ ^ (2 : ℝ))) :=
        mul_le_mul hpow hexp (by positivity) (by positivity)
    _ = _ := by ring

/-- **The sum over the annuli is bounded by an integral in `s`** (fourth display of the proof of
(D.7), with the weights of erratum D.2-frac (a)): on `s ∈ [2^k, (3/2) 2^k)`,
`2^{k(d+1+α)} e^{-4^{k-2}} 2^{-kqα} ⨍_{B_{2^k√t}} h ≤ 32 · 2^{qα} 2^d s^d e^{-s²/64} s^{-qα}
⨍_{B_{s√t}} h`, and `∫_{2^k}^{(3/2) 2^k} ds/s ≥ 1/3`. -/
private theorem tsum_le_lintegral_sigmaWeight {q β : ℝ} (hq : 1 < q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Vec d) (H : Vec d → ℝ≥0∞) :
    ∑' k : ℕ, ENNReal.ofReal (jensenWeight d k β) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * β * q))) *
            ballAvg x (2 ^ k * Real.sqrt t) H) ≤
      ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (96 * 2 ^ d) *
        ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ) *
          (ENNReal.ofReal (σ ^ (-(β * q))) * ballAvg x (σ * Real.sqrt t) H) := by
  have hq0 : 0 < q := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set Ψ : ℝ → ℝ≥0∞ := fun σ => ENNReal.ofReal (sigmaWeight d σ) *
    (ENNReal.ofReal (σ ^ (-(β * q))) * ballAvg x (σ * Real.sqrt t) H) with hΨ
  set Kc := ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (96 * 2 ^ d) with hKc
  have hterm : ∀ k : ℕ, ENNReal.ofReal (jensenWeight d k β) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * β * q))) * ballAvg x (2 ^ k * Real.sqrt t) H) ≤
      Kc * ∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), Ψ σ := by
    intro k
    set T := ENNReal.ofReal (jensenWeight d k β) *
      (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * β * q))) * ballAvg x (2 ^ k * Real.sqrt t) H)
      with hT
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    have hthird : (3 : ℝ≥0∞)⁻¹ ≤ ∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), ENNReal.ofReal σ⁻¹ := by
      have e : (3 / 2 * (2 : ℝ) ^ k)⁻¹ * (3 / 2 * 2 ^ k - 2 ^ k) = 3⁻¹ := by
        field_simp
        ring
      calc (3 : ℝ≥0∞)⁻¹
          = ∫⁻ _ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), ENNReal.ofReal (3 / 2 * (2 : ℝ) ^ k)⁻¹ := by
            rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity), e,
              ENNReal.ofReal_inv_of_pos three_pos, ENNReal.ofReal_ofNat]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ico fun σ hσ =>
            ENNReal.ofReal_le_ofReal (inv_anti₀ (hk0.trans_le hσ.1) hσ.2.le)
    have hpt : ∀ σ ∈ Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), T * ENNReal.ofReal σ⁻¹ ≤
        ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (32 * 2 ^ d) * Ψ σ := by
      intro σ hσ
      have hσ0 : 0 < σ := hk0.trans_le hσ.1
      have hσ2 : σ ≤ 2 ^ (k + 1) := by rw [pow_succ]; linarith [hσ.2]
      have hb : (2 : ℝ) ^ (-((k : ℝ) * β * q)) ≤ 2 ^ (β * q) * σ ^ (-(β * q)) := by
        have h1 : ((2 : ℝ) ^ (k + 1)) ^ (-(β * q)) ≤ σ ^ (-(β * q)) :=
          Real.rpow_le_rpow_of_nonpos hσ0 hσ2 (neg_nonpos.2 (mul_nonneg hβ0 hq0.le))
        have h2 : ((2 : ℝ) ^ (k + 1)) ^ (-(β * q)) = 2 ^ (-(((k : ℝ) + 1) * (β * q))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
        have h3 : (2 : ℝ) ^ (-((k : ℝ) * β * q)) =
            2 ^ (β * q) * 2 ^ (-(((k : ℝ) + 1) * (β * q))) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left (h2 ▸ h1) (by positivity)
      have hc : ballAvg x (2 ^ k * Real.sqrt t) H ≤
          ENNReal.ofReal (2 ^ d) * ballAvg x (σ * Real.sqrt t) H := by
        refine ballAvg_le_two_pow_mul x (by positivity)
          (mul_le_mul_of_nonneg_right hσ.1 hst.le) ?_ H
        have : σ ≤ 2 * 2 ^ k := by rw [← pow_succ']; exact hσ2
        nlinarith
      have hsw0 : 0 ≤ sigmaWeight d σ := by unfold sigmaWeight; positivity
      have hσσ : ENNReal.ofReal σ * ENNReal.ofReal σ⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hσ0.le, mul_inv_cancel₀ hσ0.ne', ENNReal.ofReal_one]
      calc T * ENNReal.ofReal σ⁻¹
          ≤ ENNReal.ofReal (32 * (σ * sigmaWeight d σ)) *
              (ENNReal.ofReal (2 ^ (β * q) * σ ^ (-(β * q))) *
                (ENNReal.ofReal (2 ^ d) * ballAvg x (σ * Real.sqrt t) H)) *
              ENNReal.ofReal σ⁻¹ :=
            mul_le_mul' (mul_le_mul'
              (ENNReal.ofReal_le_ofReal (jensenWeight_le_mul_sigmaWeight hβ1 hσ))
              (mul_le_mul' (ENNReal.ofReal_le_ofReal hb) hc)) le_rfl
        _ = (ENNReal.ofReal σ * ENNReal.ofReal σ⁻¹) *
              (ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (32 * 2 ^ d) * Ψ σ) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32), ENNReal.ofReal_mul hσ0.le,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32),
              hΨ]
            ring
        _ = _ := by rw [hσσ, one_mul]
    have hm : Measurable fun σ : ℝ => ENNReal.ofReal σ⁻¹ := measurable_inv.ennreal_ofReal
    calc T = 3 * 3⁻¹ * T := by
          rw [ENNReal.mul_inv_cancel three_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 3 * (∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), ENNReal.ofReal σ⁻¹) * T := by gcongr
      _ = 3 * ∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), T * ENNReal.ofReal σ⁻¹ := by
          rw [lintegral_const_mul _ hm]
          ring
      _ ≤ 3 * ∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k),
            ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (32 * 2 ^ d) * Ψ σ :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ico hpt)
      _ = Kc * ∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), Ψ σ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top), hKc, show (96 : ℝ) * 2 ^ d = 3 * (32 * 2 ^ d) by ring,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
          ring
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k)) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · refine Set.disjoint_left.2 fun σ h1 h2 => ?_
      have : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      exact absurd (h1.2.trans_le (by have := pow_pos (two_pos : (0 : ℝ) < 2) a; linarith : 3 / 2 * (2 : ℝ) ^ a ≤ 2 ^ a * 2)) (not_lt.2
        (this.trans h2.1))
    · refine Set.disjoint_left.2 fun σ h1 h2 => ?_
      have : (2 : ℝ) ^ (b + 1) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      exact absurd (h2.2.trans_le (by have := pow_pos (two_pos : (0 : ℝ) < 2) b; linarith : 3 / 2 * (2 : ℝ) ^ b ≤ 2 ^ b * 2)) (not_lt.2
        (this.trans h1.1))
  have hsub : (⋃ k : ℕ, Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k)) ⊆ Ioi 0 := by
    intro σ hσ
    obtain ⟨k, hk⟩ := mem_iUnion.1 hσ
    exact lt_of_lt_of_le (by positivity) hk.1
  calc _ ≤ ∑' k : ℕ, Kc * ∫⁻ σ in Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), Ψ σ :=
        ENNReal.tsum_le_tsum hterm
    _ = Kc * ∫⁻ σ in ⋃ k : ℕ, Ico ((2 : ℝ) ^ k) (3 / 2 * 2 ^ k), Ψ σ := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun k => measurableSet_Ico) hdisj]
    _ ≤ Kc * ∫⁻ σ in Ioi (0 : ℝ), Ψ σ := mul_le_mul' le_rfl (lintegral_mono_set hsub)

/-! ## (D.7), fifth display: the change of variables `r = s √t` and the integral in `r` -/

/-- `∫_0^∞ F(s √t) dt/t = 2 ∫_0^∞ F(r) dr/r`. -/
private theorem lintegral_Ioi_inv_mul_comp_mul_sqrt {σ : ℝ} (hσ : 0 < σ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * F (σ * Real.sqrt t) =
      2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * F r := by
  have himg : (fun t => σ * Real.sqrt t) '' Ioi 0 = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos hσ (Real.sqrt_pos.2 ht)
    · intro hr
      have hr' : 0 < r / σ := div_pos hr hσ
      refine ⟨(r / σ) ^ 2, pow_pos hr' 2, ?_⟩
      simp only
      rw [Real.sqrt_sq hr'.le]
      field_simp
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => σ * Real.sqrt t)
      (σ * (1 / (2 * Real.sqrt t))) (Ioi 0) t :=
    fun t ht => ((Real.hasDerivAt_sqrt (ne_of_gt ht)).const_mul σ).hasDerivWithinAt
  have hinj : InjOn (fun t => σ * Real.sqrt t) (Ioi 0) := by
    intro a ha b hb hab
    have h1 : Real.sqrt a = Real.sqrt b := mul_left_cancel₀ hσ.ne' hab
    rw [← Real.sq_sqrt (le_of_lt ha), ← Real.sq_sqrt (le_of_lt hb), h1]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun r => ENNReal.ofReal r⁻¹ * F r)
  rw [himg] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : 0 < t := ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have e : |σ * (1 / (2 * Real.sqrt t))| * (σ * Real.sqrt t)⁻¹ = 2⁻¹ * t⁻¹ := by
    rw [abs_of_pos (by positivity)]
    conv_rhs => rw [← hss]
    field_simp
  rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (abs_nonneg _), e,
    ENNReal.ofReal_mul (p := (2 : ℝ)⁻¹) (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **The integral in `r`**: `∫_0^∞ r^{-qα} ⨍_{B_r(x)} h dr/r
≤ α⁻¹ |B_1|⁻¹ ∫ h(y) |x - y|^{-d-qα} dy` for `h(x) = 0`. -/
private theorem lintegral_Ioi_ballAvg_le {q β : ℝ} (hq : 1 < q) (hβ : 0 < β) (x : Vec d)
    {H : Vec d → ℝ≥0∞} (hH : Measurable H) (hHx : H x = 0) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (r ^ (-(β * q))) * ballAvg x r H) ≤
      ENNReal.ofReal β⁻¹ * (volume (ball (0 : Vec d) 1))⁻¹ *
        ∫⁻ y, H y * ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))) := by
  have hq0 : 0 < q := by linarith
  have hω0 := volume_ball_unit_ne_zero' (d := d)
  have hωt := volume_ball_unit_ne_top' (d := d)
  set c : ℝ := (d : ℝ) + β * q with hc
  have hc0 : β ≤ c := by
    have : β ≤ β * q := le_mul_of_one_le_right hβ.le hq.le
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  set g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (-c - 1)) with hg
  have hgm : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (r ^ (-(β * q))) * ballAvg x r H) =
        (volume (ball (0 : Vec d) 1))⁻¹ * ∫⁻ y, g r * (ball x r).indicator H y := by
    intro r hr
    have hr0 : 0 < r := hr
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ballAvg,
      ENNReal.mul_inv (Or.inr hωt) (Or.inr hω0), ← ENNReal.ofReal_inv_of_pos (pow_pos hr0 d)]
    have e : r⁻¹ * r ^ (-(β * q)) * (r ^ d)⁻¹ = r ^ (-c - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      rw [hc]
      ring
    calc ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (r ^ (-(β * q))) *
          (ENNReal.ofReal (r ^ d)⁻¹ * (volume (ball (0 : Vec d) 1))⁻¹ *
            ∫⁻ y, (ball x r).indicator H y))
        = (volume (ball (0 : Vec d) 1))⁻¹ * (ENNReal.ofReal (r⁻¹ * r ^ (-(β * q)) * (r ^ d)⁻¹) *
            ∫⁻ y, (ball x r).indicator H y) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
      _ = _ := by rw [e]
  have hmeas : AEMeasurable (Function.uncurry fun r y => g r * (ball x r).indicator H y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (Measurable.mul (hgm.comp measurable_fst) ?_).aemeasurable
    exact measurable_indicator_ball (a := fun _ : ℝ × Vec d => x) (r := Prod.fst) (y := Prod.snd)
      (G := fun _ => H) measurable_const measurable_fst measurable_snd (hH.comp measurable_snd)
  have hy : ∀ y, ∫⁻ r in Ioi (0 : ℝ), g r * (ball x r).indicator H y ≤
      ENNReal.ofReal β⁻¹ * (H y * ENNReal.ofReal (euclideanNorm (x - y) ^ (-c))) := by
    intro y
    rcases eq_or_ne y x with rfl | hyx
    · have : ∀ r, g r * (ball y r).indicator H y = 0 := fun r => by
        by_cases h : y ∈ ball y r
        · rw [indicator_of_mem h, hHx, mul_zero]
        · rw [indicator_of_notMem h, mul_zero]
      simp only [this, lintegral_zero, zero_le]
    set ρ := euclideanNorm (x - y) with hρ
    have hρ0 : 0 < ρ := euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hyx))
    have hind : ∀ r, g r * (ball x r).indicator H y = (Ioi ρ).indicator (fun r => g r * H y) r := by
      intro r
      by_cases h : ρ < r
      · have hm : y ∈ ball x r := by
          change euclideanNorm (y - x) < r
          rw [← euclideanNorm_sub_swap]
          exact h
        rw [indicator_of_mem hm, indicator_of_mem (show r ∈ Ioi ρ from h)]
      · have hm : y ∉ ball x r := by
          intro hm
          change euclideanNorm (y - x) < r at hm
          rw [← euclideanNorm_sub_swap] at hm
          exact h hm
        rw [indicator_of_notMem hm, indicator_of_notMem (show r ∉ Ioi ρ from h), mul_zero]
    have ha : -c - 1 < -1 := by linarith
    have hint := integrableOn_Ioi_rpow_of_lt ha hρ0
    have hval : ∫⁻ r in Ioi ρ, g r = ENNReal.ofReal (ρ ^ (-c) / c) := by
      rw [hg, ← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
          Real.rpow_nonneg (hρ0.trans hr).le _)), integral_Ioi_rpow_of_lt ha hρ0]
      congr 1
      rw [show -c - 1 + 1 = -c by ring, neg_div_neg_eq]
    calc ∫⁻ r in Ioi (0 : ℝ), g r * (ball x r).indicator H y
        = ∫⁻ r in Ioi (0 : ℝ), (Ioi ρ).indicator (fun r => g r * H y) r := by simp_rw [hind]
      _ ≤ ∫⁻ r, (Ioi ρ).indicator (fun r => g r * H y) r := setLIntegral_le_lintegral _ _
      _ = (∫⁻ r in Ioi ρ, g r) * H y := by
          rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ hgm]
      _ ≤ ENNReal.ofReal β⁻¹ * (H y * ENNReal.ofReal (ρ ^ (-c))) := by
          rw [hval, mul_comm _ (H y), ← mul_assoc, mul_comm _ (H y), mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hβ.le)]
          refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hβ hc0) (Real.rpow_nonneg hρ0.le _)
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ *
        (ENNReal.ofReal (r ^ (-(β * q))) * ballAvg x r H)
      = ∫⁻ r in Ioi (0 : ℝ), (volume (ball (0 : Vec d) 1))⁻¹ *
          ∫⁻ y, g r * (ball x r).indicator H y := setLIntegral_congr_fun measurableSet_Ioi hpt
    _ = (volume (ball (0 : Vec d) 1))⁻¹ * ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
          g r * (ball x r).indicator H y := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hω0), lintegral_lintegral_swap hmeas]
    _ ≤ (volume (ball (0 : Vec d) 1))⁻¹ * ∫⁻ y,
          ENNReal.ofReal β⁻¹ * (H y * ENNReal.ofReal (euclideanNorm (x - y) ^ (-c))) :=
        mul_le_mul' le_rfl (lintegral_mono hy)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring


/-! ## (D.7): assembly -/

/-- `(4π)^{-d/2} |B_1|`. -/
private def heatConst (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi) ^ (-(d : ℝ) / 2)) * volume (ball (0 : Vec d) 1)

/-- The constant `(d (4π)^{-d/2} |B_1|)^q C(d)^{q-1} 2^{qα} 96 · 2^d` of the pointwise bound. -/
private def pointConst (d : ℕ) (q β : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (d : ℝ) * heatConst d) ^ q * ENNReal.ofReal (jensenBound d) ^ (q - 1) *
    (ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (96 * 2 ^ d))

private theorem pointConst_ne_top {q β : ℝ} (hq : 1 < q) : pointConst d q β ≠ ⊤ := by
  unfold pointConst heatConst
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      volume_ball_unit_ne_top'))) (ENNReal.rpow_ne_top_of_nonneg hq1 ENNReal.ofReal_ne_top))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

/-- The constant is `M^q` with `M` independent of `q` (erratum D.2-frac (b)). -/
private theorem pointConst_mul_le {q β : ℝ} (hq : 1 < q) (hβ1 : β ≤ 1) (E : ℝ≥0∞) :
    pointConst d q β * E ≤
      (ENNReal.ofReal (d : ℝ) * heatConst d * max (ENNReal.ofReal (jensenBound d)) 1 * 2 *
        max (ENNReal.ofReal (96 * 2 ^ d) * E) 1) ^ q := by
  have hq0 : 0 < q := by linarith
  have hP : ENNReal.ofReal ((2 : ℝ) ^ (β * q)) ≤ 2 ^ q := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_of_le_one_left hq0.le hβ1)
  have hB : ENNReal.ofReal (jensenBound d) ^ (q - 1) ≤
      max (ENNReal.ofReal (jensenBound d)) 1 ^ q :=
    (ENNReal.rpow_le_rpow (le_max_left _ _) (by linarith)).trans
      (ENNReal.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith))
  have hE : ENNReal.ofReal (96 * 2 ^ d) * E ≤
      max (ENNReal.ofReal (96 * 2 ^ d) * E) 1 ^ q := by
    refine le_trans (le_max_left _ (1 : ℝ≥0∞)) ?_
    calc max (ENNReal.ofReal (96 * 2 ^ d) * E) 1
        = max (ENNReal.ofReal (96 * 2 ^ d) * E) 1 ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (le_max_right _ _) hq.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  unfold pointConst
  calc _ = (ENNReal.ofReal (d : ℝ) * heatConst d) ^ q * ENNReal.ofReal (jensenBound d) ^ (q - 1) *
        ENNReal.ofReal ((2 : ℝ) ^ (β * q)) * (ENNReal.ofReal (96 * 2 ^ d) * E) := by ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hB) hP) hE

/-- The integrand `s^{d-1} e^{-s²/64} t^{-1} (s √t)^{-qα} ⨍_{B_{s√t}(x)} |v - v(x)|^q` (against `ds dt`). -/
private def d7Integrand (d : ℕ) (q β : ℝ) (v : Vec d → ℝ) (x : Vec d) (σ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (sigmaWeight d σ) * (ENNReal.ofReal t⁻¹ *
    (ENNReal.ofReal ((σ * Real.sqrt t) ^ (-(β * q))) *
      ballAvg x (σ * Real.sqrt t) (fun y => ENNReal.ofReal |v y - v x| ^ q)))

private theorem measurable_d7Integrand {q β : ℝ} {v : Vec d → ℝ} (hv : Measurable v) :
    Measurable (fun p : (ℝ × Vec d) × ℝ => d7Integrand d q β v p.1.2 p.2 p.1.1) := by
  have ht : Measurable (fun p : (ℝ × Vec d) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have hx : Measurable (fun p : (ℝ × Vec d) × ℝ => p.1.2) := measurable_snd.comp measurable_fst
  have hr : Measurable (fun p : (ℝ × Vec d) × ℝ => p.2 * Real.sqrt p.1.1) :=
    measurable_snd.mul (Real.continuous_sqrt.measurable.comp ht)
  have hG : Measurable (fun p : ((ℝ × Vec d) × ℝ) × Vec d =>
      ENNReal.ofReal |v p.2 - v p.1.1.2| ^ q) :=
    ((continuous_abs.measurable.comp ((hv.comp measurable_snd).sub
      (hv.comp (hx.comp measurable_fst)))).ennreal_ofReal).pow_const _
  have hB : Measurable (fun p : (ℝ × Vec d) × ℝ =>
      ballAvg p.1.2 (p.2 * Real.sqrt p.1.1) (fun y => ENNReal.ofReal |v y - v p.1.2| ^ q)) :=
    measurable_ballAvg (α := (ℝ × Vec d) × ℝ) (a := fun p => p.1.2)
      (r := fun p => p.2 * Real.sqrt p.1.1)
      (G := fun (p : (ℝ × Vec d) × ℝ) (y : Vec d) => ENNReal.ofReal |v y - v p.1.2| ^ q) hx hr hG
  have h1 : Measurable (fun p : (ℝ × Vec d) × ℝ => ENNReal.ofReal (sigmaWeight d p.2)) :=
    (measurable_sigmaWeight.comp measurable_snd).ennreal_ofReal
  have h2 : Measurable (fun p : (ℝ × Vec d) × ℝ => ENNReal.ofReal p.1.1⁻¹) :=
    ht.inv.ennreal_ofReal
  have h3 : Measurable (fun p : (ℝ × Vec d) × ℝ =>
      ENNReal.ofReal ((p.2 * Real.sqrt p.1.1) ^ (-(β * q)))) := (hr.pow_const _).ennreal_ofReal
  unfold d7Integrand
  exact h1.mul (h2.mul (h3.mul hB))

/-- **The pointwise bound of the proof of (D.7)**: the first four displays, for one `t` and one
`x`, with `s^{-qα} t^{-qα/2} = (s √t)^{-qα}`. -/
private theorem pointwise_D7 {q β : ℝ} (hq : 1 < q) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℝ}
    (ht : 0 < t) {v : Vec d → ℝ} (hvm : Measurable v) (x : Vec d)
    (hv : ∀ w : Fin 1 → Fin d,
      Integrable (fun y => heatKernelDeriv t (List.ofFn w) (x - y) * v y)) :
    ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
        ENNReal.ofReal (Real.sqrt (heatGradSq 1 t v x)) ^ q ≤
      pointConst d q β * ∫⁻ σ in Ioi (0 : ℝ), d7Integrand d q β v x σ t := by
  unfold d7Integrand
  have hq0 : 0 < q := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hh1m : Measurable (fun y => ENNReal.ofReal |v y - v x|) :=
    (continuous_abs.measurable.comp (hvm.sub measurable_const)).ennreal_ofReal
  have hA : ENNReal.ofReal (Real.sqrt t * Real.sqrt (heatGradSq 1 t v x)) ^ q ≤
      (ENNReal.ofReal (d : ℝ) * heatConst d) ^ q *
        (∑' k : ℕ, ENNReal.ofReal (annulusWeight d k) *
          ballAvg x (2 ^ k * Real.sqrt t) (fun y => ENNReal.ofReal |v y - v x|)) ^ q := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    calc _ ≤ ENNReal.ofReal (d : ℝ) *
          ∫⁻ y, ENNReal.ofReal (gradWeight t (x - y)) * ENNReal.ofReal |v y - v x| :=
          ofReal_sqrt_mul_sqrt_heatGradSq_one_le ht v x hv
      _ ≤ ENNReal.ofReal (d : ℝ) * (heatConst d *
          ∑' k : ℕ, ENNReal.ofReal (annulusWeight d k) *
            ballAvg x (2 ^ k * Real.sqrt t) (fun y => ENNReal.ofReal |v y - v x|)) :=
          mul_le_mul' le_rfl (lintegral_gradWeight_mul_le ht x hh1m)
      _ = _ := (mul_assoc _ _ _).symm
  have hB := (tsum_annulus_rpow_le hq hβ1 ht x hh1m).trans (mul_le_mul' le_rfl
    (tsum_le_lintegral_sigmaWeight hq hβ0 hβ1 ht x (fun y => ENNReal.ofReal |v y - v x| ^ q)))
  have hg0 := Real.sqrt_nonneg (heatGradSq 1 t v x)
  have hT : ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
        ENNReal.ofReal (Real.sqrt (heatGradSq 1 t v x)) ^ q =
      ENNReal.ofReal (t ^ (-(β * q) / 2) * t⁻¹) *
        ENNReal.ofReal (Real.sqrt t * Real.sqrt (heatGradSq 1 t v x)) ^ q := by
    rw [ENNReal.ofReal_rpow_of_nonneg hg0 hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hst.le hg0) hq0.le,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ht.le _) ht.le),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (inv_nonneg.2 ht.le))]
    congr 1
    have hs : Real.sqrt t ^ q = t ^ (1 / 2 * q) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    have h2 : t ^ (q * (1 - β) / 2) = t ^ (-(β * q) / 2) * t ^ (1 / 2 * q) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    rw [Real.mul_rpow hst.le hg0, hs, h2, div_eq_mul_inv]
    ring
  have hΨ : ENNReal.ofReal (t ^ (-(β * q) / 2) * t⁻¹) *
        ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ) *
          (ENNReal.ofReal (σ ^ (-(β * q))) *
            ballAvg x (σ * Real.sqrt t) (fun y => ENNReal.ofReal |v y - v x| ^ q)) =
      ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ) *
        (ENNReal.ofReal t⁻¹ * (ENNReal.ofReal ((σ * Real.sqrt t) ^ (-(β * q))) *
          ballAvg x (σ * Real.sqrt t) (fun y => ENNReal.ofReal |v y - v x| ^ q))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun σ hσ => ?_)
    have hσ0 : 0 < σ := hσ
    have e : (σ * Real.sqrt t) ^ (-(β * q)) = σ ^ (-(β * q)) * t ^ (-(β * q) / 2) := by
      rw [Real.mul_rpow hσ0.le hst.le, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
        show (1 / 2 : ℝ) * -(β * q) = -(β * q) / 2 by ring]
    rw [e, ENNReal.ofReal_mul (Real.rpow_nonneg hσ0.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    ring
  rw [hT, ← hΨ]
  calc ENNReal.ofReal (t ^ (-(β * q) / 2) * t⁻¹) *
        ENNReal.ofReal (Real.sqrt t * Real.sqrt (heatGradSq 1 t v x)) ^ q
      ≤ ENNReal.ofReal (t ^ (-(β * q) / 2) * t⁻¹) * ((ENNReal.ofReal (d : ℝ) * heatConst d) ^ q *
          (ENNReal.ofReal (jensenBound d) ^ (q - 1) *
            (ENNReal.ofReal (2 ^ (β * q)) * ENNReal.ofReal (96 * 2 ^ d) *
              ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ) *
                (ENNReal.ofReal (σ ^ (-(β * q))) *
                  ballAvg x (σ * Real.sqrt t) (fun y => ENNReal.ofReal |v y - v x| ^ q))))) :=
        mul_le_mul' le_rfl (hA.trans (mul_le_mul' le_rfl hB))
    _ = _ := by
        unfold pointConst
        ring

private theorem lintegral_sigmaWeight_ne_top (hd : 1 ≤ d) :
    ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ) ≠ ⊤ := by
  have hint : IntegrableOn (sigmaWeight d) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (d : ℝ) - 1) (p := 2) (b := 1 / 64)
      (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          linarith) (by norm_num) (by norm_num)
    unfold sigmaWeight
    exact this
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun σ hσ => by
      unfold sigmaWeight
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hσ) _) (Real.exp_pos _).le))]
  exact ENNReal.ofReal_ne_top

/-- **(D.7)** (Proposition D.2 for `α ∈ (0, 1)` and `k = 1`), with a constant `C(d)`, independent
of `α` and `q` (erratum D.2-frac (b)), and the printed factor `((1 - α)α)^{-1}` of the integral in
`r` (p. 484, `Cq/(α(1-α))`) outside the `q`-th power:
`∫_0^∞ t^{q(1-α)/2} ‖∇Φ(t, ·) ∗ v‖^q_{L^q} dt/t ≤ C^q ((1-α)α)^{-1} ∫∫ |v(x) - v(y)|^q / |x - y|^{d+αq}`. -/
private theorem lintegral_heatGradSq_one_le_fractional :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ q : ℝ, 1 < q →
      ∀ v : Vec d → ℝ, MemLp v (ENNReal.ofReal q) volume →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t v x)) ^ q ≤
        ENNReal.ofReal C ^ q * ENNReal.ofReal ((1 - β) * β)⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|v x - v y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨0, le_rfl, fun β _ _ q hq v _ => ?_⟩
    have h0 : ∀ t x, heatGradSq (d := 0) 1 t v x = 0 := fun t x => by
      unfold heatGradSq
      exact Finset.sum_eq_zero fun w _ => (Fin.elim0 (w 0))
    simp only [h0, Real.sqrt_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < q), lintegral_zero, mul_zero, zero_le]
  have hω0 := volume_ball_unit_ne_zero' (d := d)
  have hωt := volume_ball_unit_ne_top' (d := d)
  have hJt := lintegral_sigmaWeight_ne_top (d := d) hd
  set E := 2 * (∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ)) *
    (volume (ball (0 : Vec d) 1))⁻¹ with hE
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hJt)
    (ENNReal.inv_ne_top.2 hω0)
  set M := ENNReal.ofReal (d : ℝ) * heatConst d * max (ENNReal.ofReal (jensenBound d)) 1 * 2 *
    max (ENNReal.ofReal (96 * 2 ^ d) * E) 1 with hM
  have hMt : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt))
      (max_lt ENNReal.ofReal_lt_top ENNReal.one_lt_top).ne) ENNReal.ofNat_ne_top)
      (max_lt ?_ ENNReal.one_lt_top).ne
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt).lt_top
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun β hβ hβ1' q hq v hv => ?_⟩
  have hβ1 : β ≤ 1 := hβ1'.le
  rw [ENNReal.ofReal_toReal hMt]
  have hq0 : 0 < q := by linarith
  set v' := hv.aestronglyMeasurable.mk v with hv'
  have hv'm : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hvv' : v =ᵐ[volume] v' := hv.aestronglyMeasurable.ae_eq_mk
  have hv'L : MemLp v' (ENNReal.ofReal q) volume := hv.ae_eq hvv'
  have hgrad : ∀ t x, heatGradSq 1 t v x = heatGradSq 1 t v' x := fun t x => by
    unfold heatGradSq
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [kconv_apply, kconv_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hvv'] with y hy
    rw [hy]
  have hsem : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v x - v y| ^ q /
        euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v' x - v' y| ^ q /
        euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hvv'] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hvv'] with y hy
    rw [hx, hy]
  simp_rw [hgrad]
  rw [hsem]
  have hΨm := measurable_d7Integrand (d := d) (q := q) (β := β) hv'm
  have hstep : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t v' x)) ^ q ≤
        pointConst d q β * ∫⁻ x, ∫⁻ σ in Ioi (0 : ℝ), d7Integrand d q β v' x σ t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (pointConst_ne_top hq)]
    refine lintegral_mono fun x => ?_
    have hint : ∀ w : Fin 1 → Fin d,
        Integrable (fun y => heatKernelDeriv t (List.ofFn w) (x - y) * v' y) := by
      intro w
      obtain ⟨CK, -, hCK⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht0 (List.ofFn w)
      exact integrable_mul_of_bound_of_memLp
        (K := fun y => heatKernelDeriv t (List.ofFn w) (x - y))
        hq.le ((integrable_heatKernelDeriv ht0 _).comp_sub_left x)
        ((continuous_heatKernelDeriv t _).comp (continuous_const.sub continuous_id))
        (fun z => hCK (x - z)) hv'L
    exact pointwise_D7 hq hβ.le hβ1 ht0 hv'm x hint
  have hsub : ∀ x, ∀ σ ∈ Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), d7Integrand d q β v' x σ t =
      ENNReal.ofReal (sigmaWeight d σ) * (2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ *
        (ENNReal.ofReal (r ^ (-(β * q))) *
          ballAvg x r (fun y => ENNReal.ofReal |v' y - v' x| ^ q))) := by
    intro x σ hσ
    unfold d7Integrand
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioi_inv_mul_comp_mul_sqrt hσ (fun r => ENNReal.ofReal (r ^ (-(β * q))) *
        ballAvg x r (fun y => ENNReal.ofReal |v' y - v' x| ^ q))]
  have hfg : ∀ x y, ENNReal.ofReal |v' y - v' x| ^ q *
      ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))) =
        ENNReal.ofReal (|v' x - v' y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
    intro x y
    have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), abs_sub_comm,
      Real.rpow_neg hn, div_eq_mul_inv]
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (1 - β) / 2) / t) *
        ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t v' x)) ^ q
      ≤ ∫⁻ t in Ioi (0 : ℝ), pointConst d q β *
          ∫⁻ x, ∫⁻ σ in Ioi (0 : ℝ), d7Integrand d q β v' x σ t :=
        setLIntegral_mono' measurableSet_Ioi hstep
    _ = pointConst d q β *
          ∫⁻ x, ∫⁻ σ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), d7Integrand d q β v' x σ t := by
        rw [lintegral_const_mul' _ _ (pointConst_ne_top hq)]
        congr 1
        rw [lintegral_lintegral_swap (hΨm.lintegral_prod_right').aemeasurable]
        refine lintegral_congr fun x => ?_
        exact lintegral_lintegral_swap ((hΨm.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd)).aemeasurable)
    _ = pointConst d q β * ∫⁻ x, (∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ)) *
          (2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * (ENNReal.ofReal (r ^ (-(β * q))) *
            ballAvg x r (fun y => ENNReal.ofReal |v' y - v' x| ^ q))) := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [setLIntegral_congr_fun measurableSet_Ioi (hsub x),
          lintegral_mul_const _ measurable_sigmaWeight.ennreal_ofReal]
    _ ≤ pointConst d q β * ∫⁻ x, (∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (sigmaWeight d σ)) *
          (2 * (ENNReal.ofReal β⁻¹ * (volume (ball (0 : Vec d) 1))⁻¹ *
            ∫⁻ y, ENNReal.ofReal |v' y - v' x| ^ q *
              ENNReal.ofReal (euclideanNorm (x - y) ^ (-((d : ℝ) + β * q))))) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun x => mul_le_mul' le_rfl
          (mul_le_mul' le_rfl (lintegral_Ioi_ballAvg_le hq hβ x ?_ ?_)))
        · exact ((continuous_abs.measurable.comp
            (hv'm.sub measurable_const)).ennreal_ofReal).pow_const _
        · simp only [sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0]
    _ = pointConst d q β * ∫⁻ x, (E * ENNReal.ofReal β⁻¹) * ∫⁻ y,
          ENNReal.ofReal (|v' x - v' y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
        congr 1
        refine lintegral_congr fun x => ?_
        simp_rw [hfg, hE]
        ring
    _ = pointConst d q β * E * ENNReal.ofReal β⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|v' x - v' y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hEt ENNReal.ofReal_ne_top)]
        ring
    _ ≤ M ^ q * ENNReal.ofReal ((1 - β) * β)⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|v' x - v' y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
        refine mul_le_mul' (mul_le_mul' (pointConst_mul_le hq hβ1 E)
          (ENNReal.ofReal_le_ofReal ?_)) le_rfl
        have h1 : 0 < 1 - β := by linarith
        rw [mul_inv]
        exact le_mul_of_one_le_left (inv_nonneg.2 hβ.le)
          (one_le_inv₀ h1 |>.2 (by linarith))


/-! ## The reduction to `k = 1`: the semigroup property and Young's inequality -/

/-- `∂_j ∂^l Φ(t, x - z) = ∫ ∂_j Φ(t/2, x - y) ∂^l Φ(t/2, y - z) dy`. -/
private theorem heatKernelDeriv_cons_sub_eq {t : ℝ} (ht : 0 < t) (j : Fin d) (l : List (Fin d))
    (x z : Vec d) :
    heatKernelDeriv t (j :: l) (x - z) =
      ∫ y, heatKernelDeriv (t / 2) [j] (x - y) * heatKernelDeriv (t / 2) l (y - z) := by
  have ht2 := half_pos ht
  have hw : Integrable (fun y => heatKernelDeriv (t / 2) l (y - z)) :=
    (integrable_heatKernelDeriv ht2 l).comp_sub_right z
  have hsg : ∀ x', heatKernelDeriv t l (x' - z) =
      ∫ y, euclideanHeatKernel (t / 2) (x' - y) * heatKernelDeriv (t / 2) l (y - z) := by
    intro x'
    have h := foldr_euclideanHeatKernel_semigroup ht2 ht2 l x' z
    rw [add_halves] at h
    unfold heatKernelDeriv
    rw [h, ← integral_sub_left_eq_self _ volume (x' + z)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [show x' - (x' + z - y) = y - z by abel, show x' + z - y - z = x' - y by abel, mul_comm]
  have h1 := congrFun (foldr_integral_comp_sub_heatKernel ht2 hw [j]) x
  have h2 : (fun x' => ∫ y, euclideanHeatKernel (t / 2) (x' - y) *
      heatKernelDeriv (t / 2) l (y - z)) = fun x' => heatKernelDeriv t l (x' - z) :=
    funext fun x' => (hsg x').symm
  rw [h2, foldr_comp_sub [j] (heatKernelDeriv t l) z] at h1
  exact h1

/-- **The semigroup property** for `u ∈ L^q`:
`∂_j ∂^l Φ(t) ∗ u = ∂_j Φ(t/2) ∗ (∂^l Φ(t/2) ∗ u)`. -/
private theorem kconv_heatKernelDeriv_cons_eq_kconv {q : ℝ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t)
    (j : Fin d) (l : List (Fin d)) {u : Vec d → ℝ} (hum : Measurable u)
    (hu : MemLp u (ENNReal.ofReal q) volume) (x : Vec d) :
    kconv (heatKernelDeriv t (j :: l)) u x =
      ∫ y, heatKernelDeriv (t / 2) [j] (x - y) * kconv (heatKernelDeriv (t / 2) l) u y := by
  have ht2 := half_pos ht
  obtain ⟨CB, -, hCB⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht2 l
  have huq : Integrable (fun z => |u z| ^ q) := by
    have h := hu.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    simpa only [Real.norm_eq_abs] using h
  have hBi : Integrable (heatKernelDeriv (t / 2) l) := integrable_heatKernelDeriv ht2 l
  have hAi : Integrable (heatKernelDeriv (t / 2) [j]) := integrable_heatKernelDeriv ht2 [j]
  have hAc : Continuous (heatKernelDeriv (t / 2) [j]) := continuous_heatKernelDeriv _ _
  have hBc : Continuous (heatKernelDeriv (t / 2) l) := continuous_heatKernelDeriv _ _
  set KB := (∫ z, |heatKernelDeriv (t / 2) l z|) + CB * ∫ z, |u z| ^ q with hKB
  have hzint : ∀ y, Integrable (fun z => heatKernelDeriv (t / 2) l (y - z) * u z) := fun y =>
    integrable_mul_of_bound_of_memLp (K := fun z => heatKernelDeriv (t / 2) l (y - z)) hq
      (hBi.comp_sub_left y) (hBc.comp (continuous_const.sub continuous_id))
      (fun z => hCB (y - z)) hu
  have hzbound : ∀ y, ∫ z, |heatKernelDeriv (t / 2) l (y - z)| * |u z| ≤ KB := by
    intro y
    have h1 : ∀ z, |heatKernelDeriv (t / 2) l (y - z)| * |u z| ≤
        |heatKernelDeriv (t / 2) l (y - z)| + CB * |u z| ^ q := by
      intro z
      have := abs_le_one_add_abs_rpow hq (u z)
      calc |heatKernelDeriv (t / 2) l (y - z)| * |u z|
          ≤ |heatKernelDeriv (t / 2) l (y - z)| * (1 + |u z| ^ q) := by gcongr
        _ = |heatKernelDeriv (t / 2) l (y - z)| +
            |heatKernelDeriv (t / 2) l (y - z)| * |u z| ^ q := by ring
        _ ≤ |heatKernelDeriv (t / 2) l (y - z)| + CB * |u z| ^ q := by
            gcongr
            exact hCB _
    have hi1 : Integrable (fun z => |heatKernelDeriv (t / 2) l (y - z)| * |u z|) := by
      simpa only [abs_mul] using (hzint y).abs
    calc ∫ z, |heatKernelDeriv (t / 2) l (y - z)| * |u z|
        ≤ ∫ z, (|heatKernelDeriv (t / 2) l (y - z)| + CB * |u z| ^ q) :=
          integral_mono hi1 ((hBi.comp_sub_left y).abs.add (huq.const_mul CB)) h1
      _ = KB := by
          rw [integral_add (hBi.comp_sub_left y).abs (huq.const_mul CB), integral_const_mul,
            integral_sub_left_eq_self (fun z => |heatKernelDeriv (t / 2) l z|) volume y, hKB]
  have hmeas : AEStronglyMeasurable (fun p : Vec d × Vec d =>
      heatKernelDeriv (t / 2) [j] (x - p.1) *
      (heatKernelDeriv (t / 2) l (p.1 - p.2) * u p.2)) (volume.prod volume) :=
    ((hAc.comp (continuous_const.sub continuous_fst)).measurable.mul
      ((hBc.comp (continuous_fst.sub continuous_snd)).measurable.mul
        (hum.comp measurable_snd))).aestronglyMeasurable
  have hprod : Integrable (fun p : Vec d × Vec d => heatKernelDeriv (t / 2) [j] (x - p.1) *
      (heatKernelDeriv (t / 2) l (p.1 - p.2) * u p.2)) (volume.prod volume) := by
    refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (hzint y).const_mul (heatKernelDeriv (t / 2) [j] (x - y))
    · refine ((hAi.comp_sub_left x).abs.mul_const KB).mono' hmeas.norm.integral_prod_right'
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      simp_rw [norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hzbound y) (abs_nonneg _)
  rw [kconv_apply]
  calc ∫ z, heatKernelDeriv t (j :: l) (x - z) * u z
      = ∫ z, ∫ y, heatKernelDeriv (t / 2) [j] (x - y) *
          (heatKernelDeriv (t / 2) l (y - z) * u z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [heatKernelDeriv_cons_sub_eq ht j l x z, ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    _ = ∫ y, ∫ z, heatKernelDeriv (t / 2) [j] (x - y) *
          (heatKernelDeriv (t / 2) l (y - z) * u z) := (integral_integral_swap hprod).symm
    _ = ∫ y, heatKernelDeriv (t / 2) [j] (x - y) * kconv (heatKernelDeriv (t / 2) l) u y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [integral_const_mul, kconv_apply]

private theorem measurable_heatGradSq_of_memLp {q : ℝ} (n : ℕ) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) volume) {s : ℝ} (hs : 0 < s) :
    Measurable (fun y => heatGradSq n s u y) := by
  obtain ⟨H, hHm, hHeq⟩ := exists_measurable_heatGradSq n hu.aestronglyMeasurable
  have h : (fun y => heatGradSq n s u y) = fun y => H (s, y) := funext fun y => hHeq s hs y
  rw [h]
  exact hHm.comp measurable_prodMk_left

/-- **The pointwise bound of the reduction**:
`|∇^{n+1} Φ(t) ∗ u|(x) ≤ d^n ∫ (∑_j |∂_j Φ(t/2, x - y)|) |∇^n Φ(t/2) ∗ u|(y) dy`
(filled gap: the Euclidean lengths are bounded by the sums of the `d^{n+1}` components). -/
private theorem ofReal_sqrt_heatGradSq_succ_le {q : ℝ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (n : ℕ)
    {u : Vec d → ℝ} (hum : Measurable u) (hu : MemLp u (ENNReal.ofReal q) volume) (x : Vec d) :
    ENNReal.ofReal (Real.sqrt (heatGradSq (n + 1) t u x)) ≤
      ENNReal.ofReal ((d : ℝ) ^ n) * ∫⁻ y,
        ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv (t / 2) [j] (x - y)|) *
          ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) := by
  have hFle : ∀ (w : Fin n → Fin d) y,
      ENNReal.ofReal |kconv (heatKernelDeriv (t / 2) (List.ofFn w)) u y| ≤
        ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) := by
    intro w y
    refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ?_)
    unfold heatGradSq
    exact Finset.single_le_sum (f := fun w => kconv (heatKernelDeriv (t / 2) (List.ofFn w)) u y ^ 2)
      (fun w _ => sq_nonneg _) (Finset.mem_univ w)
  have hterm : ∀ (j : Fin d) (w : Fin n → Fin d),
      ENNReal.ofReal
          |kconv (heatKernelDeriv t (List.ofFn (Fin.cons j w : Fin (n + 1) → Fin d))) u x| ≤
        ∫⁻ y, ENNReal.ofReal |heatKernelDeriv (t / 2) [j] (x - y)| *
          ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) := by
    intro j w
    have e : List.ofFn (Fin.cons j w : Fin (n + 1) → Fin d) = j :: List.ofFn w := by
      simp [List.ofFn_succ]
    rw [e, kconv_heatKernelDeriv_cons_eq_kconv hq ht j _ hum hu x, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact mul_le_mul' le_rfl (hFle w y)
  have hsum : heatGradSq (n + 1) t u x = ∑ j : Fin d, ∑ w : Fin n → Fin d,
      kconv (heatKernelDeriv t (List.ofFn (Fin.cons j w : Fin (n + 1) → Fin d))) u x ^ 2 := by
    unfold heatGradSq
    exact sum_fun_succ (fun w => kconv (heatKernelDeriv t (List.ofFn w)) u x ^ 2)
  have hreal : Real.sqrt (heatGradSq (n + 1) t u x) ≤ ∑ j : Fin d, ∑ w : Fin n → Fin d,
      |kconv (heatKernelDeriv t (List.ofFn (Fin.cons j w : Fin (n + 1) → Fin d))) u x| := by
    rw [hsum]
    refine (sqrt_sum_le_sum_sqrt Finset.univ (fun j _ => Finset.sum_nonneg fun w _ =>
      sq_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun j _ => sqrt_sum_sq_le_sum_abs _ _
  have hAm : ∀ j : Fin d,
      Measurable (fun y => ENNReal.ofReal |heatKernelDeriv (t / 2) [j] (x - y)|) :=
    fun j => (continuous_abs.comp ((continuous_heatKernelDeriv _ _).comp
      (continuous_const.sub continuous_id))).measurable.ennreal_ofReal
  have hGm : Measurable (fun y => ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y))) :=
    (measurable_heatGradSq_of_memLp n hu (half_pos ht)).sqrt.ennreal_ofReal
  calc ENNReal.ofReal (Real.sqrt (heatGradSq (n + 1) t u x))
      ≤ ∑ j : Fin d, ∑ w : Fin n → Fin d,
          ENNReal.ofReal
            |kconv (heatKernelDeriv t (List.ofFn (Fin.cons j w : Fin (n + 1) → Fin d))) u x| := by
        refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun w _ => abs_nonneg _]
        exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_sum_of_nonneg fun w _ => abs_nonneg _
    _ ≤ ∑ j : Fin d, ∑ _w : Fin n → Fin d,
          ∫⁻ y, ENNReal.ofReal |heatKernelDeriv (t / 2) [j] (x - y)| *
          ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => hterm j w
    _ = ENNReal.ofReal ((d : ℝ) ^ n) * ∫⁻ y,
          ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv (t / 2) [j] (x - y)|) *
            ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← Finset.mul_sum, ← lintegral_finsetSum (f := fun j y =>
          ENNReal.ofReal |heatKernelDeriv (t / 2) [j] (x - y)| *
            ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y))) Finset.univ
          fun j _ => (hAm j).mul hGm]
        congr 1
        · rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          norm_cast
        · refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _, Finset.sum_mul]

/-- **Young's inequality** `‖K ∗ f‖_{L^q} ≤ ‖K‖_{L¹} ‖f‖_{L^q}` for nonnegative functions. -/
private theorem lintegral_conv_rpow_le_young {q : ℝ} (hq : 1 < q) {K f : Vec d → ℝ≥0∞}
    (hK : Measurable K) (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, K (x - y) * f y) ^ q ≤ (∫⁻ z, K z) ^ q * ∫⁻ y, f y ^ q := by
  have hKx : ∀ x : Vec d, ∫⁻ y, K (x - y) = ∫⁻ z, K z := fun x => lintegral_sub_left_eq_self K x
  have hm : Measurable (Function.uncurry fun (x y : Vec d) => K (x - y) * f y ^ q) :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul ((hf.comp measurable_snd).pow_const _)
  calc ∫⁻ x, (∫⁻ y, K (x - y) * f y) ^ q
      ≤ ∫⁻ x, (∫⁻ y, K (x - y)) ^ (q - 1) * ∫⁻ y, K (x - y) * f y ^ q :=
        lintegral_mono fun x => lintegral_mul_rpow_le hq
          (hK.comp (measurable_const.sub measurable_id)).aemeasurable hf.aemeasurable
    _ = (∫⁻ z, K z) ^ (q - 1) * ∫⁻ x, ∫⁻ y, K (x - y) * f y ^ q := by
        simp_rw [hKx]
        exact lintegral_const_mul _ hm.lintegral_prod_right'
    _ = (∫⁻ z, K z) ^ (q - 1) * ((∫⁻ z, K z) * ∫⁻ y, f y ^ q) := by
        congr 1
        rw [lintegral_lintegral_swap hm.aemeasurable]
        have h : ∀ y, ∫⁻ x, K (x - y) * f y ^ q = (∫⁻ z, K z) * f y ^ q := fun y => by
          rw [lintegral_mul_const _ (show Measurable (fun x => K (x - y)) from
            hK.comp (measurable_id.sub_const y)),
            lintegral_sub_right_eq_self K y]
        simp_rw [h]
        exact lintegral_const_mul _ (hf.pow_const _)
    _ = (∫⁻ z, K z) ^ q * ∫⁻ y, f y ^ q := by
        rw [← mul_assoc]
        congr 1
        conv_rhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

/-- `∑_j ‖∂_j Φ(1, ·)‖_{L¹}`. -/
private def gradL1Const (d : ℕ) : ℝ :=
  ∑ j : Fin d, ∏ i, heatDerivConst (countIndex (fun _ : Fin 1 => j) i).val

private theorem gradL1Const_nonneg : 0 ≤ gradL1Const d :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => heatDerivConst_nonneg _

/-- `∫ ∑_j |∂_j Φ(s, z)| dz = C s^{-1/2}`. -/
private theorem lintegral_sum_abs_heatKernelDeriv_one {s : ℝ} (hs : 0 < s) :
    ∫⁻ z, ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv s [j] z|) =
      ENNReal.ofReal (gradL1Const d * s ^ (-(1 : ℝ) / 2)) := by
  have h0 : (fun z => ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv s [j] z|)) =
      fun z => ∑ j : Fin d, ‖heatKernelDeriv s [j] z‖ₑ := funext fun z => by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    simp_rw [Real.enorm_eq_ofReal_abs]
  rw [h0, lintegral_finsetSum _ fun j _ => (continuous_heatKernelDeriv s [j]).measurable.enorm]
  have h1 : ∀ j : Fin d, ∫⁻ z, ‖heatKernelDeriv s [j] z‖ₑ =
      ENNReal.ofReal ((∏ i, heatDerivConst (countIndex (fun _ : Fin 1 => j) i).val) *
        s ^ (-(1 : ℝ) / 2)) := by
    intro j
    have h := lintegral_enorm_heatKernelDeriv (d := d) hs (fun _ : Fin 1 => j)
    have e : List.ofFn (fun _ : Fin 1 => j) = [j] := by simp
    rw [e, Nat.cast_one] at h
    exact h
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (Finset.prod_nonneg fun _ _ =>
    heatDerivConst_nonneg _) (Real.rpow_nonneg hs.le _), ← Finset.sum_mul]
  rfl

/-- The time integral `∫_0^∞ t^{qe/2} ‖∇^n Φ(t, ·) ∗ u‖^q_{L^q} dt/t`. -/
private def timeIntegral (q e : ℝ) (n : ℕ) (u : Vec d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * e / 2) / t) *
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq n t u x)) ^ q

private theorem step_weight_eq {s : ℝ} (hs : 0 < s) (q e c : ℝ) (hc : 0 ≤ c) :
    (2 * s) ^ (q * e / 2) / (2 * s) * (c * s ^ (-(1 : ℝ) / 2)) ^ q =
      (c * 2 ^ (e / 2)) ^ q * 2⁻¹ * (s ^ (q * (e - 1) / 2) / s) := by
  rw [Real.mul_rpow (x := 2) (by norm_num) hs.le,
    Real.mul_rpow (x := c) hc (Real.rpow_nonneg hs.le _),
    Real.mul_rpow (x := c) hc (by positivity), ← Real.rpow_mul hs.le,
    ← Real.rpow_mul (x := 2) (by norm_num)]
  have h1 : s ^ (q * e / 2) * s ^ (-(1 : ℝ) / 2 * q) = s ^ (q * (e - 1) / 2) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  rw [← h1, show (2 : ℝ) ^ (e / 2 * q) = 2 ^ (q * e / 2) by congr 1; ring]
  field_simp

/-- **One step of the reduction**: `∂_j ∂^l Φ(t) ∗ u = ∂_j Φ(t/2) ∗ (∂^l Φ(t/2) ∗ u)`, Young's
inequality with `‖∂_j Φ(t/2)‖_{L¹} = C t^{-1/2}`, and `t = 2s`. -/
private theorem timeIntegral_succ_le {q : ℝ} (hq : 1 < q) (e : ℝ) (n : ℕ) {u : Vec d → ℝ}
    (hum : Measurable u) (hu : MemLp u (ENNReal.ofReal q) volume) :
    timeIntegral q e (n + 1) u ≤
      ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q *
        timeIntegral q (e - 1) n u := by
  have hq0 : 0 < q := by linarith
  have hc0 : 0 ≤ (d : ℝ) ^ n * gradL1Const d := mul_nonneg (by positivity) gradL1Const_nonneg
  set G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (q * (e - 1) / 2) / s) *
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq n s u x)) ^ q with hG
  have hDt : ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q * 2⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 two_ne_zero)
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * e / 2) / t) *
      ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (n + 1) t u x)) ^ q ≤
        ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q * 2⁻¹ * G (t / 2) := by
    intro t ht
    have ht0 : 0 < t := ht
    have ht2 : 0 < t / 2 := half_pos ht0
    have hK : Measurable (fun z : Vec d =>
        ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv (t / 2) [j] z|)) :=
      (Finset.measurable_sum _ fun j _ =>
        (continuous_abs.comp (continuous_heatKernelDeriv _ _)).measurable).ennreal_ofReal
    have hf : Measurable (fun y => ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y))) :=
      (measurable_heatGradSq_of_memLp n hu ht2).sqrt.ennreal_ofReal
    have hY : ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (n + 1) t u x)) ^ q ≤
        ENNReal.ofReal ((d : ℝ) ^ n) ^ q *
          (ENNReal.ofReal (gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2)) ^ q *
            ∫⁻ y, ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) ^ q) := by
      calc _ ≤ ∫⁻ x, (ENNReal.ofReal ((d : ℝ) ^ n) * ∫⁻ y,
              ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv (t / 2) [j] (x - y)|) *
                ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y))) ^ q :=
            lintegral_mono fun x => ENNReal.rpow_le_rpow
              (ofReal_sqrt_heatGradSq_succ_le hq.le ht0 n hum hu x) hq0.le
        _ = ENNReal.ofReal ((d : ℝ) ^ n) ^ q * ∫⁻ x, (∫⁻ y,
              ENNReal.ofReal (∑ j : Fin d, |heatKernelDeriv (t / 2) [j] (x - y)|) *
                ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y))) ^ q := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
            exact lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
        _ ≤ _ := by
            refine mul_le_mul' le_rfl ?_
            rw [← lintegral_sum_abs_heatKernelDeriv_one ht2]
            exact lintegral_conv_rpow_le_young hq hK hf
    have hB : 0 ≤ (d : ℝ) ^ n := by positivity
    have hCc : 0 ≤ gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2) :=
      mul_nonneg gradL1Const_nonneg (Real.rpow_nonneg ht2.le _)
    have hA0 : 0 ≤ t ^ (q * e / 2) / t := div_nonneg (Real.rpow_nonneg ht0.le _) ht0.le
    have hreal : t ^ (q * e / 2) / t *
        ((d : ℝ) ^ n * (gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2))) ^ q =
        ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q * 2⁻¹ *
          ((t / 2) ^ (q * (e - 1) / 2) / (t / 2)) := by
      rw [show (d : ℝ) ^ n * (gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2)) =
        (d : ℝ) ^ n * gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2) by ring]
      have h := step_weight_eq ht2 q e _ hc0
      rw [show 2 * (t / 2) = t by ring] at h
      exact h
    calc ENNReal.ofReal (t ^ (q * e / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (n + 1) t u x)) ^ q
        ≤ ENNReal.ofReal (t ^ (q * e / 2) / t) * (ENNReal.ofReal ((d : ℝ) ^ n) ^ q *
            (ENNReal.ofReal (gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2)) ^ q *
              ∫⁻ y, ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) ^ q)) :=
          mul_le_mul' le_rfl hY
      _ = ENNReal.ofReal (t ^ (q * e / 2) / t *
            ((d : ℝ) ^ n * (gradL1Const d * (t / 2) ^ (-(1 : ℝ) / 2))) ^ q) *
            ∫⁻ y, ENNReal.ofReal (Real.sqrt (heatGradSq n (t / 2) u y)) ^ q := by
          rw [ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hB hCc) hq0.le,
            ENNReal.ofReal_mul hB, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          ring
      _ = ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q * 2⁻¹ * G (t / 2) := by
          rw [hreal, hG, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
            ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
          ring
  unfold timeIntegral
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * e / 2) / t) *
        ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (n + 1) t u x)) ^ q
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q * 2⁻¹ * G (t / 2) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q * 2⁻¹ *
          (2 * ∫⁻ s in Ioi (0 : ℝ), G s) := by
        rw [lintegral_const_mul' _ _ hDt, lintegral_Ioi_comp_half G]
    _ = ENNReal.ofReal ((d : ℝ) ^ n * gradL1Const d * 2 ^ (e / 2)) ^ q *
          ∫⁻ s in Ioi (0 : ℝ), G s := by
        rw [mul_assoc, ← mul_assoc 2⁻¹, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

/-- **The reduction R1**, iterated from `p + b` down to `b`: `C(p, b, e, d)` does not depend on
`q`. -/
private theorem timeIntegral_le (b p : ℕ) : ∀ e : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 < q →
    ∀ u : Vec d → ℝ, Measurable u → MemLp u (ENNReal.ofReal q) volume →
      timeIntegral q e (p + b) u ≤ ENNReal.ofReal C ^ q * timeIntegral q (e - p) b u := by
  induction p with
  | zero =>
    intro e
    refine ⟨1, zero_le_one, fun q hq u _ _ => ?_⟩
    simp only [Nat.cast_zero, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, zero_add,
      le_refl]
  | succ p ih =>
    intro e
    obtain ⟨C, hC, h⟩ := ih (e - 1)
    have hD : 0 ≤ (d : ℝ) ^ (p + b) * gradL1Const d * 2 ^ (e / 2) :=
      mul_nonneg (mul_nonneg (by positivity) gradL1Const_nonneg) (by positivity)
    refine ⟨(d : ℝ) ^ (p + b) * gradL1Const d * 2 ^ (e / 2) * C, mul_nonneg hD hC,
      fun q hq u hum hu => ?_⟩
    have hq0 : 0 < q := by linarith
    have he : e - 1 - p = e - ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [show p + 1 + b = p + b + 1 by omega]
    calc timeIntegral q e (p + b + 1) u
        ≤ ENNReal.ofReal ((d : ℝ) ^ (p + b) * gradL1Const d * 2 ^ (e / 2)) ^ q *
            timeIntegral q (e - 1) (p + b) u := timeIntegral_succ_le hq e (p + b) hum hu
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p + b) * gradL1Const d * 2 ^ (e / 2)) ^ q *
            (ENNReal.ofReal C ^ q * timeIntegral q (e - 1 - p) b u) :=
          mul_le_mul' le_rfl (h q hq u hum hu)
      _ = _ := by
          rw [he, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_mul hD]

/-- **(D.7) for every order `k ≥ 1`**, with `C(k, α, d)` independent of `q`: the reduction to
`k = 1` and (D.7). -/
private theorem lintegral_heatGradSq_le_fractional_uniform {k : ℕ} (hk : 0 < k) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 < q → ∀ v : Vec d → ℝ, MemLp v (ENNReal.ofReal q) volume →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (k - β) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t v x)) ^ q ≤
        ENNReal.ofReal C ^ q * ENNReal.ofReal ((1 - β) * β)⁻¹ * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|v x - v y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  obtain ⟨C1, hC1, h1⟩ := timeIntegral_le (d := d) 1 p (((p + 1 : ℕ) : ℝ) - β)
  obtain ⟨C2, hC2, h2'⟩ := lintegral_heatGradSq_one_le_fractional (d := d)
  have h2 := h2' β hβ hβ1
  refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun q hq v hv => ?_⟩
  have hq0 : 0 < q := by linarith
  set v' := hv.aestronglyMeasurable.mk v with hv'
  have hv'm : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hvv' : v =ᵐ[volume] v' := hv.aestronglyMeasurable.ae_eq_mk
  have hv'L : MemLp v' (ENNReal.ofReal q) volume := hv.ae_eq hvv'
  have hgrad : ∀ n t x, heatGradSq n t v x = heatGradSq n t v' x := fun n t x => by
    unfold heatGradSq
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [kconv_apply, kconv_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hvv'] with y hy
    rw [hy]
  have hsem : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v x - v y| ^ q /
        euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v' x - v' y| ^ q /
        euclideanNorm (x - y) ^ ((d : ℝ) + β * q)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hvv'] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hvv'] with y hy
    rw [hx, hy]
  simp_rw [hgrad]
  rw [hsem]
  have h := h1 q hq v' hv'm hv'L
  rw [show ((p + 1 : ℕ) : ℝ) - β - p = 1 - β by push_cast; ring] at h
  unfold timeIntegral at h
  calc _ ≤ _ := h
    _ ≤ ENNReal.ofReal C1 ^ q * (ENNReal.ofReal C2 ^ q * ENNReal.ofReal ((1 - β) * β)⁻¹ *
          ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|v' x - v' y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + β * q))) :=
        mul_le_mul' le_rfl (h2 q hq v' hv'L)
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.ofReal_mul hC1]

/-- **Proposition D.2, (D.4), for `α ∈ (0, 1)`**, with `C(k, α, d)` chosen before `q`. -/
private theorem fractional_lt_one_uniform {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 < q → ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal q) volume →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (k - α) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t u x)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * fractionalSeminorm α q u := by
  obtain ⟨C, hC, h⟩ := lintegral_heatGradSq_le_fractional_uniform (d := d) hk hα hα1
  have h1α : 0 < 1 - α := by linarith
  set E : ℝ := ((1 - α) * α)⁻¹ with hEdef
  have hE1 : 1 ≤ E := by
    rw [hEdef]
    exact one_le_inv₀ (by positivity) |>.2 (by nlinarith)
  refine ⟨C * E * (1 - α)⁻¹, by positivity, fun q hq u hu => ?_⟩
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ 1 / q := by positivity
  have hEq : ENNReal.ofReal E ^ (1 / q) ≤ ENNReal.ofReal E := by
    calc ENNReal.ofReal E ^ (1 / q) ≤ ENNReal.ofReal E ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hE1)
            (by rw [div_le_one hq0]; linarith)
      _ = _ := ENNReal.rpow_one _
  have ha1 : ENNReal.ofReal (1 - α) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have h2 : ENNReal.ofReal (1 - α) ≤ ENNReal.ofReal (1 - α) ^ (1 / q) := by
    calc ENNReal.ofReal (1 - α) = ENNReal.ofReal (1 - α) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge ha1 (by rw [div_le_one hq0]; linarith)
  have h3 : 1 ≤ ENNReal.ofReal (1 - α)⁻¹ * ENNReal.ofReal (1 - α) ^ (1 / q) := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - α)⁻¹ * ENNReal.ofReal (1 - α) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 h1α.le), inv_mul_cancel₀ h1α.ne',
            ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul' le_rfl h2
  calc _ ≤ (ENNReal.ofReal C ^ q * ENNReal.ofReal E * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|u x - u y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + α * q))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (h q hq u hu) hq1
    _ = ENNReal.ofReal C * ENNReal.ofReal E ^ (1 / q) * (∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (|u x - u y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + α * q))) ^
            (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq1, ENNReal.mul_rpow_of_nonneg _ _ hq1,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal E *
          (ENNReal.ofReal (1 - α)⁻¹ * fractionalSeminorm α q u) := by
        refine mul_le_mul' (mul_le_mul' le_rfl hEq) ?_
        rw [fractionalSeminorm, ENNReal.mul_rpow_of_nonneg _ _ hq1, ← mul_assoc]
        calc _ = 1 * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (|u x - u y| ^ q /
              euclideanNorm (x - y) ^ ((d : ℝ) + α * q))) ^ (1 / q) := (one_mul _).symm
          _ ≤ _ := mul_le_mul' h3 le_rfl
    _ = ENNReal.ofReal (C * E * (1 - α)⁻¹) * fractionalSeminorm α q u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]

/-- **Proposition D.2, (D.4), for `α ∈ (0, 1)`**: for `k ∈ ℕ ∩ (α, ∞)` and `q ∈ (1, ∞)` there is
`C(k, α, q, d)` such that, for every `u ∈ L^q(ℝ^d)`,
`(∫_0^∞ (t^{(k-α)/2} ‖∇^k Φ(t, ·) ∗ u‖_{L^q(ℝ^d)})^q dt/t)^{1/q} ≤ C [u]_{W^{α,q}(ℝ^d)}`;
the constant is the one of `fractional_lt_one_uniform`, which does not depend on `q`.
Departure from the printed proof (erratum D.2-frac): (D.7) is proved with the annulus weights
`2^{k(d+1)} e^{-4^{k-2}}`, the weight `s^d e^{-s²/64}` and the Jensen weights
`2^{k(d+1+α)} e^{-4^{k-2}}` in place of the printed ones. -/
theorem propositionD2_fractional_lt_one {α q : ℝ} (hα : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : 0 < k) (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal q) volume →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (k - α) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t u x)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * fractionalSeminorm α q u := by
  obtain ⟨C, hC, h⟩ := fractional_lt_one_uniform (d := d) hα hα1 hk
  exact ⟨C, hC, fun u hu => h q hq u hu⟩

/-! ## Derivatives moved onto `u ∈ W^{m,q}(ℝ^d)` -/

/-- `u ∈ W^{m,q}(ℝ^d)` with its weak derivatives `g l = ∂_{l₁} ⋯ ∂_{l_j} u` along the lists of
coordinates of length `j ≤ m`, all in `L^q(ℝ^d)`. -/
structure IsSobolevFamilyLp (q : ℝ) (m : ℕ) (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ) :
    Prop where
  nil : g [] = u
  memLp : ∀ l : List (Fin d), l.length ≤ m → MemLp (g l) (ENNReal.ofReal q) volume
  weak : ∀ (l : List (Fin d)) (i : Fin d), l.length < m →
    HasWeakPartialDerivative univ i (g l) (g (i :: l))

/-- **One derivative moved onto the weak derivative**, for `f, g ∈ L^q`. -/
theorem kconv_heatKernelDeriv_cons_eq_of_memLp {t : ℝ} (ht : 0 < t) {i : Fin d}
    {f g : Vec d → ℝ} {q : ℝ} (hq : 1 ≤ q) (hw : HasWeakPartialDerivative univ i f g)
    (hf : MemLp f (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (l : List (Fin d)) (x : Vec d) :
    kconv (heatKernelDeriv t (i :: l)) f x = kconv (heatKernelDeriv t l) g x := by
  set K := heatKernelDeriv t l with hK
  have hKs : ContDiff ℝ ∞ K := contDiff_heatKernelDeriv t l
  have hφ : ContDiff ℝ ∞ (fun y => K (x - y)) := hKs.comp (contDiff_const.sub contDiff_id)
  have hdφ : ∀ y, coordinateDerivative i (fun y => K (x - y)) y =
      -heatKernelDeriv t (i :: l) (x - y) := by
    intro y
    have h1 : HasFDerivAt (fun y : Vec d => x - y) (-ContinuousLinearMap.id ℝ (Vec d)) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 : HasFDerivAt (fun y => K (x - y))
        ((fderiv ℝ K (x - y)).comp (-ContinuousLinearMap.id ℝ (Vec d))) y :=
      ((hKs.differentiable (by simp) (x - y)).hasFDerivAt).comp y h1
    unfold coordinateDerivative
    rw [h2.fderiv, show heatKernelDeriv t (i :: l) = coordinateDerivative i K from rfl]
    simp [coordinateDerivative]
  have hint : ∀ (l' : List (Fin d)) {h : Vec d → ℝ}, MemLp h (ENNReal.ofReal q) volume →
      Integrable (fun y => heatKernelDeriv t l' (x - y) * h y) := by
    intro l' h hh
    obtain ⟨CK, -, hCK⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht l'
    exact integrable_mul_of_bound_of_memLp (K := fun y => heatKernelDeriv t l' (x - y)) hq
      ((integrable_heatKernelDeriv ht _).comp_sub_left x)
      ((continuous_heatKernelDeriv t _).comp (continuous_const.sub continuous_id))
      (fun z => hCK (x - z)) hh
  have hfdφ : Integrable (fun y => f y * coordinateDerivative i (fun y => K (x - y)) y) := by
    simp_rw [hdφ]
    exact ((hint (i :: l) hf).neg).congr (Eventually.of_forall fun y => by simp [mul_comm])
  have hfφ : Integrable (fun y => f y * K (x - y)) :=
    (hint l hf).congr (Eventually.of_forall fun y => mul_comm _ _)
  have hgφ : Integrable (fun y => g y * K (x - y)) :=
    (hint l hg).congr (Eventually.of_forall fun y => mul_comm _ _)
  have h := integral_mul_coordinateDerivative_of_hasWeakPartialDerivative_of_integrable hw
    hf.aestronglyMeasurable hg.aestronglyMeasurable hφ hfdφ hfφ hgφ
  simp_rw [hdφ, mul_neg, integral_neg, neg_inj] at h
  rw [kconv_apply, kconv_apply]
  calc ∫ y, heatKernelDeriv t (i :: l) (x - y) * f y
      = ∫ y, f y * heatKernelDeriv t (i :: l) (x - y) :=
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    _ = ∫ y, g y * K (x - y) := h
    _ = ∫ y, K (x - y) * g y := integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **All the derivatives moved onto the weak derivatives**, for `u ∈ W^{m,q}(ℝ^d)`. -/
theorem kconv_heatKernelDeriv_append_eq_of_memLp {q : ℝ} (hq : 1 ≤ q) {m : ℕ} {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hS : IsSobolevFamilyLp q m u g) {t : ℝ} (ht : 0 < t)
    (p : List (Fin d)) (x : Vec d) :
    ∀ l n : List (Fin d), l.length + n.length ≤ m →
      kconv (heatKernelDeriv t (l ++ p)) (g n) x =
        kconv (heatKernelDeriv t p) (g (l.reverse ++ n)) x := by
  intro l
  induction l with
  | nil => intro n _; simp
  | cons i l ih =>
    intro n hln
    simp only [List.length_cons] at hln
    have hlen : n.length < m := by omega
    rw [List.cons_append, kconv_heatKernelDeriv_cons_eq_of_memLp ht hq (hS.weak n i hlen)
      (hS.memLp n hlen.le) (hS.memLp (i :: n) (by simp only [List.length_cons]; omega)) (l ++ p) x,
      ih (i :: n) (by simp only [List.length_cons]; omega)]
    simp [List.reverse_cons, List.append_assoc]

/-- The seminorm `[u]_{W^{m+β,q}(ℝ^d)} = ∑_{|w| = m} [∂_w u]_{W^{β,q}(ℝ^d)}` of (B.3), the sum over
the lists `w` of `m` coordinates. -/
def fractionalSobolevSeminorm (m : ℕ) (β q : ℝ) (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ∑ w : Fin m → Fin d, fractionalSeminorm β q (g (List.ofFn w))

/-- **Splitting the derivatives**: `|∇^{m+n} Φ(t, ·) ∗ u|² = ∑_{|w| = m} |∇^n Φ(t, ·) ∗ ∂_w u|²`
for `u ∈ W^{m,q}(ℝ^d)`. -/
theorem heatGradSq_add_eq_of_memLp {q : ℝ} (hq : 1 ≤ q) {m : ℕ} {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hS : IsSobolevFamilyLp q m u g) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (x : Vec d) :
    heatGradSq (m + n) t u x = ∑ w : Fin m → Fin d, heatGradSq n t (g (List.ofFn w)) x := by
  unfold heatGradSq
  rw [← (Fin.appendEquiv (α := Fin d) m n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  have hperm : heatKernelDeriv t (List.ofFn (Fin.append v w)) =
      heatKernelDeriv t ((List.ofFn v).reverse ++ List.ofFn w) := by
    rw [List.ofFn_fin_append]
    exact foldr_coordinateDerivative_perm (contDiff_euclideanHeatKernel t)
      ((List.reverse_perm _).symm.append_right _)
  have h := kconv_heatKernelDeriv_append_eq_of_memLp hq hS ht (List.ofFn w) x
    (List.ofFn v).reverse [] (by simp)
  rw [hS.nil, List.reverse_reverse, List.append_nil] at h
  change kconv (heatKernelDeriv t (List.ofFn (Fin.append v w))) u x ^ 2 = _
  rw [hperm, h]

/-- **The reduction R2** (`n = 1`): `|∇^{m+1} Φ(t, ·) ∗ u|² = ∑_{|w| = m} |∇Φ(t, ·) ∗ ∂_w u|²` for
`u ∈ W^{m,q}(ℝ^d)` (`heatGradSq_add_eq_of_memLp`), and (D.7) for each `∂_w u`
(`fractional_lt_one_uniform`); `C(m, β, d)` does not depend on `q`. -/
private theorem timeIntegral_add_one_le (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 < q → ∀ (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u g →
      timeIntegral q (((m + 1 : ℕ) : ℝ) - (m + β)) (m + 1) u ≤
        (ENNReal.ofReal C * fractionalSobolevSeminorm m β q g) ^ q := by
  obtain ⟨C₀, hC₀, h0⟩ := fractional_lt_one_uniform (d := d) hβ hβ1 (k := 1) one_pos
  refine ⟨(Fintype.card (Fin m → Fin d) : ℝ) * C₀, by positivity, fun q hq u g hS => ?_⟩
  have hq0 : 0 < q := by linarith
  set N : ℝ≥0∞ := ((Fintype.card (Fin m → Fin d) : ℕ) : ℝ≥0∞) with hN
  have hNtop : N ^ (q - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hexp : ∀ t : ℝ, t ^ (q * (((m + 1 : ℕ) : ℝ) - (m + β)) / 2) =
      t ^ (q * (((1 : ℕ) : ℝ) - β) / 2) :=
    fun t => by
      congr 1
      push_cast
      ring
  have hH : ∀ w : Fin m → Fin d, ∃ H : ℝ × Vec d → ℝ, Measurable H ∧
      ∀ t, 0 < t → ∀ x, heatGradSq 1 t (g (List.ofFn w)) x = H (t, x) := fun w =>
    exists_measurable_heatGradSq 1 (hS.memLp _ (by simp)).aestronglyMeasurable
  choose H hHm hHeq using hH
  set G : (Fin m → Fin d) → ℝ → Vec d → ℝ≥0∞ := fun w t x =>
    ENNReal.ofReal (Real.sqrt (heatGradSq 1 t (g (List.ofFn w)) x)) ^ q with hG
  set T : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q * (((1 : ℕ) : ℝ) - β) / 2) / t) with hT
  have hpt : ∀ t, 0 < t → ∀ x,
      ENNReal.ofReal (Real.sqrt (heatGradSq (m + 1) t u x)) ^ q ≤ N ^ (q - 1) * ∑ w, G w t x := by
    intro t ht x
    rw [heatGradSq_add_eq_of_memLp hq.le hS ht 1 x]
    have hs := sqrt_sum_le_sum_sqrt Finset.univ
      (h := fun w : Fin m → Fin d => heatGradSq 1 t (g (List.ofFn w)) x)
      (fun w _ => heatGradSq_nonneg _ _ _ _)
    calc ENNReal.ofReal (Real.sqrt (∑ w, heatGradSq 1 t (g (List.ofFn w)) x)) ^ q
        ≤ (∑ w, ENNReal.ofReal (Real.sqrt (heatGradSq 1 t (g (List.ofFn w)) x))) ^ q := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => Real.sqrt_nonneg _]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs) hq0.le
      _ ≤ N ^ (q - 1) * ∑ w, G w t x := by
          have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
            (f := fun w : Fin m → Fin d =>
              ENNReal.ofReal (Real.sqrt (heatGradSq 1 t (g (List.ofFn w)) x))) hq.le
          rw [Finset.card_univ] at h
          exact h
  have hGm : ∀ w, Measurable (fun p : ℝ × Vec d => ENNReal.ofReal (Real.sqrt (H w p)) ^ q) :=
    fun w => ((hHm w).sqrt.ennreal_ofReal).pow_const _
  have hGx : ∀ w t, 0 < t → AEMeasurable (G w t) volume := by
    intro w t ht
    refine ((hGm w).comp (measurable_prodMk_left (x := t))).aemeasurable.congr
      (Eventually.of_forall fun x => ?_)
    simp only [hG, Function.comp_apply, hHeq w t ht x]
  have hIt : ∀ w, AEMeasurable (fun t => T t * ∫⁻ x, G w t x) (volume.restrict (Ioi 0)) := by
    intro w
    have hm : Measurable (fun t => T t * ∫⁻ x, ENNReal.ofReal (Real.sqrt (H w (t, x))) ^ q) :=
      (((measurable_id.pow_const _).div measurable_id).ennreal_ofReal).mul
        (hGm w).lintegral_prod_right'
    refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t (ht : 0 < t) => ?_))
    simp only [hG]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [hHeq w t ht x]
  have hterm : ∀ w, ∫⁻ t in Ioi (0 : ℝ), T t * ∫⁻ x, G w t x ≤
      (ENNReal.ofReal C₀ * fractionalSeminorm β q (g (List.ofFn w))) ^ q := by
    intro w
    have h := ENNReal.rpow_le_rpow (h0 q hq (g (List.ofFn w)) (hS.memLp _ (by simp))) hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h
  set S := fractionalSobolevSeminorm m β q g with hSdef
  have hle : ∀ w, ENNReal.ofReal C₀ * fractionalSeminorm β q (g (List.ofFn w)) ≤
      ENNReal.ofReal C₀ * S := fun w =>
    mul_le_mul' le_rfl (Finset.single_le_sum
      (f := fun w => fractionalSeminorm β q (g (List.ofFn w))) (fun w _ => zero_le)
      (Finset.mem_univ w))
  have hmain : timeIntegral q (((m + 1 : ℕ) : ℝ) - (m + β)) (m + 1) u ≤
      N ^ (q - 1) * (N * (ENNReal.ofReal C₀ * S) ^ q) := by
    unfold timeIntegral
    calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), N ^ (q - 1) * ∑ w, T t * ∫⁻ x, G w t x := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          rw [hexp t]
          calc ENNReal.ofReal (t ^ (q * (((1 : ℕ) : ℝ) - β) / 2) / t) *
                ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq (m + 1) t u x)) ^ q
              ≤ T t * ∫⁻ x, N ^ (q - 1) * ∑ w, G w t x :=
                mul_le_mul' le_rfl (lintegral_mono fun x => hpt t ht0 x)
            _ = N ^ (q - 1) * ∑ w, T t * ∫⁻ x, G w t x := by
                rw [lintegral_const_mul' _ _ hNtop,
                  lintegral_finsetSum' _ fun w _ => hGx w t ht0, ← mul_assoc,
                  mul_comm (T t), mul_assoc, Finset.mul_sum]
      _ = N ^ (q - 1) * ∑ w, ∫⁻ t in Ioi (0 : ℝ), T t * ∫⁻ x, G w t x := by
          rw [lintegral_const_mul' _ _ hNtop, lintegral_finsetSum' _ fun w _ => hIt w]
      _ ≤ N ^ (q - 1) * ∑ _w : Fin m → Fin d, (ENNReal.ofReal C₀ * S) ^ q := by
          gcongr with w
          exact (hterm w).trans (ENNReal.rpow_le_rpow (hle w) hq0.le)
      _ = N ^ (q - 1) * (N * (ENNReal.ofReal C₀ * S) ^ q) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfin : N ^ (q - 1) * (N * (ENNReal.ofReal C₀ * S) ^ q) =
      (N * (ENNReal.ofReal C₀ * S)) ^ q := by
    have hNq : N ^ (q - 1) * N = N ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    rw [← mul_assoc, hNq, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  calc _ ≤ (N * (ENNReal.ofReal C₀ * S)) ^ q := hmain.trans_eq hfin
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Proposition D.2, (D.4)**: for `α = m + β` with `m ∈ ℕ` and `β ∈ (0, 1)` and `k ∈ ℕ ∩ (α, ∞)`,
there is `C(k, α, d)` such that, for every `q ∈ (1, ∞)` and every `u ∈ W^{α,q}(ℝ^d)` (here
`u ∈ W^{m,q}(ℝ^d)` with its weak derivatives `g`; the right-hand side is infinite otherwise),
`(∫_0^∞ (t^{(k-α)/2} ‖∇^k Φ(t, ·) ∗ u‖_{L^q(ℝ^d)})^q dt/t)^{1/q} ≤ C [u]_{W^{α,q}(ℝ^d)}`.
The proof is the book's: the reduction R1 from `k` to `m + 1` (`timeIntegral_le`), the reduction
R2 to `∇^m u` (`timeIntegral_add_one_le`), and (D.7) (`lintegral_heatGradSq_one_le_fractional`).
Departure from the printed proof (erratum D.2-frac): (D.7) is proved with the annulus weights
`2^{k(d+1)} e^{-4^{k-2}}`, the weight `s^d e^{-s²/64}` and the Jensen weights
`2^{k(d+1+α)} e^{-4^{k-2}}` in place of the printed ones, so that `C` depends only on `k, α, d`. -/
theorem propositionD2_fractional (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {k : ℕ}
    (hk : m < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 < q → ∀ (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u g →
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q * (k - (m + β)) / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.sqrt (heatGradSq k t u x)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * fractionalSobolevSeminorm m β q g := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + (m + 1) := ⟨k - (m + 1), by omega⟩
  obtain ⟨C₁, hC₁, hR1⟩ := timeIntegral_le (d := d) (m + 1) p
    (((p + (m + 1) : ℕ) : ℝ) - (m + β))
  obtain ⟨C₂, hC₂, hR2⟩ := timeIntegral_add_one_le (d := d) m hβ hβ1
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun q hq u g hS => ?_⟩
  have hq0 : 0 < q := by linarith
  have hu : MemLp u (ENNReal.ofReal q) volume := by
    have h := hS.memLp [] (by simp)
    rwa [hS.nil] at h
  set u' := hu.aestronglyMeasurable.mk u with hu'
  have hu'm : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huu' : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'L : MemLp u' (ENNReal.ofReal q) volume := hu.ae_eq huu'
  have hT : ∀ e n, timeIntegral q e n u = timeIntegral q e n u' := fun e n => by
    have hgrad : ∀ t x, heatGradSq n t u x = heatGradSq n t u' x := fun t x => by
      unfold heatGradSq
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [kconv_apply, kconv_apply]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [huu'] with y hy
      rw [hy]
    unfold timeIntegral
    simp_rw [hgrad]
  have h1 := hR1 q hq u' hu'm hu'L
  rw [← hT, ← hT, show ((p + (m + 1) : ℕ) : ℝ) - (m + β) - p = ((m + 1 : ℕ) : ℝ) - (m + β) by
    push_cast; ring] at h1
  have h2 := h1.trans (mul_le_mul' le_rfl (hR2 q hq u g hS))
  calc _ ≤ (ENNReal.ofReal C₁ ^ q *
        (ENNReal.ofReal C₂ * fractionalSobolevSeminorm m β q g) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow h2 (by positivity)
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
          ENNReal.rpow_one, ← mul_assoc, ← ENNReal.ofReal_mul hC₁]

end QSH
