import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Bounds

/-!
# Proposition 4.27: the Green function and (4.158)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 3 (p. 184), `d = 2`, under the erratum E-4.156:
the printed `G(x) = -(2π)⁻¹ log |x| = ∫_0^∞ Φ(t, x) dt` (4.156) is not a
convergent integral in `d = 2`; it is used for the derivatives of order `m ≥ 1` only.

* `p427LogGreen`: `G(x) = -(4π)⁻¹ log |x|² = -(2π)⁻¹ log |x|`, and `G^ā = D⁻¹ G(Q⁻¹ ·)`
  (`p427Green_eq`).
* (filled gap) `∇^m G(x) = ∫_0^∞ ∇^m Φ(t, x) dt` for `m ≥ 1`, `x ≠ 0`
  (`p427_iteratedFDeriv_logGreen`).
* (4.158): `|∇^m G(x) − ∇^m H(x)| ≤ C r^{-m} exp(-|x|²/(16 r²)) + C R^{-m}` for `|x| ≥ r`
  (`estimate_4_158`), and its form in the metric of `ā` (`estimate_4_158_adapted`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Green function -/

/-- Departure from the printed proof (erratum E-4.156): (4.156) diverges in d = 2; used for
derivatives m ≥ 1 only. The printed `G(x) = -(2π)⁻¹ log |x|`, written `-(4π)⁻¹ log |x|²`. -/
def p427LogGreen (x : Vec d) : ℝ := -(4 * Real.pi)⁻¹ * Real.log (euclideanSq x)

/-- Departure from the printed proof (erratum E-4.27-S6): `G^ā = D⁻¹ G(Q⁻¹ ·)`. -/
theorem p427Green_eq (Q : Mat d) (x : Vec d) :
    p427Green Q x = |Q.det|⁻¹ * p427LogGreen (Q⁻¹ *ᵥ x) := by
  unfold p427Green p427LogGreen p427Quad
  ring

theorem p427_euclideanSq_pos {x : Vec d} (hx : x ≠ 0) : 0 < euclideanSq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  unfold euclideanSq dot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- The heat kernel in `d = 2`: `Φ(t, y) = (4π)⁻¹ t⁻¹ exp(-|y|²/(4t))`. -/
theorem p427_heat_two (t : ℝ) (y : Vec 2) :
    euclideanHeatKernel t y = (4 * Real.pi)⁻¹ * t⁻¹ * Real.exp (-euclideanSq y / (4 * t)) := by
  unfold euclideanHeatKernel
  rw [show (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, mul_inv]

/-! ## Two integrals over `(0, ∞)` -/

/-- `t ↦ t^{-p} exp(-c/t)` is integrable on `(0, ∞)` for `p > 1`, `c > 0` (the
substitution `u = c/t` turns it into the Euler integral of `Γ(p - 1)`). -/
theorem p427_integrableOn_rpow_mul_exp_neg_div {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (-p) * Real.exp (-c / t)) (Ioi 0) := by
  have hG := Real.GammaIntegral_convergent (s := p - 1) (by linarith)
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(c * u)) * (c * u) ^ (p - 1 - 1)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (p - 1 - 1)) 0 hc).mpr
    rw [mul_zero] at h
    exact h hG
  have h2 := (integrableOn_Ioi_comp_rpow_iff
    (fun u : ℝ => Real.exp (-(c * u)) * (c * u) ^ (p - 1 - 1)) (p := -1) (by norm_num)).mpr h1
  refine IntegrableOn.congr_fun (h2.integrable.const_mul (c ^ (-(p - 1 - 1))))
    (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  have e2 : (c * t⁻¹) ^ (p - 1 - 1) = c ^ (p - 1 - 1) * t ^ (-(p - 1 - 1)) := by
    rw [Real.mul_rpow hc.le (inv_nonneg.mpr ht'.le), Real.inv_rpow ht'.le, Real.rpow_neg ht'.le]
  have e3 : t ^ (-(2 : ℝ)) * t ^ (-(p - 1 - 1)) = t ^ (-p) := by
    rw [← Real.rpow_add ht']
    congr 1
    ring
  have e4 : c ^ (-(p - 1 - 1)) * c ^ (p - 1 - 1) = 1 := by
    rw [Real.rpow_neg hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne']
  rw [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one,
    show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, e2, show -(c * t⁻¹) = -c / t by ring]
  calc _ = (c ^ (-(p - 1 - 1)) * c ^ (p - 1 - 1)) * (t ^ (-(2 : ℝ)) * t ^ (-(p - 1 - 1))) *
        Real.exp (-c / t) := by ring
    _ = _ := by rw [e4, e3, one_mul]

/-- `∫_0^∞ t⁻² exp(-a/t) dt = a⁻¹` for `a > 0` (substitution `u = 1/t`). -/
theorem p427_integral_inv_sq_mul_exp {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-a / t) = a⁻¹ := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ => Real.exp ((-a) * u)) (p := -1) (by norm_num)
  rw [integral_exp_mul_Ioi (by linarith) 0] at h
  have e : ∫ t in Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-a / t) =
      ∫ x in Ioi (0 : ℝ),
        (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • Real.exp ((-a) * x ^ (-1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    rw [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one,
      show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht'.le, Real.rpow_natCast,
      inv_pow, div_eq_mul_inv]
  rw [e, h, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- The substitution `t = b u`:
`∫_0^∞ t^{-p} exp(-(b/16)/t) dt = b · b^{-p} ∫_0^∞ u^{-p} exp(-(1/16)/u) du`. -/
theorem p427_integral_rpow_mul_exp_scale {p b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t ^ (-p) * Real.exp (-(b / 16) / t) =
      b * b ^ (-p) * ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-(1 / 16) / u) := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ (-p) * Real.exp (-(b / 16) / t)) 0 hb
  rw [mul_zero, smul_eq_mul] at h
  have e : ∫ u in Ioi (0 : ℝ), (b * u) ^ (-p) * Real.exp (-(b / 16) / (b * u)) =
      b ^ (-p) * ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-(1 / 16) / u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    have hbu : -(b / 16) / (b * u) = -(1 / 16) / u := by
      rw [show -(b / 16) = b * (-(1 / 16)) by ring, mul_div_mul_left _ _ hb.ne']
    rw [Real.mul_rpow hb.le hu'.le, hbu]
    ring
  rw [e] at h
  rw [mul_assoc, h, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

/-! ## Domination of `∇^k Φ(t, y)` on `t ∈ (0, ∞)` (`d = 2`, `k ≥ 1`) -/

theorem p427_continuousOn_Ioi_iteratedFDeriv_heat (k : ℕ) (y : Vec d) :
    ContinuousOn (fun t => iteratedFDeriv ℝ k (euclideanHeatKernel t) y) (Ioi 0) :=
  fun t ht => by
    have h1 := (p427_contDiffAt_iteratedFDeriv_heat k (Set.mem_Ioi.mp ht) y).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => ((s, y) : ℝ × Vec d)) t :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (f := fun s : ℝ => ((s, y) : ℝ × Vec d)) h1 h2).continuousWithinAt

/-- For `k ≥ 1` and `|y|² ≥ c > 0`, `‖∇^k Φ(t, y)‖ ≤ C t^{-(2+k)/2} exp(-c/(8t))`, and
the bound is integrable on `(0, ∞)`. -/
theorem p427_heat_dominated (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 < c →
    IntegrableOn (fun t : ℝ => C * t ^ (-(((2 : ℕ) : ℝ) + k) / 2) * Real.exp (-c / (8 * t)))
      (Ioi 0) ∧
    ∀ t : ℝ, 0 < t → ∀ y : Vec 2, c ≤ euclideanSq y →
      ‖iteratedFDeriv ℝ k (euclideanHeatKernel t) y‖ ≤
        C * t ^ (-(((2 : ℕ) : ℝ) + k) / 2) * Real.exp (-c / (8 * t)) := by
  obtain ⟨C, hC, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := 2) k
  refine ⟨C, hC, fun c hc => ⟨?_, fun t ht y hy => (hb t ht y).trans ?_⟩⟩
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : 1 < (((2 : ℕ) : ℝ) + k) / 2 := by
      push_cast
      linarith
    have hI := p427_integrableOn_rpow_mul_exp_neg_div hp (div_pos hc (by norm_num : (0 : ℝ) < 8))
    refine IntegrableOn.congr_fun (hI.integrable.const_mul C) (fun t _ => ?_) measurableSet_Ioi
    have e1 : t ^ (-(((2 : ℕ) : ℝ) + k) / 2) = t ^ (-((((2 : ℕ) : ℝ) + k) / 2)) := by
      rw [neg_div]
    have e2 : -c / (8 * t) = -(c / 8) / t := by ring
    show C * (t ^ (-((((2 : ℕ) : ℝ) + k) / 2)) * Real.exp (-(c / 8) / t)) =
      C * t ^ (-(((2 : ℕ) : ℝ) + k) / 2) * Real.exp (-c / (8 * t))
    rw [e1, e2]
    ring
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hC (Real.rpow_nonneg ht.le _))
    exact div_le_div_of_nonneg_right (neg_le_neg hy) (by linarith)

theorem p427_integrableOn_Ioi_iteratedFDeriv_heat (k : ℕ) (hk : 1 ≤ k) {y : Vec 2}
    (hy : y ≠ 0) :
    IntegrableOn (fun t => iteratedFDeriv ℝ k (euclideanHeatKernel t) y) (Ioi 0) := by
  obtain ⟨C, -, hC⟩ := p427_heat_dominated k hk
  obtain ⟨hI, hb⟩ := hC (euclideanSq y) (p427_euclideanSq_pos hy)
  exact Integrable.mono' hI.integrable
    ((p427_continuousOn_Ioi_iteratedFDeriv_heat k y).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      hb t (Set.mem_Ioi.mp ht) y le_rfl)

/-! ## Differentiation under the integral over `(0, ∞)` -/

/-- Differentiation under the integral sign with an integrable bound, for integrands with
values in `n`-linear maps (derivative through `continuousMultilinearCurryLeftEquiv`). -/
theorem p427_hasFDerivAt_integral_curry_of_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ}
    (f : E → α → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (g : E → α → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F) (x : E) {s : Set E}
    (hs : s ∈ 𝓝 x) {b : α → ℝ} (hb : Integrable b μ)
    (hf : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) μ) (hfi : Integrable (f x) μ)
    (hg : AEStronglyMeasurable (g x) μ) (hgb : ∀ᵐ a ∂μ, ∀ y ∈ s, ‖g y a‖ ≤ b a)
    (hd : ∀ᵐ a ∂μ, ∀ y ∈ s, HasFDerivAt (fun z => f z a)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (g y a)) y) :
    HasFDerivAt (fun y => ∫ a, f y a ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (∫ a, g x a ∂μ)) x := by
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := f)
    (F' := fun y a => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (g y a))
    (bound := b) hs hf hfi
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).continuous
      |>.comp_aestronglyMeasurable hg)
    (hgb.mono fun a ha y hy => (LinearIsometryEquiv.norm_map _ _).trans_le (ha y hy)) hb hd
  have hc : ∫ a, continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (g x a) ∂μ =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (∫ a, g x a ∂μ) := by
    have hgi : Integrable (g x) μ :=
      hb.mono' hg (hgb.mono fun a ha => ha x (mem_of_mem_nhds hs))
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F →L[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) := by
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
        ).toContinuousLinearEquiv.toContinuousLinearMap
    have h1 := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
      (Fₗ := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) L hgi
    exact h1
  exact h.congr_fderiv hc

theorem p427_hasFDerivAt_iteratedFDeriv_heat (n : ℕ) (t : ℝ) (y : Vec d) :
    HasFDerivAt (iteratedFDeriv ℝ n (euclideanHeatKernel t))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec d) ℝ
        (iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) y)) y := by
  rw [← p427_fderiv_iteratedFDeriv_heat]
  exact ((p427_contDiff_heat t).differentiable_iteratedFDeriv
    (by exact_mod_cast ENat.natCast_lt_top n) y).hasFDerivAt

/-- `∇ ∫_0^∞ ∇^n Φ(t, ·) dt = ∫_0^∞ ∇^{n+1} Φ(t, ·) dt` at `x ≠ 0`, `n ≥ 1`. -/
theorem p427_hasFDerivAt_integral_Ioi_heat (n : ℕ) (hn : 1 ≤ n) {x : Vec 2} (hx : x ≠ 0) :
    HasFDerivAt (fun y => ∫ t in Ioi 0, iteratedFDeriv ℝ n (euclideanHeatKernel t) y)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec 2) ℝ
        (∫ t in Ioi 0, iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) x)) x := by
  have hx0 := p427_euclideanSq_pos hx
  obtain ⟨C, -, hC⟩ := p427_heat_dominated (n + 1) (by omega)
  obtain ⟨hI, hb⟩ := hC (euclideanSq x / 2) (div_pos hx0 (by norm_num))
  have hs : {y : Vec 2 | euclideanSq x / 2 < euclideanSq y} ∈ 𝓝 x :=
    (isOpen_lt continuous_const p427_contDiff_euclideanSq.continuous).mem_nhds
      (show euclideanSq x / 2 < euclideanSq x by linarith)
  exact p427_hasFDerivAt_integral_curry_of_bound (μ := volume.restrict (Ioi 0))
    (fun y t => iteratedFDeriv ℝ n (euclideanHeatKernel t) y)
    (fun y t => iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) y) x hs hI.integrable
    (Eventually.of_forall fun y =>
      (p427_continuousOn_Ioi_iteratedFDeriv_heat n y).aestronglyMeasurable measurableSet_Ioi)
    (p427_integrableOn_Ioi_iteratedFDeriv_heat n hn hx).integrable
    ((p427_continuousOn_Ioi_iteratedFDeriv_heat (n + 1) x).aestronglyMeasurable
      measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y hy =>
      hb t (Set.mem_Ioi.mp ht) y (show euclideanSq x / 2 < euclideanSq y from hy).le)
    (Eventually.of_forall fun t y _ => p427_hasFDerivAt_iteratedFDeriv_heat n t y)

/-! ## (4.156) for the derivatives: `∇^m G = ∫_0^∞ ∇^m Φ(t, ·) dt`, `m ≥ 1` -/

theorem p427_fderiv_logGreen_apply {x : Vec 2} (hx : x ≠ 0) (w : Vec 2) :
    fderiv ℝ p427LogGreen x w = -(4 * Real.pi)⁻¹ * (2 * ∑ i, x i * w i) / euclideanSq x := by
  have hq : HasFDerivAt (fun y : Vec 2 => ∑ i, y i * y i)
      (∑ i, (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i +
        x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i)) x :=
    HasFDerivAt.fun_sum (A := fun i (y : Vec 2) => y i * y i) fun i _ =>
      (hasFDerivAt_apply i x).mul (hasFDerivAt_apply i x)
  have hE : (∑ i, x i * x i) ≠ 0 := (p427_euclideanSq_pos hx).ne'
  have h := (hq.log hE).const_mul (-(4 * Real.pi)⁻¹)
  have e : p427LogGreen (d := 2) = fun y => -(4 * Real.pi)⁻¹ * Real.log (∑ i, y i * y i) := rfl
  rw [e, h.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hs : ∑ i, (x i * w i + x i * w i) = 2 * ∑ i, x i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs, show euclideanSq x = ∑ i, x i * x i from rfl]
  ring

theorem p427_integral_heat_gradForm {x : Vec 2} (hx : x ≠ 0) (w : Vec 2) :
    ∫ t in Ioi (0 : ℝ), euclideanHeatKernel t x * p427GradForm 2 t x w =
      -(4 * Real.pi)⁻¹ * (2 * ∑ i, x i * w i) / euclideanSq x := by
  have hE := p427_euclideanSq_pos hx
  have e : ∀ t ∈ Ioi (0 : ℝ), euclideanHeatKernel t x * p427GradForm 2 t x w =
      (-(4 * Real.pi)⁻¹ * 2⁻¹ * ∑ i, x i * w i) *
        (t⁻¹ ^ 2 * Real.exp (-(euclideanSq x / 4) / t)) := by
    intro t _
    rw [p427_heat_two, p427GradForm_apply,
      show -euclideanSq x / (4 * t) = -(euclideanSq x / 4) / t by ring]
    ring
  have hI : ∫ t in Ioi (0 : ℝ), euclideanHeatKernel t x * p427GradForm 2 t x w =
      ∫ t in Ioi (0 : ℝ), (-(4 * Real.pi)⁻¹ * 2⁻¹ * ∑ i, x i * w i) *
        (t⁻¹ ^ 2 * Real.exp (-(euclideanSq x / 4) / t)) :=
    setIntegral_congr_fun measurableSet_Ioi e
  rw [hI, integral_const_mul, p427_integral_inv_sq_mul_exp (div_pos hE (by norm_num))]
  ring

/-- The case `m = 1` of `∇^m G(x) = ∫_0^∞ ∇^m Φ(t, x) dt`: both sides equal
`-(4π)⁻¹ 2⟨x, ·⟩/|x|²`, by `∫_0^∞ t⁻² exp(-|x|²/(4t)) dt = 4/|x|²`. -/
theorem p427_iteratedFDeriv_one_logGreen {x : Vec 2} (hx : x ≠ 0) :
    iteratedFDeriv ℝ 1 p427LogGreen x =
      ∫ t in Ioi (0 : ℝ), iteratedFDeriv ℝ 1 (euclideanHeatKernel t) x := by
  ext v
  rw [iteratedFDeriv_one_apply, ContinuousMultilinearMap.integral_apply
    (p427_integrableOn_Ioi_iteratedFDeriv_heat 1 le_rfl hx).integrable,
    p427_fderiv_logGreen_apply hx, ← p427_integral_heat_gradForm hx (v 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [iteratedFDeriv_one_apply, (p427_hasFDerivAt_heat t x).fderiv, _root_.smul_apply,
    smul_eq_mul]

/-- Departure from the printed proof (erratum E-4.156): (4.156) diverges in d = 2; used for
derivatives m ≥ 1 only. Filled gap: `∇^m G(x) = ∫_0^∞ ∇^m Φ(t, x) dt` for `m ≥ 1`, `x ≠ 0`:
the case `m = 1` by direct computation, then differentiation under the integral sign. -/
theorem p427_iteratedFDeriv_logGreen (m : ℕ) (hm : 1 ≤ m) :
    ∀ x : Vec 2, x ≠ 0 → iteratedFDeriv ℝ m p427LogGreen x =
      ∫ t in Ioi (0 : ℝ), iteratedFDeriv ℝ m (euclideanHeatKernel t) x := by
  induction m, hm using Nat.le_induction with
  | base => exact fun x hx => p427_iteratedFDeriv_one_logGreen hx
  | succ m hm ih =>
    intro x hx
    have hev : iteratedFDeriv ℝ m p427LogGreen =ᶠ[𝓝 x]
        fun y => ∫ t in Ioi (0 : ℝ), iteratedFDeriv ℝ m (euclideanHeatKernel t) y :=
      (eventually_ne_nhds hx).mono fun y hy => ih y hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq,
      (p427_hasFDerivAt_integral_Ioi_heat m hm hx).fderiv, LinearIsometryEquiv.symm_apply_apply]

/-! ## (4.158) -/

/-- The small times (p. 184): for `|x| ≥ r`,
`|∫_0^{r²} ∇^m Φ(t, x) dt| ≤ C ∫_0^{r²} t^{-1-m/2} exp(-|x|²/(8t)) dt
≤ C r^{-m} exp(-|x|²/(16r²))`.
`exp(-|x|²/(8t)) ≤ exp(-|x|²/(16r²)) exp(-r²/(16t))` for `t ≤ r² ≤ |x|²`, and the
substitution `t = r² u` (`p427_integral_rpow_mul_exp_scale`). -/
theorem p427_norm_integral_small_le (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℝ, 0 < r → ∀ x : Vec 2, r ^ 2 ≤ euclideanSq x →
      ‖∫ t in Ioc 0 (r ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x‖ ≤
        C * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) := by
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
  refine ⟨C * K, mul_nonneg hC hK0, fun r hr x hx => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hE0 : 0 ≤ euclideanSq x := p427_euclideanSq_nonneg x
  have hpt : ∀ t ∈ Ioc 0 (r ^ 2), ‖iteratedFDeriv ℝ m (euclideanHeatKernel t) x‖ ≤
      C * Real.exp (-euclideanSq x / (16 * r ^ 2)) *
        (t ^ (-p) * Real.exp (-(r ^ 2 / 16) / t)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    refine (hb t ht0 x).trans ?_
    have a1 : euclideanSq x / (16 * r ^ 2) ≤ euclideanSq x / (16 * t) :=
      div_le_div_of_nonneg_left hE0 (by linarith) (by linarith [ht.2])
    have a2 : r ^ 2 / (16 * t) ≤ euclideanSq x / (16 * t) :=
      div_le_div_of_nonneg_right hx (by linarith)
    have hexp : Real.exp (-euclideanSq x / (8 * t)) ≤
        Real.exp (-euclideanSq x / (16 * r ^ 2)) * Real.exp (-(r ^ 2 / 16) / t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have e1 : -euclideanSq x / (8 * t) =
          -(euclideanSq x / (16 * t)) - euclideanSq x / (16 * t) := by ring
      have e2 : -euclideanSq x / (16 * r ^ 2) = -(euclideanSq x / (16 * r ^ 2)) := by ring
      have e3 : -(r ^ 2 / 16) / t = -(r ^ 2 / (16 * t)) := by ring
      rw [e1, e2, e3]
      linarith
    have e0 : t ^ (-(((2 : ℕ) : ℝ) + m) / 2) = t ^ (-p) := by rw [hp, neg_div]
    rw [e0]
    calc C * t ^ (-p) * Real.exp (-euclideanSq x / (8 * t))
        ≤ C * t ^ (-p) * (Real.exp (-euclideanSq x / (16 * r ^ 2)) *
            Real.exp (-(r ^ 2 / 16) / t)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
      _ = _ := by ring
  have hIb : IntegrableOn (fun t : ℝ => t ^ (-p) * Real.exp (-(r ^ 2 / 16) / t)) (Ioi 0) :=
    p427_integrableOn_rpow_mul_exp_neg_div hp1 (div_pos hr2 (by norm_num))
  have hrp : (r ^ 2) ^ (-p) = r⁻¹ ^ (m + 2) := by
    rw [hp, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * -((((2 : ℕ) : ℝ) + m) / 2) = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  have hrr : r ^ 2 * r⁻¹ ^ (m + 2) = r⁻¹ ^ m := by
    rw [pow_add r⁻¹ m 2, ← mul_assoc, mul_comm (r ^ 2) (r⁻¹ ^ m), mul_assoc, ← mul_pow r r⁻¹ 2,
      mul_inv_cancel₀ hr.ne', one_pow, mul_one]
  have hmono : ∫ t in Ioc 0 (r ^ 2), t ^ (-p) * Real.exp (-(r ^ 2 / 16) / t) ≤
      r⁻¹ ^ m * K := by
    refine (setIntegral_mono_set hIb (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
      Ioc_subset_Ioi_self.eventuallyLE).trans (le_of_eq ?_)
    rw [p427_integral_rpow_mul_exp_scale hr2, ← hK, hrp, hrr]
  refine (norm_integral_le_of_norm_le
    ((hIb.mono_set Ioc_subset_Ioi_self).integrable.const_mul
      (C * Real.exp (-euclideanSq x / (16 * r ^ 2))))
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt)).trans ?_
  rw [integral_const_mul]
  calc C * Real.exp (-euclideanSq x / (16 * r ^ 2)) *
        ∫ t in Ioc 0 (r ^ 2), t ^ (-p) * Real.exp (-(r ^ 2 / 16) / t)
      ≤ C * Real.exp (-euclideanSq x / (16 * r ^ 2)) * (r⁻¹ ^ m * K) :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * K * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) := by ring

/-- The large times (p. 184):
`|∫_{R²}^∞ ∇^m Φ(t, x) dt| ≤ C ∫_{R²}^∞ t^{-1-m/2} dt = C (2/m) R^{-m}`. -/
theorem p427_norm_integral_large_le (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 0 < R → ∀ x : Vec 2,
      ‖∫ t in Ioi (R ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x‖ ≤ C * R⁻¹ ^ m := by
  obtain ⟨C, hC, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := 2) m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨C * (2 / m), mul_nonneg hC (by positivity), fun R hR x => ?_⟩
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have ha : -(((2 : ℕ) : ℝ) + m) / 2 < -1 := by
    push_cast
    linarith
  have hIR := integrableOn_Ioi_rpow_of_lt ha hR2
  have hpt : ∀ t ∈ Ioi (R ^ 2), ‖iteratedFDeriv ℝ m (euclideanHeatKernel t) x‖ ≤
      C * t ^ (-(((2 : ℕ) : ℝ) + m) / 2) := by
    intro t ht
    have ht0 : 0 < t := hR2.trans (Set.mem_Ioi.mp ht)
    have he : Real.exp (-euclideanSq x / (8 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (p427_euclideanSq_nonneg x)) (by linarith))
    exact (hb t ht0 x).trans ((mul_le_mul_of_nonneg_left he
      (mul_nonneg hC (Real.rpow_nonneg ht0.le _))).trans_eq (mul_one _))
  refine (norm_integral_le_of_norm_le (hIR.integrable.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi hpt)).trans (le_of_eq ?_)
  have ha1 : -(((2 : ℕ) : ℝ) + m) / 2 + 1 = -(m : ℝ) / 2 := by
    push_cast
    ring
  have hRm : (R ^ 2) ^ (-(m : ℝ) / 2) = R⁻¹ ^ m := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
      show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg hR.le, Real.rpow_natCast, inv_pow]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hR2, ha1, hRm, div_div_eq_mul_div,
    neg_mul, neg_div_neg_eq]
  ring

/-- **(4.158)** (p. 184), `d = 2`: for `m ≥ 1` and `|x| ≥ r`,
`|∇^m G(x) − ∇^m H(x)| ≤ |∫_0^{r²} ∇^m Φ(t, x) dt| + |∫_{R²}^∞ ∇^m Φ(t, x) dt|
≤ C r^{-m} exp(-|x|²/(16 r²)) + C R^{-m}`, with `∇^m G = ∫_0^∞ ∇^m Φ(t, ·) dt`
(`p427_iteratedFDeriv_logGreen`, erratum E-4.156). -/
theorem estimate_4_158 (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r R : ℝ, 0 < r → r ≤ R → ∀ x : Vec 2, r ^ 2 ≤ euclideanSq x →
      ‖iteratedFDeriv ℝ m p427LogGreen x - iteratedFDeriv ℝ m (p427HeatPotential r R) x‖ ≤
        C * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) + C * R⁻¹ ^ m := by
  obtain ⟨C₁, hC₁, h₁⟩ := p427_norm_integral_small_le m hm
  obtain ⟨C₂, hC₂, h₂⟩ := p427_norm_integral_large_le m hm
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun r R hr hrR x hx => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hR : 0 < R := hr.trans_le hrR
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h0 : euclideanSq (0 : Vec 2) = 0 := by simp [euclideanSq, dot]
    linarith
  have hH : iteratedFDeriv ℝ m (p427HeatPotential r R) x =
      ∫ t in Ioc (r ^ 2) (R ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x := by
    rw [p427_iteratedFDeriv_heatPotential hr hrR m]
  have hfi := p427_integrableOn_Ioi_iteratedFDeriv_heat m hm hx0
  have hdisj : ∀ a b : ℝ, Disjoint (Ioc a b) (Ioi b) := fun a b =>
    Set.disjoint_left.mpr fun t h1 h2 => absurd h1.2 (not_le.mpr h2)
  have hs1 : ∫ t in Ioi 0, iteratedFDeriv ℝ m (euclideanHeatKernel t) x =
      (∫ t in Ioc 0 (r ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x) +
        ∫ t in Ioi (r ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x := by
    rw [← setIntegral_union (hdisj 0 (r ^ 2)) measurableSet_Ioi
      (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hr2.le)),
      Ioc_union_Ioi_eq_Ioi hr2.le]
  have hs2 : ∫ t in Ioi (r ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x =
      (∫ t in Ioc (r ^ 2) (R ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x) +
        ∫ t in Ioi (R ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x := by
    rw [← setIntegral_union (hdisj (r ^ 2) (R ^ 2)) measurableSet_Ioi
      (hfi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hr2.le)))
      (hfi.mono_set (Ioi_subset_Ioi (hr2.le.trans hle))), Ioc_union_Ioi_eq_Ioi hle]
  have hcancel : ∀ a b c : ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec 2) ℝ,
      a + (b + c) - b = a + c := fun a b c => by abel
  rw [p427_iteratedFDeriv_logGreen m hm x hx0, hH, hs1, hs2, hcancel]
  refine (norm_add_le _ _).trans ?_
  have hX : 0 ≤ r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) (Real.exp_pos _).le
  have hY : 0 ≤ R⁻¹ ^ m := pow_nonneg (inv_nonneg.mpr hR.le) _
  have i1 := h₁ r hr x hx
  have i2 := h₂ R hR x
  have j1 : C₂ * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) ≥ 0 := by
    rw [mul_assoc]
    exact mul_nonneg hC₂ hX
  have j2 : C₁ * R⁻¹ ^ m ≥ 0 := mul_nonneg hC₁ hY
  have k1 : (C₁ + C₂) * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) =
      C₁ * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) +
        C₂ * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) := by ring
  have k2 : (C₁ + C₂) * R⁻¹ ^ m = C₁ * R⁻¹ ^ m + C₂ * R⁻¹ ^ m := by ring
  rw [k1, k2]
  linarith

/-- **(4.158) on `|x| ⩾ r/2`** (the case `k = 1` of Step 3, pp. 184–185), `d = 2`, `m ≥ 1`:
for `|x| ⩾ r/2`, `|∇^m G(x) − ∇^m H(x)| ≤ C r^{-m} exp(-|x|²/(16 r²)) + C R^{-m}`.

Filled gap: AKM applies (4.158), stated for |x| ⩾ r, on A₁, which reaches |x| = r/2; the bound
holds there with a larger constant.

Proof: `H_{r/2} = H_r + ∫_{r²/4}^{r²} Φ(t, ·) dt` (`p427_iteratedFDeriv_heatPotential`);
(4.158) at `r/2` (`estimate_4_158`) and, on the finite band, `|∇^m Φ(t, x)| ≤
C t^{-(2+m)/2} exp(-|x|²/(8t)) ≤ C 2^{m+2} r^{-m-2} exp(-|x|²/(8r²))`. -/
theorem estimate_4_158_half (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r R : ℝ, 0 < r → r ≤ R → ∀ x : Vec 2, r ^ 2 ≤ 4 * euclideanSq x →
      ‖iteratedFDeriv ℝ m p427LogGreen x - iteratedFDeriv ℝ m (p427HeatPotential r R) x‖ ≤
        C * r⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * r ^ 2)) + C * R⁻¹ ^ m := by
  obtain ⟨C₁, hC₁, h₁⟩ := estimate_4_158 m hm
  obtain ⟨C₀, hC₀, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := 2) m
  refine ⟨C₁ * 2 ^ m + C₀ * 2 ^ (m + 2) + C₁, by positivity, fun r R hr hrR x hx => ?_⟩
  have hr2 : 0 < r / 2 := by positivity
  have hrR2 : r / 2 ≤ R := by linarith
  have hab : (r / 2) ^ 2 ≤ r ^ 2 := by nlinarith
  have ha0 : 0 < (r / 2) ^ 2 := by positivity
  have hE0 := p427_euclideanSq_nonneg x
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h0 : euclideanSq (0 : Vec 2) = 0 := by simp [euclideanSq, dot]
    nlinarith
  set B := ∫ t in Ioc ((r / 2) ^ 2) (r ^ 2), iteratedFDeriv ℝ m (euclideanHeatKernel t) x
    with hBdef
  have hfi := p427_integrableOn_Ioi_iteratedFDeriv_heat m hm hx0
  have hsplit : iteratedFDeriv ℝ m (p427HeatPotential (r / 2) R) x =
      B + iteratedFDeriv ℝ m (p427HeatPotential r R) x := by
    rw [p427_iteratedFDeriv_heatPotential hr2 hrR2, p427_iteratedFDeriv_heatPotential hr hrR,
      ← setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => absurd h1.2 (not_le.mpr h2.1))
        measurableSet_Ioc (hfi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha0.le)))
        (hfi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (ha0.le.trans hab)))),
      Ioc_union_Ioc_eq_Ioc hab (pow_le_pow_left₀ hr.le hrR 2)]
  have hd : iteratedFDeriv ℝ m p427LogGreen x - iteratedFDeriv ℝ m (p427HeatPotential r R) x =
      (iteratedFDeriv ℝ m p427LogGreen x - iteratedFDeriv ℝ m (p427HeatPotential (r / 2) R) x)
        + B := by rw [hsplit]; abel
  set E := Real.exp (-euclideanSq x / (16 * r ^ 2))
  have hp0 : -(((2 : ℕ) : ℝ) + m) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast; linarith
  have hrp : ((r / 2) ^ 2) ^ (-(((2 : ℕ) : ℝ) + m) / 2) = (r / 2)⁻¹ ^ (m + 2) := by
    rw [← Real.rpow_natCast (r / 2) 2, ← Real.rpow_mul hr2.le,
      show ((2 : ℕ) : ℝ) * (-(((2 : ℕ) : ℝ) + m) / 2) = -((m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hr2.le, Real.rpow_natCast, inv_pow]
  have hB : ‖B‖ ≤ C₀ * 2 ^ (m + 2) * r⁻¹ ^ m * E := by
    rw [hBdef, ← intervalIntegral.integral_of_le hab]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C₀ * (r / 2)⁻¹ ^ (m + 2) *
      Real.exp (-euclideanSq x / (8 * r ^ 2))) fun t ht => ?_).trans ?_
    · rw [Set.uIoc_of_le hab] at ht
      have ht0 : 0 < t := ha0.trans ht.1
      refine (hb t ht0 x).trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC₀) ?_
        (Real.exp_pos _).le (by positivity))
      · rw [← hrp]
        exact Real.rpow_le_rpow_of_nonpos ha0 ht.1.le hp0
      · rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hE0 (by positivity) (by linarith [ht.2])
    · have e8 : Real.exp (-euclideanSq x / (8 * r ^ 2)) ≤ E := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hE0 (by positivity) (by nlinarith)
      have hw : |r ^ 2 - (r / 2) ^ 2| ≤ r ^ 2 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have e2 : (r / 2)⁻¹ ^ (m + 2) * r ^ 2 = 2 ^ (m + 2) * r⁻¹ ^ m := by
        have h1 : r ^ 2 * r⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
        rw [show (r / 2)⁻¹ = 2 * r⁻¹ by rw [inv_div, div_eq_mul_inv], mul_pow, pow_add r⁻¹]
        linear_combination (2 : ℝ) ^ (m + 2) * r⁻¹ ^ m * h1
      calc C₀ * (r / 2)⁻¹ ^ (m + 2) * Real.exp (-euclideanSq x / (8 * r ^ 2)) *
            |r ^ 2 - (r / 2) ^ 2|
          ≤ C₀ * (r / 2)⁻¹ ^ (m + 2) * E * r ^ 2 := by gcongr
        _ = C₀ * ((r / 2)⁻¹ ^ (m + 2) * r ^ 2) * E := by ring
        _ = C₀ * 2 ^ (m + 2) * r⁻¹ ^ m * E := by rw [e2]; ring
  have hA := h₁ (r / 2) R hr2 hrR2 x (by nlinarith)
  have e4 : Real.exp (-euclideanSq x / (16 * (r / 2) ^ 2)) ≤ E := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hE0 (by positivity) (by nlinarith)
  have e5 : (r / 2)⁻¹ ^ m = 2 ^ m * r⁻¹ ^ m := by rw [← mul_pow]; field_simp
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  have hX : 0 ≤ r⁻¹ ^ m * E := by positivity
  have hR0 : 0 < R := hr.trans_le hrR
  calc _ ≤ C₁ * (r / 2)⁻¹ ^ m * Real.exp (-euclideanSq x / (16 * (r / 2) ^ 2)) +
          C₁ * R⁻¹ ^ m + C₀ * 2 ^ (m + 2) * r⁻¹ ^ m * E := add_le_add hA hB
    _ ≤ C₁ * (2 ^ m * r⁻¹ ^ m) * E + C₁ * R⁻¹ ^ m + C₀ * 2 ^ (m + 2) * r⁻¹ ^ m * E := by
        rw [e5]; gcongr
    _ ≤ _ := by
        have h2 : 0 ≤ (C₁ * 2 ^ m + C₀ * 2 ^ (m + 2)) * R⁻¹ ^ m := by positivity
        have key : (C₁ * 2 ^ m + C₀ * 2 ^ (m + 2) + C₁) * r⁻¹ ^ m * E +
            (C₁ * 2 ^ m + C₀ * 2 ^ (m + 2) + C₁) * R⁻¹ ^ m -
            (C₁ * (2 ^ m * r⁻¹ ^ m) * E + C₁ * R⁻¹ ^ m + C₀ * 2 ^ (m + 2) * r⁻¹ ^ m * E) =
            C₁ * (r⁻¹ ^ m * E) + (C₁ * 2 ^ m + C₀ * 2 ^ (m + 2)) * R⁻¹ ^ m := by ring
        linarith [mul_nonneg hC₁ hX]

/-- The transfer `x = Q y` of `G − H` to `G^ā − H^ā` (`p427Green_eq`,
`p427AdaptedHeatPotential_eq`): at `Q⁻¹x ≠ 0`,
`|∇^m G^ā(x) − ∇^m H^ā(x)| ≤ D⁻¹ |∇^m G(Q⁻¹x) − ∇^m H(Q⁻¹x)| ‖Q⁻¹‖^m`. -/
theorem p427_norm_iteratedFDeriv_green_sub_le (m : ℕ) (Q : Mat 2) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) {x : Vec 2} (hx0 : Q⁻¹ *ᵥ x ≠ 0) :
    ‖iteratedFDeriv ℝ m (p427Green Q) x -
        iteratedFDeriv ℝ m (p427AdaptedHeatPotential Q r R) x‖ ≤
      |Q.det|⁻¹ * (‖iteratedFDeriv ℝ m p427LogGreen (Q⁻¹ *ᵥ x) -
        iteratedFDeriv ℝ m (p427HeatPotential r R) (Q⁻¹ *ᵥ x)‖ * ‖p427MulVecCLM Q⁻¹‖ ^ m) := by
  have hsx : 0 < euclideanSq (Q⁻¹ *ᵥ x) := p427_euclideanSq_pos hx0
  have hne : ∀ z : Vec 2, 0 < euclideanSq z → z ≠ 0 := fun z hz h => by
    rw [h] at hz
    have h0 : euclideanSq (0 : Vec 2) = 0 := by simp [euclideanSq, dot]
    linarith
  have hGc : ∀ z : Vec 2, z ≠ 0 → ContDiffAt ℝ ∞ p427LogGreen z := fun z hz => by
    unfold p427LogGreen
    exact contDiffAt_const.mul
      (p427_contDiff_euclideanSq.contDiffAt.log (p427_euclideanSq_pos hz).ne')
  have hH := p427_contDiff_heatPotential (d := 2) hr hrR
  have hFc : ∀ z : Vec 2, 0 < euclideanSq z →
      ContDiffAt ℝ ∞ (p427LogGreen - p427HeatPotential (d := 2) r R) z :=
    fun z hz => (hGc z (hne z hz)).sub hH.contDiffAt
  obtain ⟨s, hs_def⟩ : ∃ s : Set (Vec 2), s = {z | 0 < euclideanSq z} := ⟨_, rfl⟩
  have hsmem : ∀ z, z ∈ s ↔ 0 < euclideanSq z := fun z => by
    subst hs_def
    exact Iff.rfl
  have hs : IsOpen s := by
    rw [hs_def]
    exact isOpen_lt continuous_const p427_contDiff_euclideanSq.continuous
  have hFs : ContDiffOn ℝ ∞ (p427LogGreen - p427HeatPotential (d := 2) r R) s :=
    fun z hz => (hFc z ((hsmem z).mp hz)).contDiffWithinAt
  have hs' : IsOpen (p427MulVecCLM Q⁻¹ ⁻¹' s) := hs.preimage (p427MulVecCLM Q⁻¹).continuous
  have hxs : p427MulVecCLM Q⁻¹ x ∈ s := (hsmem _).mpr hsx
  have hcomp := (p427MulVecCLM Q⁻¹).iteratedFDerivWithin_comp_right hFs hs.uniqueDiffOn
    hs'.uniqueDiffOn hxs (i := m) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hs'
      (show x ∈ p427MulVecCLM Q⁻¹ ⁻¹' s from hxs),
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hs hxs] at hcomp
  have hFL : ‖iteratedFDeriv ℝ m ((p427LogGreen - p427HeatPotential (d := 2) r R) ∘
      ⇑(p427MulVecCLM Q⁻¹)) x‖ ≤
      ‖iteratedFDeriv ℝ m (p427LogGreen - p427HeatPotential (d := 2) r R) (Q⁻¹ *ᵥ x)‖ *
        ‖p427MulVecCLM Q⁻¹‖ ^ m := by
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, p427MulVecCLM_apply]
  have hsub : iteratedFDeriv ℝ m (p427LogGreen - p427HeatPotential (d := 2) r R) (Q⁻¹ *ᵥ x) =
      iteratedFDeriv ℝ m p427LogGreen (Q⁻¹ *ᵥ x) -
        iteratedFDeriv ℝ m (p427HeatPotential r R) (Q⁻¹ *ᵥ x) :=
    iteratedFDeriv_sub_apply (i := m)
      ((hGc _ (hne _ hsx)).of_le (WithTop.coe_le_coe.mpr le_top))
      (hH.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hGa : ContDiffAt ℝ ∞ (p427Green Q) x := by
    unfold p427Green
    exact contDiffAt_const.mul ((contDiff_p427Quad Q).contDiffAt.log hsx.ne')
  have hHaeq : p427AdaptedHeatPotential Q r R =
      fun y => |Q.det|⁻¹ * p427HeatPotential r R (Q⁻¹ *ᵥ y) :=
    funext fun y => p427AdaptedHeatPotential_eq Q r R y
  have hHa : ContDiffAt ℝ ∞ (p427AdaptedHeatPotential Q r R) x := by
    rw [hHaeq]
    exact (contDiff_const.mul (hH.comp (p427MulVecCLM Q⁻¹).contDiff)).contDiffAt
  have hfun : p427Green Q - p427AdaptedHeatPotential Q r R =
      ⇑((|Q.det|⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘
        ((p427LogGreen - p427HeatPotential (d := 2) r R) ∘ ⇑(p427MulVecCLM Q⁻¹)) := by
    funext y
    rw [Pi.sub_apply, p427Green_eq, p427AdaptedHeatPotential_eq]
    show _ = |Q.det|⁻¹ * (p427LogGreen (Q⁻¹ *ᵥ y) - p427HeatPotential r R (Q⁻¹ *ᵥ y))
    ring
  have hFLc : ContDiffAt ℝ ∞
      ((p427LogGreen - p427HeatPotential (d := 2) r R) ∘ ⇑(p427MulVecCLM Q⁻¹)) x :=
    (hFc (p427MulVecCLM Q⁻¹ x) hsx).comp x (p427MulVecCLM Q⁻¹).contDiff.contDiffAt
  have hc0 : 0 ≤ |Q.det|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hLc : ‖(|Q.det|⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ |Q.det|⁻¹ := by
    refine (norm_smul_le (|Q.det|⁻¹ : ℝ) (ContinuousLinearMap.id ℝ ℝ)).trans ?_
    rw [Real.norm_of_nonneg hc0]
    exact mul_le_of_le_one_right hc0 ContinuousLinearMap.norm_id_le
  have hest : ‖iteratedFDeriv ℝ m ((p427LogGreen - p427HeatPotential (d := 2) r R) ∘
      ⇑(p427MulVecCLM Q⁻¹)) x‖ ≤
      ‖iteratedFDeriv ℝ m p427LogGreen (Q⁻¹ *ᵥ x) -
        iteratedFDeriv ℝ m (p427HeatPotential r R) (Q⁻¹ *ᵥ x)‖ * ‖p427MulVecCLM Q⁻¹‖ ^ m := by
    rw [← hsub]
    exact hFL
  rw [← iteratedFDeriv_sub_apply (i := m) (hGa.of_le (WithTop.coe_le_coe.mpr le_top))
    (hHa.of_le (WithTop.coe_le_coe.mpr le_top)), hfun]
  refine (((|Q.det|⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ).norm_iteratedFDeriv_comp_left
    (x := x) (n := m) hFLc (WithTop.coe_le_coe.mpr le_top)).trans ?_
  exact mul_le_mul hLc hest (norm_nonneg _) hc0

/-- Departure from the printed proof (erratum E-4.27-S6): **(4.158^ā)**. With `G^ā = D⁻¹ G(Q⁻¹ ·)`
(`p427Green_eq`) and `H^ā = D⁻¹ H(Q⁻¹ ·)`, the printed bound (4.158) (`estimate_4_158`)
transfers by `x = Q y`: for `|Q⁻¹x| ≥ r`,
`|∇^m G^ā(x) − ∇^m H^ā(x)| ≤ D⁻¹ (C r^{-m} exp(-|Q⁻¹x|²/(16r²)) + C R^{-m}) ‖Q⁻¹‖^m`. -/
theorem estimate_4_158_adapted (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Q : Mat 2) (r R : ℝ), 0 < r → r ≤ R → ∀ x : Vec 2, r ^ 2 ≤ p427Quad Q x →
      ‖iteratedFDeriv ℝ m (p427Green Q) x -
          iteratedFDeriv ℝ m (p427AdaptedHeatPotential Q r R) x‖ ≤
        |Q.det|⁻¹ * ((C * r⁻¹ ^ m * Real.exp (-p427Quad Q x / (16 * r ^ 2)) + C * R⁻¹ ^ m) *
          ‖p427MulVecCLM Q⁻¹‖ ^ m) := by
  obtain ⟨C, hC0, hC⟩ := estimate_4_158 m hm
  refine ⟨C, hC0, fun Q r R hr hrR x hx => ?_⟩
  have hx0 : Q⁻¹ *ᵥ x ≠ 0 := fun h => by
    have h0 : p427Quad Q x = 0 := by
      show euclideanSq (Q⁻¹ *ᵥ x) = 0
      rw [h]; simp [euclideanSq, dot]
    nlinarith [pow_pos hr 2]
  exact (p427_norm_iteratedFDeriv_green_sub_le m Q hr hrR hx0).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC r R hr hrR _ hx)
      (pow_nonneg (norm_nonneg _) _)) (inv_nonneg.mpr (abs_nonneg _)))

/-- Departure from the printed proof (erratum E-4.27-S6): **(4.158^ā) on `|Q⁻¹x| ⩾ r/2`** (the case `k = 1` of
Step 3), by the transfer `x = Q y` of `estimate_4_158_half`, as for `estimate_4_158_adapted`.

Filled gap: AKM applies (4.158), stated for |x| ⩾ r, on A₁, which reaches |x| = r/2; the bound
holds there with a larger constant. -/
theorem estimate_4_158_half_adapted (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Q : Mat 2) (r R : ℝ), 0 < r → r ≤ R → ∀ x : Vec 2, r ^ 2 ≤ 4 * p427Quad Q x →
      ‖iteratedFDeriv ℝ m (p427Green Q) x -
          iteratedFDeriv ℝ m (p427AdaptedHeatPotential Q r R) x‖ ≤
        |Q.det|⁻¹ * ((C * r⁻¹ ^ m * Real.exp (-p427Quad Q x / (16 * r ^ 2)) + C * R⁻¹ ^ m) *
          ‖p427MulVecCLM Q⁻¹‖ ^ m) := by
  obtain ⟨C, hC0, hC⟩ := estimate_4_158_half m hm
  refine ⟨C, hC0, fun Q r R hr hrR x hx => ?_⟩
  have hx0 : Q⁻¹ *ᵥ x ≠ 0 := fun h => by
    have h0 : p427Quad Q x = 0 := by
      show euclideanSq (Q⁻¹ *ᵥ x) = 0
      rw [h]; simp [euclideanSq, dot]
    nlinarith [pow_pos hr 2]
  exact (p427_norm_iteratedFDeriv_green_sub_le m Q hr hrR hx0).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC r R hr hrR _ hx)
      (pow_nonneg (norm_nonneg _) _)) (inv_nonneg.mpr (abs_nonneg _)))

end QSH
