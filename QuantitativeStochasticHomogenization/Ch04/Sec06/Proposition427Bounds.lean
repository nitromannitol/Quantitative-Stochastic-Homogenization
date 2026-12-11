import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatKernelPointwise
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Steps

/-!
# Proposition 4.27: the bound (4.155) and its form in the metric of `ā`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 2 (AKM 11775-11798), `d = 2`, and item 3 of the gap erratum
E-4.27-S6 (the deterministic bounds in the coordinates `x = Q y`).

* (fill) `H = ∫_{r²}^{R²} Φ(t, ·) dt` is smooth and `∇^m H(x) = ∫_{r²}^{R²} ∇^m Φ(t, x) dt`
  (`p427_iteratedFDeriv_heatPotential`, `p427_contDiff_heatPotential`): differentiation under
  the integral, dominated by the pointwise bounds of `HeatKernelPointwise.lean`.
* AKM 11777-11787: for `m ≥ 1` and `|x| ≥ ρ`,
  `|∇^m H(x)| ≤ ∫_{r²}^{R²} |∇^m Φ(t, x)| dt ≤ C ∫_{r²}^{R²} t^{-m/2-1} exp(-ρ²/(8t)) dt
  ≤ C r^{-m} exp(-ρ²/(8R²))` (`p427_norm_iteratedFDeriv_heatPotential_le`).
* (4.155): with (4.152) for `η_k`, `‖∇^m (η_k ∇H)‖_{L∞(A_k)} ≤ C r^{-(m+1)} exp(-ρ²/(8R²))`
  (`estimate_4_155`), where `ρ ≤ |x|` on `A_k`.
* (4.155^ā): the same bound for `η_k^ā ∇H^ā` on `Q A_k`, times `‖D⁻¹Q⁻ᵀ‖ ‖Q⁻¹‖^m`
  (`estimate_4_155_adapted`). (4.152^ā) is `norm_iteratedFDeriv_p427StepCutoff_le_of_bound`
  (`Proposition427Steps.lean`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Joint smoothness of the derivatives of the heat kernel -/

theorem p427_contDiffAt_heat_uncurry {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : Vec d) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Vec d => euclideanHeatKernel p.1 p.2) (t₀, x₀) := by
  have hne : (4 * Real.pi * t₀ : ℝ) ≠ 0 := (mul_pos (by positivity) ht₀).ne'
  have hne4 : (4 * t₀ : ℝ) ≠ 0 := (mul_pos (by norm_num) ht₀).ne'
  have hlin : ContDiffAt ℝ ∞ (fun p : ℝ × Vec d => 4 * Real.pi * p.1) (t₀, x₀) :=
    contDiffAt_const.mul contDiffAt_fst
  have hlin4 : ContDiffAt ℝ ∞ (fun p : ℝ × Vec d => 4 * p.1) (t₀, x₀) :=
    contDiffAt_const.mul contDiffAt_fst
  have h1 := hlin.rpow_const_of_ne (p := -(d : ℝ) / 2) hne
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × Vec d => -euclideanSq p.2) (t₀, x₀) :=
    (p427_contDiff_euclideanSq.comp contDiff_snd).contDiffAt.neg
  have h2 := hq.div hlin4 hne4
  exact h1.mul h2.exp

/-- (fill) `(t, x) ↦ ∇^n Φ(t, ·)(x)` is smooth on `t > 0`. -/
theorem p427_contDiffAt_iteratedFDeriv_heat (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : Vec d) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Vec d => iteratedFDeriv ℝ n (euclideanHeatKernel p.1) p.2)
      (t₀, x₀) := by
  induction n generalizing t₀ x₀ with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (Vec d) ℝ).symm.contDiff.contDiffAt.comp (t₀, x₀)
      (p427_contDiffAt_heat_uncurry ht₀ x₀)
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hc : ContDiffAt ℝ ∞ (fun q : (ℝ × Vec d) × Vec d => (q.1.1, q.2)) ((t₀, x₀), x₀) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have hf0 := ContDiffAt.comp (g := fun p : ℝ × Vec d =>
      iteratedFDeriv ℝ n (euclideanHeatKernel p.1) p.2) ((t₀, x₀), x₀) (ih ht₀ x₀) hc
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (p : ℝ × Vec d) (y : Vec d) =>
        iteratedFDeriv ℝ n (euclideanHeatKernel p.1) y) ((t₀, x₀), x₀) := hf0
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec d) ℝ).symm.contDiff
      |>.contDiffAt.comp (t₀, x₀)
        (ContDiffAt.fderiv (f := fun (p : ℝ × Vec d) (y : Vec d) =>
          iteratedFDeriv ℝ n (euclideanHeatKernel p.1) y) (g := Prod.snd) (m := ∞)
          hf contDiffAt_snd le_rfl)

/-- The derivatives of `Φ(t, ·)` are bounded uniformly for `t ≥ r²`. -/
theorem p427_norm_iteratedFDeriv_heat_le_const (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, ∀ t : ℝ, r ^ 2 ≤ t → ∀ y : Vec d,
      ‖iteratedFDeriv ℝ k (euclideanHeatKernel t) y‖ ≤ K := by
  obtain ⟨C, hC, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := d) k
  refine ⟨C * (r ^ 2) ^ (-((d : ℝ) + k) / 2), fun t ht y => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have ht0 : 0 < t := hr2.trans_le ht
  refine (hb t ht0 y).trans ?_
  have he : Real.exp (-euclideanSq y / (8 * t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (p427_euclideanSq_nonneg y)) (by linarith))
  have hp : t ^ (-((d : ℝ) + k) / 2) ≤ (r ^ 2) ^ (-((d : ℝ) + k) / 2) := by
    refine Real.rpow_le_rpow_of_nonpos hr2 ht ?_
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  calc C * t ^ (-((d : ℝ) + k) / 2) * Real.exp (-euclideanSq y / (8 * t))
      ≤ C * t ^ (-((d : ℝ) + k) / 2) * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
    _ ≤ C * (r ^ 2) ^ (-((d : ℝ) + k) / 2) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hp hC

/-! ## Differentiation under the integral -/

theorem p427_continuousOn_iteratedFDeriv_heat {r : ℝ} (hr : 0 < r) (R : ℝ) (k : ℕ)
    (y : Vec d) : ContinuousOn (fun t => iteratedFDeriv ℝ k (euclideanHeatKernel t) y)
      (Ioc (r ^ 2) (R ^ 2)) := fun t ht => by
  have h1 :=
    (p427_contDiffAt_iteratedFDeriv_heat k ((pow_pos hr 2).trans ht.1) y).continuousAt
  have h2 : ContinuousAt (fun s : ℝ => ((s, y) : ℝ × Vec d)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (ContinuousAt.comp (f := fun s : ℝ => ((s, y) : ℝ × Vec d)) h1 h2).continuousWithinAt

theorem p427_integrableOn_iteratedFDeriv_heat {r : ℝ} (hr : 0 < r) (R : ℝ) (k : ℕ)
    (y : Vec d) : IntegrableOn (fun t => iteratedFDeriv ℝ k (euclideanHeatKernel t) y)
      (Ioc (r ^ 2) (R ^ 2)) := by
  obtain ⟨K, hK⟩ := p427_norm_iteratedFDeriv_heat_le_const (d := d) k hr
  exact Integrable.of_bound
    ((p427_continuousOn_iteratedFDeriv_heat hr R k y).aestronglyMeasurable measurableSet_Ioc) K
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hK t ht.1.le y)

theorem p427_fderiv_iteratedFDeriv_heat (n : ℕ) (t : ℝ) (y : Vec d) :
    fderiv ℝ (iteratedFDeriv ℝ n (euclideanHeatKernel (d := d) t)) y =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec d) ℝ
        (iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) y) := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- (fill) Differentiation under the integral sign for integrands with values in `n`-linear
maps, the derivative written through `continuousMultilinearCurryLeftEquiv`. -/
theorem p427_hasFDerivAt_integral_curry {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ}
    (f : E → α → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (g : E → α → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F) (x : E) {K₀ K : ℝ}
    (hf : ∀ y, AEStronglyMeasurable (f y) μ) (hg : AEStronglyMeasurable (g x) μ)
    (hf0 : ∀ᵐ a ∂μ, ‖f x a‖ ≤ K₀) (hgK : ∀ᵐ a ∂μ, ∀ y, ‖g y a‖ ≤ K)
    (hd : ∀ a y, HasFDerivAt (fun z => f z a)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (g y a)) y) :
    HasFDerivAt (fun y => ∫ a, f y a ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (∫ a, g x a ∂μ)) x := by
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := f)
    (F' := fun y a => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (g y a))
    (bound := fun _ => K) univ_mem (Eventually.of_forall hf)
    (Integrable.of_bound (hf x) K₀ hf0)
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).continuous
      |>.comp_aestronglyMeasurable hg)
    (hgK.mono fun a ha y _ => (LinearIsometryEquiv.norm_map _ _).trans_le (ha y))
    (integrable_const K) (Eventually.of_forall fun a y _ => hd a y)
  have hc : ∫ a, continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (g x a) ∂μ =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F (∫ a, g x a ∂μ) := by
    have hgi : Integrable (g x) μ := Integrable.of_bound hg K (hgK.mono fun a ha => ha x)
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F →L[ℝ]
        (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) := by
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
        ).toContinuousLinearEquiv.toContinuousLinearMap
    have h1 := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
      (Fₗ := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) L hgi
    exact h1
  exact h.congr_fderiv hc

/-- (fill) Differentiation under the integral sign:
`∇ ∫_{r²}^{R²} ∇^n Φ(t, ·) dt = ∫_{r²}^{R²} ∇^{n+1} Φ(t, ·) dt`. -/
theorem p427_hasFDerivAt_integral_heat {r : ℝ} (hr : 0 < r) (R : ℝ) (n : ℕ) (x : Vec d) :
    HasFDerivAt
      (fun y => ∫ t in Ioc (r ^ 2) (R ^ 2), iteratedFDeriv ℝ n (euclideanHeatKernel t) y)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec d) ℝ
        (∫ t in Ioc (r ^ 2) (R ^ 2), iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) x)) x := by
  obtain ⟨K₀, hK₀⟩ := p427_norm_iteratedFDeriv_heat_le_const (d := d) n hr
  obtain ⟨K, hK⟩ := p427_norm_iteratedFDeriv_heat_le_const (d := d) (n + 1) hr
  have hd : ∀ (t : ℝ) (y : Vec d), HasFDerivAt (iteratedFDeriv ℝ n (euclideanHeatKernel t))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec d) ℝ
        (iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) y)) y := fun t y => by
    rw [← p427_fderiv_iteratedFDeriv_heat]
    exact ((p427_contDiff_heat t).differentiable_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top n) y).hasFDerivAt
  exact p427_hasFDerivAt_integral_curry (μ := volume.restrict (Ioc (r ^ 2) (R ^ 2)))
    (fun y t => iteratedFDeriv ℝ n (euclideanHeatKernel t) y)
    (fun y t => iteratedFDeriv ℝ (n + 1) (euclideanHeatKernel t) y) x
    (fun y => (p427_continuousOn_iteratedFDeriv_heat hr R n y).aestronglyMeasurable
      measurableSet_Ioc)
    ((p427_continuousOn_iteratedFDeriv_heat hr R (n + 1) x).aestronglyMeasurable
      measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hK₀ t ht.1.le x)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht y => hK t ht.1.le y)
    (fun t y => hd t y)

/-- (fill) `∇^n H(x) = ∫_{r²}^{R²} ∇^n Φ(t, x) dt`. -/
theorem p427_iteratedFDeriv_heatPotential {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (n : ℕ) :
    iteratedFDeriv ℝ n (p427HeatPotential (d := d) r R) =
      fun x => ∫ t in Ioc (r ^ 2) (R ^ 2), iteratedFDeriv ℝ n (euclideanHeatKernel t) x := by
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  induction n with
  | zero =>
    funext x
    ext m
    rw [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.integral_apply
      (p427_integrableOn_iteratedFDeriv_heat hr R 0 x).integrable, p427HeatPotential,
      intervalIntegral.integral_of_le hle]
    exact integral_congr_ae (Eventually.of_forall fun t => (iteratedFDeriv_zero_apply m).symm)
  | succ n ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (p427_hasFDerivAt_integral_heat hr R n x).fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- (fill) `H` is smooth. -/
theorem p427_contDiff_heatPotential {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ContDiff ℝ ∞ (p427HeatPotential (d := d) r R) :=
  contDiff_of_differentiable_iteratedFDeriv fun n _ => by
    rw [p427_iteratedFDeriv_heatPotential hr hrR n]
    exact fun x => (p427_hasFDerivAt_integral_heat hr R n x).differentiableAt

/-! ## The derivatives of `H` away from the origin (`d = 2`) -/

/-- **Step 2 of the proof of Proposition 4.27** (AKM 11777-11787), `d = 2`: for `m ≥ 1` and
`|x| ≥ ρ`, `|∇^m H(x)| ≤ ∫_{r²}^{R²} |∇^m Φ(t, x)| dt ≤ C ∫_{r²}^{R²} t^{-m/2-1}
exp(-ρ²/(8t)) dt ≤ C r^{-m} exp(-ρ²/(8R²))`. -/
theorem p427_norm_iteratedFDeriv_heatPotential_le (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r R : ℝ, 0 < r → r ≤ R → ∀ ρ : ℝ, ∀ x : Vec 2, ρ ^ 2 ≤ euclideanSq x →
      ‖iteratedFDeriv ℝ m (p427HeatPotential r R) x‖ ≤
        C * r⁻¹ ^ m * Real.exp (-ρ ^ 2 / (8 * R ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := 2) m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm' : (m : ℝ) ≠ 0 := hm0.ne'
  refine ⟨C * (2 / m), mul_nonneg hC (by positivity), fun r R hr hrR ρ x hρ => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hle : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hR2 : 0 < R ^ 2 := hr2.trans_le hle
  have h0 : (0 : ℝ) ∉ Set.uIcc (r ^ 2) (R ^ 2) := by
    rw [Set.uIcc_of_le hle]
    exact fun h => (not_le.mpr hr2) h.1
  set p : ℝ := -(((2 : ℕ) : ℝ) + m) / 2 with hp
  have hp1 : p + 1 = -(m : ℝ) / 2 := by
    rw [hp]
    push_cast
    ring
  have hpne : p ≠ -1 := fun h => by
    rw [h] at hp1
    linarith
  have he0 : 0 ≤ Real.exp (-ρ ^ 2 / (8 * R ^ 2)) := (Real.exp_pos _).le
  have hg : IntegrableOn (fun t : ℝ => C * t ^ p * Real.exp (-ρ ^ 2 / (8 * R ^ 2)))
      (Ioc (r ^ 2) (R ^ 2)) :=
    (Integrable.const_mul (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := p)
      (Or.inr h0)).1 C).mul_const _
  have hpt : ∀ t ∈ Ioc (r ^ 2) (R ^ 2), ‖iteratedFDeriv ℝ m (euclideanHeatKernel t) x‖ ≤
      C * t ^ p * Real.exp (-ρ ^ 2 / (8 * R ^ 2)) := by
    intro t ht
    have ht0 : 0 < t := hr2.trans ht.1
    refine (hb t ht0 x).trans ?_
    have h1 : Real.exp (-euclideanSq x / (8 * t)) ≤ Real.exp (-ρ ^ 2 / (8 * R ^ 2)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have h2 : ρ ^ 2 / (8 * R ^ 2) ≤ ρ ^ 2 / (8 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg ρ) (by linarith) (by linarith [ht.2])
      have h3 : ρ ^ 2 / (8 * t) ≤ euclideanSq x / (8 * t) :=
        div_le_div_of_nonneg_right hρ (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
  rw [p427_iteratedFDeriv_heatPotential hr hrR m]
  refine (norm_integral_le_of_norm_le hg
    (ae_restrict_of_forall_mem measurableSet_Ioc hpt)).trans ?_
  have hrm : (r ^ 2) ^ (-(m : ℝ) / 2) = r⁻¹ ^ m := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  have hdiv : ∀ a b : ℝ, (a - b) / (-(m : ℝ) / 2) = 2 / m * (b - a) := fun a b => by
    field_simp
    ring
  have hq0 : 0 ≤ (R ^ 2) ^ (-(m : ℝ) / 2) := Real.rpow_nonneg hR2.le _
  have hcalc : ∫ t in Ioc (r ^ 2) (R ^ 2), C * t ^ p * Real.exp (-ρ ^ 2 / (8 * R ^ 2)) =
      C * Real.exp (-ρ ^ 2 / (8 * R ^ 2)) *
        (2 / m * (r⁻¹ ^ m - (R ^ 2) ^ (-(m : ℝ) / 2))) := by
    rw [← intervalIntegral.integral_of_le hle]
    have hf : (fun t : ℝ => C * t ^ p * Real.exp (-ρ ^ 2 / (8 * R ^ 2))) =
        fun t => (C * Real.exp (-ρ ^ 2 / (8 * R ^ 2))) * t ^ p := by
      funext t
      ring
    rw [hf, intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hpne, h0⟩), hp1, hdiv,
      hrm]
  rw [hcalc]
  have h2m : 0 ≤ 2 / (m : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC he0) h2m) hq0]

/-! ## (4.155) -/

/-- The map `φ ↦ (φ(eᵢ))ᵢ` from linear forms to vectors: `∇f = E ∘ Df`. -/
def p427GradEval (d : ℕ) : (Vec d →L[ℝ] ℝ) →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (unitVector i)

theorem p427_gradient_eq (f : Vec d → ℝ) : gradient f = ⇑(p427GradEval d) ∘ fderiv ℝ f := by
  funext x i
  rfl

/-- **(4.155)** (AKM 11789-11798), `d = 2`: if `η` satisfies (4.152) on `A`,
`‖∇^j η‖ ≤ B ρ⁻ʲ` for `j ≤ m` (in the print `ρ = r 2^k`), and `|y| ≥ ρ'` on `A`, then
`‖∇^m (η ∇H)‖ ≤ C r^{-(m+1)} exp(-ρ'²/(8R²))` on `A`. -/
theorem estimate_4_155 (m : ℕ) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r R ρ ρ' : ℝ, 0 < r → r ≤ R → r ≤ ρ → ∀ η : Vec 2 → ℝ, ContDiff ℝ ∞ η →
      ∀ A : Set (Vec 2), (∀ j ≤ m, ∀ y ∈ A, ‖iteratedFDeriv ℝ j η y‖ ≤ B * ρ⁻¹ ^ j) →
        (∀ y ∈ A, ρ' ^ 2 ≤ euclideanSq y) → ∀ x ∈ A,
          ‖iteratedFDeriv ℝ m (fun y => η y • gradient (p427HeatPotential r R) y) x‖ ≤
            C * r⁻¹ ^ (m + 1) * Real.exp (-ρ' ^ 2 / (8 * R ^ 2)) := by
  choose C hC0 hC using fun k : ℕ =>
    p427_norm_iteratedFDeriv_heatPotential_le (k + 1) (by omega)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * C (m - j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hC0 _)
  refine ⟨(∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * C (m - j)) * max B 0 *
    ‖p427GradEval 2‖, mul_nonneg (mul_nonneg hS0 (le_max_right _ _))
      (ContinuousLinearMap.opNorm_nonneg _), ?_⟩
  intro r R ρ ρ' hr hrR hrρ η hη A hηb hA x hx
  have hH := p427_contDiff_heatPotential (d := 2) hr hrR
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (p427HeatPotential (d := 2) r R)) :=
    hH.fderiv_right (m := ∞) le_rfl
  have hg : ContDiff ℝ ∞ (gradient (p427HeatPotential (d := 2) r R)) := by
    rw [p427_gradient_eq]
    exact (p427GradEval 2).contDiff.comp hfd
  have hrinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hρ0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (hr.le.trans hrρ)
  have hρr : ρ⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrρ
  have hBp0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
  refine (norm_iteratedFDeriv_smul_le hη hg x (n := m) (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j η x‖ *
          ‖iteratedFDeriv ℝ (m - j) (gradient (p427HeatPotential r R)) x‖ ≤
        (m.choose j : ℝ) * C (m - j) * (max B 0 * ‖p427GradEval 2‖ *
          (r⁻¹ ^ (m + 1) * Real.exp (-ρ' ^ 2 / (8 * R ^ 2)))) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : ‖iteratedFDeriv ℝ j η x‖ ≤ max B 0 * r⁻¹ ^ j :=
      (hηb j hj' x hx).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hρ0 hρr j)
        (pow_nonneg hρ0 _) hBp0)
    have h2 : ‖iteratedFDeriv ℝ (m - j) (gradient (p427HeatPotential r R)) x‖ ≤
        ‖p427GradEval 2‖ * (C (m - j) * r⁻¹ ^ (m - j + 1) *
          Real.exp (-ρ' ^ 2 / (8 * R ^ 2))) := by
      rw [p427_gradient_eq]
      refine ((p427GradEval 2).norm_iteratedFDeriv_comp_left (x := x) (n := m - j)
        hfd.contDiffAt (WithTop.coe_le_coe.mpr le_top)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _)
      rw [norm_iteratedFDeriv_fderiv]
      exact hC (m - j) r R hr hrR ρ' x (hA x hx)
    have hpow : r⁻¹ ^ j * r⁻¹ ^ (m - j + 1) = r⁻¹ ^ (m + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j η x‖ *
          ‖iteratedFDeriv ℝ (m - j) (gradient (p427HeatPotential r R)) x‖
        ≤ (m.choose j : ℝ) * (max B 0 * r⁻¹ ^ j) * (‖p427GradEval 2‖ *
            (C (m - j) * r⁻¹ ^ (m - j + 1) * Real.exp (-ρ' ^ 2 / (8 * R ^ 2)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hBp0 (pow_nonneg hrinv _)))
      _ = _ := by
          rw [← hpow]
          ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

/-! ## (4.155^ā) -/

theorem p427_gradient_const_mul (c : ℝ) {g : Vec d → ℝ} {y : Vec d}
    (hg : DifferentiableAt ℝ g y) : gradient (fun z => c * g z) y = c • gradient g y := by
  funext i
  simp only [gradient, coordinateDerivative, fderiv_const_mul hg, Pi.smul_apply,
    _root_.smul_apply, smul_eq_mul]

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 3: **(4.155^ā)**. The field `η_k^ā ∇H^ā` of the
metric of `ā` is `y ↦ D⁻¹Q⁻ᵀ (η_k ∇H)(Q⁻¹y)`, so the printed bound (4.155) (`estimate_4_155`)
transfers by `x = Q y`: on `Q A_k`,
`‖∇^m (η_k^ā ∇H^ā)‖ ≤ ‖D⁻¹Q⁻ᵀ‖ · C r^{-(m+1)} exp(-ρ'²/(8R²)) · ‖Q⁻¹‖^m`. -/
theorem estimate_4_155_adapted (m : ℕ) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Q : Mat 2) (r R ρ ρ' : ℝ), 0 < r → r ≤ R → r ≤ ρ → ∀ η : Vec 2 → ℝ, ContDiff ℝ ∞ η →
      ∀ A : Set (Vec 2), (∀ j ≤ m, ∀ y ∈ A, ‖iteratedFDeriv ℝ j η y‖ ≤ B * ρ⁻¹ ^ j) →
        (∀ y ∈ A, ρ' ^ 2 ≤ euclideanSq y) → ∀ x : Vec 2, Q⁻¹ *ᵥ x ∈ A →
          ‖iteratedFDeriv ℝ m (fun y => p427StepCutoff Q η y •
              gradient (p427AdaptedHeatPotential Q r R) y) x‖ ≤
            ‖p427MulVecCLM (|Q.det|⁻¹ • (Q⁻¹).transpose)‖ *
              (C * r⁻¹ ^ (m + 1) * Real.exp (-ρ' ^ 2 / (8 * R ^ 2)) *
                ‖p427MulVecCLM Q⁻¹‖ ^ m) := by
  obtain ⟨C, hC0, hC⟩ := estimate_4_155 m B
  refine ⟨C, hC0, fun Q r R ρ ρ' hr hrR hrρ η hη A hηb hA x hx => ?_⟩
  have hH := p427_contDiff_heatPotential (d := 2) hr hrR
  have hdiff : Differentiable ℝ (p427HeatPotential (d := 2) r R) := hH.differentiable (by simp)
  have hg : ContDiff ℝ ∞ (gradient (p427HeatPotential (d := 2) r R)) := by
    rw [p427_gradient_eq]
    exact (p427GradEval 2).contDiff.comp (hH.fderiv_right (m := ∞) le_rfl)
  have e : (fun y => p427StepCutoff Q η y • gradient (p427AdaptedHeatPotential Q r R) y) =
      fun y => (|Q.det|⁻¹ • (Q⁻¹).transpose) *ᵥ
        (η (Q⁻¹ *ᵥ y) • gradient (p427HeatPotential r R) (Q⁻¹ *ᵥ y)) := by
    funext y
    have hHa : p427AdaptedHeatPotential Q r R =
        fun z => |Q.det|⁻¹ * p427HeatPotential r R (Q⁻¹ *ᵥ z) :=
      funext fun z => p427AdaptedHeatPotential_eq Q r R z
    have hd : DifferentiableAt ℝ (fun z => p427HeatPotential (d := 2) r R (Q⁻¹ *ᵥ z)) y :=
      (hdiff.comp (p427MulVecCLM Q⁻¹).differentiable) y
    rw [hHa, p427_gradient_const_mul _ hd, p427_gradient_comp_mulVec Q⁻¹ hdiff]
    funext i
    simp only [p427StepCutoff, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact norm_iteratedFDeriv_adapted_le (|Q.det|⁻¹ • (Q⁻¹).transpose) Q⁻¹ (hη.smul hg)
    (fun y hy => hC r R ρ ρ' hr hrR hrρ η hη A hηb hA y hy) hx

end QSH
