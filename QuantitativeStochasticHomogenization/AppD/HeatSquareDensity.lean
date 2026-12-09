import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional

/-!
# Appendix D: Proposition D.2 for `α ∈ ℕ`, the reduction to `α = 0` and the density step

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Proposition D.2 for `α ∈ ℕ` (AKM.txt 29323-29333): "We may assume without
loss of generality that `α = 0`. That is, it suffices to show that for every `k ∈ ℕ \ {0}`, there
exists `C(k, q, d) < ∞` such that for every `f ∈ L^q(ℝ^d)`,
`(∫_{ℝ^d} (∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)(x)|² dt/t)^{q/2} dx)^{1/q} ≤ C ‖f‖_{L^q(ℝ^d)}` (D.8).
Indeed, for general `α ∈ ℕ`, we obtain the desired inequality from (D.8) and the fact that
`∇^k(Φ(t, ·) ∗ f) = ∇^{k-α}(Φ(t, ·) ∗ ∇^α f)`. By density, it is enough to prove the estimate (D.8)
for a compactly supported smooth function `f`."

This file proves the two sentences after (D.8):
* **density** (`heatSquare_lq_le_of_smooth`): (D.8) with a constant `C` for every compactly
  supported smooth `f` gives (D.8) with the same `C` for every `f ∈ L^q(ℝ^d)`. For a smooth
  compactly supported approximation `f_n → f` in `L^q`, `∇^k Φ(t, ·) ∗ f_n → ∇^k Φ(t, ·) ∗ f`
  pointwise for `t > 0` (Hölder's inequality, `tendsto_heatGradSq_of_tendsto_eLpNorm`), and
  Fatou's lemma in `t` and then in `x` passes the estimate to the limit;
* **the reduction to `α = 0`** (`heatSquare_lq_le_of_sobolev`): (D.8) with `k - α` in place of `k`
  for every `f ∈ L^q` gives (D.3) for `u ∈ W^{α,q}(ℝ^d)`, by the identity
  `|∇^k Φ(t, ·) ∗ u|² = ∑_{|w| = α} |∇^{k-α} Φ(t, ·) ∗ ∂_w u|²` (`heatGradSq_add_eq_of_memLp`)
  and the triangle inequality in `L^q`.

`[u]_{W^{α,q}(ℝ^d)} = ‖∇^α u‖_{L^q(ℝ^d)}` is `sobolevSeminormLp`, with `|∇^α u|` the Euclidean
norm of the tensor of the `α`-th weak derivatives; for `α = 0` it is `‖u‖_{L^q(ℝ^d)}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The seminorm `[u]_{W^{α,q}(ℝ^d)} = ‖∇^α u‖_{L^q(ℝ^d)} = (∫ |∇^α u|^q)^{1/q}`, for `u` given with
its weak derivatives `g w = ∂_{w₁} ⋯ ∂_{w_α} u`, `|∇^α u|² = ∑_{|w| = α} |g w|²`. For `α = 0`,
`[u]_{W^{0,q}(ℝ^d)} = ‖g []‖_{L^q(ℝ^d)}`. -/
def sobolevSeminormLp (α : ℕ) (q : ℝ) (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (∑ v : Fin α → Fin d, g (List.ofFn v) x ^ 2) ^ (q / 2)) ^ (1 / q)

/-! ## Measurability -/

/-- `x ↦ ∫_0^∞ t^j |∇^k Φ(t, ·) ∗ g|²(x) dt/t` is measurable. -/
theorem measurable_lintegral_heatGradSq (j k : ℕ) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    Measurable fun x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ j / t) *
      ENNReal.ofReal (heatGradSq k t g x) := by
  obtain ⟨H, hHm, hH⟩ := exists_measurable_heatGradSq k hg
  have hm : Measurable (fun p : Vec d × ℝ =>
      ENNReal.ofReal (p.2 ^ j / p.2) * ENNReal.ofReal (H (p.2, p.1))) :=
    ((measurable_snd.pow_const _).div measurable_snd).ennreal_ofReal.mul
      (hHm.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
  have heq : (fun x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ j / t) *
      ENNReal.ofReal (heatGradSq k t g x)) = fun x => ∫⁻ t in Ioi 0,
      ENNReal.ofReal (t ^ j / t) * ENNReal.ofReal (H (t, x)) :=
    funext fun x => setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hH t ht x]
  rw [heq]
  exact hm.lintegral_prod_right'

/-- `t ↦ t^j |∇^k Φ(t, ·) ∗ g|²(x) / t` is a.e.-measurable on `(0, ∞)`. -/
theorem aemeasurable_heatGradSq_time (j k : ℕ) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) (x : Vec d) :
    AEMeasurable (fun t => ENNReal.ofReal (t ^ j / t) * ENNReal.ofReal (heatGradSq k t g x))
      (volume.restrict (Ioi 0)) := by
  obtain ⟨H, hHm, hH⟩ := exists_measurable_heatGradSq k hg
  have hm : Measurable fun t => ENNReal.ofReal (t ^ j / t) * ENNReal.ofReal (H (t, x)) :=
    ((measurable_id.pow_const j).div measurable_id).ennreal_ofReal.mul
      (hHm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  refine hm.aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  simp only [hH t ht x]

/-! ## Pointwise convergence of the heat flow under `L^q` convergence -/

/-- **Hölder's inequality for the convolution**: for a bounded integrable continuous kernel `K`,
`F n → f` in `L^q` (`q > 1`) gives `K ∗ F n → K ∗ f` at every point. -/
theorem tendsto_kconv_of_tendsto_eLpNorm {K : Vec d → ℝ} (hK : Integrable K) (hKc : Continuous K)
    {B : ℝ} (hKB : ∀ z, |K z| ≤ B) {q : ℝ} (hq : 1 < q) {f : Vec d → ℝ} {F : ℕ → Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hF : ∀ n, MemLp (F n) (ENNReal.ofReal q) volume)
    (hlim : Tendsto (fun n => eLpNorm (F n - f) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (x : Vec d) :
    Tendsto (fun n => kconv K (F n) x) atTop (𝓝 (kconv K f x)) := by
  set q' := Real.conjExponent q with hq'
  have hpq : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hq'1 : 1 < q' := hpq.lt
  have hq0 : 0 < q := by linarith
  set Kx : Vec d → ℝ := fun y => K (x - y) with hKx
  have hKxi : Integrable Kx := hK.comp_sub_left x
  have hKxc : Continuous Kx := hKc.comp (continuous_const.sub continuous_id)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hKB 0)
  set A : ℝ≥0∞ := (∫⁻ y, ‖Kx y‖ₑ ^ q') ^ (1 / q') with hA
  have hAtop : A ≠ ⊤ := by
    have hle : ∫⁻ y, ‖Kx y‖ₑ ^ q' ≤ ∫⁻ y, ENNReal.ofReal B ^ (q' - 1) * ‖Kx y‖ₑ := by
      refine lintegral_mono fun y => ?_
      have hb : ‖Kx y‖ₑ ≤ ENNReal.ofReal B := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hKB _)
      calc ‖Kx y‖ₑ ^ q' = ‖Kx y‖ₑ ^ (q' - 1) * ‖Kx y‖ₑ ^ (1 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
        _ ≤ ENNReal.ofReal B ^ (q' - 1) * ‖Kx y‖ₑ := by
            rw [ENNReal.rpow_one]
            gcongr
    have hfin : ∫⁻ y, ‖Kx y‖ₑ ^ q' ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hle
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        ENNReal.ofReal_ne_top)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
        hKxi.hasFiniteIntegral.ne
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hint : ∀ {h : Vec d → ℝ}, MemLp h (ENNReal.ofReal q) volume →
      Integrable (fun y => Kx y * h y) := fun hh =>
    integrable_mul_of_bound_of_memLp hq.le hKxi hKxc (fun z => hKB (x - z)) hh
  have hbound : ∀ n, edist (kconv K (F n) x) (kconv K f x) ≤
      A * eLpNorm (F n - f) (ENNReal.ofReal q) volume := by
    intro n
    have hdiff : kconv K (F n) x - kconv K f x = ∫ y, Kx y * (F n - f) y := by
      rw [kconv_apply, kconv_apply, ← integral_sub (hint (hF n)) (hint hf)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [hKx, mul_sub])
    have hFf : AEStronglyMeasurable (F n - f) volume :=
      (hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [edist_eq_enorm_sub, hdiff, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hFf, ENNReal.toReal_ofReal hq0.le]
    calc ‖∫ y, Kx y * (F n - f) y‖ₑ ≤ ∫⁻ y, ‖Kx y * (F n - f) y‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ((fun y => ‖Kx y‖ₑ) * fun y => ‖(F n - f) y‖ₑ) y :=
          lintegral_congr fun y => by simp only [Pi.mul_apply, enorm_mul]
      _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
          hKxc.aestronglyMeasurable.enorm hFf.enorm
  have h0 : Tendsto (fun n => A * eLpNorm (F n - f) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hAtop)
  rw [tendsto_iff_edist_tendsto_0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    hbound

/-- `F n → f` in `L^q` (`q > 1`) gives `|∇^k Φ(t, ·) ∗ F n|²(x) → |∇^k Φ(t, ·) ∗ f|²(x)` for
`t > 0` and every `x`. -/
theorem tendsto_heatGradSq_of_tendsto_eLpNorm (k : ℕ) {t : ℝ} (ht : 0 < t) {q : ℝ} (hq : 1 < q)
    {f : Vec d → ℝ} {F : ℕ → Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume)
    (hF : ∀ n, MemLp (F n) (ENNReal.ofReal q) volume)
    (hlim : Tendsto (fun n => eLpNorm (F n - f) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (x : Vec d) :
    Tendsto (fun n => heatGradSq k t (F n) x) atTop (𝓝 (heatGradSq k t f x)) := by
  unfold heatGradSq
  refine tendsto_finsetSum _ fun w _ => ?_
  obtain ⟨B, -, hB⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht (List.ofFn w)
  exact (tendsto_kconv_of_tendsto_eLpNorm (integrable_heatKernelDeriv ht _)
    (continuous_heatKernelDeriv t _) hB hq hf hF hlim x).pow 2

/-! ## The density step -/

/-- `(∫ ‖f‖^q)^{1/q} = ‖f‖_{L^q}`. -/
theorem lintegral_enorm_rpow_one_div_eq_eLpNorm {q : ℝ} (hq0 : 0 < q) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) = eLpNorm f (ENNReal.ofReal q) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq0.le]

/-- **The density step after (D.8)**: if (D.8),
`(∫_{ℝ^d} (∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)(x)|² dt/t)^{q/2} dx)^{1/q} ≤ C ‖f‖_{L^q(ℝ^d)}`,
holds for every compactly supported smooth `f`, then it holds with the same `C` for every
`f ∈ L^q(ℝ^d)`. -/
theorem heatSquare_lq_le_of_smooth (k : ℕ) {q C : ℝ} (hq : 1 < q)
    (hC : ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q))
    (f : Vec d → ℝ) (hf : MemLp f (ENNReal.ofReal q) volume) :
    (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
        ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
      ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  choose F hFc hFs hFle using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp1 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hFm : ∀ n, MemLp (F n) (ENNReal.ofReal q) volume := fun n =>
    (hFs n).continuous.memLp_of_hasCompactSupport (hFc n)
  have hlim : Tendsto (fun n => eLpNorm (F n - f) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun n => ?_
    rw [eLpNorm_sub_comm]
    exact hFle n
  set I : (Vec d → ℝ) → Vec d → ℝ≥0∞ := fun g x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
    ENNReal.ofReal (heatGradSq k t g x) with hI
  -- Fatou's lemma in `t`
  have hIx : ∀ x, I f x ≤ liminf (fun n => I (F n) x) atTop := by
    intro x
    calc I f x = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t (F n) x)) atTop := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have h := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_heatGradSq_of_tendsto_eLpNorm k ht hq hf hFm hlim x))
            (Or.inr (ENNReal.ofReal_ne_top (r := t ^ k / t)))
          exact h.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n =>
          aemeasurable_heatGradSq_time k k (hFm n).aestronglyMeasurable x
  have hIq : ∀ x, I f x ^ (q / 2) ≤ liminf (fun n => I (F n) x ^ (q / 2)) atTop := by
    intro x
    have h := (ENNReal.orderIsoRpow (q / 2) (by positivity)).liminf_apply
      (u := fun n => I (F n) x) (f := atTop)
    simp only [ENNReal.orderIsoRpow_apply] at h
    rw [← h]
    exact ENNReal.rpow_le_rpow (hIx x) (by positivity)
  -- Fatou's lemma in `x`
  have hL : ∫⁻ x, I f x ^ (q / 2) ≤ liminf (fun n => ∫⁻ x, I (F n) x ^ (q / 2)) atTop :=
    (lintegral_mono hIq).trans (lintegral_liminf_le' fun n =>
      ((measurable_lintegral_heatGradSq k k (hFm n).aestronglyMeasurable).pow_const _).aemeasurable)
  set b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal C * (eLpNorm f (ENNReal.ofReal q) volume +
    eLpNorm (F n - f) (ENNReal.ofReal q) volume) with hb
  have hblim : Tendsto b atTop (𝓝 (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume)) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hlim)
      (Or.inr ENNReal.ofReal_ne_top)
  have hLn : ∀ n, ∫⁻ x, I (F n) x ^ (q / 2) ≤ b n ^ q := by
    intro n
    have h := hC (F n) (hFs n) (hFc n)
    rw [lintegral_enorm_rpow_one_div_eq_eLpNorm hq0 (hFm n).aestronglyMeasurable] at h
    have hsplit : eLpNorm (F n) (ENNReal.ofReal q) volume ≤ eLpNorm f (ENNReal.ofReal q) volume +
        eLpNorm (F n - f) (ENNReal.ofReal q) volume := by
      have h' := eLpNorm_add_le (f := f) (g := F n - f) (μ := volume) hp1
      rwa [add_sub_cancel] at h'
    have h2 := ENNReal.rpow_le_rpow (h.trans (mul_le_mul' le_rfl hsplit)) hq0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h2
  have hfin : ∫⁻ x, I f x ^ (q / 2) ≤
      (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume) ^ q := by
    refine hL.trans ?_
    calc liminf (fun n => ∫⁻ x, I (F n) x ^ (q / 2)) atTop ≤ liminf (fun n => b n ^ q) atTop :=
          liminf_le_liminf (Eventually.of_forall hLn)
      _ = _ := ((ENNReal.continuous_rpow_const.tendsto _).comp hblim).liminf_eq
  rw [lintegral_enorm_rpow_one_div_eq_eLpNorm hq0 hf.aestronglyMeasurable]
  calc _ ≤ ((ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hfin (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-! ## The reduction to `α = 0` -/

/-- For `φ ≥ 0` measurable, `‖φ^{1/2}‖_{L^q} = (∫ φ^{q/2})^{1/q}`. -/
theorem eLpNorm_rpow_half_eq {q : ℝ} (hq0 : 0 < q) {φ : Vec d → ℝ≥0∞} (hφ : Measurable φ) :
    eLpNorm (fun x => φ x ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) volume =
      (∫⁻ x, φ x ^ (q / 2)) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top (hφ.pow_const _).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [enorm_eq_self, ← ENNReal.rpow_mul]
  ring_nf

/-- **The reduction to `α = 0`**: if (D.8) holds with `k - α` in place of `k` and a constant `C`
for every `f ∈ L^q(ℝ^d)`, then (D.3) holds for every `u ∈ W^{α,q}(ℝ^d)`:
`(∫_{ℝ^d} (∫_0^∞ t^{k-α} |∇^k Φ(t, ·) ∗ u(x)|² dt/t)^{q/2} dx)^{1/q} ≤ d^α C [u]_{W^{α,q}(ℝ^d)}`,
by `∇^k(Φ(t, ·) ∗ u) = ∇^{k-α}(Φ(t, ·) ∗ ∇^α u)` (`heatGradSq_add_eq_of_memLp`). -/
theorem heatSquare_lq_le_of_sobolev {α k : ℕ} (hαk : α ≤ k) {q C : ℝ} (hq : 1 < q)
    (hD8 : ∀ f : Vec d → ℝ, MemLp f (ENNReal.ofReal q) volume →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (k - α) / t) *
          ENNReal.ofReal (heatGradSq (k - α) t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q))
    (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ) (hS : IsSobolevFamilyLp q α u g) :
    (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (k - α) / t) *
        ENNReal.ofReal (heatGradSq k t u x)) ^ (q / 2)) ^ (1 / q) ≤
      ENNReal.ofReal ((Fintype.card (Fin α → Fin d) : ℝ) * C) * sobolevSeminormLp α q g := by
  obtain ⟨n, rfl⟩ : ∃ n, k = α + n := ⟨k - α, by omega⟩
  rw [Nat.add_sub_cancel_left] at hD8 ⊢
  have hq0 : 0 < q := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hgv : ∀ v : Fin α → Fin d, MemLp (g (List.ofFn v)) (ENNReal.ofReal q) volume := fun v =>
    hS.memLp _ (by simp)
  set J : (Fin α → Fin d) → Vec d → ℝ≥0∞ := fun v x => ∫⁻ t in Ioi 0,
    ENNReal.ofReal (t ^ n / t) * ENNReal.ofReal (heatGradSq n t (g (List.ofFn v)) x) with hJ
  have hJm : ∀ v, Measurable (J v) := fun v =>
    measurable_lintegral_heatGradSq n n (hgv v).aestronglyMeasurable
  have hsum : ∀ x, ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ n / t) *
      ENNReal.ofReal (heatGradSq (α + n) t u x) = ∑ v, J v x := by
    intro x
    rw [← lintegral_finsetSum' _ fun v _ =>
      aemeasurable_heatGradSq_time n n (hgv v).aestronglyMeasurable x]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [heatGradSq_add_eq_of_memLp hq.le hS ht n x, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      heatGradSq_nonneg _ _ _ _, Finset.mul_sum]
  set S : ℝ≥0∞ := sobolevSeminormLp α q g with hSdef
  -- each `‖∂_w u‖_{L^q}` is at most `[u]_{W^{α,q}}`
  have hgS : ∀ v : Fin α → Fin d, (∫⁻ x, ‖g (List.ofFn v) x‖ₑ ^ q) ^ (1 / q) ≤ S := by
    intro v
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    have he : ‖g (List.ofFn v) x‖ₑ ^ q = ENNReal.ofReal (g (List.ofFn v) x ^ 2) ^ (q / 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      ring_nf
    rw [he]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Finset.single_le_sum
      (f := fun v : Fin α → Fin d => g (List.ofFn v) x ^ 2) (fun v _ => sq_nonneg _)
      (Finset.mem_univ v))) (by positivity)
  have hJv : ∀ v, eLpNorm (fun x => J v x ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C * S := by
    intro v
    rw [eLpNorm_rpow_half_eq hq0 (hJm v)]
    exact (hD8 _ (hgv v)).trans (mul_le_mul' le_rfl (hgS v))
  have hmeasL : Measurable fun x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ n / t) *
      ENNReal.ofReal (heatGradSq (α + n) t u x) :=
    measurable_lintegral_heatGradSq n (α + n) (hS.nil ▸ hS.memLp [] (by simp)).aestronglyMeasurable
  rw [← eLpNorm_rpow_half_eq hq0 hmeasL]
  calc eLpNorm (fun x => (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ n / t) *
        ENNReal.ofReal (heatGradSq (α + n) t u x)) ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) volume
      ≤ eLpNorm (∑ v, fun x => J v x ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) volume := by
        refine eLpNorm_mono_enorm ((hmeasL.pow_const _).aestronglyMeasurable) fun x => ?_
        rw [enorm_eq_self, enorm_eq_self, hsum x, Finset.sum_apply]
        exact Finset.le_sum_of_subadditive (fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ))
          (ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
          (fun a b => ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)) _ _
    _ ≤ ∑ v, eLpNorm (fun x => J v x ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) volume :=
        eLpNorm_sum_le hp1
    _ ≤ ∑ _v : Fin α → Fin d, ENNReal.ofReal C * S := Finset.sum_le_sum fun v _ => hJv v
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end QSH
