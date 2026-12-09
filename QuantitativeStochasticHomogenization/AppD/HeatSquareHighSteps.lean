import QuantitativeStochasticHomogenization.AppD.HeatSquareLow
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceIntegral

/-!
# Proposition D.2, Step 3: the comparison step (D.15)

The book's Step 3 of the proof of Proposition D.2 bounds `|∇^k v(t)|²` by
`Φ(t/2) ∗ |∇^k v(t/2)|²` (display (D.15)), since `|∇^k v|²` is a subsolution of the heat
equation: `(∂_t − Δ)|∇^k v|² = −2|∇^{k+1} v|² ≤ 0`. We write out the comparison principle on the
whole space for this subsolution, by the duality computation
`d/ds ∫ Φ(t − s, x − y) w(s, y) dy = ∫ Φ(t − s, x − y) (∂_s − Δ) w(s, y) dy ≤ 0` on `(t₀, t)`,
and apply it with `t₀ = t/2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The heat kernel has unit mass around any center. -/
theorem integral_euclideanHeatKernel_sub_eq_one {s : ℝ} (hs : 0 < s) (z : Vec d) :
    ∫ x, euclideanHeatKernel s (x - z) = 1 := by
  rw [integral_sub_right_eq_self (fun x => euclideanHeatKernel s x) z,
    integral_euclideanHeatKernel hs]

/-- **Comparison principle (whole space, bounded smooth subsolutions)**, for the subsolution
`w = u²` of a heat flow `u = Φ(·) ∗ ψ`, `ψ` smooth and compactly supported:
`(∂_s − Δ) u² = −2|∇u|² ≤ 0`, so for `t₀ < t`,
`u(t, z)² ≤ ∫ Φ(t − t₀, x − z) u(t₀, x)² dx`.

The function `s ↦ ∫ Φ(t − s, x − z) u(s, x)² dx` has derivative
`∫ Φ(t − s, x − z) (∂_s − Δ) u(s, x)² dx = −2 ∫ Φ(t − s, x − z) |∇u(s, x)|² dx ≤ 0` on `(t₀, t)`
(`hasDerivAt_integral_heatKernel_heatSmooth_variance`, integrated in
`integral_heatVariance_energy_of_pos`), so it is nonincreasing there, and it tends to `u(t, z)²`
as `s → t`. -/
theorem heatSmooth_sq_le_backward_average {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) (z : Vec d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    heatSmooth t ψ z ^ 2 ≤ ∫ x, euclideanHeatKernel (t - t₀) (x - z) * heatSmooth t₀ ψ x ^ 2 := by
  set F : ℝ → ℝ := fun s => ∫ x, euclideanHeatKernel (t - s) (x - z) * heatSmooth s ψ x ^ 2
    with hF
  have hmono : ∀ s ∈ Ico t₀ t, F s ≤ F t₀ := by
    intro s hs
    have h := integral_heatVariance_energy_of_pos ht₀ hs.1 hs.2 z hψ
    have hnn : 0 ≤ ∫ τ in t₀..s, ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (t - τ)) x *
        heatSmooth τ (coordinateDerivative j ψ) x ^ 2 :=
      intervalIntegral.integral_nonneg hs.1 fun τ _ => Finset.sum_nonneg fun j _ =>
        integral_nonneg fun x => mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _)
    simp only [hF]
    linarith
  set G : ℝ → ℝ := fun s => ∫ x, euclideanHeatKernel (t - s) (x - z) * heatSmooth t ψ x ^ 2
    with hG
  have hs : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝 (t - t)) :=
        ((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
      rwa [sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      exact sub_pos.mpr hs
  have hGlim : Tendsto G (𝓝[<] t) (𝓝 (heatSmooth t ψ z ^ 2)) :=
    (tendsto_heatSmooth_sq_zero (ht₀.trans ht) z hψ).comp hs
  obtain ⟨C, hC0, hC⟩ := exists_abs_heatSmooth_sq_sub_le hψ
  have hdiff : Tendsto (fun s => F s - G s) (𝓝[<] t) (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ => C * (t - s)) (𝓝[<] t) (𝓝 0) := by
      have h : Tendsto (fun s : ℝ => C * (t - s)) (𝓝[<] t) (𝓝 (C * (t - t))) :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto t).mono_left
          nhdsWithin_le_nhds
      rwa [sub_self, mul_zero] at h
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s := ht₀.trans hs.1
    have hi1 := integrable_heatKernel_heatSmooth_sq hts hs0 z hψ
    have hi2 := integrable_heatKernel_heatSmooth_sq hts (ht₀.trans ht) z hψ
    have hK : Integrable (fun x => euclideanHeatKernel (t - s) (x - z) * (C * (t - s))) :=
      ((integrable_euclideanHeatKernel (d := d) hts).comp_sub_right z).mul_const _
    rw [hF, hG, ← integral_sub hi1 hi2]
    calc ‖∫ x, (euclideanHeatKernel (t - s) (x - z) * heatSmooth s ψ x ^ 2 -
          euclideanHeatKernel (t - s) (x - z) * heatSmooth t ψ x ^ 2)‖
        ≤ ∫ x, euclideanHeatKernel (t - s) (x - z) * (C * (t - s)) := by
          refine norm_integral_le_of_norm_le hK (Eventually.of_forall fun x => ?_)
          have hk := euclideanHeatKernel_nonneg hts.le (x - z)
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hk, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hC hs0 hs.2.le x) hk
      _ = C * (t - s) := by
          rw [integral_mul_const, integral_euclideanHeatKernel_sub_eq_one hts, one_mul]
  have hFlim : Tendsto F (𝓝[<] t) (𝓝 (heatSmooth t ψ z ^ 2)) := by
    have h := hdiff.add hGlim
    simpa only [sub_add_cancel, zero_add] using h
  refine le_of_tendsto hFlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact hmono s ⟨hs.1.le, hs.2⟩

/-- **The comparison step (D.15)**: `|∇^k v(t, z)|² ≤ ∫ Φ(t − t₀, x − z) |∇^k v(t₀, x)|² dx` for
`0 < t₀ < t`, by the comparison principle `heatSmooth_sq_le_backward_average` applied to the
subsolution `|∇^k v|² = ∑_w (∂^w v)²` (each `∂^w v` solves the heat equation, so
`(∂_t − Δ)|∇^k v|² = −2|∇^{k+1} v|² ≤ 0`). -/
theorem heatGradSq_le_backward_average {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) (k : ℕ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) (z : Vec d) :
    heatGradSq k t f z ≤ ∫ x, euclideanHeatKernel (t - t₀) (x - z) * heatGradSq k t₀ f x := by
  have hts : 0 < t - t₀ := sub_pos.mpr ht
  have hsm : ∀ w : Fin k → Fin d,
      IsSmoothCompact ((List.ofFn w).reverse.foldr coordinateDerivative f) := fun w =>
    foldr_coordinateDerivative_smooth hf hcf _
  have hint : ∀ w : Fin k → Fin d, Integrable (fun x => euclideanHeatKernel (t - t₀) (x - z) *
      heatSmooth t₀ ((List.ofFn w).reverse.foldr coordinateDerivative f) x ^ 2) := fun w =>
    integrable_heatKernel_heatSmooth_sq hts ht₀ z (hsm w)
  simp only [heatGradSq, kconv_heatKernelDeriv_eq_heatSmooth hf hcf, Finset.mul_sum]
  rw [integral_finsetSum _ fun w _ => hint w]
  exact Finset.sum_le_sum fun w _ => heatSmooth_sq_le_backward_average ht₀ ht z (hsm w)

/-- **(D.15)**: `|∇^k v(t)|² ≤ Φ(t/2) ∗ |∇^k v(t/2)|²`, the comparison step at `t₀ = t/2`. -/
theorem heatGradSq_le_half_average {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) (k : ℕ) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    heatGradSq k t f z ≤ ∫ x, euclideanHeatKernel (t / 2) (x - z) * heatGradSq k (t / 2) f x := by
  have h := heatGradSq_le_backward_average hf hcf k (half_pos ht) (half_lt_self ht) z
  rwa [sub_half] at h

/-! ## The energy identity of Step 3

For heat flows `w = Φ ∗ φ` and `u = Φ ∗ g` of test functions, the book's identity
`t^k |∇w|² u = t^k ∇·(w∇w u + ½ w² ∇u) − ∂_t(½ t^k w² u) − 2 t^k w ∇w·∇u + (k/2) t^{k−1} w² u`
integrated over `(a, b] × ℝ^d`. -/

section Energy

theorem integrable_heatSmooth_of_integrable {b : ℝ} (hb : 0 < b) {h : Vec d → ℝ} (hh : Integrable h) :
    Integrable (heatSmooth b h) :=
  (integrable_euclideanHeatKernel hb).integrable_convolution _ hh

theorem IsSmoothCompact.exists_abs_le {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |ψ x| ≤ M := by
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hM' : ∀ x, |ψ x| ≤ M := fun x => by simpa only [Real.norm_eq_abs] using hM x
  exact ⟨M, (abs_nonneg _).trans (hM' 0), hM'⟩

theorem IsSmoothCompact.continuous_heatSmooth {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (t : ℝ) :
    Continuous (heatSmooth t ψ) :=
  continuous_heatSmooth_of_compact hψ.1 hψ.2 t

theorem IsSmoothCompact.differentiable_heatSmooth {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ)
    {t : ℝ} (ht : 0 < t) : Differentiable ℝ (heatSmooth t ψ) :=
  differentiable_kconv (integrable_euclideanHeatKernel ht).locallyIntegrable hψ

theorem IsSmoothCompact.laplacian {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    IsSmoothCompact (coordLaplacian ψ) :=
  ⟨contDiff_coordLaplacian hψ.1, hasCompactSupport_coordLaplacian hψ.2⟩

/-- A bounded measurable factor times a product of two heat flows of test functions is
integrable. -/
theorem integrable_mul_heatSmooth_mul {t : ℝ} (ht : 0 < t) {A F G : Vec d → ℝ}
    (hA : AEStronglyMeasurable A volume) {C : ℝ} (hC : ∀ x, |A x| ≤ C)
    (hF : IsSmoothCompact F) (hG : IsSmoothCompact G) :
    Integrable (fun x => A x * (heatSmooth t F x * heatSmooth t G x)) :=
  (integrable_kconv_mul (measurable_euclideanHeatKernel t)
    (lintegral_enorm_euclideanHeatKernel_ne_top ht) hF hG).bdd_mul hA
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem coordinateDerivative_mul_of_differentiable {A B : Vec d → ℝ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (fun y => A y * B y) x =
      coordinateDerivative j A x * B x + A x * coordinateDerivative j B x := by
  unfold coordinateDerivative
  rw [show (fun y => A y * B y) = A * B from rfl, fderiv_mul (hA x) (hB x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Integration by parts in one coordinate**. -/
theorem integral_mul_coordinateDerivative_of_differentiable {A B : Vec d → ℝ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (j : Fin d)
    (h1 : Integrable fun x => coordinateDerivative j A x * B x)
    (h2 : Integrable fun x => A x * coordinateDerivative j B x)
    (h3 : Integrable fun x => A x * B x) :
    ∫ x, A x * coordinateDerivative j B x = -∫ x, coordinateDerivative j A x * B x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (fun x _ => hA x)
    (fun x _ => hB x)

/-- The pointwise time derivative of `t^k u w²`. -/
theorem hasDerivAt_pow_mul_heatSmooth_mul_sq (k : ℕ) {t : ℝ} (ht : 0 < t) {φ g : Vec d → ℝ}
    (hφ : IsSmoothCompact φ) (hg : IsSmoothCompact g) (x : Vec d) :
    HasDerivAt (fun τ => τ ^ k * (heatSmooth τ g x * heatSmooth τ φ x ^ 2))
      ((k : ℝ) * t ^ (k - 1) * (heatSmooth t g x * heatSmooth t φ x ^ 2) +
        t ^ k * (heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2 +
          heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x))) t := by
  have hu := hasDerivAt_heatSmooth ht hg.1 hg.2 x
  have hw := hasDerivAt_heatSmooth ht hφ.1 hφ.2 x
  have h := (hasDerivAt_pow k t).mul (hu.mul (hw.pow 2))
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one, Pi.mul_apply, Pi.pow_apply]
  try ring

/-- The density `u |∇w|² = ∑ⱼ u (∂ⱼ w)²`. -/
def heatGradWeighted (t : ℝ) (φ g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ j, heatSmooth t g x * heatSmooth t (coordinateDerivative j φ) x ^ 2

/-- The density `w ∇w · ∇u = ∑ⱼ w (∂ⱼ w)(∂ⱼ u)`. -/
def heatCross (t : ℝ) (φ g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ j, heatSmooth t φ x * heatSmooth t (coordinateDerivative j φ) x *
    heatSmooth t (coordinateDerivative j g) x

/-- The heat flow of a test function is Lipschitz in time up to `t = 0`:
`|(Φ(a) ∗ ψ)(x) − ψ(x)| ≤ C a`. -/
theorem exists_abs_heatSmooth_sub_self_le {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → ∀ x, |heatSmooth a ψ x - ψ x| ≤ C * a := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_heatSmooth_sub_le hψ
  refine ⟨C, hC0, fun {a} ha x => ?_⟩
  have hlim : Tendsto (fun s => |heatSmooth a ψ x - heatSmooth s ψ x|) (𝓝[>] 0)
      (𝓝 |heatSmooth a ψ x - ψ x|) :=
    ((tendsto_const_nhds.sub (tendsto_heatSmooth_zero hψ.1.continuous hψ.2 x)).abs)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with s hs
  calc |heatSmooth a ψ x - heatSmooth s ψ x| ≤ C * (a - s) := hC hs.1 hs.2.le x
    _ ≤ C * a := by nlinarith [hs.1]

/-- A measurable function bounded on `(a, b] × ℝ^d` by an integrable function of `x` is integrable
there. -/
theorem integrable_of_window_bound {a b : ℝ} {H : ℝ × Vec d → ℝ} (hm : Measurable H)
    {B : Vec d → ℝ} (hB : Integrable B) (hHB : ∀ t ∈ Ioc a b, ∀ x, |H (t, x)| ≤ B x) :
    Integrable H ((volume.restrict (Ioc a b)).prod volume) := by
  refine ((integrable_const (1 : ℝ)).mul_prod hB).mono' hm.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc a b))
    (ν := (volume : Measure (Vec d)))).ae (ae_restrict_mem measurableSet_Ioc)] with p hp
  rw [Real.norm_eq_abs, one_mul]
  exact hHB p.1 hp p.2

theorem heatSmooth_nonneg {t : ℝ} (ht : 0 < t) {g : Vec d → ℝ} (hg0 : ∀ x, 0 ≤ g x) (x : Vec d) :
    0 ≤ heatSmooth t g x := by
  rw [heatSmooth_eq_integral]
  exact integral_nonneg fun y => mul_nonneg (euclideanHeatKernel_nonneg ht.le y) (hg0 _)

/-- `(0, ∞)` is the increasing union of the windows `(1/(n+1), n+1]`. -/
theorem Ioi_zero_eq_iUnion_Ioc :
    Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  ext t
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
    refine ⟨n, ?_, ?_⟩
    · have h1 : 1 / t < n + 1 := by linarith [le_max_right t (1 / t)]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ ht] at h1
      linarith
    · linarith [le_max_left t (1 / t)]
  · rintro ⟨n, hn, -⟩
    exact lt_trans (by positivity) hn

theorem monotone_Ioc_window :
    Monotone fun n : ℕ => Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := fun m n hmn =>
  Ioc_subset_Ioc (one_div_le_one_div_of_le (by positivity)
    (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith))
    (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith)

theorem tendsto_one_div_window :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩

section Space

variable {φ g : Vec d → ℝ} (hφ : IsSmoothCompact φ) (hg : IsSmoothCompact g)
include hφ hg

theorem integrable_heatGradWeighted {t : ℝ} (ht : 0 < t) :
    Integrable (heatGradWeighted t φ g) := by
  obtain ⟨M, -, hM⟩ := hg.exists_abs_le
  unfold heatGradWeighted
  refine integrable_finsetSum _ fun j _ => ?_
  have h := integrable_mul_heatSmooth_mul ht (hg.continuous_heatSmooth t).aestronglyMeasurable
    (fun x => abs_heatSmooth_le_of_abs_le ht hM x) (hφ.coordinateDerivative j)
    (hφ.coordinateDerivative j)
  convert h using 2 with x
  ring

theorem integrable_heatCross {t : ℝ} (ht : 0 < t) : Integrable (heatCross t φ g) := by
  obtain ⟨M, -, hM⟩ := hφ.exists_abs_le
  unfold heatCross
  refine integrable_finsetSum _ fun j _ => ?_
  have h := integrable_mul_heatSmooth_mul ht (hφ.continuous_heatSmooth t).aestronglyMeasurable
    (fun x => abs_heatSmooth_le_of_abs_le ht hM x) (hφ.coordinateDerivative j)
    (hg.coordinateDerivative j)
  convert h using 2 with x
  ring

theorem integrable_heatSmooth_mul_sq {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => heatSmooth t g x * heatSmooth t φ x ^ 2) := by
  obtain ⟨M, -, hM⟩ := hg.exists_abs_le
  have h := integrable_mul_heatSmooth_mul ht (hg.continuous_heatSmooth t).aestronglyMeasurable
    (fun x => abs_heatSmooth_le_of_abs_le ht hM x) hφ hφ
  convert h using 2 with x
  ring

/-- **The energy identity in space** at a time `t > 0`:
`∫ (Δu w² + 2 u w Δw) = −2 ∫ u |∇w|² − 4 ∫ w ∇w · ∇u`. -/
theorem integral_energy_space {t : ℝ} (ht : 0 < t) :
    ∫ x, (heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2 +
        heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x)) =
      -2 * (∫ x, heatGradWeighted t φ g x) - 4 * ∫ x, heatCross t φ g x := by
  obtain ⟨Mφ, -, hMφ⟩ := hφ.exists_abs_le
  obtain ⟨Mg, -, hMg⟩ := hg.exists_abs_le
  have hw := hφ.continuous_heatSmooth t
  have hu := hg.continuous_heatSmooth t
  have hwb : ∀ x, |heatSmooth t φ x| ≤ Mφ := abs_heatSmooth_le_of_abs_le ht hMφ
  have hub : ∀ x, |heatSmooth t g x| ≤ Mg := abs_heatSmooth_le_of_abs_le ht hMg
  have hDφ := fun j => hφ.coordinateDerivative j
  have hDg := fun j => hg.coordinateDerivative j
  have hDDφ := fun j => (hDφ j).coordinateDerivative j
  have hDDg := fun j => (hDg j).coordinateDerivative j
  have hlapφ : ∀ x, heatSmooth t (coordLaplacian φ) x =
      ∑ j, heatSmooth t (coordinateDerivative j (coordinateDerivative j φ)) x := fun x =>
    heatSmooth_finsetSum Finset.univ (fun j _ => ⟨(hDDφ j).1.continuous, (hDDφ j).2⟩) x
  have hlapg : ∀ x, heatSmooth t (coordLaplacian g) x =
      ∑ j, heatSmooth t (coordinateDerivative j (coordinateDerivative j g)) x := fun x =>
    heatSmooth_finsetSum Finset.univ (fun j _ => ⟨(hDDg j).1.continuous, (hDDg j).2⟩) x
  -- the derivatives of the heat flows
  have hdw : ∀ j, coordinateDerivative j (heatSmooth t φ) =
      heatSmooth t (coordinateDerivative j φ) := fun j =>
    coordinateDerivative_heatSmooth ht hφ.1 hφ.2 j
  have hdu : ∀ j, coordinateDerivative j (heatSmooth t g) =
      heatSmooth t (coordinateDerivative j g) := fun j =>
    coordinateDerivative_heatSmooth ht hg.1 hg.2 j
  have hddw : ∀ j, coordinateDerivative j (heatSmooth t (coordinateDerivative j φ)) =
      heatSmooth t (coordinateDerivative j (coordinateDerivative j φ)) := fun j =>
    coordinateDerivative_heatSmooth ht (hDφ j).1 (hDφ j).2 j
  have hddu : ∀ j, coordinateDerivative j (heatSmooth t (coordinateDerivative j g)) =
      heatSmooth t (coordinateDerivative j (coordinateDerivative j g)) := fun j =>
    coordinateDerivative_heatSmooth ht (hDg j).1 (hDg j).2 j
  have hdiffw := hφ.differentiable_heatSmooth ht
  have hdiffu := hg.differentiable_heatSmooth ht
  -- one coordinate
  have hj : ∀ j : Fin d,
      ∫ x, (heatSmooth t (coordinateDerivative j (coordinateDerivative j g)) x *
          heatSmooth t φ x ^ 2 + heatSmooth t g x * (2 * heatSmooth t φ x *
            heatSmooth t (coordinateDerivative j (coordinateDerivative j φ)) x)) =
        -∫ x, (2 * (heatSmooth t g x * heatSmooth t (coordinateDerivative j φ) x ^ 2) +
          4 * (heatSmooth t φ x * heatSmooth t (coordinateDerivative j φ) x *
            heatSmooth t (coordinateDerivative j g) x)) := by
    intro j
    set w := heatSmooth t φ
    set u := heatSmooth t g
    set Wj := heatSmooth t (coordinateDerivative j φ)
    set Uj := heatSmooth t (coordinateDerivative j g)
    set Wjj := heatSmooth t (coordinateDerivative j (coordinateDerivative j φ))
    set Ujj := heatSmooth t (coordinateDerivative j (coordinateDerivative j g))
    have hdA1 : ∀ x, coordinateDerivative j (fun y => w y * w y) x = 2 * w x * Wj x := by
      intro x
      rw [coordinateDerivative_mul_of_differentiable hdiffw hdiffw, hdw]
      ring
    have hdA2 : ∀ x, coordinateDerivative j (fun y => u y * w y) x =
        Uj x * w x + u x * Wj x := by
      intro x
      rw [coordinateDerivative_mul_of_differentiable hdiffu hdiffw, hdw, hdu]
    have hWjd := (hDφ j).differentiable_heatSmooth ht
    have hUjd := (hDg j).differentiable_heatSmooth ht
    -- `∫ w² Δⱼu = −∫ 2 w Wⱼ Uⱼ`
    have hI1 : ∫ x, (w x * w x) * Ujj x = -∫ x, (2 * w x * Wj x) * Uj x := by
      have h := integral_mul_coordinateDerivative_of_differentiable (A := fun y => w y * w y) (B := Uj)
        (hdiffw.mul hdiffw) hUjd j ?_ ?_ ?_
      · rw [show coordinateDerivative j Uj = Ujj from hddu j] at h
        simpa only [hdA1] using h
      · simp only [hdA1]
        have h := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb (hDφ j) (hDg j)
        refine (h.const_mul 2).congr (Eventually.of_forall fun x => ?_)
        simp only [w, Wj, Uj]
        ring
      · rw [show coordinateDerivative j Uj = Ujj from hddu j]
        have h := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb hφ (hDDg j)
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only [w, Ujj]
        ring
      · have h := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb hφ (hDg j)
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only [w, Uj]
        ring
    -- `∫ u w ΔⱼW = −∫ (Uⱼ w + u Wⱼ) Wⱼ`
    have hI2 : ∫ x, (u x * w x) * Wjj x = -∫ x, (Uj x * w x + u x * Wj x) * Wj x := by
      have h := integral_mul_coordinateDerivative_of_differentiable (A := fun y => u y * w y) (B := Wj)
        (hdiffu.mul hdiffw) hWjd j ?_ ?_ ?_
      · rw [show coordinateDerivative j Wj = Wjj from hddw j] at h
        simpa only [hdA2] using h
      · simp only [hdA2]
        have h1 := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb (hDg j) (hDφ j)
        have h2 := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub (hDφ j) (hDφ j)
        refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
        simp only [w, u, Wj, Uj, Pi.add_apply]
        ring
      · rw [show coordinateDerivative j Wj = Wjj from hddw j]
        have h := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub hφ (hDDφ j)
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only [w, u, Wjj]
        ring
      · have h := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub hφ (hDφ j)
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only [w, u, Wj]
        ring
    have hi1 : Integrable fun x => (w x * w x) * Ujj x := by
      have h := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb hφ (hDDg j)
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp only [w, Ujj]
      ring
    have hi2 : Integrable fun x => (u x * w x) * Wjj x := by
      have h := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub hφ (hDDφ j)
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp only [w, u, Wjj]
      ring
    have hi3 : Integrable fun x => (2 * w x * Wj x) * Uj x := by
      have h := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb (hDφ j) (hDg j)
      refine (h.const_mul 2).congr (Eventually.of_forall fun x => ?_)
      simp only [w, Wj, Uj]
      ring
    have hi4 : Integrable fun x => (Uj x * w x + u x * Wj x) * Wj x := by
      have h1 := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb (hDg j) (hDφ j)
      have h2 := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub (hDφ j) (hDφ j)
      refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
      simp only [w, u, Wj, Uj, Pi.add_apply]
      ring
    calc ∫ x, (Ujj x * w x ^ 2 + u x * (2 * w x * Wjj x))
        = ∫ x, ((w x * w x) * Ujj x + 2 * ((u x * w x) * Wjj x)) := by
          congr 1; funext x; ring
      _ = (∫ x, (w x * w x) * Ujj x) + 2 * ∫ x, (u x * w x) * Wjj x := by
          rw [integral_add hi1 (hi2.const_mul 2), integral_const_mul]
      _ = -((∫ x, (2 * w x * Wj x) * Uj x) +
            2 * ∫ x, (Uj x * w x + u x * Wj x) * Wj x) := by
          rw [hI1, hI2]; ring
      _ = -∫ x, ((2 * w x * Wj x) * Uj x + 2 * ((Uj x * w x + u x * Wj x) * Wj x)) := by
          rw [integral_add hi3 (hi4.const_mul 2), integral_const_mul]
      _ = _ := by
          congr 2; funext x; ring
  -- sum over the coordinates
  have hint : ∀ j : Fin d, Integrable fun x =>
      heatSmooth t (coordinateDerivative j (coordinateDerivative j g)) x *
          heatSmooth t φ x ^ 2 + heatSmooth t g x * (2 * heatSmooth t φ x *
            heatSmooth t (coordinateDerivative j (coordinateDerivative j φ)) x) := by
    intro j
    have h1 := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb hφ (hDDg j)
    have h2 := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub hφ (hDDφ j)
    refine (h1.add (h2.const_mul 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hpt : ∀ x, heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2 +
      heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x) =
      ∑ j : Fin d, (heatSmooth t (coordinateDerivative j (coordinateDerivative j g)) x *
          heatSmooth t φ x ^ 2 + heatSmooth t g x * (2 * heatSmooth t φ x *
            heatSmooth t (coordinateDerivative j (coordinateDerivative j φ)) x)) := by
    intro x
    rw [hlapg, hlapφ, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp_rw [hj]
  have hG := integrable_heatGradWeighted hφ hg ht
  have hX := integrable_heatCross hφ hg ht
  unfold heatGradWeighted heatCross
  have hGj : ∀ j : Fin d, Integrable fun x =>
      heatSmooth t g x * heatSmooth t (coordinateDerivative j φ) x ^ 2 := by
    intro j
    have h := integrable_mul_heatSmooth_mul ht hu.aestronglyMeasurable hub (hDφ j) (hDφ j)
    refine h.congr (Eventually.of_forall fun x => ?_)
    ring
  have hXj : ∀ j : Fin d, Integrable fun x => heatSmooth t φ x *
      heatSmooth t (coordinateDerivative j φ) x * heatSmooth t (coordinateDerivative j g) x := by
    intro j
    have h := integrable_mul_heatSmooth_mul ht hw.aestronglyMeasurable hwb (hDφ j) (hDg j)
    refine h.congr (Eventually.of_forall fun x => ?_)
    ring
  have e1 : ∫ x, ∑ j : Fin d, heatSmooth t g x * heatSmooth t (coordinateDerivative j φ) x ^ 2 =
      ∑ j : Fin d, ∫ x, heatSmooth t g x * heatSmooth t (coordinateDerivative j φ) x ^ 2 :=
    integral_finsetSum _ fun j _ => hGj j
  have e2 : ∫ x, ∑ j : Fin d, heatSmooth t φ x * heatSmooth t (coordinateDerivative j φ) x *
      heatSmooth t (coordinateDerivative j g) x = ∑ j : Fin d, ∫ x, heatSmooth t φ x *
        heatSmooth t (coordinateDerivative j φ) x * heatSmooth t (coordinateDerivative j g) x :=
    integral_finsetSum _ fun j _ => hXj j
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_add ((hGj j).const_mul 2) ((hXj j).const_mul 4), integral_const_mul,
    integral_const_mul]
  ring


/-- The time derivative `∂_t (t^k u w²) = k t^{k−1} u w² + t^k (Δu w² + 2 u w Δw)`. -/
def energyDeriv (k : ℕ) (t : ℝ) (φ g : Vec d → ℝ) (x : Vec d) : ℝ :=
  (k : ℝ) * t ^ (k - 1) * (heatSmooth t g x * heatSmooth t φ x ^ 2) +
    t ^ k * (heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2 +
      heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x))

theorem continuousAt_energyDeriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ContinuousAt (fun τ => energyDeriv k τ φ g x) t := by
  have h1 := (hasDerivAt_heatSmooth ht hg.1 hg.2 x).continuousAt
  have h2 := (hasDerivAt_heatSmooth ht hφ.1 hφ.2 x).continuousAt
  have h3 := (hasDerivAt_heatSmooth ht hg.laplacian.1 hg.laplacian.2 x).continuousAt
  have h4 := (hasDerivAt_heatSmooth ht hφ.laplacian.1 hφ.laplacian.2 x).continuousAt
  unfold energyDeriv
  exact ((continuousAt_const.mul (continuousAt_id.pow _)).mul (h1.mul (h2.pow 2))).add
    ((continuousAt_id.pow k).mul ((h3.mul (h2.pow 2)).add
      (h1.mul ((continuousAt_const.mul h2).mul h4))))

theorem measurable_energyDeriv (k : ℕ) :
    Measurable (fun p : ℝ × Vec d => energyDeriv k p.1 φ g p.2) := by
  have h1 := measurable_heatSmooth_swap hg.1.continuous.measurable
  have h2 := measurable_heatSmooth_swap hφ.1.continuous.measurable
  have h3 := measurable_heatSmooth_swap hg.laplacian.1.continuous.measurable
  have h4 := measurable_heatSmooth_swap hφ.laplacian.1.continuous.measurable
  unfold energyDeriv
  exact ((measurable_const.mul (measurable_fst.pow_const _)).mul (h1.mul (h2.pow_const 2))).add
    ((measurable_fst.pow_const k).mul ((h3.mul (h2.pow_const 2)).add
      (h1.mul ((measurable_const.mul h2).mul h4))))

/-- `energyDeriv` is integrable on `(a, b] × ℝ^d`. -/
theorem integrable_energyDeriv (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (Function.uncurry fun (t : ℝ) (x : Vec d) => energyDeriv k t φ g x)
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ.exists_abs_le
  obtain ⟨MΔ, hMΔ0, hMΔ⟩ := hφ.laplacian.exists_abs_le
  set c : ℝ := (b / a) ^ ((d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set Ug : Vec d → ℝ := heatSmooth b (fun y => |g y|) with hUg
  set UΔ : Vec d → ℝ := heatSmooth b (fun y => |coordLaplacian g y|) with hUΔ
  have hpos : ∀ (h : Vec d → ℝ) x, 0 ≤ heatSmooth b (fun y => |h y|) x := fun h x => by
    rw [heatSmooth_eq_integral]
    exact integral_nonneg fun y => mul_nonneg (euclideanHeatKernel_nonneg hb.le y) (abs_nonneg _)
  have hUg0 : ∀ x, 0 ≤ Ug x := hpos g
  have hUΔ0 : ∀ x, 0 ≤ UΔ x := hpos (coordLaplacian g)
  have hiUg : Integrable Ug :=
    integrable_heatSmooth_of_integrable hb (hg.1.continuous.integrable_of_hasCompactSupport hg.2).abs
  have hiUΔ : Integrable UΔ :=
    integrable_heatSmooth_of_integrable hb (hg.laplacian.1.continuous.integrable_of_hasCompactSupport
      hg.laplacian.2).abs
  set K1 : ℝ := (k : ℝ) * b ^ (k - 1) * c * Mφ ^ 2 + b ^ k * c * (2 * Mφ * MΔ) with hK1
  set K2 : ℝ := b ^ k * c * Mφ ^ 2 with hK2
  have hB : Integrable (fun x => K1 * Ug x + K2 * UΔ x) :=
    (hiUg.const_mul K1).add (hiUΔ.const_mul K2)
  have hBp : Integrable (fun z : ℝ × Vec d => (1 : ℝ) * (K1 * Ug z.2 + K2 * UΔ z.2))
      ((volume.restrict (Ioc a b)).prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod hB
  refine hBp.mono' (measurable_energyDeriv hφ hg k).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc a b))
    (ν := (volume : Measure (Vec d)))).ae (ae_restrict_mem measurableSet_Ioc)] with p hp
  obtain ⟨t, x⟩ := p
  have ht : t ∈ Ioc a b := hp
  have ht0 : 0 < t := ha.trans ht.1
  have htw : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  have hu := abs_heatSmooth_le_mul ha htw hg.1.continuous hg.2 x
  have hΔu := abs_heatSmooth_le_mul ha htw hg.laplacian.1.continuous hg.laplacian.2 x
  have hw := abs_heatSmooth_le_of_abs_le ht0 hMφ x
  have hΔw := abs_heatSmooth_le_of_abs_le ht0 hMΔ x
  have htb : t ≤ b := ht.2
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, one_mul]
  unfold energyDeriv
  calc |(k : ℝ) * t ^ (k - 1) * (heatSmooth t g x * heatSmooth t φ x ^ 2) +
        t ^ k * (heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2 +
          heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x))|
      ≤ |(k : ℝ) * t ^ (k - 1) * (heatSmooth t g x * heatSmooth t φ x ^ 2)| +
        |t ^ k| * (|heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2| +
          |heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x)|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (t ^ k)]
        gcongr
        exact abs_add_le _ _
    _ = (k : ℝ) * t ^ (k - 1) * (|heatSmooth t g x| * |heatSmooth t φ x| ^ 2) +
        t ^ k * (|heatSmooth t (coordLaplacian g) x| * |heatSmooth t φ x| ^ 2 +
          |heatSmooth t g x| * (2 * |heatSmooth t φ x| * |heatSmooth t (coordLaplacian φ) x|)) := by
        simp only [abs_mul, abs_pow, abs_two, Nat.abs_cast, abs_of_nonneg ht0.le]
    _ ≤ (k : ℝ) * b ^ (k - 1) * ((c * Ug x) * Mφ ^ 2) +
        b ^ k * ((c * UΔ x) * Mφ ^ 2 + (c * Ug x) * (2 * Mφ * MΔ)) := by
        have h1 := mul_nonneg hc0 (hUg0 x)
        have h2 := mul_nonneg hc0 (hUΔ0 x)
        gcongr
    _ = K1 * Ug x + K2 * UΔ x := by
        rw [hK1, hK2]; ring

/-- **The energy identity of Step 3, integrated over `(a, b] × ℝ^d`**:
`b^k ∫ u(b) w(b)² − a^k ∫ u(a) w(a)² =
  ∫_a^b (k t^{k−1} ∫ u w² − 2 t^k ∫ u |∇w|² − 4 t^k ∫ w ∇w·∇u) dt`. -/
theorem integral_energy_time (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ k * (∫ x, heatSmooth b g x * heatSmooth b φ x ^ 2) -
        a ^ k * ∫ x, heatSmooth a g x * heatSmooth a φ x ^ 2 =
      ∫ t in Ioc a b, ((k : ℝ) * t ^ (k - 1) * (∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) -
        2 * t ^ k * (∫ x, heatGradWeighted t φ g x) - 4 * t ^ k * ∫ x, heatCross t φ g x) := by
  have hb : 0 < b := ha.trans_le hab
  have hpos : ∀ t ∈ uIcc a b, 0 < t := fun t ht => by
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hftc : ∀ x, b ^ k * (heatSmooth b g x * heatSmooth b φ x ^ 2) -
      a ^ k * (heatSmooth a g x * heatSmooth a φ x ^ 2) =
      ∫ t in Ioc a b, energyDeriv k t φ g x := by
    intro x
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ => τ ^ k * (heatSmooth τ g x * heatSmooth τ φ x ^ 2))
      (f' := fun t => energyDeriv k t φ g x) (a := a) (b := b)
      (fun t ht => hasDerivAt_pow_mul_heatSmooth_mul_sq k (hpos t ht) hφ hg x)
      (ContinuousOn.intervalIntegrable fun t ht =>
        (continuousAt_energyDeriv hφ hg k (hpos t ht) x).continuousWithinAt)
    rw [intervalIntegral.integral_of_le hab] at h
    exact h.symm
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_heatSmooth_mul_sq hφ hg hb).const_mul _)
      ((integrable_heatSmooth_mul_sq hφ hg ha).const_mul _)]
  simp_rw [hftc]
  rw [← integral_integral_swap (integrable_energyDeriv hφ hg k ha hab)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := ha.trans ht.1
  have hE := integrable_heatSmooth_mul_sq hφ hg ht0
  obtain ⟨Mφ, -, hMφ⟩ := hφ.exists_abs_le
  obtain ⟨Mg, -, hMg⟩ := hg.exists_abs_le
  have hwb : ∀ x, |heatSmooth t φ x| ≤ Mφ := abs_heatSmooth_le_of_abs_le ht0 hMφ
  have hub : ∀ x, |heatSmooth t g x| ≤ Mg := abs_heatSmooth_le_of_abs_le ht0 hMg
  have hS : Integrable fun x => heatSmooth t (coordLaplacian g) x * heatSmooth t φ x ^ 2 +
      heatSmooth t g x * (2 * heatSmooth t φ x * heatSmooth t (coordLaplacian φ) x) := by
    have h1 := integrable_mul_heatSmooth_mul ht0 (hφ.continuous_heatSmooth t).aestronglyMeasurable
      hwb hφ hg.laplacian
    have h2 := integrable_mul_heatSmooth_mul ht0 (hg.continuous_heatSmooth t).aestronglyMeasurable
      hub hφ hφ.laplacian
    refine (h1.add (h2.const_mul 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    ring
  unfold energyDeriv
  rw [integral_add (hE.const_mul _) (hS.const_mul _), integral_const_mul, integral_const_mul,
    integral_energy_space hφ hg ht0]
  ring

/-- **The initial value of the energy**: `∫ u(a) w(a)² → ∫ g φ²` as `a → 0`, the functions
being smooth up to `t = 0`. -/
theorem tendsto_integral_heatSmooth_mul_sq_zero :
    Tendsto (fun a => ∫ x, heatSmooth a g x * heatSmooth a φ x ^ 2) (𝓝[>] 0)
      (𝓝 (∫ x, g x * φ x ^ 2)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_heatSmooth_sub_self_le hg
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_heatSmooth_sub_self_le hφ
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ.exists_abs_le
  obtain ⟨Mg, -, hMg⟩ := hg.exists_abs_le
  have hgi : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hgφ : Integrable fun x => g x * φ x ^ 2 := by
    refine (hgi.norm.mul_const (Mφ ^ 2)).mono' (hg.1.continuous.mul
      (hφ.1.continuous.pow 2)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMφ x) 2) (abs_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlin : Tendsto (fun a : ℝ => a * (Cg * ∫ x, φ x ^ 2) + a * (2 * Mφ * Cφ * ∫ x, |g x|))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun a : ℝ => a * (Cg * ∫ x, φ x ^ 2) + a * (2 * Mφ * Cφ * ∫ x, |g x|) :=
      by fun_prop
    have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [zero_mul, add_zero] using h0
  refine squeeze_zero_norm' ?_ hlin
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hJ := integrable_heatSmooth_mul_sq hφ hg ha
  have hw2 : Integrable fun x => heatSmooth a φ x ^ 2 := by
    have h := integrable_kconv_mul (measurable_euclideanHeatKernel a)
      (lintegral_enorm_euclideanHeatKernel_ne_top ha) hφ hφ
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [heatSmooth_eq_kconv]
    ring
  have hbound : Integrable fun x => Cg * a * heatSmooth a φ x ^ 2 + 2 * Mφ * Cφ * a * |g x| :=
    (hw2.const_mul _).add (hgi.abs.const_mul _)
  rw [norm_norm, ← integral_sub hJ hgφ]
  calc ‖∫ x, (heatSmooth a g x * heatSmooth a φ x ^ 2 - g x * φ x ^ 2)‖
      ≤ ∫ x, (Cg * a * heatSmooth a φ x ^ 2 + 2 * Mφ * Cφ * a * |g x|) := by
        refine norm_integral_le_of_norm_le hbound (Eventually.of_forall fun x => ?_)
        have hw := abs_heatSmooth_le_of_abs_le ha hMφ x
        have h1 := hCg ha x
        have h2 := hCφ ha x
        have hsplit : heatSmooth a g x * heatSmooth a φ x ^ 2 - g x * φ x ^ 2 =
            (heatSmooth a g x - g x) * heatSmooth a φ x ^ 2 +
              g x * ((heatSmooth a φ x - φ x) * (heatSmooth a φ x + φ x)) := by ring
        have hsum : |heatSmooth a φ x + φ x| ≤ 2 * Mφ := by
          have := abs_add_le (heatSmooth a φ x) (φ x)
          linarith [hMφ x]
        rw [Real.norm_eq_abs, hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (heatSmooth a φ x))]
        have e1 : |heatSmooth a g x - g x| * heatSmooth a φ x ^ 2 ≤
            Cg * a * heatSmooth a φ x ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        have e2 : |g x| * (|heatSmooth a φ x - φ x| * |heatSmooth a φ x + φ x|) ≤
            |g x| * (Cφ * a * (2 * Mφ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 hsum (abs_nonneg _) (by positivity))
            (abs_nonneg _)
        nlinarith [abs_nonneg (g x)]
    _ = a * (Cg * ∫ x, heatSmooth a φ x ^ 2) + a * (2 * Mφ * Cφ * ∫ x, |g x|) := by
        rw [integral_add (hw2.const_mul _) (hgi.abs.const_mul _), integral_const_mul,
          integral_const_mul]
        ring
    _ ≤ a * (Cg * ∫ x, φ x ^ 2) + a * (2 * Mφ * Cφ * ∫ x, |g x|) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (integral_heatSmooth_sq_le hφ.1 hφ.2 ha) hCg0) ha.le) le_rfl

/-- The three space-time densities of the energy identity are integrable on `(a, b] × ℝ^d`. -/
theorem integrable_energy_pieces (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun p : ℝ × Vec d => (k : ℝ) * p.1 ^ (k - 1) *
        (heatSmooth p.1 g p.2 * heatSmooth p.1 φ p.2 ^ 2))
        ((volume.restrict (Ioc a b)).prod volume) ∧
      Integrable (fun p : ℝ × Vec d => p.1 ^ k * heatGradWeighted p.1 φ g p.2)
        ((volume.restrict (Ioc a b)).prod volume) ∧
      Integrable (fun p : ℝ × Vec d => p.1 ^ k * |heatCross p.1 φ g p.2|)
        ((volume.restrict (Ioc a b)).prod volume) ∧
      Integrable (fun p : ℝ × Vec d => p.1 ^ k * heatCross p.1 φ g p.2)
        ((volume.restrict (Ioc a b)).prod volume) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ.exists_abs_le
  have hMD := fun j => (hφ.coordinateDerivative j).exists_abs_le
  choose MD hMD0 hMD using hMD
  set c : ℝ := (b / a) ^ ((d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpos : ∀ (h : Vec d → ℝ) x, 0 ≤ heatSmooth b (fun y => |h y|) x := fun h x =>
    heatSmooth_nonneg hb (fun y => abs_nonneg (h y)) x
  have hint : ∀ h : Vec d → ℝ, IsSmoothCompact h →
      Integrable (heatSmooth b (fun y => |h y|)) := fun h hh =>
    integrable_heatSmooth_of_integrable hb (hh.1.continuous.integrable_of_hasCompactSupport hh.2).abs
  have hu : ∀ h : Vec d → ℝ, IsSmoothCompact h → ∀ t ∈ Ioc a b, ∀ x,
      |heatSmooth t h x| ≤ c * heatSmooth b (fun y => |h y|) x := fun h hh t ht x =>
    abs_heatSmooth_le_mul ha ⟨ht.1.le, ht.2⟩ hh.1.continuous hh.2 x
  have hmg := measurable_heatSmooth_swap hg.1.continuous.measurable
  have hmφ := measurable_heatSmooth_swap hφ.1.continuous.measurable
  have hmDφ := fun j => measurable_heatSmooth_swap (hφ.coordinateDerivative j).1.continuous.measurable
  have hmDg := fun j => measurable_heatSmooth_swap (hg.coordinateDerivative j).1.continuous.measurable
  have htk : ∀ t ∈ Ioc a b, ∀ m : ℕ, |t ^ m| ≤ b ^ m := fun t ht m => by
    rw [abs_pow, abs_of_pos (ha.trans ht.1)]
    exact pow_le_pow_left₀ (ha.trans ht.1).le ht.2 m
  have hiB : Integrable fun x => b ^ k * ∑ j, Mφ * MD j *
      (c * heatSmooth b (fun y => |coordinateDerivative j g y|) x) :=
    (integrable_finsetSum _ fun j _ =>
      ((hint _ (hg.coordinateDerivative j)).const_mul c).const_mul (Mφ * MD j)).const_mul _
  have hcross : ∀ t ∈ Ioc a b, ∀ x, |∑ j, heatSmooth t φ x *
      heatSmooth t (coordinateDerivative j φ) x * heatSmooth t (coordinateDerivative j g) x| ≤
      ∑ j, Mφ * MD j * (c * heatSmooth b (fun y => |coordinateDerivative j g y|) x) := by
    intro t ht x
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (abs_heatSmooth_le_of_abs_le (ha.trans ht.1) hMφ x)
      (abs_heatSmooth_le_of_abs_le (ha.trans ht.1) (hMD j) x) (abs_nonneg _) hMφ0)
      (hu _ (hg.coordinateDerivative j) t ht x) (abs_nonneg _) (mul_nonneg hMφ0 (hMD0 j))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine integrable_of_window_bound ((measurable_const.mul (measurable_fst.pow_const _)).mul
      (hmg.mul (hmφ.pow_const 2))) ((hint g hg).const_mul ((k : ℝ) * b ^ (k - 1) * c * Mφ ^ 2))
      fun t ht x => ?_
    have h1 := hu g hg t ht x
    have h2 := abs_heatSmooth_le_of_abs_le (ha.trans ht.1) hMφ x
    have h3 := htk t ht (k - 1)
    rw [abs_pow] at h3
    have h5 := mul_nonneg hc0 (hpos g x)
    show _ ≤ (k : ℝ) * b ^ (k - 1) * c * Mφ ^ 2 * heatSmooth b (fun y => |g y|) x
    simp only [abs_mul, abs_pow, Nat.abs_cast]
    calc (k : ℝ) * |t| ^ (k - 1) * (|heatSmooth t g x| * |heatSmooth t φ x| ^ 2)
        ≤ (k : ℝ) * b ^ (k - 1) * ((c * heatSmooth b (fun y => |g y|) x) * Mφ ^ 2) := by
          gcongr
      _ = _ := by ring
  · refine integrable_of_window_bound ((measurable_fst.pow_const _).mul
      (Finset.measurable_sum _ fun j _ => hmg.mul ((hmDφ j).pow_const 2)))
      ((hint g hg).const_mul (b ^ k * c * ∑ j, MD j ^ 2)) fun t ht x => ?_
    have h1 := hu g hg t ht x
    have h3 := htk t ht k
    show _ ≤ b ^ k * c * (∑ j, MD j ^ 2) * heatSmooth b (fun y => |g y|) x
    unfold heatGradWeighted
    rw [abs_mul]
    calc |t ^ k| * |∑ j, heatSmooth t g x * heatSmooth t (coordinateDerivative j φ) x ^ 2|
        ≤ b ^ k * ∑ j, (c * heatSmooth b (fun y => |g y|) x) * MD j ^ 2 := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_pow]
          exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _)
            (abs_heatSmooth_le_of_abs_le (ha.trans ht.1) (hMD j) x) 2) (by positivity)
            (mul_nonneg hc0 (hpos g x))
      _ = _ := by rw [← Finset.mul_sum]; ring
  · refine integrable_of_window_bound ((measurable_fst.pow_const _).mul
      (Finset.measurable_sum _ fun j _ => (hmφ.mul (hmDφ j)).mul (hmDg j)).abs) hiB
      fun t ht x => ?_
    have h3 := htk t ht k
    unfold heatCross
    rw [abs_mul, abs_abs]
    gcongr
    exact hcross t ht x
  · refine integrable_of_window_bound ((measurable_fst.pow_const _).mul
      (Finset.measurable_sum _ fun j _ => (hmφ.mul (hmDφ j)).mul (hmDg j))) hiB
      fun t ht x => ?_
    have h3 := htk t ht k
    unfold heatCross
    rw [abs_mul]
    gcongr
    exact hcross t ht x

/-- **The energy inequality of Step 3 on `(a, b]`**, for `g ≥ 0`:
`2 ∫_a^b t^k ∫ u |∇w|² ≤ a^k ∫ u(a) w(a)² + ∫_a^b k t^{k−1} ∫ u w² + 4 ∫_a^b t^k ∫ |w ∇w·∇u|`. -/
theorem lintegral_energy_Ioc (k : ℕ) (hg0 : ∀ x, 0 ≤ g x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * ∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t φ g x) ≤
      ENNReal.ofReal (a ^ k * ∫ x, heatSmooth a g x * heatSmooth a φ x ^ 2) +
        (∫⁻ t in Ioc a b, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
          ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2)) +
        4 * ∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ k * ∫ x, |heatCross t φ g x|) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨hA, hB, hC, hX⟩ := integrable_energy_pieces hφ hg k ha hab
  have hA' := hA.integral_prod_left
  have hB' := hB.integral_prod_left
  have hC' := hC.integral_prod_left
  have hX' := hX.integral_prod_left
  have eA : ∀ t, ∫ x, (k : ℝ) * t ^ (k - 1) * (heatSmooth t g x * heatSmooth t φ x ^ 2) =
      (k : ℝ) * t ^ (k - 1) * ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2 := fun t =>
    integral_const_mul _ _
  have eB : ∀ t, ∫ x, t ^ k * heatGradWeighted t φ g x = t ^ k * ∫ x, heatGradWeighted t φ g x :=
    fun t => integral_const_mul _ _
  have eC : ∀ t, ∫ x, t ^ k * |heatCross t φ g x| = t ^ k * ∫ x, |heatCross t φ g x| :=
    fun t => integral_const_mul _ _
  have eX : ∀ t, ∫ x, t ^ k * heatCross t φ g x = t ^ k * ∫ x, heatCross t φ g x :=
    fun t => integral_const_mul _ _
  simp only [eA, eB, eC, eX] at hA' hB' hC' hX'
  have hJ0 : ∀ t, 0 < t → 0 ≤ ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2 := fun t ht =>
    integral_nonneg fun x => mul_nonneg (heatSmooth_nonneg ht hg0 x) (sq_nonneg _)
  have hG0 : ∀ t, 0 < t → 0 ≤ ∫ x, heatGradWeighted t φ g x := fun t ht =>
    integral_nonneg fun x => Finset.sum_nonneg fun j _ =>
      mul_nonneg (heatSmooth_nonneg ht hg0 x) (sq_nonneg _)
  have hid := integral_energy_time hφ hg k ha hab
  have hsplit : (∫ t in Ioc a b, ((k : ℝ) * t ^ (k - 1) *
      (∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) -
        2 * t ^ k * (∫ x, heatGradWeighted t φ g x) - 4 * t ^ k * ∫ x, heatCross t φ g x)) =
      (∫ t in Ioc a b, (k : ℝ) * t ^ (k - 1) * ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) -
        2 * (∫ t in Ioc a b, t ^ k * ∫ x, heatGradWeighted t φ g x) -
        4 * ∫ t in Ioc a b, t ^ k * ∫ x, heatCross t φ g x := by
    have hAB : IntegrableOn (fun t => (k : ℝ) * t ^ (k - 1) *
        (∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) -
          2 * (t ^ k * ∫ x, heatGradWeighted t φ g x)) (Ioc a b) := hA'.sub (hB'.const_mul 2)
    have hX4 : IntegrableOn (fun t => 4 * (t ^ k * ∫ x, heatCross t φ g x)) (Ioc a b) :=
      hX'.const_mul 4
    have hB2 : IntegrableOn (fun t => 2 * (t ^ k * ∫ x, heatGradWeighted t φ g x)) (Ioc a b) :=
      hB'.const_mul 2
    calc (∫ t in Ioc a b, ((k : ℝ) * t ^ (k - 1) *
          (∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) -
            2 * t ^ k * (∫ x, heatGradWeighted t φ g x) - 4 * t ^ k * ∫ x, heatCross t φ g x))
        = ∫ t in Ioc a b, (((k : ℝ) * t ^ (k - 1) *
          (∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) -
            2 * (t ^ k * ∫ x, heatGradWeighted t φ g x)) -
              4 * (t ^ k * ∫ x, heatCross t φ g x)) := by
          congr 1; funext t; ring
      _ = _ := by
          rw [integral_sub hAB hX4, integral_sub hA' hB2, integral_const_mul, integral_const_mul]
  have hXle : -(∫ t in Ioc a b, t ^ k * ∫ x, heatCross t φ g x) ≤
      ∫ t in Ioc a b, t ^ k * ∫ x, |heatCross t φ g x| := by
    rw [← integral_neg]
    refine setIntegral_mono_on hX'.neg hC' measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ha.trans ht.1
    rw [neg_mul_eq_mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0.le k)
    exact (neg_le_abs _).trans (abs_integral_le_integral_abs)
  have hAi0 : 0 ≤ ∫ t in Ioc a b, (k : ℝ) * t ^ (k - 1) *
      ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (pow_nonneg (ha.trans ht.1).le _)) (hJ0 t (ha.trans ht.1))
  have hCi0 : 0 ≤ ∫ t in Ioc a b, t ^ k * ∫ x, |heatCross t φ g x| :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg
      (pow_nonneg (ha.trans ht.1).le _) (integral_nonneg fun x => abs_nonneg _)
  have hbJ : 0 ≤ b ^ k * ∫ x, heatSmooth b g x * heatSmooth b φ x ^ 2 :=
    mul_nonneg (pow_nonneg hb.le _) (hJ0 b hb)
  have haJ : 0 ≤ a ^ k * ∫ x, heatSmooth a g x * heatSmooth a φ x ^ 2 :=
    mul_nonneg (pow_nonneg ha.le _) (hJ0 a ha)
  have hmain : 2 * (∫ t in Ioc a b, t ^ k * ∫ x, heatGradWeighted t φ g x) ≤
      a ^ k * (∫ x, heatSmooth a g x * heatSmooth a φ x ^ 2) +
        (∫ t in Ioc a b, (k : ℝ) * t ^ (k - 1) * ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) +
        4 * ∫ t in Ioc a b, t ^ k * ∫ x, |heatCross t φ g x| := by
    rw [hsplit] at hid
    linarith
  have hlB : ∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t φ g x) =
      ENNReal.ofReal (∫ t in Ioc a b, t ^ k * ∫ x, heatGradWeighted t φ g x) :=
    (ofReal_integral_eq_lintegral_ofReal hB' (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg (ha.trans ht.1).le _) (hG0 t (ha.trans ht.1)))).symm
  have hlA : ENNReal.ofReal (∫ t in Ioc a b, (k : ℝ) * t ^ (k - 1) *
      ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
        ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hA' (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (ha.trans ht.1).le _))
        (hJ0 t (ha.trans ht.1)))
  have hlC : ENNReal.ofReal (∫ t in Ioc a b, t ^ k * ∫ x, |heatCross t φ g x|) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (t ^ k * ∫ x, |heatCross t φ g x|) :=
    ofReal_integral_eq_lintegral_ofReal hC' (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg (ha.trans ht.1).le _) (integral_nonneg fun x => abs_nonneg _))
  rw [hlB, ← hlA, ← hlC, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num),
    ← ENNReal.ofReal_add haJ hAi0,
    ← ENNReal.ofReal_add (add_nonneg haJ hAi0) (mul_nonneg (by norm_num) hCi0)]
  exact ENNReal.ofReal_le_ofReal hmain

/-- **The energy inequality of Step 3** (the book's "integration by parts yields"), for `g ≥ 0`:
`2 ∫_0^∞ t^k ∫ u |∇w|² ≤ δ_{0k} ∫ g φ² + ∫_0^∞ k t^{k−1} ∫ u w² + 4 ∫_0^∞ t^k ∫ |w ∇w·∇u|`;
the boundary term `0^k ∫ g φ²` is the limit of `a^k ∫ u(a) w(a)²` as `a → 0`. -/
theorem lintegral_energy (k : ℕ) (hg0 : ∀ x, 0 ≤ g x) :
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t φ g x) ≤
      ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * φ x ^ 2) +
        (∫⁻ t in Ioi 0, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
          ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2)) +
        4 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k * ∫ x, |heatCross t φ g x|) := by
  set R := (∫⁻ t in Ioi 0, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
          ∫ x, heatSmooth t g x * heatSmooth t φ x ^ 2)) +
        4 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k * ∫ x, |heatCross t φ g x|) with hR
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ k *
      ∫ x, heatSmooth (1 / ((n : ℝ) + 1)) g x * heatSmooth (1 / ((n : ℝ) + 1)) φ x ^ 2) + R)
      atTop (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * φ x ^ 2) + R)) := by
    have hpow : Tendsto (fun a : ℝ => a ^ k) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ k)) :=
      ((continuous_pow k).tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (hpow.mul (tendsto_integral_heatSmooth_mul_sq_zero hφ hg)).comp tendsto_one_div_window
    exact (ENNReal.tendsto_ofReal h).add tendsto_const_nhds
  conv_lhs => rw [Ioi_zero_eq_iUnion_Ioc,
    setLIntegral_iUnion_of_directed _ monotone_Ioc_window.directed_le, ENNReal.mul_iSup]
  rw [add_assoc]
  refine iSup_le fun n => ?_
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have ha : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hab : 1 / ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hsub : Ioc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Ioi 0 := fun t ht => ha.trans ht.1
  calc 2 * ∫⁻ t in Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
        ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t φ g x)
      ≤ 2 * ∫⁻ t in Ioc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1),
        ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t φ g x) := by
        exact mul_le_mul_right (lintegral_mono_set (monotone_Ioc_window hm)) 2
    _ ≤ _ := lintegral_energy_Ioc hφ hg k hg0 ha hab
    _ ≤ _ := by
        rw [hR, add_assoc]
        exact add_le_add le_rfl (add_le_add (lintegral_mono_set hsub)
          (mul_le_mul_right (lintegral_mono_set hsub) 4))

end Space

/-! ## The components of `∇^k v` -/

section Components

/-- The derivative `∂^α f = ∂_{α₁} ⋯ ∂_{α_k} f`, so that the component `∂^α v` of `∇^k v` is
`Φ ∗ ∂^α f`. -/
def multiDeriv {k : ℕ} (α : Fin k → Fin d) (f : Vec d → ℝ) : Vec d → ℝ :=
  (List.ofFn α).reverse.foldr coordinateDerivative f

variable {f : Vec d → ℝ} (hf : IsSmoothCompact f)
include hf

theorem IsSmoothCompact.multiDeriv {k : ℕ} (α : Fin k → Fin d) :
    IsSmoothCompact (QSH.multiDeriv α f) :=
  foldr_coordinateDerivative_smooth hf.1 hf.2 _

theorem heatGradSq_eq_sum (k : ℕ) (t : ℝ) (x : Vec d) :
    heatGradSq k t f x = ∑ α : Fin k → Fin d, heatSmooth t (multiDeriv α f) x ^ 2 := by
  unfold heatGradSq multiDeriv
  simp only [kconv_heatKernelDeriv_eq_heatSmooth hf.1 hf.2]

theorem kconv_heatKernelDeriv_cons_eq_heatSmooth (t : ℝ) (j : Fin d) (l : List (Fin d)) :
    kconv (heatKernelDeriv t (j :: l)) f =
      heatSmooth t (coordinateDerivative j (l.reverse.foldr coordinateDerivative f)) := by
  rw [kconv_heatKernelDeriv_eq_heatSmooth hf.1 hf.2, List.reverse_cons,
    foldr_coordinateDerivative_perm hf.1 (List.perm_append_singleton j l.reverse),
    List.foldr_cons]

/-- `|∇^{k+1} v|² = ∑_α ∑_j |∂_j ∂^α v|²`. -/
theorem heatGradSq_succ_eq_sum (k : ℕ) (t : ℝ) (x : Vec d) :
    heatGradSq (k + 1) t f x = ∑ α : Fin k → Fin d, ∑ j : Fin d,
      heatSmooth t (coordinateDerivative j (multiDeriv α f)) x ^ 2 := by
  unfold heatGradSq
  rw [sum_fun_succ, Finset.sum_comm]
  simp only [List.ofFn_cons, kconv_heatKernelDeriv_cons_eq_heatSmooth hf, multiDeriv]

/-- `|∇u|² = ∑_j |∂_j u|²`. -/
theorem heatGradSq_one_eq (t : ℝ) (x : Vec d) :
    heatGradSq 1 t f x = ∑ j : Fin d, heatSmooth t (coordinateDerivative j f) x ^ 2 := by
  rw [heatGradSq_succ_eq_sum hf 0]
  simp only [Finset.univ_unique, Finset.sum_singleton, multiDeriv, List.ofFn_zero,
    List.reverse_nil, List.foldr_nil]

end Components

/-- **Cauchy–Schwarz for the cross term**: `∑_α |w_α ∇w_α · ∇u| ≤ |∇^k v| |∇^{k+1} v| |∇u|`. -/
theorem sum_abs_heatCross_le {f g : Vec d → ℝ} (hf : IsSmoothCompact f) (hg : IsSmoothCompact g)
    (k : ℕ) (t : ℝ) (x : Vec d) :
    ∑ α : Fin k → Fin d, |heatCross t (multiDeriv α f) g x| ≤
      √(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x) := by
  rw [heatGradSq_eq_sum hf, heatGradSq_succ_eq_sum hf, heatGradSq_one_eq hg]
  set w : (Fin k → Fin d) → ℝ := fun α => heatSmooth t (multiDeriv α f) x
  set W : (Fin k → Fin d) × Fin d → ℝ := fun p =>
    heatSmooth t (coordinateDerivative p.2 (multiDeriv p.1 f)) x
  set U : Fin d → ℝ := fun j => heatSmooth t (coordinateDerivative j g) x
  have h1 : ∑ α : Fin k → Fin d, |heatCross t (multiDeriv α f) g x| ≤
      ∑ p : (Fin k → Fin d) × Fin d, (|w p.1| * |U p.2|) * |W p| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun α _ => ?_
    unfold heatCross
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    simp only [w, W, U, abs_mul]
    ring
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : (Fin k → Fin d) × Fin d =>
    |w p.1| * |U p.2|) (fun p => |W p|)
  have h3 : ∑ p : (Fin k → Fin d) × Fin d, (|w p.1| * |U p.2|) ^ 2 =
      (∑ α, w α ^ 2) * ∑ j, U j ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, sq_abs, sq_abs]
  have h4 : ∑ p : (Fin k → Fin d) × Fin d, |W p| ^ 2 = ∑ α, ∑ j, W (α, j) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [sq_abs]
  rw [h3, h4, Real.sqrt_mul (Finset.sum_nonneg fun α _ => sq_nonneg _)] at h2
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

/-- A time function `t ↦ c(t) ∫ H(t, x) dx` with `H` jointly measurable is measurable. -/
theorem measurable_ofReal_mul_integral {c : ℝ → ℝ} (hc : Measurable c)
    {H : ℝ × Vec d → ℝ} (hH : Measurable H) :
    Measurable fun t => ENNReal.ofReal (c t * ∫ x, H (t, x)) :=
  ENNReal.measurable_ofReal.comp (hc.mul (hH.stronglyMeasurable.integral_prod_right').measurable)

/-- **The energy inequality of Step 3 for `w = ∇^k v`**, summed over the components `∂^α v`,
`u = Φ ∗ g`, `g ≥ 0`:
`2 ∫_0^∞ t^k ∫ u |∇^{k+1} v|² ≤ δ_{0k} ∫ g f² + k ∫_0^∞ t^{k−1} ∫ u |∇^k v|²
  + 4 ∫_0^∞ t^k ∫ |∇^k v| |∇^{k+1} v| |∇u|`. -/
theorem lintegral_energy_sum {f g : Vec d → ℝ} (hf : IsSmoothCompact f) (hg : IsSmoothCompact g)
    (hg0 : ∀ x, 0 ≤ g x) (k : ℕ) :
    2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) *
        ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq (k + 1) t f x) ≤
      ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * f x ^ 2) +
        (∫⁻ t in Ioi 0, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) *
          ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq k t f x)) +
        4 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) * ∫⁻ x, ENNReal.ofReal
          (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x)) := by
  have hφ : ∀ α : Fin k → Fin d, IsSmoothCompact (multiDeriv α f) := fun α => hf.multiDeriv α
  have hmg := measurable_heatSmooth_swap hg.1.continuous.measurable
  have hmw := fun α : Fin k → Fin d => measurable_heatSmooth_swap (hφ α).1.continuous.measurable
  have hmWj := fun (α : Fin k → Fin d) (j : Fin d) =>
    measurable_heatSmooth_swap ((hφ α).coordinateDerivative j).1.continuous.measurable
  have hmUj := fun j : Fin d =>
    measurable_heatSmooth_swap (hg.coordinateDerivative j).1.continuous.measurable
  have hcont : ∀ (ψ : Vec d → ℝ), IsSmoothCompact ψ → ∀ t, Continuous (heatSmooth t ψ) :=
    fun ψ hψ t => hψ.continuous_heatSmooth t
  -- (i) the left side
  have hL : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ k) *
      ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq (k + 1) t f x) =
      ∑ α : Fin k → Fin d, ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t (multiDeriv α f) g x) := by
    intro t ht
    have ht0 : 0 < t := ht
    simp_rw [ENNReal.ofReal_mul (pow_nonneg ht0.le k)]
    rw [← Finset.mul_sum]
    congr 1
    have hG0 : ∀ (α : Fin k → Fin d) (x : Vec d), 0 ≤ heatGradWeighted t (multiDeriv α f) g x :=
      fun α x =>
      Finset.sum_nonneg fun j _ => mul_nonneg (heatSmooth_nonneg ht0 hg0 x) (sq_nonneg _)
    simp_rw [fun α => ofReal_integral_eq_lintegral_ofReal
      (integrable_heatGradWeighted (hφ α) hg ht0) (Eventually.of_forall (hG0 α))]
    rw [← lintegral_finsetSum' _ fun α _ => ?_]
    swap
    · exact (ENNReal.measurable_ofReal.comp
        (Finset.measurable_sum _ fun j _ => (hcont g hg t).measurable.mul
          ((hcont _ ((hφ α).coordinateDerivative j) t).measurable.pow_const 2))).aemeasurable
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => hG0 α x, heatGradSq_succ_eq_sum hf,
      Finset.mul_sum]
    unfold heatGradWeighted
    simp_rw [Finset.mul_sum]
  -- (ii) the `k t^{k−1}` term
  have hA : ∀ t ∈ Ioi (0 : ℝ), ∑ α : Fin k → Fin d, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
      ∫ x, heatSmooth t g x * heatSmooth t (multiDeriv α f) x ^ 2) =
      ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) *
        ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq k t f x) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hc0 : 0 ≤ (k : ℝ) * t ^ (k - 1) := mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht0.le _)
    simp_rw [ENNReal.ofReal_mul hc0]
    rw [← Finset.mul_sum]
    congr 1
    have hJ0 : ∀ (α : Fin k → Fin d) (x : Vec d),
        0 ≤ heatSmooth t g x * heatSmooth t (multiDeriv α f) x ^ 2 := fun α x =>
      mul_nonneg (heatSmooth_nonneg ht0 hg0 x) (sq_nonneg _)
    simp_rw [fun α => ofReal_integral_eq_lintegral_ofReal
      (integrable_heatSmooth_mul_sq (hφ α) hg ht0) (Eventually.of_forall (hJ0 α))]
    rw [← lintegral_finsetSum' _ fun α _ => ?_]
    swap
    · exact (ENNReal.measurable_ofReal.comp
        ((hcont g hg t).measurable.mul ((hcont _ (hφ α) t).measurable.pow_const 2))).aemeasurable
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => hJ0 α x, heatGradSq_eq_sum hf, Finset.mul_sum]
  -- (iii) the cross term
  have hX : ∀ t ∈ Ioi (0 : ℝ), ∑ α : Fin k → Fin d, ENNReal.ofReal (t ^ k *
      ∫ x, |heatCross t (multiDeriv α f) g x|) ≤
      ENNReal.ofReal (t ^ k) * ∫⁻ x, ENNReal.ofReal
        (√(heatGradSq k t f x) * √(heatGradSq (k + 1) t f x) * √(heatGradSq 1 t g x)) := by
    intro t ht
    have ht0 : 0 < t := ht
    simp_rw [ENNReal.ofReal_mul (pow_nonneg ht0.le k)]
    rw [← Finset.mul_sum]
    gcongr
    simp_rw [fun α => ofReal_integral_eq_lintegral_ofReal
      (integrable_heatCross (hφ α) hg ht0).abs (Eventually.of_forall fun x => abs_nonneg
        (heatCross t (multiDeriv α f) g x))]
    rw [← lintegral_finsetSum' _ fun α _ => ?_]
    swap
    · exact (ENNReal.measurable_ofReal.comp
        (Finset.measurable_sum _ fun j _ => ((hcont _ (hφ α) t).measurable.mul
          (hcont _ ((hφ α).coordinateDerivative j) t).measurable).mul
            (hcont _ (hg.coordinateDerivative j) t).measurable).abs).aemeasurable
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (sum_abs_heatCross_le hf hg k t x)
  -- (iv) the boundary term
  have hδ : ∑ α : Fin k → Fin d, ENNReal.ofReal ((0 : ℝ) ^ k *
      ∫ x, g x * multiDeriv α f x ^ 2) = ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * f x ^ 2) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Finset.univ_unique, Finset.sum_singleton, multiDeriv, List.ofFn_zero,
        List.reverse_nil, List.foldr_nil]
    · simp only [zero_pow hk.ne', zero_mul, ENNReal.ofReal_zero, Finset.sum_const_zero]
  -- measurability in time of the component terms
  have hmG : ∀ α : Fin k → Fin d, Measurable fun t =>
      ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t (multiDeriv α f) g x) := fun α =>
    measurable_ofReal_mul_integral (measurable_id.pow_const k)
      (H := fun p => heatGradWeighted p.1 (multiDeriv α f) g p.2)
      (Finset.measurable_sum _ fun j _ => hmg.mul ((hmWj α j).pow_const 2))
  have hmJ : ∀ α : Fin k → Fin d, Measurable fun t => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
      ∫ x, heatSmooth t g x * heatSmooth t (multiDeriv α f) x ^ 2) := fun α =>
    measurable_ofReal_mul_integral (measurable_const.mul (measurable_id.pow_const _))
      (H := fun p => heatSmooth p.1 g p.2 * heatSmooth p.1 (multiDeriv α f) p.2 ^ 2)
      (hmg.mul ((hmw α).pow_const 2))
  have hmX : ∀ α : Fin k → Fin d, Measurable fun t => ENNReal.ofReal (t ^ k *
      ∫ x, |heatCross t (multiDeriv α f) g x|) := fun α =>
    measurable_ofReal_mul_integral (measurable_id.pow_const k)
      (H := fun p => |heatCross p.1 (multiDeriv α f) g p.2|)
      (Finset.measurable_sum _ fun j _ => ((hmw α).mul (hmWj α j)).mul (hmUj j)).abs
  calc 2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k) *
        ∫⁻ x, ENNReal.ofReal (heatSmooth t g x * heatGradSq (k + 1) t f x)
      = ∑ α : Fin k → Fin d, 2 * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (t ^ k * ∫ x, heatGradWeighted t (multiDeriv α f) g x) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hL,
          lintegral_finsetSum' _ fun α _ => (hmG α).aemeasurable, Finset.mul_sum]
    _ ≤ ∑ α : Fin k → Fin d, (ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * multiDeriv α f x ^ 2) +
          (∫⁻ t in Ioi 0, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
            ∫ x, heatSmooth t g x * heatSmooth t (multiDeriv α f) x ^ 2)) +
          4 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k *
            ∫ x, |heatCross t (multiDeriv α f) g x|)) :=
        Finset.sum_le_sum fun α _ => lintegral_energy (hφ α) hg k hg0
    _ = ENNReal.ofReal ((0 : ℝ) ^ k * ∫ x, g x * f x ^ 2) +
          (∫⁻ t in Ioi 0, ∑ α : Fin k → Fin d, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1) *
            ∫ x, heatSmooth t g x * heatSmooth t (multiDeriv α f) x ^ 2)) +
          4 * ∫⁻ t in Ioi 0, ∑ α : Fin k → Fin d, ENNReal.ofReal (t ^ k *
            ∫ x, |heatCross t (multiDeriv α f) g x|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hδ, ← Finset.mul_sum,
          lintegral_finsetSum' _ fun α _ => (hmJ α).aemeasurable,
          lintegral_finsetSum' _ fun α _ => (hmX α).aemeasurable]
    _ ≤ _ := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hA]
        exact add_le_add le_rfl (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hX) 4)

end Energy

end QSH
