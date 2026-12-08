import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff

/-!
# Weak gradients of Lipschitz functions and the product rule with a Lipschitz factor

Armstrong–Kuusi–Mourrat, Appendix B (the `W^{2,2}` regularity of Proposition B.18 under a
`C^{1,1}` change of variables, whose Jacobian has Lipschitz entries).

* `LipschitzWith.hasWeakGradient_lineDerivGradient`: a Lipschitz function `c` on `ℝ^d` has the
  weak gradient `(∂_k c)_k` given by its line derivatives (Rademacher; Mathlib's integration by
  parts `LipschitzWith.integral_lineDeriv_mul_eq`), bounded by the Lipschitz constant.
* `HasWeakPartialDerivative.integral_lineDeriv_of_lipschitzWith`: the identity
  `∫ w ∂_k ψ = -∫ g ψ` extends from smooth tests to Lipschitz `ψ` with compact support in `V`
  (mollification of `ψ`, almost everywhere convergence of the mollified line derivatives).
* `HasWeakGradient.mul_lipschitzWith`, `HasWeakGradient.mul_of_lipschitzOnWith`: the product rule
  `∇(c w) = c ∇w + w ∇c` for `c` Lipschitz (on `ℝ^d`, or on `V` with any weak gradient `Dc`).
* `LipschitzOnWith.exists_hasWeakGradient`: a Lipschitz function on an open `V` has a measurable
  weak gradient whose entries are bounded by the Lipschitz constant.
-/

open MeasureTheory Set Filter Metric
open scoped NNReal Topology Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The gradient of `c` made of its line derivatives `∂_k c(x) = lineDeriv c x e_k`. -/
def lineDerivGradient (c : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun k => lineDeriv ℝ c x (Pi.single k 1)

private theorem norm_single_le_one (k : Fin d) : ‖(Pi.single k (1 : ℝ) : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [Pi.single_apply]
    split_ifs <;> simp

private theorem abs_lineDeriv_single_le {c : Vec d → ℝ} {L : ℝ≥0} (hc : LipschitzWith L c)
    (x : Vec d) (k : Fin d) : |lineDeriv ℝ c x (Pi.single k 1)| ≤ L := by
  have h := norm_lineDeriv_le_of_lipschitz ℝ hc (x₀ := x) (v := (Pi.single k (1 : ℝ) : Vec d))
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right L.2 (norm_single_le_one k))

theorem abs_lineDerivGradient_le {c : Vec d → ℝ} {L : ℝ≥0} (hc : LipschitzWith L c)
    (x : Vec d) (k : Fin d) : |lineDerivGradient c x k| ≤ L :=
  abs_lineDeriv_single_le hc x k

theorem measurable_lineDerivGradient {c : Vec d → ℝ} (hc : Continuous c) :
    Measurable (lineDerivGradient c) :=
  measurable_pi_iff.2 fun k => measurable_lineDeriv (𝕜 := ℝ) (v := Pi.single k 1) hc

/-- **The weak gradient of a Lipschitz function** is its gradient of line derivatives. -/
theorem LipschitzWith.hasWeakGradient_lineDerivGradient {c : Vec d → ℝ} {L : ℝ≥0}
    (hc : LipschitzWith L c) (U : Set (Vec d)) : HasWeakGradient U c (lineDerivGradient c) := by
  intro k
  refine ⟨hc.continuous.locallyIntegrable.locallyIntegrableOn U,
    (hc.locallyIntegrable_lineDeriv _).locallyIntegrableOn U, fun φ hφ => ?_⟩
  show ∫ x in U, c x * coordinateDerivative k φ x =
    -∫ x in U, lineDeriv ℝ c x (Pi.single k 1) * φ x
  obtain ⟨Lφ, hLφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2.1 hφ.1 (by simp)
  have h := hc.integral_lineDeriv_mul_eq (μ := volume) hLφ hφ.2.1 (Pi.single k 1)
  have hφd : ∀ x, lineDeriv ℝ φ x (-(Pi.single k 1 : Vec d)) = -coordinateDerivative k φ x :=
    fun x => by
      rw [(((hφ.1.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _).lineDeriv, map_neg]
      rfl
  have h0 : ∀ f : Vec d → ℝ, (∀ x ∉ tsupport φ, f x = 0) → ∫ x in U, f x = ∫ x, f x :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hf x fun h => hx (hφ.2.2 h)
  rw [h0 (fun x => c x * coordinateDerivative k φ x) fun x hx => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx, mul_zero],
    h0 (fun x => lineDeriv ℝ c x (Pi.single k 1) * φ x) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero], h]
  simp only [hφd, neg_mul, integral_neg, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

/-! ## Lipschitz test functions -/

/-- **The weak derivative identity for Lipschitz tests**: if `∂_k w = g` weakly in an open `V`
and `ψ` is Lipschitz with compact support in `V`, then `∫_V w ∂_k ψ = -∫_V g ψ`, with the line
derivative `∂_k ψ`. -/
theorem HasWeakPartialDerivative.integral_lineDeriv_of_lipschitzWith {V : Set (Vec d)}
    (hV : IsOpen V) {k : Fin d} {w g : Vec d → ℝ} (h : HasWeakPartialDerivative V k w g)
    {ψ : Vec d → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V) :
    ∫ x in V, w x * lineDeriv ℝ ψ x (Pi.single k 1) = -∫ x in V, g x * ψ x := by
  obtain ⟨δ, hδ, hδV⟩ := hψc.isCompact.exists_cthickening_subset_open hV hψV
  set K := cthickening δ (tsupport ψ) with hKdef
  have hK : IsCompact K := hψc.isCompact.cthickening
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  set v : Vec d := Pi.single k 1 with hvdef
  set Dψ : Vec d → ℝ := fun x => lineDeriv ℝ ψ x v with hDψdef
  have hDψb : ∀ x, |Dψ x| ≤ C := fun x => abs_lineDeriv_single_le hψ x k
  -- the mollifiers
  let φ : ℕ → ContDiffBump (0 : Vec d) := fun n =>
    ⟨δ / (2 * ((n : ℝ) + 1)), δ / ((n : ℝ) + 1), by positivity,
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)⟩
  set ρ : ℕ → Vec d → ℝ := fun n => (φ n).normed volume with hρdef
  set ψn : ℕ → Vec d → ℝ := fun n => ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
    with hψndef
  have hrOut : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝 0)
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hρc : ∀ n, Continuous (ρ n) := fun n => (φ n).contDiff_normed.continuous (n := 0)
  have hcont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψn n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hψ.continuous.locallyIntegrable
  have hconv : ∀ n x, ψn n x = ∫ t, ρ n t * ψ (x - t) := fun n x => by
    simp only [hψndef, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsupp : ∀ n, tsupport (ψn n) ⊆ K := fun n => closure_minimal (fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    rw [(φ n).support_normed_eq, mem_ball_zero_iff] at ha
    refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])))
    isClosed_cthickening
  have htest : ∀ n, IsSpatialTest V (ψn n) := fun n =>
    ⟨hcont n, hK.of_isClosed_subset (isClosed_tsupport _) (hsupp n), (hsupp n).trans hδV⟩
  have hint : ∀ n (y : Vec d), Integrable (fun t => ρ n t * ψ (y - t)) := fun n y =>
    ((hρc n).mul (hψ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (φ n).hasCompactSupport_normed.mul_right
  -- the derivative of the mollified test
  have hder : ∀ n x, coordinateDerivative k (ψn n) x = ∫ t, ρ n t * Dψ (x - t) := fun n x => by
    have hψt : LipschitzWith C (fun t => ψ (x - t)) := LipschitzWith.of_dist_le_mul fun a b =>
      (hψ.dist_le_mul _ _).trans_eq (by rw [dist_sub_left])
    have T1 := (((hcont n).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
      ).tendsto_slope_zero_right
    have T2 := hψt.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul
      ((φ n).integrable_normed (μ := volume)) (-v)
    have e : ∀ t : ℝ, t⁻¹ • (ψn n (x + t • v) - ψn n x) =
        ∫ s, (t⁻¹ • (ψ (x - (s + t • -v)) - ψ (x - s))) * ρ n s := fun t => by
      rw [hconv, hconv, ← integral_sub (hint n _) (hint n _), smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [smul_eq_mul]
      rw [show x - (s + t • -v) = x + t • v - s by rw [smul_neg]; abel]
      ring
    have T1' := T1.congr e
    have heq := tendsto_nhds_unique T1' T2
    have hld : ∀ s, lineDeriv ℝ (fun t => ψ (x - t)) s (-v) = Dψ (x - s) := fun s => by
      simp only [hDψdef, lineDeriv]
      congr 1
      funext t
      congr 1
      rw [smul_neg]
      abel
    simp only [hld] at heq
    show fderiv ℝ (ψn n) x v = _
    rw [heq]
    exact integral_congr_ae (Eventually.of_forall fun s => mul_comm _ _)
  have hderc : ∀ n x, coordinateDerivative k (ψn n) x =
      (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dψ) x := fun n x => by
    rw [hder, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  -- uniform bounds
  have hbound : ∀ n x (f : Vec d → ℝ) (B : ℝ), (∀ y, |f y| ≤ B) →
      |∫ t, ρ n t * f (x - t)| ≤ B := fun n x f B hf => by
    have h1 := norm_integral_le_of_norm_le (f := fun t => ρ n t * f (x - t))
      (((φ n).integrable_normed (μ := volume)).const_mul B)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed (μ := volume) t)]
        exact (mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_right (hf _) ((φ n).nonneg_normed (μ := volume) t)))
    rw [integral_const_mul, (φ n).integral_normed, mul_one, Real.norm_eq_abs] at h1
    exact h1
  obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hderb : ∀ n x, |coordinateDerivative k (ψn n) x| ≤ C := fun n x => by
    rw [hder]; exact hbound n x Dψ C hDψb
  have hψnb : ∀ n x, |ψn n x| ≤ B := fun n x => by
    rw [hconv]
    exact hbound n x ψ B fun y => by rw [← Real.norm_eq_abs]; exact hB y
  have hoff : ∀ n, ∀ x ∉ K, ψn n x = 0 ∧ coordinateDerivative k (ψn n) x = 0 := fun n x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h' => hx (hsupp n h'),
      coordinateDerivative_eq_zero_of_notMem_tsupport (fun h' => hx (hsupp n h')) k⟩
  have hwK : IntegrableOn w K := h.1.integrableOn_compact_subset hδV hK
  have hgK : IntegrableOn g K := h.2.1.integrableOn_compact_subset hδV hK
  -- the two limits
  have TL : Tendsto (fun n => ∫ x in V, w x * coordinateDerivative k (ψn n) x) atTop
      (𝓝 (∫ x in V, w x * Dψ x)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x => C * ‖w x‖)
      (fun n => h.1.aestronglyMeasurable.mul
        (continuous_coordinateDerivative ((hcont n).of_le (by exact_mod_cast le_top)) k
          ).aestronglyMeasurable)
      (IntegrableOn.integrable_indicator (hwK.norm.const_mul C) hKm).integrableOn (fun n => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hderb n x))
          (norm_nonneg _)
      · rw [indicator_of_notMem hx, (hoff n x hx).2, mul_zero, norm_zero]
    · refine ae_restrict_of_ae ?_
      filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        hrOut (Eventually.of_forall fun n => le_of_eq (by
          show δ / ((n : ℝ) + 1) = 2 * (δ / (2 * ((n : ℝ) + 1)))
          rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]))
        (hψ.locallyIntegrable_lineDeriv (μ := volume) v)] with x hx
      simp only [hderc]
      exact hx.const_mul (w x)
  have TR : Tendsto (fun n => ∫ x in V, g x * ψn n x) atTop (𝓝 (∫ x in V, g x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun x => B * ‖g x‖)
      (fun n => h.2.1.aestronglyMeasurable.mul (hcont n).continuous.aestronglyMeasurable)
      (IntegrableOn.integrable_indicator (hgK.norm.const_mul B) hKm).integrableOn (fun n => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hψnb n x))
          (norm_nonneg _)
      · rw [indicator_of_notMem hx, (hoff n x hx).1, mul_zero, norm_zero]
    · exact Eventually.of_forall fun x =>
        (ContDiffBump.convolution_tendsto_right_of_continuous hrOut hψ.continuous x).const_mul
          (g x)
  have hid : ∀ n, ∫ x in V, w x * coordinateDerivative k (ψn n) x =
      -∫ x in V, g x * ψn n x := fun n => h.2.2 _ (htest n)
  exact tendsto_nhds_unique TL (TR.neg.congr fun n => (hid n).symm)

/-! ## The product rule -/

private theorem lipschitzWith_mul_of_abs_le {f h : Vec d → ℝ} {Kf Kh : ℝ≥0} {A B : ℝ}
    (hf : LipschitzWith Kf f) (hh : LipschitzWith Kh h) (hfA : ∀ x, |f x| ≤ A)
    (hhB : ∀ x, |h x| ≤ B) : ∃ K, LipschitzWith K (fun x => f x * h x) := by
  refine ⟨Real.toNNReal (A * Kh + B * Kf), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hfA x)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hhB x)
  have h1 := hh.dist_le_mul x y
  have h2 := hf.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [show f x * h x - f y * h y = f x * (h x - h y) + h y * (f x - f y) by ring]
  calc _ ≤ |f x * (h x - h y)| + |h y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |h x - h y| + |h y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ A * (Kh * dist x y) + B * (Kf * dist x y) := add_le_add
        (mul_le_mul (hfA x) h1 (abs_nonneg _) hA) (mul_le_mul (hhB y) h2 (abs_nonneg _) hB)
    _ = (A * Kh + B * Kf) * dist x y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

private theorem integrableOn_mul_of_isCompact' {V K : Set (Vec d)} (hV : MeasurableSet V)
    {w h : Vec d → ℝ} (hw : LocallyIntegrableOn w V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hh : ContinuousOn h K) (h0 : ∀ x ∉ K, h x = 0) : IntegrableOn (fun x => w x * h x) V :=
  ((hw.integrableOn_compact_subset hKV hK).mul_continuousOn hh hK).of_forall_sdiff_eq_zero hV
    fun x hx => by rw [h0 x hx.2, mul_zero]

/-- **The product rule with a Lipschitz factor**: if `∇w = g` weakly in an open `V` and `c` is
Lipschitz on `ℝ^d`, then `∇(c w) = c g + w ∇c` weakly in `V`, with the gradient of line
derivatives `∇c = lineDerivGradient c`. -/
theorem HasWeakGradient.mul_lipschitzWith {V : Set (Vec d)} (hV : IsOpen V) {w : Vec d → ℝ}
    {g : Vec d → Vec d} (hw : HasWeakGradient V w g) {c : Vec d → ℝ} {L : ℝ≥0}
    (hc : LipschitzWith L c) :
    HasWeakGradient V (fun x => c x * w x) (fun x => c x • g x + w x • lineDerivGradient c x) := by
  intro k
  have hDm : Measurable fun x => lineDerivGradient c x k :=
    measurable_lineDeriv (𝕜 := ℝ) (v := Pi.single k 1) hc.continuous
  have hDb : ∀ x, ‖lineDerivGradient c x k‖ ≤ L := fun x => by
    rw [Real.norm_eq_abs]; exact abs_lineDerivGradient_le hc x k
  have hli2 : LocallyIntegrableOn (fun x => w x * lineDerivGradient c x k) V := by
    rw [locallyIntegrableOn_iff hV.isLocallyClosed]
    intro K hKV hK
    exact ((hw k).1.integrableOn_compact_subset hKV hK).mul_bdd hDm.aestronglyMeasurable
      (Eventually.of_forall hDb)
  refine ⟨(hw k).1.continuousOn_mul hc.continuous.continuousOn hV.isLocallyClosed, ?_,
    fun φ hφ => ?_⟩
  · show LocallyIntegrableOn (fun x => c x * g x k + w x * lineDerivGradient c x k) V volume
    exact ((hw k).2.1.continuousOn_mul hc.continuous.continuousOn hV.isLocallyClosed).add hli2
  show ∫ x in V, c x * w x * coordinateDerivative k φ x =
    -∫ x in V, (c x * g x k + w x * lineDerivGradient c x k) * φ x
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKV : K ⊆ V := hφ.2.2
  -- `c φ = c' φ` with `c'` the truncation of `c`, bounded and Lipschitz
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc.continuous.continuousOn
  set c' : Vec d → ℝ := fun x => max (-R) (min R (c x)) with hc'def
  have hc'L : LipschitzWith L c' := (hc.const_min R).const_max (-R)
  have hc'b : ∀ x, |c' x| ≤ |R| := fun x => abs_le.2
    ⟨(neg_le_neg (le_abs_self R)).trans (le_max_left _ _),
      max_le (neg_le_abs R) ((min_le_left _ _).trans (le_abs_self R))⟩
  obtain ⟨Lφ, hLφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2.1 hφ.1 (by simp)
  obtain ⟨B, hB⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  set ψ : Vec d → ℝ := fun x => c x * φ x with hψdef
  have hψeq : ψ = fun x => c' x * φ x := funext fun x => by
    by_cases hx : x ∈ K
    · have h1 := hR x hx
      rw [Real.norm_eq_abs] at h1
      have e : c' x = c x := by
        simp only [hc'def]
        rw [min_eq_right (abs_le.1 h1).2, max_eq_right (abs_le.1 h1).1]
      simp only [hψdef, e]
    · simp only [hψdef, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  obtain ⟨Kψ, hψL⟩ : ∃ Kψ, LipschitzWith Kψ ψ := by
    rw [hψeq]
    exact lipschitzWith_mul_of_abs_le hc'L hLφ hc'b fun x => by
      rw [← Real.norm_eq_abs]; exact hB x
  have hψc : HasCompactSupport ψ := hφ.2.1.mul_left
  have hψK : tsupport ψ ⊆ K := tsupport_mul_subset_right
  have hid := (hw k).integral_lineDeriv_of_lipschitzWith hV hψL hψc (hψK.trans hKV)
  -- the line derivative of `c φ`
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφ.1.differentiable (by simp)) x
  have hae : ∀ᵐ x, lineDeriv ℝ ψ x (Pi.single k 1) =
      lineDerivGradient c x k * φ x + c x * coordinateDerivative k φ x := by
    filter_upwards [hc.ae_lineDifferentiableAt (μ := volume) (Pi.single k (1 : ℝ))] with x hx
    have h1 : HasDerivAt (fun t : ℝ => c (x + t • (Pi.single k 1 : Vec d)))
        (lineDeriv ℝ c x (Pi.single k 1)) 0 := hx.hasLineDerivAt
    have h2 : HasDerivAt (fun t : ℝ => φ (x + t • (Pi.single k 1 : Vec d)))
        (fderiv ℝ φ x (Pi.single k 1)) 0 := (hφd x).hasFDerivAt.hasLineDerivAt _
    have h3 := h1.mul h2
    simp only [zero_smul, add_zero] at h3
    have h4 : HasLineDerivAt ℝ ψ (lineDerivGradient c x k * φ x +
        c x * coordinateDerivative k φ x) x (Pi.single k 1) := h3
    exact h4.lineDeriv
  have hφK : ∀ x ∉ K, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have I1 : IntegrableOn (fun x => w x * (c x * coordinateDerivative k φ x)) V :=
    integrableOn_mul_of_isCompact' hV.measurableSet (hw k).1 hK hKV
      (hc.continuous.mul (continuous_coordinateDerivative
        (hφ.1.of_le (by exact_mod_cast le_top)) k)).continuousOn
      fun x hx => by rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx, mul_zero]
  have I2 : IntegrableOn (fun x => w x * (lineDerivGradient c x k * φ x)) V := by
    have h1 : IntegrableOn (fun x => w x * (lineDerivGradient c x k * φ x)) K :=
      ((hw k).1.integrableOn_compact_subset hKV hK).mul_bdd (c := L * B)
        (hDm.aestronglyMeasurable.mul hφ.1.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul (hDb x) (hB x) (norm_nonneg _) L.2)
    exact h1.of_forall_sdiff_eq_zero hV.measurableSet
      fun x hx => by rw [hφK x hx.2, mul_zero, mul_zero]
  have I3 : IntegrableOn (fun x => g x k * ψ x) V :=
    integrableOn_mul_of_isCompact' hV.measurableSet (hw k).2.1 hK hKV
      (hc.continuous.mul hφ.1.continuous).continuousOn
      fun x hx => by simp only [hψdef, hφK x hx, mul_zero]
  have e1 : ∫ x in V, c x * w x * coordinateDerivative k φ x =
      ∫ x in V, w x * (c x * coordinateDerivative k φ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e2 : (∫ x in V, w x * (c x * coordinateDerivative k φ x)) +
      ∫ x in V, w x * (lineDerivGradient c x k * φ x) =
        ∫ x in V, w x * lineDeriv ℝ ψ x (Pi.single k 1) := by
    rw [← integral_add I1 I2]
    exact integral_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => by beta_reduce; rw [hx]; ring))
  have e3 : ∫ x in V, (c x * g x k + w x * lineDerivGradient c x k) * φ x =
      (∫ x in V, g x k * ψ x) + ∫ x in V, w x * (lineDerivGradient c x k * φ x) := by
    rw [← integral_add I3 I2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hψdef]; ring)
  rw [e1, e3]
  linarith [e2, hid]

/-- **The product rule with a factor Lipschitz on `V`**: if `∇w = g` weakly in an open `V`, `c` is
Lipschitz on `V` and `∇c = Dc` weakly in `V`, then `∇(c w) = c g + w Dc` weakly in `V`. -/
theorem HasWeakGradient.mul_of_lipschitzOnWith {V : Set (Vec d)} (hV : IsOpen V)
    {w : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient V w g) {c : Vec d → ℝ} {L : ℝ≥0}
    (hc : LipschitzOnWith L c V) {Dc : Vec d → Vec d} (hDc : HasWeakGradient V c Dc) :
    HasWeakGradient V (fun x => c x * w x) (fun x => c x • g x + w x • Dc x) := by
  obtain ⟨c', hc', hcc'⟩ := hc.extend_real
  have hae : ∀ᵐ x ∂(volume.restrict V), c' x = c x :=
    (ae_restrict_mem hV.measurableSet).mono fun x hx => (hcc' hx).symm
  have h1 : HasWeakGradient V c (lineDerivGradient c') :=
    (LipschitzWith.hasWeakGradient_lineDerivGradient hc' V).congr_ae hae (ae_of_all _ fun _ => rfl)
  have hD : lineDerivGradient c' =ᵐ[volume.restrict V] Dc := hasWeakGradient_ae_eq_of_isOpen hV h1 hDc
  refine (hw.mul_lipschitzWith hV hc').congr_ae ?_ ?_
  · filter_upwards [hae] with x hx
    rw [hx]
  · filter_upwards [hae, hD] with x hx hDx
    rw [hx, hDx]

/-- **A Lipschitz function on an open set has a bounded measurable weak gradient.** -/
theorem LipschitzOnWith.exists_hasWeakGradient {V : Set (Vec d)} (hV : IsOpen V)
    {c : Vec d → ℝ} {L : ℝ≥0} (hc : LipschitzOnWith L c V) :
    ∃ Dc : Vec d → Vec d, HasWeakGradient V c Dc ∧ Measurable Dc ∧ ∀ x k, |Dc x k| ≤ L := by
  obtain ⟨c', hc', hcc'⟩ := hc.extend_real
  have hae : ∀ᵐ x ∂(volume.restrict V), c' x = c x :=
    (ae_restrict_mem hV.measurableSet).mono fun x hx => (hcc' hx).symm
  exact ⟨lineDerivGradient c',
    (LipschitzWith.hasWeakGradient_lineDerivGradient hc' V).congr_ae hae (ae_of_all _ fun _ => rfl),
    measurable_lineDerivGradient hc'.continuous, abs_lineDerivGradient_le hc'⟩

end QSH
