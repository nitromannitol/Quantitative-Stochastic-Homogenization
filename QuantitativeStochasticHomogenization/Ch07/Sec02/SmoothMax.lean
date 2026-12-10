import QuantitativeStochasticHomogenization.Front.Notation

/-!
# The smooth maximum of the construction of `Ũ` (proof of Lemma 7.15)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15: the choice of the auxiliary set `Ũ` (AKM 18109-18113), which the
book asserts without proof. This module is the generic part of the step "the smooth maximum and `Ũ`"
of the construction of `Ũ` (plan `plans/qsh-7-15-utilde.md`, §2.5, row U6).

Filled gap (AKM 18109-18113; plan qsh-7-15-utilde §2.5, ruling lc-coord 8 Dec): the print selects
`Ũ` without construction.

* **The smooth absolute value** `m = |·| ∗ φ`, with `φ` an even normalized bump supported in
  `(-η/2, η/2)` (`smoothAbsConv`): `m` is `C^∞`, `|t| ≤ m(t) ≤ |t| + η/2`, `m(t) = |t|` for
  `|t| ≥ η/2`, and `m` is `1`-Lipschitz, so `|m'| ≤ 1` (`IsSmoothAbs`, `isSmoothAbs_smoothAbsConv`,
  `exists_isSmoothAbs`). The first inequality is `|t| = |∫ φ(u)(t - u) du| ≤ ∫ φ(u)|t - u| du`, the
  first moment of the even `φ` being zero.
* **The smooth maximum** `smax_η(a, b) = (a + b + m(a - b))/2` (`smoothMax`):
  `max(a, b) ≤ smax_η(a, b) ≤ max(a, b) + η/4`, and `smax_η(a, b) = max(a, b)` when
  `|a - b| ≥ η/2`.
* **The gradient formula**: for differentiable `f`, `g`,
  `∇ smax_η(f, g) = λ ∇f + (1 - λ) ∇g` with `λ = (1 + m'(f - g))/2 ∈ [0, 1]` (`smoothMaxWeight`,
  `hasFDerivAt_smoothMax`, `gradient_smoothMax`), and `λ = 1` (resp. `0`) when `f - g > η/2`
  (resp. `< -η/2`); `smax_η(f, g)` is `C^n` where `f` and `g` are.
* **The lower bound of (iii)**: for `|a|, |b| ≥ m₀`, `a · b ≥ -(1 - θ)|a||b|` and `λ ∈ [0, 1]`,
  `|λ a + (1 - λ) b|² ≥ θ m₀²/2` (`euclideanSq_convexComb_ge`).
* **Sign facts** used in (ii)-(iv), stated for two numbers `a = G(x)`, `b = ψ(x)`:
  `smax_η(a, b) < 0` forces `a < 0` and `b < 0`; for `b ≤ -3η/4`, `smax_η(a, b)`
  has the sign of `a`; if
  `smax_η(a, b) = 0` and `a ≤ -5η/4`, then `b - a ≥ η`; near a point where `f - g > η/2` the smooth
  maximum equals `f` (`smoothMax_eventuallyEq_left`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

noncomputable section

namespace QSH

/-! ## The smooth absolute value -/

/-- **A smooth absolute value at scale `η`** (plan §2.5): `m` is `C^∞`, `|t| ≤ m(t) ≤ |t| + η/2`,
`m(t) = |t|` for `|t| ≥ η/2`, and `m` is `1`-Lipschitz. -/
structure IsSmoothAbs (η : ℝ) (m : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ m
  abs_le : ∀ t, |t| ≤ m t
  le_abs_add : ∀ t, m t ≤ |t| + η / 2
  eq_abs : ∀ t, η / 2 ≤ |t| → m t = |t|
  lipschitz : LipschitzWith 1 m

/-- `m = |·| ∗ φ` for the normalized bump `φ` of a `ContDiffBump` centred at `0`. -/
def smoothAbsConv (φ : ContDiffBump (0 : ℝ)) (t : ℝ) : ℝ :=
  ∫ u, φ.normed volume u * |t - u|

section Conv

variable (φ : ContDiffBump (0 : ℝ))

theorem abs_lt_rOut_of_normed_ne_zero {u : ℝ} (hu : φ.normed volume u ≠ 0) : |u| < φ.rOut := by
  have h : u ∈ Function.support (φ.normed volume) := hu
  rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  exact h

theorem integrable_normed_mul {c : ℝ → ℝ} (hc : Continuous c) :
    Integrable (fun u => φ.normed volume u * c u) :=
  (φ.continuous_normed.mul hc).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right

/-- The first moment of the even bump vanishes. -/
theorem integral_normed_mul_self : ∫ u, φ.normed volume u * u = 0 := by
  have h := integral_neg_eq_self (fun u => φ.normed volume u * u) volume
  simp only [φ.normed_neg, mul_neg, integral_neg] at h
  linarith

/-- `∫ φ(u) (t - u) du = t`. -/
theorem integral_normed_mul_sub (t : ℝ) : ∫ u, φ.normed volume u * (t - u) = t := by
  have e : (fun u => φ.normed volume u * (t - u)) =
      fun u => φ.normed volume u * t - φ.normed volume u * u := by
    funext u
    ring
  rw [e, integral_sub (integrable_normed_mul φ (c := fun _ => t) continuous_const)
      (integrable_normed_mul φ (c := fun u => u) continuous_id'), integral_mul_const,
    φ.integral_normed, integral_normed_mul_self]
  ring

theorem integrable_normed_mul_abs_sub (t : ℝ) :
    Integrable (fun u => φ.normed volume u * |t - u|) :=
  integrable_normed_mul φ (continuous_const.sub continuous_id).abs

theorem smoothAbsConv_eq_convolution :
    smoothAbsConv φ = (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => |x|) := by
  funext t
  rw [convolution_def]
  simp only [smoothAbsConv, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem contDiff_smoothAbsConv : ContDiff ℝ ∞ (smoothAbsConv φ) := by
  rw [smoothAbsConv_eq_convolution]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    (continuous_abs.locallyIntegrable (μ := volume))

/-- `m(t) = ∫ φ(u)(t - u) du = t` for `t ≥ η/2`, and `m(t) = -t` for `t ≤ -η/2`. -/
theorem smoothAbsConv_eq_abs {t : ℝ} (ht : φ.rOut ≤ |t|) : smoothAbsConv φ t = |t| := by
  rcases le_or_gt 0 t with h0 | h0
  · have e : (fun u => φ.normed volume u * |t - u|) = fun u => φ.normed volume u * (t - u) := by
      funext u
      by_cases hu : φ.normed volume u = 0
      · rw [hu, zero_mul, zero_mul]
      · have h1 := abs_lt_rOut_of_normed_ne_zero φ hu
        rw [abs_of_nonneg h0] at ht
        rw [abs_of_pos (by linarith [le_abs_self u])]
    rw [smoothAbsConv, e, integral_normed_mul_sub, abs_of_nonneg h0]
  · have e : (fun u => φ.normed volume u * |t - u|) =
        fun u => -(φ.normed volume u * (t - u)) := by
      funext u
      by_cases hu : φ.normed volume u = 0
      · rw [hu, zero_mul, zero_mul, neg_zero]
      · have h1 := abs_lt_rOut_of_normed_ne_zero φ hu
        rw [abs_of_neg h0] at ht
        rw [abs_of_neg (by linarith [neg_abs_le u])]
        ring
    rw [smoothAbsConv, e, integral_neg, integral_normed_mul_sub, abs_of_neg h0]

theorem abs_le_smoothAbsConv (t : ℝ) : |t| ≤ smoothAbsConv φ t := by
  calc |t| = ‖∫ u, φ.normed volume u * (t - u)‖ := by
        rw [integral_normed_mul_sub, Real.norm_eq_abs]
    _ ≤ ∫ u, φ.normed volume u * |t - u| :=
        norm_integral_le_of_norm_le (integrable_normed_mul_abs_sub φ t)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed u)])

theorem smoothAbsConv_le (t : ℝ) : smoothAbsConv φ t ≤ |t| + φ.rOut := by
  calc smoothAbsConv φ t ≤ ∫ u, φ.normed volume u * (|t| + φ.rOut) := by
        refine integral_mono (integrable_normed_mul_abs_sub φ t)
          (integrable_normed_mul φ continuous_const) fun u => ?_
        by_cases hu : φ.normed volume u = 0
        · simp only [hu, zero_mul, le_refl]
        · have h1 := abs_lt_rOut_of_normed_ne_zero φ hu
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed u)
          calc |t - u| ≤ |t| + |u| := abs_sub _ _
            _ ≤ |t| + φ.rOut := by linarith
    _ = |t| + φ.rOut := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem lipschitzWith_smoothAbsConv : LipschitzWith 1 (smoothAbsConv φ) := by
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, smoothAbsConv, smoothAbsConv,
    ← integral_sub (integrable_normed_mul_abs_sub φ t) (integrable_normed_mul_abs_sub φ s)]
  calc |∫ u, (φ.normed volume u * |t - u| - φ.normed volume u * |s - u|)|
      = ‖∫ u, (φ.normed volume u * |t - u| - φ.normed volume u * |s - u|)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, φ.normed volume u * |t - s| :=
        norm_integral_le_of_norm_le (integrable_normed_mul φ continuous_const)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed u)]
            refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed u)
            calc |(|t - u| - |s - u|)| ≤ |(t - u) - (s - u)| := abs_abs_sub_abs_le_abs_sub _ _
              _ = |t - s| := by ring_nf)
    _ = |t - s| := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- `|·| ∗ φ` is a smooth absolute value at every scale `η ≥ 2 rOut`. -/
theorem isSmoothAbs_smoothAbsConv {η : ℝ} (hφ : φ.rOut ≤ η / 2) :
    IsSmoothAbs η (smoothAbsConv φ) where
  contDiff := contDiff_smoothAbsConv φ
  abs_le := abs_le_smoothAbsConv φ
  le_abs_add t := (smoothAbsConv_le φ t).trans (by linarith)
  eq_abs t ht := smoothAbsConv_eq_abs φ (hφ.trans ht)
  lipschitz := lipschitzWith_smoothAbsConv φ

end Conv

/-- **A smooth absolute value exists at every scale `η > 0`**: `|·| ∗ φ` with `φ` the normalized
bump of radii `η/4 < η/2`. -/
theorem exists_isSmoothAbs {η : ℝ} (hη : 0 < η) : ∃ m : ℝ → ℝ, IsSmoothAbs η m :=
  ⟨smoothAbsConv ⟨η / 4, η / 2, by positivity, by linarith⟩,
    isSmoothAbs_smoothAbsConv _ le_rfl⟩

namespace IsSmoothAbs

variable {η : ℝ} {m : ℝ → ℝ} (hm : IsSmoothAbs η m)
include hm

/-- `η/2 ≥ 0`: `0 ≤ m(0) ≤ η/2`. -/
theorem half_nonneg : 0 ≤ η / 2 := by
  have h0 := hm.le_abs_add 0
  have h1 := hm.abs_le 0
  rw [abs_zero] at h0 h1
  linarith

theorem differentiable : Differentiable ℝ m :=
  hm.contDiff.differentiable (by simp)

theorem hasDerivAt (t : ℝ) : HasDerivAt m (deriv m t) t :=
  (hm.differentiable t).hasDerivAt

/-- `|m'| ≤ 1`. -/
theorem abs_deriv_le_one (t : ℝ) : |deriv m t| ≤ 1 := by
  have h := norm_deriv_le_of_lipschitz (x₀ := t) hm.lipschitz
  rwa [Real.norm_eq_abs, NNReal.coe_one] at h

/-- `m' = 1` on `(η/2, ∞)`, where `m(t) = t`. -/
theorem deriv_eq_one {t : ℝ} (ht : η / 2 < t) : deriv m t = 1 := by
  have h : m =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : η / 2 < s)
    have h0 := hm.half_nonneg
    rw [hm.eq_abs s (hs.le.trans (le_abs_self s)), abs_of_pos (by linarith), id]
  rw [h.deriv_eq, deriv_id]

/-- `m' = -1` on `(-∞, -η/2)`, where `m(t) = -t`. -/
theorem deriv_eq_neg_one {t : ℝ} (ht : t < -(η / 2)) : deriv m t = -1 := by
  have h : m =ᶠ[𝓝 t] fun s => -s := by
    filter_upwards [Iio_mem_nhds ht] with s (hs : s < -(η / 2))
    have h0 := hm.half_nonneg
    rw [hm.eq_abs s (by linarith [neg_abs_le s]), abs_of_neg (by linarith)]
  rw [h.deriv_eq]
  simp

end IsSmoothAbs

/-! ## The smooth maximum -/

/-- **The smooth maximum** `smax_η(a, b) = (a + b + m(a - b))/2` (plan §2.5). -/
def smoothMax (m : ℝ → ℝ) (a b : ℝ) : ℝ := (a + b + m (a - b)) / 2

/-- **The weight of the gradient formula**: `λ = (1 + m'(a - b))/2`, so that
`∂_a smax_η = λ` and `∂_b smax_η = 1 - λ`. -/
def smoothMaxWeight (m : ℝ → ℝ) (a b : ℝ) : ℝ := (1 + deriv m (a - b)) / 2

section SmoothMax

variable {η : ℝ} {m : ℝ → ℝ} (hm : IsSmoothAbs η m)
include hm

theorem max_le_smoothMax (a b : ℝ) : max a b ≤ smoothMax m a b := by
  have h := hm.abs_le (a - b)
  unfold smoothMax
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, abs_of_nonpos (by linarith)] at *
    linarith
  · rw [max_eq_left hab, abs_of_nonneg (by linarith)] at *
    linarith

theorem smoothMax_le_max_add (a b : ℝ) : smoothMax m a b ≤ max a b + η / 4 := by
  have h := hm.le_abs_add (a - b)
  unfold smoothMax
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, abs_of_nonpos (by linarith)] at *
    linarith
  · rw [max_eq_left hab, abs_of_nonneg (by linarith)] at *
    linarith

theorem smoothMax_eq_left {a b : ℝ} (h : b + η / 2 ≤ a) : smoothMax m a b = a := by
  have hη := hm.half_nonneg
  unfold smoothMax
  rw [hm.eq_abs (a - b) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]
  ring

theorem smoothMax_eq_right {a b : ℝ} (h : a + η / 2 ≤ b) : smoothMax m a b = b := by
  have hη := hm.half_nonneg
  unfold smoothMax
  rw [hm.eq_abs (a - b) (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]
  ring

/-- `smax_η(a, b) = max(a, b)` when `|a - b| ≥ η/2`. -/
theorem smoothMax_eq_max {a b : ℝ} (h : η / 2 ≤ |a - b|) : smoothMax m a b = max a b := by
  rcases le_total 0 (a - b) with hab | hab
  · rw [abs_of_nonneg hab] at h
    rw [smoothMax_eq_left hm (by linarith), max_eq_left (by linarith)]
  · rw [abs_of_nonpos hab] at h
    rw [smoothMax_eq_right hm (by linarith), max_eq_right (by linarith)]

theorem smoothMaxWeight_nonneg (a b : ℝ) : 0 ≤ smoothMaxWeight m a b := by
  have h := hm.abs_deriv_le_one (a - b)
  unfold smoothMaxWeight
  linarith [neg_abs_le (deriv m (a - b))]

theorem smoothMaxWeight_le_one (a b : ℝ) : smoothMaxWeight m a b ≤ 1 := by
  have h := hm.abs_deriv_le_one (a - b)
  unfold smoothMaxWeight
  linarith [le_abs_self (deriv m (a - b))]

theorem smoothMaxWeight_eq_one {a b : ℝ} (h : η / 2 < a - b) : smoothMaxWeight m a b = 1 := by
  unfold smoothMaxWeight
  rw [hm.deriv_eq_one h]
  norm_num

theorem smoothMaxWeight_eq_zero {a b : ℝ} (h : a - b < -(η / 2)) :
    smoothMaxWeight m a b = 0 := by
  unfold smoothMaxWeight
  rw [hm.deriv_eq_neg_one h]
  norm_num

/-! ### Derivatives -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The gradient formula** (plan §2.5): `D smax_η(f, g) = λ Df + (1 - λ) Dg`,
`λ = (1 + m'(f - g))/2`. -/
theorem hasFDerivAt_smoothMax {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => smoothMax m (f y) (g y))
      (smoothMaxWeight m (f x) (g x) • f' + (1 - smoothMaxWeight m (f x) (g x)) • g') x := by
  have hc : HasFDerivAt (fun y => m (f y - g y)) (deriv m (f x - g x) • (f' - g')) x :=
    (hm.hasDerivAt (f x - g x)).comp_hasFDerivAt x (hf.sub hg)
  have h := ((hf.add hg).add hc).const_mul (1 / 2 : ℝ)
  have e : (fun y => smoothMax m (f y) (g y)) = fun y => 1 / 2 * (f y + g y + m (f y - g y)) := by
    funext y
    unfold smoothMax
    ring
  rw [e]
  convert h using 1
  ext v
  simp only [smoothMaxWeight, _root_.add_apply, _root_.smul_apply,
    _root_.sub_apply, smul_eq_mul]
  ring

theorem fderiv_smoothMax {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => smoothMax m (f y) (g y)) x =
      smoothMaxWeight m (f x) (g x) • fderiv ℝ f x +
        (1 - smoothMaxWeight m (f x) (g x)) • fderiv ℝ g x :=
  (hasFDerivAt_smoothMax hm hf.hasFDerivAt hg.hasFDerivAt).fderiv

theorem differentiableAt_smoothMax {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => smoothMax m (f y) (g y)) x :=
  (hasFDerivAt_smoothMax hm hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

/-- `smax_η(f, g)` is `C^n` on a set where `f` and `g` are. -/
theorem contDiffOn_smoothMax {n : ℕ∞} {f g : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) : ContDiffOn ℝ n (fun y => smoothMax m (f y) (g y)) s := by
  have hc : ContDiffOn ℝ n (fun y => m (f y - g y)) s :=
    (hm.contDiff.of_le (by exact_mod_cast le_top)).comp_contDiffOn (hf.sub hg)
  unfold smoothMax
  exact ((hf.add hg).add hc).div_const 2

theorem contDiff_smoothMax {n : ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun y => smoothMax m (f y) (g y)) :=
  contDiffOn_univ.1 (contDiffOn_smoothMax hm hf.contDiffOn hg.contDiffOn)

/-- The gradient formula in the coordinates of `ℝ^d` (`gradient`). -/
theorem gradient_smoothMax {d : ℕ} {f g : Vec d → ℝ} {x : Vec d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => smoothMax m (f y) (g y)) x =
      smoothMaxWeight m (f x) (g x) • gradient f x +
        (1 - smoothMaxWeight m (f x) (g x)) • gradient g x := by
  funext i
  simp only [gradient, coordinateDerivative, fderiv_smoothMax hm hf hg, Pi.add_apply,
    Pi.smul_apply, _root_.add_apply, _root_.smul_apply]

/-- **The smooth maximum equals `f` near a point where `f - g > η/2`.** -/
theorem smoothMax_eventuallyEq_left {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : η / 2 < f x - g x) :
    (fun y => smoothMax m (f y) (g y)) =ᶠ[𝓝 x] f := by
  filter_upwards [(hf.sub hg).eventually (lt_mem_nhds h)] with y hy
  have hy' : η / 2 < f y - g y := hy
  exact smoothMax_eq_left hm (by linarith)

/-- **The smooth maximum equals `g` near a point where `g - f > η/2`.** -/
theorem smoothMax_eventuallyEq_right {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : η / 2 < g x - f x) :
    (fun y => smoothMax m (f y) (g y)) =ᶠ[𝓝 x] g := by
  filter_upwards [(hg.sub hf).eventually (lt_mem_nhds h)] with y hy
  have hy' : η / 2 < g y - f y := hy
  exact smoothMax_eq_right hm (by linarith)

/-! ### Sign facts for (ii)-(iv) -/

/-- `smax_η(a, b) < 0` forces `a < 0` and `b < 0` (so `{H < 0} ⊆ {G < 0} ∩ {ψ < 0}`, (i)). -/
theorem neg_of_smoothMax_neg {a b : ℝ} (h : smoothMax m a b < 0) : a < 0 ∧ b < 0 := by
  have h1 := max_le_smoothMax hm a b
  exact ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩

/-- **(ii)**: where `b ≤ -3η/4`, `smax_η(a, b) < 0` if and only if `a < 0`. -/
theorem smoothMax_neg_iff {a b : ℝ} (hη : 0 < η) (hb : b ≤ -(3 * η / 4)) :
    smoothMax m a b < 0 ↔ a < 0 := by
  refine ⟨fun h => (neg_of_smoothMax_neg hm h).1, fun ha => ?_⟩
  rcases le_or_gt (b + η / 2) a with h | h
  · rw [smoothMax_eq_left hm h]
    exact ha
  · have h1 := smoothMax_le_max_add hm a b
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab] at h1
      linarith
    · rw [max_eq_left hab] at h1
      linarith

/-- **(ii)**: where `b ≤ -3η/4`, `smax_η(a, b) = 0` if and only if `a = 0`. -/
theorem smoothMax_eq_zero_iff {a b : ℝ} (hη : 0 < η) (hb : b ≤ -(3 * η / 4)) :
    smoothMax m a b = 0 ↔ a = 0 := by
  rcases le_or_gt (b + η / 2) a with h | h
  · rw [smoothMax_eq_left hm h]
  · have h1 := smoothMax_le_max_add hm a b
    have h2 : max a b < b + η / 2 := max_lt h (by linarith)
    constructor
    · intro h0
      linarith
    · intro h0
      linarith

/-- **(iii), third case**: if `smax_η(a, b) = 0` and `a ≤ -5η/4`, then `b - a ≥ η`, so that
`smax_η = b` near the point and `∇H = ∇ψ`. -/
theorem le_sub_of_smoothMax_eq_zero {a b : ℝ} (hη : 0 < η) (h : smoothMax m a b = 0)
    (ha : a ≤ -(5 * η / 4)) : η ≤ b - a := by
  have h1 := smoothMax_le_max_add hm a b
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab] at h1
    linarith
  · rw [max_eq_left hab] at h1
    linarith

end SmoothMax

/-! ## The lower bound of the gradient in (iii) -/

private theorem euclideanSq_nonneg_smax {d : ℕ} (a : Vec d) : 0 ≤ euclideanSq a := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private theorem euclideanSq_eq_euclideanNorm_sq_smax {d : ℕ} (a : Vec d) :
    euclideanSq a = euclideanNorm a ^ 2 := by
  rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg_smax a)]

theorem euclideanSq_convexComb {d : ℕ} (a b : Vec d) (w : ℝ) :
    euclideanSq (w • a + (1 - w) • b) =
      w ^ 2 * euclideanSq a + 2 * w * (1 - w) * dot a b + (1 - w) ^ 2 * euclideanSq b := by
  simp only [euclideanSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The lower bound of (iii)** (plan §2.5): for `|a|, |b| ≥ m₀ ≥ 0`, `a · b ≥ -(1 - θ)|a||b|`,
`θ ∈ [0, 1]` and `λ ∈ [0, 1]`, `|λ a + (1 - λ) b|² ≥ θ m₀²/2`. -/
theorem euclideanSq_convexComb_ge {d : ℕ} {a b : Vec d} {w m₀ θ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm₀ : 0 ≤ m₀) (ha : m₀ ≤ euclideanNorm a)
    (hb : m₀ ≤ euclideanNorm b)
    (hab : -(1 - θ) * (euclideanNorm a * euclideanNorm b) ≤ dot a b) :
    θ * m₀ ^ 2 / 2 ≤ euclideanSq (w • a + (1 - w) • b) := by
  rw [euclideanSq_convexComb, euclideanSq_eq_euclideanNorm_sq_smax a,
    euclideanSq_eq_euclideanNorm_sq_smax b]
  set A := euclideanNorm a
  set B := euclideanNorm b
  set x := w * A with hx
  set y := (1 - w) * B with hy
  have hx0 : 0 ≤ x := mul_nonneg hw0 (hm₀.trans ha)
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) (hm₀.trans hb)
  have hcross : -(1 - θ) * (2 * x * y) ≤ 2 * w * (1 - w) * dot a b := by
    have h2 : 0 ≤ 2 * w * (1 - w) := by have := sub_nonneg.2 hw1; positivity
    calc -(1 - θ) * (2 * x * y) = 2 * w * (1 - w) * (-(1 - θ) * (A * B)) := by
          rw [hx, hy]
          ring
      _ ≤ 2 * w * (1 - w) * dot a b := mul_le_mul_of_nonneg_left hab h2
  have hxy : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hmain : θ * (x ^ 2 + y ^ 2) ≤
      w ^ 2 * A ^ 2 + 2 * w * (1 - w) * dot a b + (1 - w) ^ 2 * B ^ 2 := by
    have e1 : w ^ 2 * A ^ 2 = x ^ 2 := by rw [hx]; ring
    have e2 : (1 - w) ^ 2 * B ^ 2 = y ^ 2 := by rw [hy]; ring
    rw [e1, e2]
    nlinarith
  have hx2 : (w * m₀) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ha hw0) 2
  have hy2 : ((1 - w) * m₀) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by nlinarith)
    (mul_le_mul_of_nonneg_left hb (by linarith)) 2
  have hw2 : 1 / 2 ≤ w ^ 2 + (1 - w) ^ 2 := by nlinarith [sq_nonneg (2 * w - 1)]
  have hm2 : 0 ≤ m₀ ^ 2 := sq_nonneg _
  calc θ * m₀ ^ 2 / 2 ≤ θ * (m₀ ^ 2 * (w ^ 2 + (1 - w) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hw2 hm2
        nlinarith
    _ = θ * ((w * m₀) ^ 2 + ((1 - w) * m₀) ^ 2) := by ring
    _ ≤ θ * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left (add_le_add hx2 hy2) hθ0
    _ ≤ _ := hmain

/-- In particular `λ a + (1 - λ) b ≠ 0` when `θ > 0` and `m₀ > 0`. -/
theorem convexComb_ne_zero {d : ℕ} {a b : Vec d} {w m₀ θ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hm₀ : 0 < m₀) (ha : m₀ ≤ euclideanNorm a)
    (hb : m₀ ≤ euclideanNorm b)
    (hab : -(1 - θ) * (euclideanNorm a * euclideanNorm b) ≤ dot a b) :
    w • a + (1 - w) • b ≠ 0 := by
  intro h0
  have h := euclideanSq_convexComb_ge hw0 hw1 hθ0.le hθ1 hm₀.le ha hb hab
  rw [h0, show euclideanSq (0 : Vec d) = 0 by simp [euclideanSq, dot]] at h
  have : 0 < θ * m₀ ^ 2 / 2 := by positivity
  linarith

/-! ## `∇H ≠ 0` on `{H = 0}`: the case analysis of (iii) -/

/-- **(iii), abstract form.** Let `H = smax_η(f, g)` with `f`, `g` differentiable at `x` and
`H(x) = 0`. Suppose that `∇f(x) ≠ 0` if `f(x) = 0`, that `∇g(x) ≠ 0`, and that, if
`|f(x) - g(x)| ≤ η/2`, the two gradients have lengths at least `m₀ > 0` and are not opposite:
`∇f · ∇g ≥ -(1 - θ)|∇f||∇g|` with `θ ∈ (0, 1]`. Then `∇H(x) ≠ 0`.

Where `f - g > η/2`, `H = f` near `x` (so `f(x) = 0`) and `λ = 1`; where `f - g < -η/2`, `λ = 0` and
`∇H = ∇g`; otherwise `∇H = λ∇f + (1 - λ)∇g` with the lower bound `θ m₀²/2` of
`euclideanSq_convexComb_ge`. In the construction `f = G`, `g = ψ = |· - c|² - r²`: the first
hypothesis is (g), the second is `∇ψ = 2(x - c) ≠ 0`, and the third holds near
`T = {G = 0} ∩ ∂B_r(c)` by the choice of `c` (plan §2.4); the third case of (iii) of the plan
(`G < -δ₁/2`) falls in the case `f - g < -η/2` (`le_sub_of_smoothMax_eq_zero`). -/
theorem gradient_smoothMax_ne_zero {η : ℝ} {m : ℝ → ℝ} (hm : IsSmoothAbs η m) {d : ℕ}
    {f g : Vec d → ℝ} {x : Vec d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hH : smoothMax m (f x) (g x) = 0) (hf0 : f x = 0 → gradient f x ≠ 0)
    (hg0 : gradient g x ≠ 0) {m₀ θ : ℝ} (hm₀ : 0 < m₀) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hangle : |f x - g x| ≤ η / 2 →
      m₀ ≤ euclideanNorm (gradient f x) ∧ m₀ ≤ euclideanNorm (gradient g x) ∧
        -(1 - θ) * (euclideanNorm (gradient f x) * euclideanNorm (gradient g x)) ≤
          dot (gradient f x) (gradient g x)) :
    gradient (fun y => smoothMax m (f y) (g y)) x ≠ 0 := by
  rw [gradient_smoothMax hm hf hg]
  set w := smoothMaxWeight m (f x) (g x)
  rcases lt_or_ge (η / 2) (f x - g x) with h1 | h1
  · have hw : w = 1 := smoothMaxWeight_eq_one hm h1
    have hfx : f x = 0 := by
      rw [← smoothMax_eq_left hm (a := f x) (b := g x) (by linarith)]
      exact hH
    rw [hw, sub_self, zero_smul, add_zero, one_smul]
    exact hf0 hfx
  rcases lt_or_ge (f x - g x) (-(η / 2)) with h2 | h2
  · have hw : w = 0 := smoothMaxWeight_eq_zero hm h2
    rw [hw, zero_smul, zero_add, sub_zero, one_smul]
    exact hg0
  · obtain ⟨ha, hb, hab⟩ := hangle (abs_le.2 ⟨by linarith, h1⟩)
    exact convexComb_ne_zero (smoothMaxWeight_nonneg hm _ _) (smoothMaxWeight_le_one hm _ _)
      hθ0 hθ1 hm₀ ha hb hab

end QSH
