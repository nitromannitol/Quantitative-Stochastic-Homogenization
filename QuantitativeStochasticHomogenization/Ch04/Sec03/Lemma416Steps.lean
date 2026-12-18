import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Defect
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Os
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Bound
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413
import QuantitativeStochasticHomogenization.Ch04.Sec03.ImprovedAdditivity
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec01.Definition45
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Lemma 4.16, first part: (4.58), the Cauchy step and `ξ(∞) = 0`, at a centre `x`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the proof of Lemma 4.16, run at the centre `x` (Lemma 4.15 holds
at every centre, so no stationarity is used). For a vector field `g` (the corrector gradient
`∇φ_ξ`) and `r > 0`:

* `gaussianSmoothedMean g x r = ξ_x(r) = ∫ Φ_{x,2r}(y) (g ∗ Φ_r)(y) dy`, with
  `(g ∗ Φ_r)(y) = ∫ Φ_{y,r}(z) g(z) dz`; by the semigroup property it is `∫ Φ_{x,√5 r} g`
  (`gaussianSmoothedMean_eq`);
* `gaussianSmoothedDefect g x r = ‖g ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})}`, the left side of (4.58).

Deterministic part (the Gaussian energies `∫ Φ_{x,ρ} |g|²` finite for every `ρ > 0`):
* `integral_heatKernel_mul_euclideanSq_sub_mean_le`: the weighted mean is the minimizing constant;
* `euclideanNorm_gaussianSmoothedMean_sub_le` (the Cauchy step of the book, pathwise):
  `|ξ_x(r) - ξ_x(2r)| ≤ ‖g ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})} + 2^d ‖g ∗ Φ_{2r} - ξ_x(2r)‖_{L²(Φ_{x,4r})}`,
  from the triangle inequality, the semigroup `Φ_r ∗ Φ_{√3 r} = Φ_{2r}`, Jensen's inequality and
  `Φ_{x,r} ≤ 4^d Φ_{x,4r}`;
* `gaussianSmoothedDefect_le_mul_sqrt_smoothingDefect`: the pathwise form of (4.58), with
  `R = √5 r` (so `√(R² - r²) = 2r`) and `w = (ξ·x + φ_ξ) / max(1, ‖ξ + ∇φ_ξ‖_{L²(Φ_{x,R})}) ∈ A₁(Φ_{x,R})`:
  `‖g ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})} ≤ max(1, ‖ξ + g‖_{L²(Φ_{x,R})}) X^{1/2}` with `X` the quantity
  of (4.47) at `(x, R, r)`.

Probabilistic part, for the corrector gradient `∇φ_ξ = (S.corrector ξ).grad a`, `|ξ| ≤ 1`, with the
conclusion of Lemma 4.15 at the centre `x` as a hypothesis (`AEOsBound` of `smoothingDefect`, as in
the statement of `lemma_4_15`), and the uniqueness of corrector gradients `hU` (proved in
the repository as `Corrector.ae_grad_eq`, in Chapter 6; it identifies `ξ + ∇φ_ξ` with the corrected
field `G_ξ` of the homogenization datum of the minimal scale):
* `osBound_gaussianSmoothedDefect_corrector`, (4.58): `‖∇φ_ξ ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})} ≤ O_s(C r^{-α})`.
  The normalization: by (3.103) at the scale `max(𝒴, R)` of Proposition 3.21 and
  `Φ_{x,R} ≤ (ρ/R)^d Φ_{x,ρ}`, `‖G_ξ‖_{L²(Φ_{x,R})} ≤ C(1 + (𝒴/r)^{d/2})` with `𝒴 = 𝒴_{sd/2}(x)`
  (Definition 4.5), so `‖·‖ ≤ C X^{1/2} + C (𝒴/r)^{d/2}` (as `X ≤ 1`), and
  `(𝒴_{sd/2}/r)^{d/2} = O_s(C r^{-d/2}) ≤ O_s(C r^{-α})` since `α ≤ d/2` (the book skips this);
* `osBound_gaussianSmoothedMean_sub_corrector`, the Cauchy step: `|ξ_x(r) - ξ_x(2r)| ≤ O_s(C r^{-α})`;
* `osBound_gaussianSmoothedMean_corrector`: `|ξ_x(r)| ≤ O_s(C r^{-α})`. The sequence `ξ_x(2ⁿ r)`
  tends to `0` almost surely by (3.101) of Proposition 3.21 at the centre `x`
  (`|∫ Φ_{x,ρ} G_ξ - ξ| ≤ C ρ^{-μ}|ξ|` for `ρ ≥ 𝒴(x)`); this replaces the ergodic theorem of the book.
  The sum over the scales is Lemma A.4 on `ℕ` (`osBound_tsum_nat`).

The constants depend on `d, Λ, s, α` and the constant of the Lemma 4.15 hypothesis only.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The smoothed mean and the defect -/

/-- `ξ_x(r) = ∫ Φ_{x,2r}(y) (g ∗ Φ_r)(y) dy` with `(g ∗ Φ_r)(y) = ∫ Φ_{y,r}(z) g(z) dz`, the random
vector of (4.58) for `g = ∇φ_ξ` at the centre `x`. -/
def gaussianSmoothedMean (g : Vec d → Vec d) (x : Vec d) (r : ℝ) : Vec d :=
  ∫ y, heatKernel x (2 * r) y • ∫ z, heatKernel y r z • g z

/-- The left side of (4.58): `‖g ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})}`. -/
def gaussianSmoothedDefect (g : Vec d → Vec d) (x : Vec d) (r : ℝ) : ℝ :=
  Real.sqrt (∫ y, heatKernel x (2 * r) y *
    euclideanNorm ((∫ z, heatKernel y r z • g z) - gaussianSmoothedMean g x r) ^ 2)

/-! ## Deterministic part -/

section Deterministic

private theorem continuous_euclideanSq_l416 : Continuous (euclideanSq (d := d)) := by
  unfold euclideanSq dot
  fun_prop

private theorem euclideanSq_nonneg_l416 (v : Vec d) : 0 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- The Gaussian average `y ↦ ∫ Φ_{y,r} f` is measurable. -/
private theorem aestronglyMeasurable_smoothed_l416 (r : ℝ) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun y => ∫ z, heatKernel y r z • f z) volume := by
  have hF : AEStronglyMeasurable (fun w : Vec d × Vec d => heatKernel w.1 r w.2 • f w.2)
      (volume.prod volume) :=
    (continuous_heatKernel_uncurry r).aestronglyMeasurable.smul (hfm.comp_snd (μ := volume))
  exact hF.integral_prod_right'

/-- The components of a Gaussian average. -/
private theorem integral_heatKernel_smul_apply_l416 {f : Vec d → Vec d} {y : Vec d} {ρ : ℝ}
    (hf : Integrable fun z => heatKernel y ρ z • f z) (i : Fin d) :
    (∫ z, heatKernel y ρ z • f z) i = ∫ z, heatKernel y ρ z * f z i := by
  rw [eval_integral (fun j => hf.eval j) i]
  rfl

/-- `|a - b| ≤ |c - a| + |c - b|`. -/
private theorem euclideanNorm_sub_le_l416 (a b c : Vec d) :
    euclideanNorm (a - b) ≤ euclideanNorm (c - a) + euclideanNorm (c - b) := by
  have e : a - b = (c - b) + (-1 : ℝ) • (c - a) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine (euclideanNorm_add_le _ _).trans (le_of_eq ?_)
  rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul, add_comm]

variable {g : Vec d → Vec d} {x : Vec d}

/-- Finite Gaussian energies at the centre `x` give finite Gaussian energies at every centre:
`Φ_{y,ρ} ≤ 2^{d/2} e^{|y-x|²/(4ρ²)} Φ_{x,√2ρ}`. -/
theorem integrable_heatKernel_mul_euclideanSq_of_center (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    (y : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable fun z => heatKernel y ρ z * euclideanSq (g z) := by
  have hc := (hg (Real.sqrt 2 * ρ) (by positivity)).const_mul
    ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq (y - x) / (4 * ρ ^ 2)))
  refine hc.mono' ((heatKernel_aestronglyMeasurable y ρ).mul
    (continuous_euclideanSq_l416.comp_aestronglyMeasurable hgm)) (Eventually.of_forall fun z => ?_)
  have h0 := heatKernel_nonneg y ρ z
  have hq : 0 ≤ euclideanSq (g z) := euclideanSq_nonneg_l416 _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hq)]
  have h1 := mul_le_mul_of_nonneg_right (heatKernel_le_shift y x z hρ) hq
  calc heatKernel y ρ z * euclideanSq (g z) ≤ _ := h1
    _ = _ := by ring

/-- `Φ_{y,ρ} g` is integrable at every centre. -/
theorem integrable_heatKernel_smul_of_center (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    (y : Vec d) {ρ : ℝ} (hρ : 0 < ρ) : Integrable fun z => heatKernel y ρ z • g z :=
  integrable_heatKernel_smul_of_euclideanSq y hρ hgm
    (integrable_heatKernel_mul_euclideanSq_of_center hgm hg y hρ)

/-- `R² = T² + r²` for `T = √(R² - r²)`, `0 < r < R`. -/
private theorem semigroup_data_l416 {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    0 < R ∧ 0 < Real.sqrt (R ^ 2 - r ^ 2) ∧ R ^ 2 = Real.sqrt (R ^ 2 - r ^ 2) ^ 2 + r ^ 2 := by
  refine ⟨hr.trans hrR, sqrt_sq_sub_sq_pos hrR hr.le, ?_⟩
  rw [Real.sq_sqrt (by nlinarith)]
  ring

/-- The smoothed field `g ∗ Φ_r` has finite Gaussian energies at the centre `x`. -/
theorem integrable_heatKernel_mul_euclideanSq_smoothed (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    {r : ℝ} (hr : 0 < r) {T : ℝ} (hT : 0 < T) (η : Vec d) :
    Integrable fun y => heatKernel x T y *
      euclideanSq ((∫ z, heatKernel y r z • g z) - η) := by
  have hR : 0 < Real.sqrt (T ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hRTr : Real.sqrt (T ^ 2 + r ^ 2) ^ 2 = T ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  exact integrable_heatKernel_mul_euclideanSq_smoothed_sub x hr hT hR hRTr hgm (hg _ hR) η

/-- **The semigroup property for vector averages**: for `0 < r < R` and every centre `y`,
`∫ Φ_{y,R} g = ∫ Φ_{y,√(R²-r²)}(z) (g ∗ Φ_r)(z) dz`. -/
theorem integral_heatKernel_smul_semigroup (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    (y : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (∫ z, heatKernel y R z • g z) =
      ∫ z, heatKernel y (Real.sqrt (R ^ 2 - r ^ 2)) z • ∫ w, heatKernel z r w • g w := by
  obtain ⟨hR, hT, hRTr⟩ := semigroup_data_l416 hr hrR
  have hEy := integrable_heatKernel_mul_euclideanSq_of_center hgm hg y hR
  have hF : Integrable fun z => heatKernel y (Real.sqrt (R ^ 2 - r ^ 2)) z •
      ∫ w, heatKernel z r w • g w := by
    have h2 := integrable_heatKernel_mul_euclideanSq_smoothed_sub y hr hT hR hRTr hgm hEy 0
    simp only [sub_zero] at h2
    exact integrable_heatKernel_smul_of_euclideanSq y hT (aestronglyMeasurable_smoothed_l416 r hgm) h2
  have hyR := integrable_heatKernel_smul_of_center hgm hg y hR
  funext i
  rw [integral_heatKernel_smul_apply_l416 hyR i, integral_heatKernel_smul_apply_l416 hF i]
  have hcomp : ∀ z, (∫ w, heatKernel z r w • g w) i = ∫ w, heatKernel z r w * g w i := fun z =>
    integral_heatKernel_smul_apply_l416 (integrable_heatKernel_smul_of_center hgm hg z hr) i
  simp only [hcomp]
  have hI : Integrable fun z => heatKernel y R z * g z i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hyR.eval i
  exact (integral_heatKernel_mul_eq_integral_integral y hr hrR hI).2.2

/-- `√5 r > r` and `√((√5 r)² - r²) = 2r`. -/
private theorem sqrt_five_data_l416 {r : ℝ} (hr : 0 < r) :
    r < Real.sqrt 5 * r ∧ Real.sqrt ((Real.sqrt 5 * r) ^ 2 - r ^ 2) = 2 * r := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by nlinarith, ?_⟩
  rw [show (Real.sqrt 5 * r) ^ 2 - r ^ 2 = (2 * r) ^ 2 by rw [mul_pow, h5]; ring]
  exact Real.sqrt_sq (by linarith)

/-- **`ξ_x(r) = ∫ Φ_{x,√5 r} g`** (the semigroup property, `√((√5 r)² - r²) = 2r`). -/
theorem gaussianSmoothedMean_eq (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    {r : ℝ} (hr : 0 < r) :
    gaussianSmoothedMean g x r = ∫ z, heatKernel x (Real.sqrt 5 * r) z • g z := by
  obtain ⟨h1, h2⟩ := sqrt_five_data_l416 hr
  rw [integral_heatKernel_smul_semigroup hgm hg x hr h1, h2]
  rfl

/-- `∫ Φ (f·v) = (∫ Φ f)·v`. -/
private theorem heatKernel_mul_dot_l416 {f : Vec d → Vec d} {T : ℝ}
    (hfi : Integrable fun y => heatKernel x T y • f y) (v : Vec d) :
    (Integrable fun y => heatKernel x T y * dot (f y) v) ∧
      ∫ y, heatKernel x T y * dot (f y) v = dot (∫ y, heatKernel x T y • f y) v := by
  have hc : ∀ i, Integrable fun y => heatKernel x T y * f y i * v i := fun i => by
    have h := (hfi.eval i).mul_const (v i)
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have e : (fun y => heatKernel x T y * dot (f y) v) =
      fun y => ∑ i, heatKernel x T y * f y i * v i := by
    funext y
    simp only [dot, Finset.mul_sum, mul_assoc]
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => hc i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hc i]
  simp only [dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, integral_heatKernel_smul_apply_l416 hfi i]

/-- **The weighted mean is the minimizing constant**: for `f` measurable with `Φ_{x,T} |f|²`
integrable and `m = ∫ Φ_{x,T} f`, `∫ Φ_{x,T} |f - m|² ≤ ∫ Φ_{x,T} |f - η|²` for every `η`. -/
theorem integral_heatKernel_mul_euclideanSq_sub_mean_le {T : ℝ} (hT : 0 < T) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun y => heatKernel x T y * euclideanSq (f y)) (η : Vec d) :
    ∫ y, heatKernel x T y * euclideanSq (f y - ∫ z, heatKernel x T z • f z) ≤
      ∫ y, heatKernel x T y * euclideanSq (f y - η) := by
  set m := ∫ z, heatKernel x T z • f z with hm
  have key : ∀ u : Vec d, euclideanSq (u - η) =
      euclideanSq (u - m) + 2 * dot u (m - η) + (euclideanSq η - euclideanSq m) := by
    intro u
    simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key2 : 2 * dot m (m - η) + (euclideanSq η - euclideanSq m) = euclideanSq (m - η) := by
    simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hΦ := integrable_heatKernel x hT
  have h1 := integrable_heatKernel_mul_euclideanSq_sub x hT hfm hf m
  have hfi := integrable_heatKernel_smul_of_euclideanSq x hT hfm hf
  obtain ⟨h2, hdot⟩ := heatKernel_mul_dot_l416 hfi (m - η)
  have e : (fun y => heatKernel x T y * euclideanSq (f y - η)) = fun y =>
      heatKernel x T y * euclideanSq (f y - m) + 2 * (heatKernel x T y * dot (f y) (m - η)) +
        heatKernel x T y * (euclideanSq η - euclideanSq m) := by
    funext y
    rw [key]
    ring
  have h12 : Integrable fun y => heatKernel x T y * euclideanSq (f y - m) +
      2 * (heatKernel x T y * dot (f y) (m - η)) := h1.add (h2.const_mul 2)
  have h3 : Integrable fun y => heatKernel x T y * (euclideanSq η - euclideanSq m) :=
    hΦ.mul_const _
  have h2' : Integrable fun y => 2 * (heatKernel x T y * dot (f y) (m - η)) := h2.const_mul 2
  rw [e, integral_add h12 h3, integral_add h1 h2', integral_const_mul, integral_mul_const, hdot,
    integral_heatKernel x hT, one_mul]
  have h0 : 0 ≤ 2 * dot m (m - η) + (euclideanSq η - euclideanSq m) := by
    rw [key2]
    exact euclideanSq_nonneg_l416 _
  linarith

/-- **The Cauchy step, pathwise**: for `r > 0`,
`|ξ_x(r) - ξ_x(2r)| ≤ ‖g ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})} + 2^d ‖g ∗ Φ_{2r} - ξ_x(2r)‖_{L²(Φ_{x,4r})}`,
from the triangle inequality, the semigroup `Φ_r ∗ Φ_{√3 r} = Φ_{2r}`, Jensen's inequality and
`Φ_{x,r} ≤ 4^d Φ_{x,4r}`. -/
theorem euclideanNorm_gaussianSmoothedMean_sub_le (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    {r : ℝ} (hr : 0 < r) :
    euclideanNorm (gaussianSmoothedMean g x r - gaussianSmoothedMean g x (2 * r)) ≤
      gaussianSmoothedDefect g x r + 2 ^ d * gaussianSmoothedDefect g x (2 * r) := by
  have h2r : 0 < 2 * r := by linarith
  have h4r : 0 < 2 * (2 * r) := by linarith
  set a := gaussianSmoothedMean g x r with ha
  set b := gaussianSmoothedMean g x (2 * r) with hb
  set fr : Vec d → Vec d := fun y => ∫ z, heatKernel y r z • g z with hfr
  set F : Vec d → Vec d := fun y => ∫ z, heatKernel y (2 * r) z • g z with hF
  have hfrm : AEStronglyMeasurable fr volume := aestronglyMeasurable_smoothed_l416 r hgm
  have hFm : AEStronglyMeasurable F volume := aestronglyMeasurable_smoothed_l416 (2 * r) hgm
  -- the semigroup at every centre: `F = fr ∗ Φ_{√3 r}`
  have hrR : r < 2 * r := by linarith
  have hsemi : ∀ y, F y = ∫ z, heatKernel y (Real.sqrt ((2 * r) ^ 2 - r ^ 2)) z • fr z :=
    fun y => integral_heatKernel_smul_semigroup hgm hg y hr hrR
  obtain ⟨-, hT3, hRT3⟩ := semigroup_data_l416 hr hrR
  -- integrability
  have hFint : Integrable fun y => heatKernel x r y * euclideanSq (F y) := by
    have h := integrable_heatKernel_mul_euclideanSq_smoothed hgm hg h2r hr 0
    simpa only [sub_zero] using h
  have hfrint : Integrable fun y => heatKernel x (2 * r) y * euclideanSq (fr y) := by
    have h := integrable_heatKernel_mul_euclideanSq_smoothed hgm hg hr h2r 0
    simpa only [sub_zero] using h
  set c := ∫ y, heatKernel x r y • F y with hc
  -- `|c - a|² ≤ ‖F - a‖²_{L²(Φ_{x,r})} ≤ ‖fr - a‖²_{L²(Φ_{x,2r})}`
  have hca : euclideanSq (c - a) ≤ ∫ y, heatKernel x (2 * r) y * euclideanSq (fr y - a) := by
    refine (euclideanSq_integral_heatKernel_smul_sub_le x hr hFm hFint a).trans (le_of_eq_of_le ?_
      (integral_heatKernel_mul_euclideanSq_smoothed_sub_le x hT3 hr h2r
        (by linarith [hRT3]) hfrm hfrint a))
    simp only [hsemi]
  -- `|c - b|² ≤ ‖F - b‖²_{L²(Φ_{x,r})} ≤ 4^d ‖F - b‖²_{L²(Φ_{x,4r})}`
  have hcb : euclideanSq (c - b) ≤
      4 ^ d * ∫ y, heatKernel x (2 * (2 * r)) y * euclideanSq (F y - b) := by
    refine (euclideanSq_integral_heatKernel_smul_sub_le x hr hFm hFint b).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
      mul_nonneg (heatKernel_nonneg x r y) (euclideanSq_nonneg_l416 _))
      ((integrable_heatKernel_mul_euclideanSq_smoothed hgm hg h2r h4r b).const_mul _)
      (Eventually.of_forall fun y => ?_)
    have h := heatKernel_le_mul x hr (show r ≤ 2 * (2 * r) by linarith) y
    rw [show 2 * (2 * r) / r = 4 by field_simp; ring] at h
    have h' := mul_le_mul_of_nonneg_right h (euclideanSq_nonneg_l416 (F y - b))
    calc heatKernel x r y * euclideanSq (F y - b) ≤ _ := h'
      _ = _ := by ring
  -- the defects
  have hDa : gaussianSmoothedDefect g x r =
      Real.sqrt (∫ y, heatKernel x (2 * r) y * euclideanSq (fr y - a)) := by
    simp only [gaussianSmoothedDefect, euclideanNorm_sq]
    rfl
  have hDb : gaussianSmoothedDefect g x (2 * r) =
      Real.sqrt (∫ y, heatKernel x (2 * (2 * r)) y * euclideanSq (F y - b)) := by
    simp only [gaussianSmoothedDefect, euclideanNorm_sq]
    rfl
  have hna : euclideanNorm (c - a) ≤ gaussianSmoothedDefect g x r := by
    rw [hDa]
    exact Real.sqrt_le_sqrt hca
  have hnb : euclideanNorm (c - b) ≤ 2 ^ d * gaussianSmoothedDefect g x (2 * r) := by
    rw [hDb, show (2 : ℝ) ^ d = Real.sqrt (4 ^ d) by
      rw [show (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)], ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hcb
  exact (euclideanNorm_sub_le_l416 a b c).trans (add_le_add hna hnb)

end Deterministic

/-! ## (4.58), pathwise -/

section Pathwise

variable {a : CoefficientField d Λ} {g : Vec d → Vec d} {x ξ : Vec d}

/-- `Φ_{x,R} |ξ + g|²` is integrable. -/
private theorem integrable_heatKernel_mul_euclideanSq_const_add_l416
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    {R : ℝ} (hR : 0 < R) :
    Integrable fun z => heatKernel x R z * euclideanSq (ξ + g z) := by
  refine (((integrable_heatKernel x hR).mul_const (2 * euclideanSq ξ)).add
    ((hg R hR).const_mul 2)).mono' ((heatKernel_aestronglyMeasurable x R).mul
      (continuous_euclideanSq_l416.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add hgm))) (Eventually.of_forall fun z => ?_)
  have h0 := heatKernel_nonneg x R z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (euclideanSq_nonneg_l416 _))]
  have h1 := mul_le_mul_of_nonneg_left (euclideanSq_add_le_two ξ (g z)) h0
  simp only [Pi.add_apply]
  linarith

/-- **(4.58), pathwise**: with `R = √5 r` (so that `√(R² - r²) = 2r`), if `w ∈ A₁` has gradient
`ξ + g` (the corrected field `ξ + ∇φ_ξ`), then `w / max(1, ‖ξ + g‖_{L²(Φ_{x,R})}) ∈ A₁(Φ_{x,R})`, the
weighted mean `ξ_x(r)` is the minimizing constant, and
`‖g ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})} ≤ max(1, ‖ξ + g‖_{L²(Φ_{x,R})}) X^{1/2}` with
`X = smoothingDefect a x R r`, the quantity of (4.47). -/
theorem gaussianSmoothedDefect_le_mul_sqrt_smoothingDefect (hΛ : 1 ≤ Λ)
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    (w : HarmonicA1 a) (hw : w.grad =ᵐ[volume] fun z => ξ + g z) {r : ℝ} (hr : 0 < r) :
    gaussianSmoothedDefect g x r ≤
      max 1 (Real.sqrt (∫ z, heatKernel x (Real.sqrt 5 * r) z * euclideanSq (ξ + g z))) *
        Real.sqrt (smoothingDefect a x (Real.sqrt 5 * r) r) := by
  obtain ⟨hrR, hT⟩ := sqrt_five_data_l416 hr
  have h2r : 0 < 2 * r := by linarith
  set R := Real.sqrt 5 * r with hRdef
  have hR : 0 < R := hr.trans hrR
  have hEint := integrable_heatKernel_mul_euclideanSq_const_add_l416 (ξ := ξ) hgm hg hR
  set N := Real.sqrt (∫ z, heatKernel x R z * euclideanSq (ξ + g z)) with hN
  set M := max 1 N with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hw'g : (w.smul M⁻¹).grad =ᵐ[volume] fun z => M⁻¹ • (ξ + g z) := by
    filter_upwards [hw] with z hz
    rw [HarmonicA1.smul_grad, hz]
  -- `w / M ∈ A₁(Φ_{x,R})`
  have hw'1 : Real.sqrt (∫ z, heatKernel x R z * euclideanNorm ((w.smul M⁻¹).grad z) ^ 2) ≤ 1 := by
    have e : ∫ z, heatKernel x R z * euclideanNorm ((w.smul M⁻¹).grad z) ^ 2 = (N / M) ^ 2 := by
      rw [div_pow, hN, Real.sq_sqrt (integral_nonneg fun z =>
        mul_nonneg (heatKernel_nonneg x R z) (euclideanSq_nonneg_l416 _)), div_eq_inv_mul,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hw'g] with z hz
      rw [hz, euclideanNorm_sq, euclideanSq_smul_sq', inv_pow]
      ring
    have hNM : N / M ≤ 1 := (div_le_one hM0).2 (le_max_right _ _)
    have hNM0 : 0 ≤ N / M := div_nonneg (Real.sqrt_nonneg _) hM0.le
    rw [e, Real.sqrt_sq hNM0]
    exact hNM
  have hX := sInf_le_smoothingDefect hΛ x hr hrR (w.smul M⁻¹) hw'1
  rw [hT] at hX
  -- `∇(w/M) ∗ Φ_r = M⁻¹ (ξ + g ∗ Φ_r)`
  have hsm : ∀ y, (∫ z, heatKernel y r z • (w.smul M⁻¹).grad z) =
      M⁻¹ • (ξ + ∫ z, heatKernel y r z • g z) := by
    intro y
    have hint := integrable_heatKernel_smul_of_center hgm hg y hr
    have h1 : (fun z => heatKernel y r z • (w.smul M⁻¹).grad z) =ᵐ[volume]
        fun z => M⁻¹ • (heatKernel y r z • ξ + heatKernel y r z • g z) := by
      filter_upwards [hw'g] with z hz
      rw [hz, smul_comm, smul_add]
    rw [integral_congr_ae h1, integral_smul, integral_add ((integrable_heatKernel y hr).smul_const ξ)
      hint, integral_smul_const, integral_heatKernel y hr, one_smul]
  -- the minimizing constant
  have hfint : Integrable fun y => heatKernel x (2 * r) y *
      euclideanSq (∫ z, heatKernel y r z • g z) := by
    have h := integrable_heatKernel_mul_euclideanSq_smoothed hgm hg hr h2r 0
    simpa only [sub_zero] using h
  have hmin : M⁻¹ ^ 2 * gaussianSmoothedDefect g x r ^ 2 ≤ sInf (Set.range fun η : Vec d =>
      ∫ y, heatKernel x (2 * r) y *
        euclideanNorm ((∫ z, heatKernel y r z • (w.smul M⁻¹).grad z) - η) ^ 2) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨η, rfl⟩
    have e1 : ∀ y, heatKernel x (2 * r) y *
        euclideanNorm ((∫ z, heatKernel y r z • (w.smul M⁻¹).grad z) - η) ^ 2 =
        M⁻¹ ^ 2 * (heatKernel x (2 * r) y *
          euclideanSq ((∫ z, heatKernel y r z • g z) - (M • η - ξ))) := by
      intro y
      have hv : M⁻¹ • (ξ + ∫ z, heatKernel y r z • g z) - η =
          M⁻¹ • ((∫ z, heatKernel y r z • g z) - (M • η - ξ)) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [hsm y, euclideanNorm_sq, hv, euclideanSq_smul_sq']
      ring
    simp only [e1]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [gaussianSmoothedDefect, Real.sq_sqrt (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x (2 * r) y) (sq_nonneg _))]
    simp only [euclideanNorm_sq]
    exact integral_heatKernel_mul_euclideanSq_sub_mean_le h2r
      (aestronglyMeasurable_smoothed_l416 r hgm) hfint (M • η - ξ)
  -- conclusion
  have hD0 : 0 ≤ gaussianSmoothedDefect g x r := Real.sqrt_nonneg _
  have hfinal : gaussianSmoothedDefect g x r ^ 2 ≤ M ^ 2 * smoothingDefect a x R r := by
    have h := hmin.trans hX
    have hM2 : M ^ 2 * M⁻¹ ^ 2 = 1 := by field_simp
    calc gaussianSmoothedDefect g x r ^ 2
        = M ^ 2 * (M⁻¹ ^ 2 * gaussianSmoothedDefect g x r ^ 2) := by
          rw [← mul_assoc, hM2, one_mul]
      _ ≤ M ^ 2 * smoothingDefect a x R r := mul_le_mul_of_nonneg_left h (by positivity)
  calc gaussianSmoothedDefect g x r = Real.sqrt (gaussianSmoothedDefect g x r ^ 2) :=
        (Real.sqrt_sq hD0).symm
    _ ≤ Real.sqrt (M ^ 2 * smoothingDefect a x R r) := Real.sqrt_le_sqrt hfinal
    _ = M * Real.sqrt (smoothingDefect a x R r) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0.le]

end Pathwise

/-! ## Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → Vec d}

private theorem continuous_euclideanNorm_l416 : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem stronglyMeasurable_smoothed_family_l416
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (r : ℝ) :
    StronglyMeasurable fun q : Ω × Vec d => ∫ z, heatKernel q.2 r z • G q.1 z := by
  have h : StronglyMeasurable fun p : (Ω × Vec d) × Vec d => heatKernel p.1.2 r p.2 • G p.1.1 p.2 :=
    (((continuous_heatKernel_uncurry r).measurable.comp
      (measurable_fst.snd.prodMk measurable_snd)).smul
      (hG.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  exact h.integral_prod_right'

/-- `ξ_x(r)` is measurable in the randomness, for a jointly measurable family of fields. -/
theorem measurable_gaussianSmoothedMean (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (x : Vec d) (r : ℝ) : Measurable fun ω => gaussianSmoothedMean (G ω) x r := by
  have h1 := stronglyMeasurable_smoothed_family_l416 hG r
  have hΦ : Measurable fun y : Vec d => heatKernel x (2 * r) y :=
    ((continuous_heatKernel_uncurry (2 * r)).comp (continuous_const.prodMk continuous_id)).measurable
  have h2 : StronglyMeasurable fun q : Ω × Vec d =>
      heatKernel x (2 * r) q.2 • ∫ z, heatKernel q.2 r z • G q.1 z :=
    ((hΦ.comp measurable_snd).smul h1.measurable).stronglyMeasurable
  exact h2.integral_prod_right'.measurable

/-- The defect of (4.58) is measurable in the randomness. -/
theorem measurable_gaussianSmoothedDefect (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (x : Vec d) (r : ℝ) : Measurable fun ω => gaussianSmoothedDefect (G ω) x r := by
  have h1 := stronglyMeasurable_smoothed_family_l416 hG r
  have hm := measurable_gaussianSmoothedMean hG x r
  have hΦ : Measurable fun y : Vec d => heatKernel x (2 * r) y :=
    ((continuous_heatKernel_uncurry (2 * r)).comp (continuous_const.prodMk continuous_id)).measurable
  have h2 : StronglyMeasurable fun q : Ω × Vec d => heatKernel x (2 * r) q.2 *
      euclideanNorm ((∫ z, heatKernel q.2 r z • G q.1 z) - gaussianSmoothedMean (G q.1) x r) ^ 2 :=
    ((hΦ.comp measurable_snd).mul ((continuous_euclideanNorm_l416.measurable.comp
      (h1.measurable.sub (hm.comp measurable_fst))).pow_const 2)).stronglyMeasurable
  exact h2.integral_prod_right'.measurable.sqrt

end Measurability

/-! ## Lemma A.4 on `ℕ` -/

/-- **Lemma A.4 on `ℕ`** (every `s > 0`): nonnegative `Xₙ ≤ O_s(θₙ)` with summable scales are almost
surely summable and `∑ₙ Xₙ ≤ O_s(C_s ∑ₙ θₙ)` with `C_s = averageConstant s` (`= 1` for `s ≥ 1`). -/
theorem osBound_tsum_nat {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {θ : ℕ → ℝ} {s : ℝ} (hX0 : ∀ n ω, 0 ≤ X n ω) (hθ : Summable θ)
    (hX : ∀ n, OsBound Q (X n) s (θ n)) :
    (∀ᵐ ω ∂Q, Summable fun n => X n ω) ∧
      OsBound Q (fun ω => ∑' n, X n ω) s (averageConstant s * ∑' n, θ n) := by
  have hθ0 : ∀ n, 0 < θ n := fun n => (hX n).scale_pos
  have hXm : Measurable (Function.uncurry X) :=
    measurable_from_prod_countable_right fun n => (hX n).1
  have hθi : Integrable θ Measure.count :=
    integrable_count_iff.2 (by simpa only [Real.norm_eq_abs, abs_of_pos (hθ0 _)] using hθ)
  have hθpos : 0 < ∫ n, θ n ∂Measure.count := by
    rw [integral_count_nat_eq_tsum]
    exact hθ.tsum_pos (fun n => (hθ0 n).le) 0 (hθ0 0)
  have hsum0 : 0 ≤ ∑' n, θ n := tsum_nonneg fun n => (hθ0 n).le
  rcases le_or_gt 1 s with hs1 | hs1
  · obtain ⟨hsum, hos⟩ := osBound_integral (μ := Measure.count) hs1 hXm hX0
      (measurable_of_countable _) hθi hθpos hX
    simp only [integral_count_nat_eq_tsum] at hos
    refine ⟨?_, hos.mono_scale (le_mul_of_one_le_left hsum0 (one_le_averageConstant s))⟩
    filter_upwards [hsum] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ ω)] using integrable_count_iff.1 hω
  · obtain ⟨hsum, hos⟩ := osBound_integral_of_lt_one (μ := Measure.count) hs1 hXm hX0
      (measurable_of_countable _) hθi hθpos hX
    simp only [integral_count_nat_eq_tsum] at hos
    refine ⟨?_, hos.mono_scale (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum0)⟩
    filter_upwards [hsum] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ ω)] using integrable_count_iff.1 hω

/-! ## The corrector gradient -/

section Random

variable {P : Measure (CoefficientField d Λ)}

/-- **(3.103) below and above the scale**: if (3.101)–(3.103) hold at the masks `Φ_{x,ρ}`,
`ρ ≥ Y₀ ≥ 1`, with error `C_Y ρ^{-μ}`, and `ξ·āξ ≤ Λ|ξ|²`, then for every `ρ > 0` the Gaussian energy
of the corrected field is finite and `∫ Φ_{x,ρ} |G_ξ|² ≤ (max(Y₀, ρ)/ρ)^d (Λ + 2C_Y) |ξ|²`
(`Φ_{x,ρ} ≤ (ρ'/ρ)^d Φ_{x,ρ'}` with `ρ' = max(Y₀, ρ)`). -/
theorem integral_heatKernel_mul_euclideanSq_correctedField_le (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {Y₀ CY μ : ℝ} (hY₁ : 1 ≤ Y₀) (hCY : 0 ≤ CY)
    (hμ : 0 ≤ μ) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hb : ∀ ρ : ℝ, Y₀ ≤ ρ →
      GaussianAverageBounds a S.homogenized (correctedField S a) x ρ (CY * ρ ^ (-μ)))
    (ξ : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    (Integrable fun z => heatKernel x ρ z * euclideanSq (correctedField S a ξ z)) ∧
      ∫ z, heatKernel x ρ z * euclideanSq (correctedField S a ξ z) ≤
        (max Y₀ ρ / ρ) ^ d * ((Λ + 2 * CY) * euclideanSq ξ) := by
  set ρ' := max Y₀ ρ with hρ'
  have hρ'1 : 1 ≤ ρ' := hY₁.trans (le_max_left _ _)
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le one_pos hρ'1
  have hbd := hb ρ' (le_max_left _ _)
  obtain ⟨hi, hle, -⟩ := correctedField_energy_bounds S a hρ'0 hbd ξ
  obtain ⟨-, -, -, -, -, h6⟩ := hbd ξ
  have hε : CY * ρ' ^ (-μ) ≤ CY :=
    mul_le_of_le_one_right hCY (Real.rpow_le_one_of_one_le_of_nonpos hρ'1 (by linarith))
  have hAξ := (hA ξ).2
  have hi' : Integrable fun z => heatKernel x ρ' z * euclideanSq (correctedField S a ξ z) := by
    simpa only [euclideanNorm_sq] using hi
  have hE : ∫ z, heatKernel x ρ' z * euclideanSq (correctedField S a ξ z) ≤
      (Λ + 2 * CY) * euclideanSq ξ := by
    have h6' := (abs_le.1 h6).2
    rw [euclideanNorm_sq] at h6'
    simp only [euclideanNorm_sq] at hle
    nlinarith [euclideanSq_nonneg_l416 ξ]
  have hpt : ∀ z, heatKernel x ρ z * euclideanSq (correctedField S a ξ z) ≤
      (ρ' / ρ) ^ d * (heatKernel x ρ' z * euclideanSq (correctedField S a ξ z)) := fun z => by
    have h := mul_le_mul_of_nonneg_right (heatKernel_le_mul x hρ (le_max_right Y₀ ρ) z)
      (euclideanSq_nonneg_l416 (correctedField S a ξ z))
    calc _ ≤ _ := h
      _ = _ := by ring
  have hGm : AEStronglyMeasurable (correctedField S a ξ) volume :=
    ((measurable_correctedField S ξ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hint : Integrable fun z => heatKernel x ρ z * euclideanSq (correctedField S a ξ z) := by
    refine (hi'.const_mul ((ρ' / ρ) ^ d)).mono' ((heatKernel_aestronglyMeasurable x ρ).mul
      (continuous_euclideanSq_l416.comp_aestronglyMeasurable hGm)) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg x ρ z)
      (euclideanSq_nonneg_l416 _))]
    exact hpt z
  refine ⟨hint, (integral_mono hint (hi'.const_mul ((ρ' / ρ) ^ d)) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hE (pow_nonneg (div_nonneg hρ'0.le hρ.le) d)

/-- `p + ∑ᵢ pᵢ ∇φ_{eᵢ} = G p`. -/
private theorem correctedAffineGrad_eq_field_l416 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (p : Vec d) : correctedAffineGrad S a p = correctedField S a p := by
  funext x
  rw [correctedAffineGrad, correctedField]
  simp only [correctedCoordinate, smul_add, Finset.sum_add_distrib, sum_smul_unitVector_eq]

/-- (4.12) almost surely, from the first-order Liouville theorem. -/
private theorem ae_gradientsOfA1AreCorrected_l416 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a := by
  filter_upwards [ae_gradients_harmonicA1 firstOrderLiouville_printed hd hΛ hP S] with a ha
  refine ⟨fun w => ?_, fun ξ => ?_⟩
  · obtain ⟨c, hc, -⟩ := ha.1 w
    refine ⟨c, ?_⟩
    filter_upwards [hc] with x hx
    rw [hx, correctedAffineGrad_eq_field_l416]
  · obtain ⟨w, -, hw⟩ := ha.2 ξ
    exact ⟨w, Eventually.of_forall fun x => by rw [hw, correctedAffineGrad_eq_field_l416]⟩

/-- **The good event at the centre `x`.** Let `S'` be the homogenization datum of a minimal scale
`𝒴` (Definition 4.5). Almost surely: `ξ + ∇φ_ξ = G_ξ` a.e. (the uniqueness `hU` of corrector
gradients applied to `φ_ξ` and to the corrector `∑ᵢ ξᵢ φ_{eᵢ}` of `S'`), (3.101)–(3.103) hold at
`Φ_{x,ρ}` for `ρ ≥ 𝒴(x)`, and the Gaussian energies `∫ Φ_{x,ρ} |∇φ_ξ|²` are finite for every
`ρ > 0`. -/
theorem ae_corrector_gaussianEnergy (hΛ : 0 ≤ Λ) (hP : LawHypotheses P)
    (hU : ∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a)
    (S S' : HomogenizationData P) {s' δ μ CY : ℝ} {Y : CoefficientField d Λ → Vec d → ℝ}
    (hY : IsMinimalScale P S' s' δ μ CY Y) (hμ : 0 ≤ μ) (ξ x : Vec d) :
    ∀ᵐ a ∂P, ((fun z => ξ + (S.corrector ξ).grad a z) =ᵐ[volume] correctedField S' a ξ) ∧
      (∀ ρ : ℝ, Y a x ≤ ρ →
        GaussianAverageBounds a S'.homogenized (correctedField S' a) x ρ (CY * ρ ^ (-μ))) ∧
      ∀ ρ : ℝ, 0 < ρ →
        Integrable fun z => heatKernel x ρ z * euclideanSq ((S.corrector ξ).grad a z) := by
  have : IsProbabilityMeasure P := hP.1
  have hA := S'.homogenizedMatrixBounds hΛ
  have hCY : 0 < CY := (hY.osBound x).scale_pos
  filter_upwards [hU ξ (S.corrector ξ) (S'.linearize.corrector ξ), hY.prop321 x] with a hUa hpa
  have hGa : (fun z => ξ + (S.corrector ξ).grad a z) =ᵐ[volume] correctedField S' a ξ := by
    filter_upwards [hUa] with z hz
    rw [correctedField_eq_linearize S' a ξ z, hz]
  refine ⟨hGa, hpa, fun ρ hρ => ?_⟩
  obtain ⟨hint, -⟩ := integral_heatKernel_mul_euclideanSq_correctedField_le S' a x
    (hY.one_le a x) hCY.le hμ hA hpa ξ hρ
  have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
    ((S.corrector ξ).measurable_grad.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine ((hint.const_mul 2).add ((integrable_heatKernel x hρ).mul_const
    (2 * euclideanSq ξ))).mono' ((heatKernel_aestronglyMeasurable x ρ).mul
      (continuous_euclideanSq_l416.comp_aestronglyMeasurable hgm)) ?_
  filter_upwards [hGa] with z hz
  have hz' : ξ + (S.corrector ξ).grad a z = correctedField S' a ξ z := hz
  have e : (S.corrector ξ).grad a z = correctedField S' a ξ z + (-ξ) := by
    rw [← hz']
    abel
  have hneg : euclideanSq (-ξ) = euclideanSq ξ := by
    simp only [euclideanSq, dot, Pi.neg_apply, neg_mul_neg]
  have h0 := heatKernel_nonneg x ρ z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (euclideanSq_nonneg_l416 _))]
  have h1 := mul_le_mul_of_nonneg_left
    (euclideanSq_add_le_two (correctedField S' a ξ z) (-ξ)) h0
  rw [hneg, ← e] at h1
  simp only [Pi.add_apply]
  linarith

/-- `α ≤ d/2` and `s < 2` give `α < d/s`: the range `α ∈ (0, d/2]` of (4.32) lies in the range
`α < d/s` of the Proposition 4.11 extension. -/
theorem lt_div_of_le_half_l411 {s α : ℝ} (hd : 0 < d) (hs0 : 0 < s) (hs2 : s < 2)
    (hα : α ≤ (d : ℝ) / 2) : α < (d : ℝ) / s :=
  hα.trans_lt (div_lt_div_of_pos_left (by exact_mod_cast hd) hs0 hs2)

/-- **(4.58)** at the centre `x`, for `α < d/s` (Proposition 4.11 extension): as
`osBound_gaussianSmoothedDefect_corrector`, normalized with the minimal scale at the exponent
`t = s·max(α, d/2)` (at `α ≤ d/2`, `t = sd/2`): `(max(𝒴, R)/R)^d ≤ 1 + (𝒴/r)^{2m}`,
`m = max(α, d/2)`, and `(𝒴_t/r)^m ≤ O_s(C r^{-α})` by (4.24) at `(t, m)`. -/
theorem osBound_gaussianSmoothedDefect_corrector_ext (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α C₁₅ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hαs : α < (d : ℝ) / s) (hC₁₅ : 0 < C₁₅) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      (∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a) →
      ∀ (S : HomogenizationData P) (ξ : Vec d), euclideanNorm ξ ≤ 1 →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * r) r) (s / 2)
            (C₁₅ * r ^ (-2 * α)) →
          OsBound P (fun a => gaussianSmoothedDefect ((S.corrector ξ).grad a) x r) s
            (C * r ^ (-α)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- the minimal scale at `t = s m`, `m = max(α, d/2)` (at `α ≤ d/2`, `t = sd/2`)
  set m := max α ((d : ℝ) / 2) with hm
  have hm0 : 0 < m := lt_max_of_lt_right (by positivity)
  have hαm : α ≤ m := le_max_left _ _
  have hdm : (d : ℝ) ≤ 2 * m := by linarith [le_max_right α ((d : ℝ) / 2)]
  have hsd0 : 0 < s * m := by positivity
  have hsd : s * m < d := by
    rw [hm, mul_max_of_nonneg _ _ hs0.le]
    exact max_lt ((lt_div_iff₀' hs0).mp hαs) (by nlinarith)
  obtain ⟨δ, μ, CY, -, -, hμ, hCY, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  set K := Λ + 2 * CY with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * ((1 + Real.sqrt K) * Real.sqrt C₁₅ +
    Real.sqrt K * CY ^ m), by positivity, ?_⟩
  intro P hP hU S ξ hξ x r hr h415
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨S', Y, hY⟩ := hex P hP
  obtain ⟨X', hXX', hX'⟩ := h415.exists_osBound
  -- `X^{1/2} ≤ O_s(C₁₅^{1/2} r^{-α})`
  have hZ : OsBound P (fun a => max (X' a) 0) (s / 2) (C₁₅ * r ^ (-2 * α)) := by
    refine ⟨hX'.1.max measurable_const, hX'.2.1, hX'.2.2.1, ?_⟩
    have e : ∀ a, max (max (X' a) 0) 0 = max (X' a) 0 := fun a => max_eq_left (le_max_right _ _)
    simp only [e]
    exact hX'.2.2.2
  have h1 : OsBound P (fun a => max (X' a) 0 ^ (1 / 2 : ℝ)) s (Real.sqrt C₁₅ * r ^ (-α)) := by
    have h := hZ.rpow (fun a => le_max_right _ _) (by norm_num : (0 : ℝ) < 1 / 2)
    have e1 : s / 2 / (1 / 2) = s := by ring
    have e2 : (C₁₅ * r ^ (-2 * α)) ^ (1 / 2 : ℝ) = Real.sqrt C₁₅ * r ^ (-α) := by
      rw [Real.mul_rpow hC₁₅.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
        Real.sqrt_eq_rpow]
      congr 2
      ring
    rwa [e1, e2] at h
  -- `(𝒴/r)^m ≤ O_s(C_Y^m r^{-α})`, `𝒴 = 𝒴_{sm}`
  have h2 : OsBound P (fun a => (Y a x / r) ^ m) s (CY ^ m * r ^ (-α)) := by
    have h := osBound_rpow_div (hY.osBound x) (fun a => zero_le_one.trans (hY.one_le a x)) hr0 hm0
    rw [show s * m / m = s by field_simp] at h
    refine h.mono_scale ?_
    rw [Real.div_rpow hCY.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
      (Real.rpow_nonneg hCY.le _)
  have hsum := osBound_add_le_sum (h1.const_mul (by positivity : 0 < 1 + Real.sqrt K))
    (h2.const_mul (Real.sqrt_pos.mpr hK0))
  have hmeas : Measurable fun a => gaussianSmoothedDefect ((S.corrector ξ).grad a) x r :=
    measurable_gaussianSmoothedDefect (S.corrector ξ).measurable_grad x r
  refine (hsum.mono_scale (le_of_eq (by ring))).of_le_ae hmeas ?_
  filter_upwards [ae_corrector_gaussianEnergy (by linarith) hP hU S S' hY hμ.le ξ x, hXX',
    ae_gradientsOfA1AreCorrected_l416 hd hΛ hP S'] with a hgood hXa hspan
  obtain ⟨hGa, hpa, hga⟩ := hgood
  have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
    ((S.corrector ξ).measurable_grad.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  obtain ⟨w, hw⟩ := hspan.2 ξ
  have hw' : w.grad =ᵐ[volume] fun z => ξ + (S.corrector ξ).grad a z := hw.trans hGa.symm
  have hD := gaussianSmoothedDefect_le_mul_sqrt_smoothingDefect hΛ.le hgm hga w hw' hr0
  obtain ⟨hrR, -⟩ := sqrt_five_data_l416 hr0
  set R := Real.sqrt 5 * r with hRdef
  have hR : 0 < R := hr0.trans hrR
  -- the normalization
  have hNE : ∫ z, heatKernel x R z * euclideanSq (ξ + (S.corrector ξ).grad a z) =
      ∫ z, heatKernel x R z * euclideanSq (correctedField S' a ξ z) :=
    integral_congr_ae (hGa.mono fun z (hz : ξ + (S.corrector ξ).grad a z = correctedField S' a ξ z) => by
      simp only [hz])
  obtain ⟨-, hE⟩ := integral_heatKernel_mul_euclideanSq_correctedField_le S' a x (hY.one_le a x)
    hCY.le hμ.le (S'.homogenizedMatrixBounds (by linarith)) hpa ξ hR
  have hξ2 : euclideanSq ξ ≤ 1 := by
    rw [← euclideanNorm_sq]
    exact pow_le_one₀ (Real.sqrt_nonneg _) hξ
  have hY0 : 0 ≤ Y a x := zero_le_one.trans (hY.one_le a x)
  set T := (Y a x / r) ^ m with hTdef
  have hT0 : 0 ≤ T := Real.rpow_nonneg (div_nonneg hY0 hr0.le) _
  have hmax : (max (Y a x) R / R) ^ d ≤ 1 + T ^ 2 := by
    rcases le_total (Y a x) R with h | h
    · rw [max_eq_right h, div_self hR.ne', one_pow]
      exact le_add_of_nonneg_right (sq_nonneg T)
    · rw [max_eq_left h]
      have h1 : 1 ≤ Y a x / R := (one_le_div hR).mpr h
      have h2 : Y a x / R ≤ Y a x / r := div_le_div_of_nonneg_left hY0 hr0 hrR.le
      calc (Y a x / R) ^ d = (Y a x / R) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (Y a x / r) ^ (d : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ ≤ (Y a x / r) ^ (m * 2) := Real.rpow_le_rpow_of_exponent_le (h1.trans h2) (by linarith)
        _ = T ^ 2 := by rw [hTdef, Real.rpow_mul (div_nonneg hY0 hr0.le), Real.rpow_two]
        _ ≤ 1 + T ^ 2 := le_add_of_nonneg_left zero_le_one
  have hN : Real.sqrt (∫ z, heatKernel x R z * euclideanSq (ξ + (S.corrector ξ).grad a z)) ≤
      Real.sqrt K + Real.sqrt K * T := by
    rw [hNE]
    have hK' : (Λ + 2 * CY) * euclideanSq ξ ≤ K := by
      rw [hK]
      nlinarith [euclideanSq_nonneg_l416 ξ]
    have hI : ∫ z, heatKernel x R z * euclideanSq (correctedField S' a ξ z) ≤
        K * (1 + T ^ 2) := by
      refine hE.trans ?_
      calc (max (Y a x) R / R) ^ d * ((Λ + 2 * CY) * euclideanSq ξ)
          ≤ (1 + T ^ 2) * K :=
            mul_le_mul hmax hK' (mul_nonneg (by linarith) (euclideanSq_nonneg_l416 ξ))
              (by positivity)
        _ = _ := by ring
    have hu : 1 + T ^ 2 ≤ (1 + T) ^ 2 := by nlinarith
    calc _ ≤ Real.sqrt (K * (1 + T ^ 2)) := Real.sqrt_le_sqrt hI
      _ = Real.sqrt K * Real.sqrt (1 + T ^ 2) := Real.sqrt_mul hK0.le _
      _ ≤ Real.sqrt K * (1 + T) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          calc Real.sqrt (1 + T ^ 2) ≤ Real.sqrt ((1 + T) ^ 2) := Real.sqrt_le_sqrt hu
            _ = 1 + T := Real.sqrt_sq (by positivity)
      _ = _ := by ring
  have hM : max 1 (Real.sqrt (∫ z, heatKernel x R z *
      euclideanSq (ξ + (S.corrector ξ).grad a z))) ≤ 1 + Real.sqrt K + Real.sqrt K * T :=
    max_le (by nlinarith [Real.sqrt_nonneg K]) (by linarith)
  have hXnn := smoothingDefect_nonneg a x R r
  have hsq1 : Real.sqrt (smoothingDefect a x R r) ≤ 1 :=
    (Real.sqrt_le_sqrt (smoothingDefect_le_one a x hr0 hrR)).trans_eq Real.sqrt_one
  have hZa : max (X' a) 0 ^ (1 / 2 : ℝ) = Real.sqrt (smoothingDefect a x R r) := by
    rw [← hXa, max_eq_left hXnn, Real.sqrt_eq_rpow]
  rw [hZa]
  have hKT := mul_le_mul_of_nonneg_left hsq1 (mul_nonneg (Real.sqrt_nonneg K) hT0)
  calc gaussianSmoothedDefect ((S.corrector ξ).grad a) x r
      ≤ _ := hD
    _ ≤ (1 + Real.sqrt K + Real.sqrt K * T) * Real.sqrt (smoothingDefect a x R r) :=
        mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)
    _ ≤ (1 + Real.sqrt K) * Real.sqrt (smoothingDefect a x R r) + Real.sqrt K * T := by
        nlinarith [hKT]

/-- **(4.58)** at the centre `x`: under the conclusion of Lemma 4.15 at `(x, R, r)` with
`R = √5 r` (`√(R² - r²) = 2r`), `X ≤ O_{s/2}(C₁₅ r^{-2α})`, the corrector gradient satisfies
`‖∇φ_ξ ∗ Φ_r - ξ_x(r)‖_{L²(Φ_{x,2r})} ≤ O_s(C r^{-α})` for `|ξ| ≤ 1` and `r ≥ 1`. The proof: the
pathwise bound `‖·‖ ≤ max(1, ‖G_ξ‖_{L²(Φ_{x,R})}) X^{1/2}`, the energy bound
`‖G_ξ‖_{L²(Φ_{x,R})} ≤ (Λ + 2C_Y)^{1/2} (1 + (𝒴(x)/r)^{d/2})` with `𝒴 = 𝒴_{sd/2}` (Definition 4.5),
`X ≤ 1`, and `(𝒴_{sd/2}(x)/r)^{d/2} ≤ O_s(C r^{-d/2}) ≤ O_s(C r^{-α})` (`α ≤ d/2`, `r ≥ 1`).
`hU` is the uniqueness of corrector gradients (`Corrector.ae_grad_eq`). The constant depends on
`d, Λ, s` and `C₁₅`. -/
theorem osBound_gaussianSmoothedDefect_corrector (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α C₁₅ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα : α ≤ (d : ℝ) / 2) (hC₁₅ : 0 < C₁₅) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      (∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a) →
      ∀ (S : HomogenizationData P) (ξ : Vec d), euclideanNorm ξ ≤ 1 →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * r) r) (s / 2)
            (C₁₅ * r ^ (-2 * α)) →
          OsBound P (fun a => gaussianSmoothedDefect ((S.corrector ξ).grad a) x r) s
            (C * r ^ (-α)) :=
  osBound_gaussianSmoothedDefect_corrector_ext hd hΛ hs0 hs2 (lt_div_of_le_half_l411 (by omega) hs0
      hs2 hα) hC₁₅

/-- The Cauchy step at the centre `x`, for `α < d/s` (Proposition 4.11 extension). -/
theorem osBound_gaussianSmoothedMean_sub_corrector_ext (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α C₁₅ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hC₁₅ : 0 < C₁₅) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      (∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a) →
      ∀ (S : HomogenizationData P) (ξ : Vec d), euclideanNorm ξ ≤ 1 →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * r) r) (s / 2)
            (C₁₅ * r ^ (-2 * α)) →
          AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * (2 * r)) (2 * r)) (s / 2)
            (C₁₅ * (2 * r) ^ (-2 * α)) →
          OsBound P (fun a => euclideanNorm (gaussianSmoothedMean ((S.corrector ξ).grad a) x r -
            gaussianSmoothedMean ((S.corrector ξ).grad a) x (2 * r))) s (C * r ^ (-α)) := by
  obtain ⟨C₀, hC₀, h458⟩ := osBound_gaussianSmoothedDefect_corrector_ext hd hΛ hs0 hs2 hαs hC₁₅
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsd : s * d / 2 < d := by nlinarith
  obtain ⟨δ, μ, CY, -, -, hμ, -, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (C₀ + 2 ^ d * C₀), by positivity, ?_⟩
  intro P hP hU S ξ hξ x r hr hr1 hr2
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨S', Y, hY⟩ := hex P hP
  have h1 := h458 P hP hU S ξ hξ x r hr hr1
  have h2 := h458 P hP hU S ξ hξ x (2 * r) (by linarith) hr2
  have h2' : OsBound P (fun a => 2 ^ d * gaussianSmoothedDefect ((S.corrector ξ).grad a) x (2 * r))
      s (2 ^ d * (C₀ * r ^ (-α))) := by
    refine (h2.mono_scale ?_).const_mul (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)) hC₀.le
  have hsum := osBound_add_le_sum h1 h2'
  have hmeas : Measurable fun a => euclideanNorm
      (gaussianSmoothedMean ((S.corrector ξ).grad a) x r -
        gaussianSmoothedMean ((S.corrector ξ).grad a) x (2 * r)) :=
    continuous_euclideanNorm_l416.measurable.comp
      ((measurable_gaussianSmoothedMean (S.corrector ξ).measurable_grad x r).sub
        (measurable_gaussianSmoothedMean (S.corrector ξ).measurable_grad x (2 * r)))
  refine (hsum.mono_scale (le_of_eq (by ring))).of_le_ae hmeas ?_
  filter_upwards [ae_corrector_gaussianEnergy (by linarith) hP hU S S' hY hμ.le ξ x] with a hgood
  have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
    ((S.corrector ξ).measurable_grad.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact euclideanNorm_gaussianSmoothedMean_sub_le hgm hgood.2.2 hr0

/-- **The Cauchy step** at the centre `x`: under the conclusion of Lemma 4.15
at `(x, √5 r, r)` and `(x, √5·2r, 2r)`, `|ξ_x(r) - ξ_x(2r)| ≤ O_s(C r^{-α})` for `|ξ| ≤ 1`, `r ≥ 1`.
Pathwise `|ξ_x(r) - ξ_x(2r)| ≤ D(r) + 2^d D(2r)` (`euclideanNorm_gaussianSmoothedMean_sub_le`), and
(4.58) at `r` and `2r`. -/
theorem osBound_gaussianSmoothedMean_sub_corrector (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α C₁₅ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hC₁₅ : 0 < C₁₅) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      (∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a) →
      ∀ (S : HomogenizationData P) (ξ : Vec d), euclideanNorm ξ ≤ 1 →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * r) r) (s / 2)
            (C₁₅ * r ^ (-2 * α)) →
          AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * (2 * r)) (2 * r)) (s / 2)
            (C₁₅ * (2 * r) ^ (-2 * α)) →
          OsBound P (fun a => euclideanNorm (gaussianSmoothedMean ((S.corrector ξ).grad a) x r -
            gaussianSmoothedMean ((S.corrector ξ).grad a) x (2 * r))) s (C * r ^ (-α)) :=
  osBound_gaussianSmoothedMean_sub_corrector_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by
      omega) hs0 hs2 hα) hC₁₅

/-- `|ξ_x(r)| ≤ O_s(C r^{-α})` at the centre `x`, for `α < d/s` (Proposition 4.11 extension). -/
theorem osBound_gaussianSmoothedMean_corrector_ext (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α C₁₅ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hC₁₅ : 0 < C₁₅) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      (∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a) →
      ∀ (S : HomogenizationData P) (ξ : Vec d), euclideanNorm ξ ≤ 1 →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ ρ : ℝ, 1 ≤ ρ → AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * ρ) ρ) (s / 2)
            (C₁₅ * ρ ^ (-2 * α))) →
          OsBound P (fun a => euclideanNorm (gaussianSmoothedMean ((S.corrector ξ).grad a) x r)) s
            (C * r ^ (-α)) := by
  obtain ⟨C₁, hC₁, hcau⟩ := osBound_gaussianSmoothedMean_sub_corrector_ext hd hΛ hs0 hs2 hα0 hαs
      hC₁₅
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsd : s * d / 2 < d := by nlinarith
  obtain ⟨δ, μ, CY, -, -, hμ, hCY, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  set q : ℝ := (2 : ℝ) ^ (-α) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨averageConstant s * (C₁ * (1 - q)⁻¹),
    mul_pos (lt_of_lt_of_le one_pos (one_le_averageConstant s))
      (mul_pos hC₁ (inv_pos.mpr (by linarith))), ?_⟩
  intro P hP hU S ξ hξ x r hr h415
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨S', Y, hY⟩ := hex P hP
  set m : ℕ → CoefficientField d Λ → Vec d :=
    fun n a => gaussianSmoothedMean ((S.corrector ξ).grad a) x (2 ^ n * r) with hm
  set Δ : ℕ → CoefficientField d Λ → ℝ := fun n a => euclideanNorm (m n a - m (n + 1) a) with hΔ
  set θ : ℕ → ℝ := fun n => C₁ * r ^ (-α) * q ^ n with hθ
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) * r = 2 * (2 ^ n * r) := fun n => by ring
  have h1n : ∀ n : ℕ, 1 ≤ (2 : ℝ) ^ n * r := fun n =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr
  have hΔos : ∀ n, OsBound P (Δ n) s (θ n) := by
    intro n
    have h := hcau P hP hU S ξ hξ x (2 ^ n * r) (h1n n) (h415 _ (h1n n))
      (h415 (2 * (2 ^ n * r)) (by linarith [h1n n]))
    have e : (fun a => euclideanNorm (gaussianSmoothedMean ((S.corrector ξ).grad a) x (2 ^ n * r) -
        gaussianSmoothedMean ((S.corrector ξ).grad a) x (2 * (2 ^ n * r)))) = Δ n := by
      funext a
      simp only [hΔ, hm, hpow]
    rw [e] at h
    refine h.mono_scale (le_of_eq ?_)
    have e2 : ((2 : ℝ) ^ n * r) ^ (-α) = r ^ (-α) * q ^ n := by
      rw [Real.mul_rpow (by positivity) hr0.le, mul_comm, hq]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [e2, hθ]
    ring
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => Real.sqrt_nonneg _
  have hθs : Summable θ := (summable_geometric_of_lt_one hq0 hq1).mul_left (C₁ * r ^ (-α))
  have hθsum : ∑' n, θ n = C₁ * r ^ (-α) * (1 - q)⁻¹ := by
    rw [hθ, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  obtain ⟨hsumm, hos⟩ := osBound_tsum_nat hΔ0 hθs hΔos
  rw [hθsum] at hos
  have hmeas : Measurable fun a =>
      euclideanNorm (gaussianSmoothedMean ((S.corrector ξ).grad a) x r) :=
    continuous_euclideanNorm_l416.measurable.comp
      (measurable_gaussianSmoothedMean (S.corrector ξ).measurable_grad x r)
  refine (hos.mono_scale (le_of_eq (by ring))).of_le_ae hmeas ?_
  filter_upwards [ae_corrector_gaussianEnergy (by linarith) hP hU S S' hY hμ.le ξ x, hsumm]
    with a hgood hsa
  obtain ⟨hGa, hpa, hga⟩ := hgood
  have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
    ((S.corrector ξ).measurable_grad.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  -- `|ξ_x(2ᴺ r)| ≤ C_Y (√5 2ᴺ r)^{-μ}` once `√5 2ᴺ r ≥ 𝒴(x)`
  have hlimN : ∀ N : ℕ, Y a x ≤ Real.sqrt 5 * (2 ^ N * r) →
      euclideanNorm (m N a) ≤ CY * (Real.sqrt 5 * (2 ^ N * r)) ^ (-μ) := by
    intro N hN
    have hρ : 0 < (2 : ℝ) ^ N * r := by positivity
    have hR : 0 < Real.sqrt 5 * (2 ^ N * r) := by positivity
    obtain ⟨hGi, -, -, h4, -, -⟩ := hpa _ hN ξ
    have hmeq : m N a = (∫ z, heatKernel x (Real.sqrt 5 * (2 ^ N * r)) z •
        correctedField S' a ξ z) - ξ := by
      simp only [hm]
      rw [gaussianSmoothedMean_eq hgm hga hρ]
      have hc : (fun z => heatKernel x (Real.sqrt 5 * (2 ^ N * r)) z • (S.corrector ξ).grad a z)
          =ᵐ[volume] fun z => heatKernel x (Real.sqrt 5 * (2 ^ N * r)) z •
            correctedField S' a ξ z - heatKernel x (Real.sqrt 5 * (2 ^ N * r)) z • ξ := by
        filter_upwards [hGa] with z hz
        have hz' : ξ + (S.corrector ξ).grad a z = correctedField S' a ξ z := hz
        rw [← hz', smul_add]
        abel
      rw [integral_congr_ae hc, integral_sub hGi ((integrable_heatKernel x hR).smul_const ξ),
        integral_smul_const, integral_heatKernel x hR, one_smul]
    rw [hmeq]
    exact h4.trans (mul_le_of_le_one_right
      (mul_nonneg hCY.le (Real.rpow_nonneg hR.le _)) hξ)
  -- the telescoping sum
  have htel : ∀ N : ℕ, euclideanNorm (m 0 a - m N a) ≤ ∑ n ∈ Finset.range N, Δ n a := by
    intro N
    induction N with
    | zero => simp [euclideanNorm, euclideanSq, dot]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have e : m 0 a - m (N + 1) a = (m 0 a - m N a) + (m N a - m (N + 1) a) := by abel
      rw [e]
      exact (euclideanNorm_add_le _ _).trans (add_le_add ih le_rfl)
  have hbound : ∀ N : ℕ, Y a x ≤ Real.sqrt 5 * (2 ^ N * r) →
      euclideanNorm (m 0 a) ≤ ∑' n, Δ n a + CY * (Real.sqrt 5 * (2 ^ N * r)) ^ (-μ) := by
    intro N hN
    have e : m 0 a = (m 0 a - m N a) + m N a := by abel
    calc euclideanNorm (m 0 a) = euclideanNorm ((m 0 a - m N a) + m N a) := by rw [← e]
      _ ≤ euclideanNorm (m 0 a - m N a) + euclideanNorm (m N a) := euclideanNorm_add_le _ _
      _ ≤ _ := add_le_add ((htel N).trans (hsa.sum_le_tsum _ fun n _ => hΔ0 n a)) (hlimN N hN)
  have hρlim : Tendsto (fun N : ℕ => Real.sqrt 5 * (2 ^ N * r)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hr0).const_mul_atTop
      (by positivity)
  have hlim : Tendsto (fun N : ℕ => ∑' n, Δ n a + CY * (Real.sqrt 5 * (2 ^ N * r)) ^ (-μ))
      atTop (nhds (∑' n, Δ n a + CY * 0)) :=
    tendsto_const_nhds.add (((tendsto_rpow_neg_atTop hμ).comp hρlim).const_mul CY)
  rw [mul_zero, add_zero] at hlim
  have h0r : m 0 a = gaussianSmoothedMean ((S.corrector ξ).grad a) x r := by
    simp only [hm, pow_zero, one_mul]
  rw [← h0r]
  exact ge_of_tendsto hlim ((hρlim.eventually_ge_atTop (Y a x)).mono fun N hN => hbound N hN)

/-- **`|ξ_x(r)| ≤ O_s(C r^{-α})`** at the centre `x` (with `ξ(∞) = 0` from
Proposition 3.21): under the conclusion of Lemma 4.15 at `(x, √5 ρ, ρ)` for every `ρ ≥ 1`, for
`|ξ| ≤ 1` and `r ≥ 1`. The increments `|ξ_x(2ⁿ r) - ξ_x(2ⁿ⁺¹ r)| ≤ O_s(C (2ⁿ r)^{-α})` are summed by
Lemma A.4 on `ℕ` (`osBound_tsum_nat`), and `ξ_x(2ᴺ r) = ∫ Φ_{x,√5 2ᴺ r} G_ξ - ξ` tends to `0` almost
surely by (3.101) at the centre `x` (`|·| ≤ C_Y (√5 2ᴺ r)^{-μ}` once `√5 2ᴺ r ≥ 𝒴(x)`). -/
theorem osBound_gaussianSmoothedMean_corrector (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α C₁₅ : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hC₁₅ : 0 < C₁₅) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      (∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a) →
      ∀ (S : HomogenizationData P) (ξ : Vec d), euclideanNorm ξ ≤ 1 →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ ρ : ℝ, 1 ≤ ρ → AEOsBound P (fun a => smoothingDefect a x (Real.sqrt 5 * ρ) ρ) (s / 2)
            (C₁₅ * ρ ^ (-2 * α))) →
          OsBound P (fun a => euclideanNorm (gaussianSmoothedMean ((S.corrector ξ).grad a) x r)) s
            (C * r ^ (-α)) :=
  osBound_gaussianSmoothedMean_corrector_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega)
      hs0 hs2 hα) hC₁₅

end Random

end QSH
