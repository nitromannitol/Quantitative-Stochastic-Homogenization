import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Defect
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Os
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Bound
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413
import QuantitativeStochasticHomogenization.Ch04.Sec03.ImprovedAdditivity
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec01.Definition45
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification

/-!
# Lemma 4.16, first part: (4.58), the Cauchy step and `ξ(∞) = 0`, at a centre `x`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the proof of Lemma 4.16 (AKM.txt 9355-9383), run at the centre `x` (Lemma 4.15 holds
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
the approved statement of `lemma_4_15`), and the uniqueness of corrector gradients `hU` (proved in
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
  (`|∫ Φ_{x,ρ} G_ξ - ξ| ≤ C ρ^{-μ}|ξ|` for `ρ ≥ 𝒴(x)`); this replaces the ergodic theorem of the book
  (AKM.txt 9385-9387). The sum over the scales is Lemma A.4 on `ℕ` (`osBound_tsum_nat`).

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

/-- **The Cauchy step, pathwise** (AKM.txt 9360-9372): for `r > 0`,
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

end QSH
