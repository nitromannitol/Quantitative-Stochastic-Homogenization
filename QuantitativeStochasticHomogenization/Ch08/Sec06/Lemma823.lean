import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel
import QuantitativeStochasticHomogenization.AppE.GreenUniquenessSteps
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.AppB.TheoremB9

/-!
# Section 8.6, Lemma 8.23: the corrector initial error `v`, (8.81)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 8.23 and its proof (AKM.txt 20843–20883). The function `v` of (8.79) is
`greenCorrectorInitialError`; the statement is `lemma_8_23_statement` of `Statements.lean`.

The printed proof has three steps, followed here in order.

1. (8.82), from (3.94) of Remark 3.19 at `y` above the scale `X ≤ √s`:
   `|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(s, ·))(y)| ⩽ C s^{(1−θ)/2} (1 + |z − y|/√s)`
   (`ae_abs_sub_heatKernelConvolution_le`). Filled gap: the print cites Remark 3.19 only. The
   oscillation bound (3.94) on `B_R(y)` and the comparison of the averages on `B_{√s}(y) ⊆ B_R(y)`
   give `|φ_{e_k} − (φ_{e_k})_{B_{√s}(y)}| ⩽ 2K R^{1−θ}` on `B_R(y)`; the radii `R = (n + 1)√s`
   give the linear growth in `|z − y|/√s` (`ae_abs_sub_setAverage_le`); integrating against
   `Φ(s, · − y)`, whose polynomial moments are absorbed by a Gaussian, compares the heat average
   with `(φ_{e_k})_{B_{√s}(y)}`.
2. The pointwise bound of the integrand of (8.79) by (8.82), the Gaussian bound of `∂_kP̄`
   (`exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay`, Section 8.6 G2) and the
   Nash–Aronson bound (E.7) (`IsNashAronsonBounded`):
   `|…| ⩽ C s^{−θ/2} gaussianDecay γ s (z − y) · gaussianDecay γ (t − s) (x − z)`.
   Filled gap: the factor `1 + |z − y|/√s` of (8.82) is absorbed by lowering the Gaussian exponent
   from `β = (α + Λ⁻¹)/2` to `γ = (α + β)/2 ∈ (α, β)` (`one_add_mul_gaussianDecay_le`).
3. The semigroup property of the Gaussian (`integral_gaussianDecay_mul_g5`) and the definition of
   `v` give (8.81) with the exponent `γ`, hence with `α ⩽ γ`.

The four facts on `gaussianDecay` of `GreenInputs.lean` (Section 8.6, G1) are restated privately
here (`…_g5`). They were written when `GreenInputs.lean` and `HomogenizedHeatKernel.lean` both
declared `QSH.exists_homogenizedHeatKernel_le_gaussianDecay`. Since the G1 rework (`173a87a6`),
`GreenInputs.lean` imports `HomogenizedHeatKernel.lean`, and the private copies clash with nothing.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem euclideanSq_nonneg_g5 (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem measurableSet_ball_g5 (y : Vec d) (r : ℝ) : MeasurableSet (ball y r) := by
  have hc : Continuous fun z : Vec d => euclideanNorm (z - y) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact measurableSet_lt hc.measurable measurable_const

/-! ## The Gaussian envelope (restated from `GreenInputs.lean`) -/

private theorem gaussianDecay_eq_mul_euclideanHeatKernel_g5 {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : Vec d) :
    gaussianDecay α t x = (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) x := by
  have hc : 0 < 4 * Real.pi / α := by positivity
  have hne : (4 * Real.pi / α) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have key : (4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((4 * Real.pi / α) ^ ((d : ℝ) / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  unfold gaussianDecay euclideanHeatKernel
  have h1 : 4 * Real.pi * (t / α) = (4 * Real.pi / α) * t := by ring
  have h2 : -euclideanSq x / (4 * (t / α)) = -(α * euclideanSq x) / (4 * t) := by
    rw [show 4 * (t / α) = 4 * t / α by ring, div_div_eq_mul_div]
    ring
  rw [h1, Real.mul_rpow hc.le ht.le, h2, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hc.le]
  linear_combination (-(t ^ (-((d : ℝ) / 2)) * Real.exp (-(α * euclideanSq x) / (4 * t)))) * key

private theorem integrable_gaussianDecay_g5 {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (gaussianDecay α t : Vec d → ℝ) := by
  have h := (integrable_euclideanHeatKernel (d := d) (div_pos ht hα)).const_mul
    ((4 * Real.pi / α) ^ ((d : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (gaussianDecay_eq_mul_euclideanHeatKernel_g5 hα ht x).symm

private theorem integral_gaussianDecay_g5 {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ x : Vec d, gaussianDecay α t x = (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  simp_rw [gaussianDecay_eq_mul_euclideanHeatKernel_g5 hα ht]
  rw [integral_const_mul, integral_euclideanHeatKernel (div_pos ht hα), mul_one]

/-- The semigroup property of the Gaussian envelope (`integral_gaussianDecay_mul` of
`GreenInputs.lean`). -/
private theorem integral_gaussianDecay_mul_g5 {α s t : ℝ} (hα : 0 < α) (hs : 0 < s)
    (ht : 0 < t) (x z : Vec d) :
    ∫ y, gaussianDecay α s (x - y) * gaussianDecay α t (y - z) =
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * gaussianDecay α (s + t) (x - z) := by
  simp_rw [gaussianDecay_eq_mul_euclideanHeatKernel_g5 hα hs,
    gaussianDecay_eq_mul_euclideanHeatKernel_g5 hα ht]
  have hfun : ∀ y : Vec d,
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (x - y) *
          ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) (y - z)) =
        ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          (euclideanHeatKernel (s / α) (x - y) * euclideanHeatKernel (t / α) (y - z)) := by
    intro y
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_euclideanHeatKernel_mul (div_pos hs hα) (div_pos ht hα),
    gaussianDecay_eq_mul_euclideanHeatKernel_g5 hα (add_pos hs ht), add_div]
  ring

/-- The envelope decreases in its exponent: `gaussianDecay β t x ⩽ gaussianDecay α t x` for
`α ⩽ β`. -/
theorem gaussianDecay_anti_exponent {α β t : ℝ} (hαβ : α ≤ β) (ht : 0 < t) (x : Vec d) :
    gaussianDecay β t x ≤ gaussianDecay α t x := by
  have he := euclideanSq_nonneg_g5 x
  unfold gaussianDecay
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht.le _)
  have hm : α * euclideanSq x ≤ β * euclideanSq x := mul_le_mul_of_nonneg_right hαβ he
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- The heat kernel as an envelope: `Φ(t, x) = (4π)^{-d/2} gaussianDecay 1 t x`. -/
theorem euclideanHeatKernel_eq_mul_gaussianDecay {t : ℝ} (ht : 0 < t) (x : Vec d) :
    euclideanHeatKernel t x = (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay 1 t x := by
  unfold euclideanHeatKernel gaussianDecay
  rw [Real.mul_rpow (by positivity) ht.le, one_mul]
  ring

/-- **A polynomial factor absorbed by a Gaussian**: `1 + u ⩽ (1 + 1/(4ε)) exp(εu²)`. -/
theorem one_add_le_mul_exp_sq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    1 + u ≤ (1 + 1 / (4 * ε)) * Real.exp (ε * u ^ 2) := by
  have h4 : 0 < 4 * ε := by positivity
  have hu : u ≤ ε * u ^ 2 + 1 / (4 * ε) := by
    rw [← sub_nonneg]
    have : ε * u ^ 2 + 1 / (4 * ε) - u = (2 * ε * u - 1) ^ 2 / (4 * ε) := by
      field_simp
      ring
    rw [this]
    positivity
  have he : 1 + ε * u ^ 2 ≤ Real.exp (ε * u ^ 2) := by
    linarith [Real.add_one_le_exp (ε * u ^ 2)]
  have hc : 0 ≤ 1 / (4 * ε) := by positivity
  have hεu : 0 ≤ ε * u ^ 2 := by positivity
  calc 1 + u ≤ (1 + 1 / (4 * ε)) * (1 + ε * u ^ 2) := by nlinarith
    _ ≤ (1 + 1 / (4 * ε)) * Real.exp (ε * u ^ 2) := by gcongr

/-- **The factor `1 + |w|/√s` absorbed by the envelope**:
`(1 + |w|/√s) gaussianDecay β s w ⩽ (1 + 1/(4ε)) gaussianDecay (β − 4ε) s w`. -/
theorem one_add_mul_gaussianDecay_le {β ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (w : Vec d) :
    (1 + euclideanNorm w / Real.sqrt s) * gaussianDecay β s w ≤
      (1 + 1 / (4 * ε)) * gaussianDecay (β - 4 * ε) s w := by
  have hsq : (euclideanNorm w / Real.sqrt s) ^ 2 = euclideanSq w / s := by
    rw [div_pow, Real.sq_sqrt hs.le, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg_g5 w)]
  have h1 := one_add_le_mul_exp_sq hε (euclideanNorm w / Real.sqrt s)
  rw [hsq] at h1
  have hg : 0 ≤ gaussianDecay β s w := gaussianDecay_nonneg hs w
  have hexp : Real.exp (ε * (euclideanSq w / s)) * Real.exp (-(β * euclideanSq w) / (4 * s)) =
      Real.exp (-((β - 4 * ε) * euclideanSq w) / (4 * s)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (1 + euclideanNorm w / Real.sqrt s) * gaussianDecay β s w
      ≤ (1 + 1 / (4 * ε)) * Real.exp (ε * (euclideanSq w / s)) * gaussianDecay β s w :=
        mul_le_mul_of_nonneg_right h1 hg
    _ = (1 + 1 / (4 * ε)) * s ^ (-(d : ℝ) / 2) *
          (Real.exp (ε * (euclideanSq w / s)) * Real.exp (-(β * euclideanSq w) / (4 * s))) := by
        unfold gaussianDecay
        ring
    _ = (1 + 1 / (4 * ε)) * gaussianDecay (β - 4 * ε) s w := by
        rw [hexp]
        unfold gaussianDecay
        ring

/-! ## Averages over balls -/

/-- If `|f − m| ⩽ c` almost everywhere on `B_r(y)`, then `|(f)_{B_r(y)} − m| ⩽ c`. -/
theorem abs_setAverage_ball_sub_le_of_ae_abs_sub_le {f : Vec d → ℝ} {y : Vec d} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball y r)) {m c : ℝ}
    (hc : ∀ᵐ z ∂(volume.restrict (ball y r)), |f z - m| ≤ c) :
    |(⨍ w in ball y r, f w) - m| ≤ c := by
  have hfin := volume_ball_ne_top_of_pos y hr
  have h0 : volume.real (ball y r) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨(volume_ball_pos_of_pos y hr).ne', hfin⟩
  have hpos : 0 < volume.real (ball y r) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  have : IsFiniteMeasure (volume.restrict (ball y r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hint : ∫ z in ball y r, (f z - m) = (∫ z in ball y r, f z) - volume.real (ball y r) * m := by
    rw [integral_sub hf (integrable_const m), setIntegral_const, smul_eq_mul]
  have hb := norm_setIntegral_le_of_norm_le_const_ae (f := fun z => f z - m) hfin.lt_top
    (by simpa only [Real.norm_eq_abs] using hc)
  rw [Real.norm_eq_abs, hint] at hb
  have hav : (⨍ w in ball y r, f w) - m =
      (volume.real (ball y r))⁻¹ * ((∫ z in ball y r, f z) - volume.real (ball y r) * m) := by
    rw [setAverage_eq, smul_eq_mul]
    field_simp
  rw [hav, abs_mul, abs_inv, abs_of_pos hpos]
  calc (volume.real (ball y r))⁻¹ * |(∫ z in ball y r, f z) - volume.real (ball y r) * m|
      ≤ (volume.real (ball y r))⁻¹ * (c * volume.real (ball y r)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hpos.le)
    _ = c := by field_simp

/-! ## (8.82) from (3.94) -/

section Corrector

variable {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ K : ℝ}

/-- **The correctors are measurable** under (3.94): they are integrable on every ball
`B_R(y)`, `R ⩾ X`, and these balls cover `ℝ^d`. -/
theorem aestronglyMeasurable_of_correctorOscillationAbove
    (hosc : CorrectorOscillationAbove φ y X θ K) (k : Fin d) :
    AEStronglyMeasurable (φ (unitVector k)) volume := by
  have h : ∀ n : ℕ, AEStronglyMeasurable (φ (unitVector k))
      (volume.restrict (ball y (|X| + n + 1))) := fun n =>
    (hosc (|X| + n + 1) (by linarith [le_abs_self X, (n.cast_nonneg : (0 : ℝ) ≤ n)])
      k).1.aestronglyMeasurable
  have hU : (⋃ n : ℕ, ball y (|X| + n + 1)) = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (z - y))
    exact ⟨n, show euclideanNorm (z - y) < |X| + n + 1 by linarith [abs_nonneg X]⟩
  have := aestronglyMeasurable_iUnion_iff.2 h
  rwa [hU, Measure.restrict_univ] at this

/-- **Linear growth of the oscillation** (filled gap of (8.82)): under (3.94) at `y` above `X`,
for `r ⩾ X`, `|φ_{e_k}(z) − (φ_{e_k})_{B_r(y)}| ⩽ 2|K| r^{1−θ} (1 + |z − y|/r)` for almost every
`z`. On `B_R(y)`, `R = (n + 1) r`, (3.94) at the radius `R` and the comparison of the averages on
`B_r(y) ⊆ B_R(y)` give `2|K| R^{1−θ} ⩽ 2|K| r^{1−θ} (n + 1)`. -/
theorem ae_abs_sub_setAverage_le (hθ0 : 0 ≤ θ) (hosc : CorrectorOscillationAbove φ y X θ K)
    {r : ℝ} (hr : 0 < r) (hXr : X ≤ r) (k : Fin d) :
    ∀ᵐ z, |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w| ≤
      2 * |K| * r ^ (1 - θ) * (1 + euclideanNorm (z - y) / r) := by
  have hR : ∀ n : ℕ, ∀ᵐ z, z ∈ ball y (r * ((n : ℝ) + 1)) →
      |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w| ≤
        2 * |K| * (r * ((n : ℝ) + 1)) ^ (1 - θ) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hrR : r ≤ r * ((n : ℝ) + 1) := le_mul_of_one_le_right hr.le (by linarith)
    have hRpos : 0 < r * ((n : ℝ) + 1) := by positivity
    obtain ⟨-, haeR⟩ := hosc (r * ((n : ℝ) + 1)) (hXr.trans hrR) k
    obtain ⟨hintr, -⟩ := hosc r hXr k
    have hK : ∀ᵐ z ∂(volume.restrict (ball y (r * ((n : ℝ) + 1)))),
        |φ (unitVector k) z - ⨍ w in ball y (r * ((n : ℝ) + 1)), φ (unitVector k) w| ≤
          |K| * (r * ((n : ℝ) + 1)) ^ (1 - θ) :=
      haeR.mono fun z hz => hz.trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg hRpos.le _))
    have hsub : ball y r ⊆ ball y (r * ((n : ℝ) + 1)) := fun z hz =>
      show euclideanNorm (z - y) < r * ((n : ℝ) + 1) from lt_of_lt_of_le hz hrR
    have hm := abs_setAverage_ball_sub_le_of_ae_abs_sub_le hr hintr
      (ae_restrict_of_ae_restrict_of_subset hsub hK)
    refine (ae_restrict_iff' (measurableSet_ball_g5 y _)).1 ?_
    filter_upwards [hK] with z hz
    calc |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w|
        = |(φ (unitVector k) z - ⨍ w in ball y (r * ((n : ℝ) + 1)), φ (unitVector k) w) -
            ((⨍ w in ball y r, φ (unitVector k) w) -
              ⨍ w in ball y (r * ((n : ℝ) + 1)), φ (unitVector k) w)| := by
          congr 1
          ring
      _ ≤ _ := abs_sub _ _
      _ ≤ 2 * |K| * (r * ((n : ℝ) + 1)) ^ (1 - θ) := by linarith
  filter_upwards [ae_all_iff.2 hR] with z hz
  have hq0 : 0 ≤ euclideanNorm (z - y) / r := div_nonneg (Real.sqrt_nonneg _) hr.le
  have hlt : euclideanNorm (z - y) / r < ⌊euclideanNorm (z - y) / r⌋₊ + 1 := Nat.lt_floor_add_one _
  have hle : (⌊euclideanNorm (z - y) / r⌋₊ : ℝ) ≤ euclideanNorm (z - y) / r := Nat.floor_le hq0
  set n := ⌊euclideanNorm (z - y) / r⌋₊
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hmem : z ∈ ball y (r * ((n : ℝ) + 1)) := by
    show euclideanNorm (z - y) < r * ((n : ℝ) + 1)
    rw [div_lt_iff₀ hr] at hlt
    linarith
  have hpow : (r * ((n : ℝ) + 1)) ^ (1 - θ) ≤ r ^ (1 - θ) * ((n : ℝ) + 1) := by
    rw [Real.mul_rpow hr.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
    calc ((n : ℝ) + 1) ^ (1 - θ) ≤ ((n : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (n : ℝ) + 1 := Real.rpow_one _
  have hK0 : 0 ≤ 2 * |K| := by positivity
  have hr0 : 0 ≤ r ^ (1 - θ) := Real.rpow_nonneg hr.le _
  calc |φ (unitVector k) z - ⨍ w in ball y r, φ (unitVector k) w|
      ≤ 2 * |K| * (r * ((n : ℝ) + 1)) ^ (1 - θ) := hz n hmem
    _ ≤ 2 * |K| * (r ^ (1 - θ) * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hpow hK0
    _ ≤ 2 * |K| * (r ^ (1 - θ) * (1 + euclideanNorm (z - y) / r)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hr0) hK0
    _ = 2 * |K| * r ^ (1 - θ) * (1 + euclideanNorm (z - y) / r) := by ring

/-- The constant `3 (4π)^{-d/2} (8π)^{d/2}` of the comparison of the heat average with the ball
average. -/
def correctorHeatAverageConst (d : ℕ) : ℝ :=
  3 * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 * Real.pi / (1 / 2)) ^ ((d : ℝ) / 2))

theorem correctorHeatAverageConst_nonneg : 0 ≤ correctorHeatAverageConst d := by
  unfold correctorHeatAverageConst
  positivity

/-- The weight `(1 + |w|/√s) Φ(s, w) ⩽ 3 (4π)^{-d/2} gaussianDecay (1/2) s w`. -/
private theorem one_add_mul_euclideanHeatKernel_le {s : ℝ} (hs : 0 < s) (w : Vec d) :
    (1 + euclideanNorm w / Real.sqrt s) * euclideanHeatKernel s w ≤
      3 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay (1 / 2) s w := by
  have h := one_add_mul_gaussianDecay_le (β := 1) (ε := 1 / 8) (by norm_num) hs w
  rw [show (1 : ℝ) - 4 * (1 / 8) = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / (4 * (1 / 8)) = 3 by norm_num] at h
  rw [euclideanHeatKernel_eq_mul_gaussianDecay hs]
  have hc : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  calc (1 + euclideanNorm w / Real.sqrt s) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay 1 s w)
      = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((1 + euclideanNorm w / Real.sqrt s) * gaussianDecay 1 s w) := by ring
    _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (3 * gaussianDecay (1 / 2) s w) :=
        mul_le_mul_of_nonneg_left h hc
    _ = 3 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay (1 / 2) s w := by ring

/-- **(8.82)** of the proof of Lemma 8.23 (AKM 20857–20864), with the existence of the heat
average: under (3.94) at `y` above `X ⩽ √s`, `(φ_{e_k} ∗ Φ(s, ·))(y)` exists and, for almost
every `z`,
`|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(s, ·))(y)| ⩽ 2|K|(1 + C_d) (√s)^{1−θ} (1 + |z − y|/√s)`.

Filled gap (the print cites Remark 3.19): `ae_abs_sub_setAverage_le` at `r = √s`, and the heat
average minus `(φ_{e_k})_{B_{√s}(y)}` is `∫ (φ_{e_k} − (φ_{e_k})_{B_{√s}(y)}) Φ(s, · − y)`,
bounded by the same growth integrated against `Φ(s, · − y)` (`correctorHeatAverageConst`). -/
theorem hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le (hθ0 : 0 ≤ θ)
    (hosc : CorrectorOscillationAbove φ y X θ K) {s : ℝ} (hs : 0 < s) (hXs : X ≤ Real.sqrt s)
    (k : Fin d) :
    HasHeatAverage (φ (unitVector k)) s y ∧
      ∀ᵐ z, |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| ≤
        2 * |K| * (1 + correctorHeatAverageConst d) * Real.sqrt s ^ (1 - θ) *
          (1 + euclideanNorm (z - y) / Real.sqrt s) := by
  set r := Real.sqrt s with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hs
  set f := φ (unitVector k) with hf_def
  set m := ⨍ w in ball y r, f w with hm_def
  set A := 2 * |K| * r ^ (1 - θ) with hA_def
  have hA0 : 0 ≤ A := by positivity
  have hgrowth : ∀ᵐ z, |f z - m| ≤ A * (1 + euclideanNorm (z - y) / r) :=
    ae_abs_sub_setAverage_le hθ0 hosc hr hXs k
  have hfm : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_correctorOscillationAbove hosc k
  have hΦc : Continuous fun z : Vec d => euclideanHeatKernel s (z - y) := by
    unfold euclideanHeatKernel euclideanSq dot
    fun_prop
  have hΦint : Integrable fun z : Vec d => euclideanHeatKernel s (z - y) :=
    (integrable_euclideanHeatKernel (d := d) hs).comp_sub_right y
  have hG : Integrable fun z : Vec d => gaussianDecay (1 / 2) s (z - y) :=
    (integrable_gaussianDecay_g5 (d := d) (by norm_num) hs).comp_sub_right y
  have hweight : ∀ z : Vec d, (1 + euclideanNorm (z - y) / r) * euclideanHeatKernel s (z - y) ≤
      3 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay (1 / 2) s (z - y) := fun z =>
    one_add_mul_euclideanHeatKernel_le hs (z - y)
  have hΦ0 : ∀ z : Vec d, 0 ≤ euclideanHeatKernel s (z - y) := fun z => by
    unfold euclideanHeatKernel
    positivity
  have hu0 : ∀ z : Vec d, 0 ≤ euclideanNorm (z - y) / r := fun z =>
    div_nonneg (Real.sqrt_nonneg _) hr.le
  -- the heat average exists
  have hfΦ : Integrable fun z => f z * euclideanHeatKernel s (z - y) := by
    refine (hG.const_mul ((|m| + A) * (3 * (4 * Real.pi) ^ (-(d : ℝ) / 2)))).mono'
      (hfm.mul hΦc.aestronglyMeasurable) ?_
    filter_upwards [hgrowth] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ0 z)]
    have hfz : |f z| ≤ (|m| + A) * (1 + euclideanNorm (z - y) / r) := by
      have h1 : |f z| ≤ |m| + |f z - m| := by
        calc |f z| = |m + (f z - m)| := by congr 1; ring
          _ ≤ |m| + |f z - m| := abs_add_le _ _
      nlinarith [abs_nonneg m, hu0 z]
    calc |f z| * euclideanHeatKernel s (z - y)
        ≤ (|m| + A) * (1 + euclideanNorm (z - y) / r) * euclideanHeatKernel s (z - y) :=
          mul_le_mul_of_nonneg_right hfz (hΦ0 z)
      _ = (|m| + A) * ((1 + euclideanNorm (z - y) / r) * euclideanHeatKernel s (z - y)) := by
          ring
      _ ≤ (|m| + A) * (3 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay (1 / 2) s (z - y)) :=
          mul_le_mul_of_nonneg_left (hweight z) (by positivity)
      _ = _ := by ring
  refine ⟨hfΦ, ?_⟩
  -- the heat average minus the ball average
  have hconv : heatKernelConvolution s f y - m =
      ∫ z, (f z - m) * euclideanHeatKernel s (z - y) := by
    have hmass : ∫ z, euclideanHeatKernel s (z - y) = 1 := by
      rw [integral_sub_right_eq_self (euclideanHeatKernel s) y]
      exact integral_euclideanHeatKernel hs
    have hsplit : (fun z => (f z - m) * euclideanHeatKernel s (z - y)) =
        fun z => f z * euclideanHeatKernel s (z - y) - m * euclideanHeatKernel s (z - y) := by
      funext z
      ring
    rw [hsplit, integral_sub hfΦ (hΦint.const_mul m), integral_const_mul, hmass, mul_one]
    simp only [heatKernelConvolution, hs.ne', ↓reduceIte]
  have hdiff : |heatKernelConvolution s f y - m| ≤ A * correctorHeatAverageConst d := by
    rw [hconv]
    have hbound : ∀ᵐ z, ‖(f z - m) * euclideanHeatKernel s (z - y)‖ ≤
        A * (3 * (4 * Real.pi) ^ (-(d : ℝ) / 2)) * gaussianDecay (1 / 2) s (z - y) := by
      filter_upwards [hgrowth] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ0 z)]
      calc |f z - m| * euclideanHeatKernel s (z - y)
          ≤ A * (1 + euclideanNorm (z - y) / r) * euclideanHeatKernel s (z - y) :=
            mul_le_mul_of_nonneg_right hz (hΦ0 z)
        _ = A * ((1 + euclideanNorm (z - y) / r) * euclideanHeatKernel s (z - y)) := by ring
        _ ≤ A * (3 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * gaussianDecay (1 / 2) s (z - y)) :=
            mul_le_mul_of_nonneg_left (hweight z) hA0
        _ = _ := by ring
    have h := norm_integral_le_of_norm_le (hG.const_mul _) hbound
    rw [Real.norm_eq_abs, integral_const_mul,
      integral_sub_right_eq_self (gaussianDecay (1 / 2) s) y,
      integral_gaussianDecay_g5 (by norm_num) hs] at h
    calc _ ≤ _ := h
      _ = A * correctorHeatAverageConst d := by
          unfold correctorHeatAverageConst
          ring
  filter_upwards [hgrowth] with z hz
  have hH := correctorHeatAverageConst_nonneg (d := d)
  calc |f z - heatKernelConvolution s f y|
      = |(f z - m) - (heatKernelConvolution s f y - m)| := by
        congr 1
        ring
    _ ≤ |f z - m| + |heatKernelConvolution s f y - m| := abs_sub _ _
    _ ≤ A * (1 + euclideanNorm (z - y) / r) + A * correctorHeatAverageConst d := by linarith
    _ ≤ 2 * |K| * (1 + correctorHeatAverageConst d) * r ^ (1 - θ) *
          (1 + euclideanNorm (z - y) / r) := by
        have hu := hu0 z
        have hAH : 0 ≤ A * correctorHeatAverageConst d := mul_nonneg hA0 hH
        rw [hA_def] at hAH ⊢
        nlinarith [mul_nonneg hAH hu]

end Corrector

/-! ## Lemma 8.23 -/

/-- **Lemma 8.23**, (8.81) (AKM 20843–20883). The proof as printed: (8.82), the bounds of
`∂_kP̄` and (E.7) give the integrand of (8.79) a bound
`C s^{−θ/2} gaussianDecay γ s (z − y) · gaussianDecay γ (t − s) (x − z)`, and the semigroup
property of the Gaussian gives (8.81). Filled gaps: (8.82) from (3.94)
(`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`); the factor `1 + |z − y|/√s` of (8.82)
is absorbed by lowering the Gaussian exponent from `β = (α + Λ⁻¹)/2` to `γ = (α + β)/2`
(`one_add_mul_gaussianDecay_le`). -/
theorem lemma_8_23 : lemma_8_23_statement := by
  rintro d Λ - θ hθ0 - α hα0 hαΛ CA K
  have hΛ : 0 < Λ⁻¹ := lt_of_le_of_lt hα0 hαΛ
  -- the exponents `α ⩽ γ < β < Λ⁻¹`
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (α + Λ⁻¹) / 2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (α + β) / 2 := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (β - γ) / 4 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hβΛ : β < Λ⁻¹ := by rw [hβ]; linarith
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hαγ : α ≤ γ := by rw [hγ]; linarith
  have hε : 0 < ε := by rw [hεdef, hγ]; linarith
  have hβε : β - 4 * ε = γ := by rw [hεdef]; ring
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ)
      (α := β) ⟨hβ0, hβΛ⟩
  obtain ⟨C82, hC82⟩ : ∃ C82 : ℝ, C82 = 2 * |K| * (1 + correctorHeatAverageConst d) := ⟨_, rfl⟩
  have hC820 : 0 ≤ C82 := by
    rw [hC82]
    exact mul_nonneg (by positivity) (by linarith [correctorHeatAverageConst_nonneg (d := d)])
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C82 * C₁ * |CA β| * (1 + 1 / (4 * ε)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC820 hC₁0) (abs_nonneg _))
      (add_pos one_pos (one_div_pos.2 (by linarith))).le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (4 * Real.pi / γ) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact Real.rpow_nonneg (div_nonneg (by positivity) hγ0.le) _
  have hdMq : 0 ≤ (d : ℝ) * (M * q) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM0 hq0)
  refine ⟨(d : ℝ) * (M * q) + 1, by linarith, ?_⟩
  rintro a aBar hsymm haBar P _ _ hP - hNA φ _ - y X hX1 hosc x s t hXs hst
  have hA : HomogenizedMatrixBounds aBar Λ := haBar
  have hs : 0 < s := lt_of_lt_of_le (pow_pos (by linarith) 2) hXs
  have hts : 0 < t - s := sub_pos.2 hst
  have ht : 0 < t := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hXs' : X ≤ Real.sqrt s := by
    have := Real.sqrt_le_sqrt hXs
    rwa [Real.sqrt_sq (by linarith)] at this
  have hS : 0 ≤ s ^ (-θ / 2) := Real.rpow_nonneg hs.le _
  -- the Gaussian semigroup
  have hcont : Continuous fun z : Vec d => gaussianDecay γ (t - s) (x - z) := by
    unfold gaussianDecay euclideanSq dot
    fun_prop
  have hBint : Integrable fun z : Vec d =>
      gaussianDecay γ (t - s) (x - z) * gaussianDecay γ s (z - y) := by
    refine ((integrable_gaussianDecay_g5 hγ0 hs).comp_sub_right y).bdd_mul
      (c := (t - s) ^ (-(d : ℝ) / 2)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (gaussianDecay_nonneg hts _)]
    unfold gaussianDecay
    refine mul_le_of_le_one_right (Real.rpow_nonneg hts.le _) (Real.exp_le_one_iff.2 ?_)
    have he := euclideanSq_nonneg_g5 (x - z)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg hγ0.le he)) (by linarith)
  have hint : ∫ z, gaussianDecay γ (t - s) (x - z) * gaussianDecay γ s (z - y) =
      q * gaussianDecay γ t (x - y) := by
    have := integral_gaussianDecay_mul_g5 hγ0 hts hs x y
    rwa [sub_add_cancel, ← hq] at this
  -- the power of `s`
  have e5 : Real.sqrt s ^ (1 - θ) / Real.sqrt s = s ^ (-θ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, ← Real.rpow_sub hs]
    congr 1
    ring
  -- the integrands of (8.79)
  have hk : ∀ k : Fin d, HasHeatAverage (φ (unitVector k)) s y ∧
      Integrable (fun z => (φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
        coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z) ∧
      ∀ᵐ z, ‖(φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
          coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z‖ ≤
        M * s ^ (-θ / 2) * (gaussianDecay γ (t - s) (x - z) * gaussianDecay γ s (z - y)) := by
    intro k
    obtain ⟨hav, h82⟩ :=
      hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0.le hosc hs hXs' k
    have hbound : ∀ᵐ z, ‖(φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
          coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z‖ ≤
        M * s ^ (-θ / 2) * (gaussianDecay γ (t - s) (x - z) * gaussianDecay γ s (z - y)) := by
      filter_upwards [h82] with z e1
      rw [← hC82] at e1
      have hu : 0 ≤ euclideanNorm (z - y) / Real.sqrt s := div_nonneg (Real.sqrt_nonneg _) hsq.le
      have e2 : |coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)| ≤
          C₁ * gaussianDecay β s (z - y) / Real.sqrt s := by
        rw [le_div_iff₀ hsq]
        linarith [hC₁ aBar hsymm hA s hs (z - y) k]
      have e3 : |P (t - s) x z| ≤ |CA β| * gaussianDecay γ (t - s) (x - z) :=
        (hNA β hβ0 hβΛ (t - s) hts x z).trans
          (mul_le_mul (le_abs_self _) (gaussianDecay_anti_exponent (by linarith) hts _)
            (gaussianDecay_nonneg hts _) (abs_nonneg _))
      have e4 := one_add_mul_gaussianDecay_le (β := β) hε hs (z - y)
      rw [hβε] at e4
      have hL1 : 0 ≤ C82 * Real.sqrt s ^ (1 - θ) * (1 + euclideanNorm (z - y) / Real.sqrt s) :=
        mul_nonneg (mul_nonneg hC820 (Real.rpow_nonneg hsq.le _)) (by linarith)
      have hL2 : 0 ≤ C₁ * gaussianDecay β s (z - y) / Real.sqrt s :=
        div_nonneg (mul_nonneg hC₁0 (gaussianDecay_nonneg hs _)) hsq.le
      have hc : 0 ≤ C82 * C₁ * |CA β| * (Real.sqrt s ^ (1 - θ) / Real.sqrt s) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC820 hC₁0) (abs_nonneg _))
          (div_nonneg (Real.rpow_nonneg hsq.le _) hsq.le)
      have hg' := gaussianDecay_nonneg (α := γ) hts (x - z)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| *
            |coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y)| * |P (t - s) x z|
          ≤ (C82 * Real.sqrt s ^ (1 - θ) * (1 + euclideanNorm (z - y) / Real.sqrt s)) *
              (C₁ * gaussianDecay β s (z - y) / Real.sqrt s) *
              (|CA β| * gaussianDecay γ (t - s) (x - z)) :=
            mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) hL1) e3 (abs_nonneg _)
              (mul_nonneg hL1 hL2)
        _ = C82 * C₁ * |CA β| * (Real.sqrt s ^ (1 - θ) / Real.sqrt s) *
              ((1 + euclideanNorm (z - y) / Real.sqrt s) * gaussianDecay β s (z - y)) *
              gaussianDecay γ (t - s) (x - z) := by ring
        _ ≤ C82 * C₁ * |CA β| * (Real.sqrt s ^ (1 - θ) / Real.sqrt s) *
              ((1 + 1 / (4 * ε)) * gaussianDecay γ s (z - y)) *
              gaussianDecay γ (t - s) (x - z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hc) hg'
        _ = M * s ^ (-θ / 2) *
              (gaussianDecay γ (t - s) (x - z) * gaussianDecay γ s (z - y)) := by
            rw [e5, hM]
            ring
    have hfm := aestronglyMeasurable_of_correctorOscillationAbove hosc k
    have hDm : Measurable fun z =>
        coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) := by
      unfold coordinateDerivative
      exact (measurable_fderiv_apply_const (𝕜 := ℝ) (f := homogenizedHeatKernel aBar s)
        (unitVector k)).comp (measurable_id.sub_const y)
    have hPm : Integrable fun z => P (t - s) x z :=
      (integrable_green_slice hP hts x).congr
        (Eventually.of_forall fun z => hP.symm (t - s) hts z x)
    refine ⟨hav, (hBint.const_mul (M * s ^ (-θ / 2))).mono' ?_ hbound, hbound⟩
    exact ((hfm.sub aestronglyMeasurable_const).mul hDm.aestronglyMeasurable).mul
      hPm.aestronglyMeasurable
  refine ⟨fun k => ⟨(hk k).1, (hk k).2.1⟩, ?_⟩
  have hgγα := gaussianDecay_anti_exponent hαγ ht (x - y)
  have hgα0 := gaussianDecay_nonneg (α := α) ht (x - y)
  have h1 : s ^ (-θ / 2) * gaussianDecay γ t (x - y) ≤ s ^ (-θ / 2) * gaussianDecay α t (x - y) :=
    mul_le_mul_of_nonneg_left hgγα hS
  unfold greenCorrectorInitialError
  calc |∑ k : Fin d, ∫ z, (φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
          coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z|
      ≤ ∑ k : Fin d, |∫ z, (φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y) *
          coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ∫ z, M * s ^ (-θ / 2) *
          (gaussianDecay γ (t - s) (x - z) * gaussianDecay γ s (z - y)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have := norm_integral_le_of_norm_le (hBint.const_mul (M * s ^ (-θ / 2))) (hk k).2.2
        rwa [Real.norm_eq_abs] at this
    _ = (d : ℝ) * (M * q) * (s ^ (-θ / 2) * gaussianDecay γ t (x - y)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          integral_const_mul, hint]
        ring
    _ ≤ (d : ℝ) * (M * q) * (s ^ (-θ / 2) * gaussianDecay α t (x - y)) :=
        mul_le_mul_of_nonneg_left h1 hdMq
    _ ≤ ((d : ℝ) * (M * q) + 1) * s ^ (-θ / 2) * gaussianDecay α t (x - y) := by
        nlinarith [mul_nonneg hS hgα0]

end QSH
