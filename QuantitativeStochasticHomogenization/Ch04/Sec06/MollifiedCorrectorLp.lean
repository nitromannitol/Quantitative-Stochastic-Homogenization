import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedCorrectorAverages
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Section 4.6: the `L^p(Ψ)` bounds (4.143) for the mollified corrector fields

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24, (4.143), for `p ∈ [2, ∞)`, `Ψ(x) = exp(-|x|)` and the mollified fields
`f_ε = F_ε ∗ ζ_ε`, `F_ε` a component of `∇φ_e(·/ε)` or of `a(·/ε)(e + ∇φ_e(·/ε)) - āe`.

* `heatKernel_expWeight_integral_le`: `∫ Φ(t, y) e^{|y|} dy ≤ 2^{d/2} e²` for `t ∈ (0, 1]`.
* `lintegral_expWeight_heatAverage_rpow_le`: Young's inequality for convolutions with the weight
  `e^{|y|} = 1/Ψ(y)` on the kernel,
  `‖f ∗ Φ(t)‖^p_{L^p(Ψ)} ≤ ‖Φ(t)‖_{L¹(e^{|·|})} ‖f‖^p_{L^p(Ψ)}`, `t ∈ (0, 1]`
  (Jensen's inequality in the probability kernel `Φ(t)`, Fubini, `Ψ(x) ≤ Ψ(y) e^{|y - x|}`).
* `ofReal_mollifierConv_sq_le`: `|f_ε(x)|² ≤ A (1 + C(d) ∫_{B₁(x/ε)} U)` when `F_ε² ≤ A(1 + U(·/ε))`
  (Jensen's inequality in `ζ_ε`, `ζ_ε ≤ C(d) ε^{-d}` on its support `B_ε`).
* `exists_osBound_expWeight_Lp_of_unitBall`: Lemma A.4 against `Ψ(x) dx` and the `p`-th root.
* `mollifiedCorrector_expWeight_Lp_osBound`: (4.143) for `t ∈ (0, 1]`, and the bound of
  `‖f_ε‖_{L^p(Ψ)}`, with (3.87) on the unit balls `B₁(x/ε)` (`unitBallColumnEnergy_osBound`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Jensen's inequality in a probability kernel -/

/-- **Jensen's inequality in a probability kernel** `k` (`∫ k = 1`), for `p > 1`:
`(∫ G k)^p ≤ ∫ G^p k`. (fill): Hölder's inequality for `G k^{1/p}` and `k^{1/q}`. -/
theorem lintegral_mul_kernel_rpow_le {k G : Vec d → ℝ≥0∞} (hk : Measurable k)
    (hk1 : ∫⁻ y, k y = 1) (hG : AEMeasurable G volume) {p : ℝ} (hp : 1 < p) :
    (∫⁻ y, G y * k y) ^ p ≤ ∫⁻ y, G y ^ p * k y := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = p / (p - 1) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hsum : 1 / p + 1 / q = 1 := by
    rw [hq, one_div_div]
    field_simp
    ring
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using hsum⟩
  have hF : AEMeasurable (fun y => G y * k y ^ (1 / p)) volume :=
    hG.mul (hk.pow_const _).aemeasurable
  have hH : AEMeasurable (fun y => k y ^ (1 / q)) volume := (hk.pow_const _).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hF hH
  have e1 : ∫⁻ y, ((fun y => G y * k y ^ (1 / p)) * fun y => k y ^ (1 / q)) y =
      ∫⁻ y, G y * k y := by
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have e2 : ∫⁻ y, (G y * k y ^ (1 / p)) ^ p = ∫⁻ y, G y ^ p * k y := by
    refine lintegral_congr fun y => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have e3 : ∫⁻ y, (k y ^ (1 / q)) ^ q = 1 := by
    rw [← hk1]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have h' : ∫⁻ y, G y * k y ≤ (∫⁻ y, (G y * k y ^ (1 / p)) ^ p) ^ (1 / p) *
      (∫⁻ y, (k y ^ (1 / q)) ^ q) ^ (1 / q) := by
    rw [← e1]
    exact h
  rw [e2, e3, ENNReal.one_rpow, mul_one] at h'
  calc (∫⁻ y, G y * k y) ^ p ≤ ((∫⁻ y, G y ^ p * k y) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h' hp0.le
    _ = ∫⁻ y, G y ^ p * k y := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- `|∫ F| ≤ ∫ |F|` in `[0, ∞]`, for every `F`. -/
theorem ofReal_abs_integral_le_lintegral (F : Vec d → ℝ) :
    ENNReal.ofReal |∫ y, F y| ≤ ∫⁻ y, ENNReal.ofReal |F y| := by
  by_cases hF : Integrable F
  · rw [← ofReal_integral_eq_lintegral_ofReal hF.abs (Eventually.of_forall fun y => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
  · rw [integral_undef hF, abs_zero, ENNReal.ofReal_zero]
    simp

/-! ## The heat kernel against the weight `e^{|y|}` -/

/-- The constant `2^{d/2} e²` bounding `‖Φ(t)‖_{L¹(e^{|·|})}` for `t ∈ (0, 1]`. -/
def heatExpWeightConst (d : ℕ) : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2

theorem one_le_heatExpWeightConst : 1 ≤ heatExpWeightConst d := by
  unfold heatExpWeightConst
  have h1 : (1 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  nlinarith

theorem integrable_euclideanHeatKernel_mul_exp_norm {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : Vec d => euclideanHeatKernel t y * Real.exp (euclideanNorm y)) := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  refine ((integrable_euclideanHeatKernel (d := d) h2t).const_mul
    (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t))).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((contDiff_euclideanHeatKernel t).continuous.mul
      (Real.continuous_exp.comp continuous_euclideanNorm')).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg ht.le y)
      (Real.exp_pos _).le)]
    exact euclideanHeatKernel_mul_exp_norm_le ht y

/-- **The heat kernel in `L¹(e^{|y|} dy)`**: `∫ Φ(t, y) e^{|y|} dy ≤ 2^{d/2} e²` for `t ∈ (0, 1]`,
from `Φ(t, y) e^{|y|} ≤ 2^{d/2} e^{2t} Φ(2t, y)` (the Gaussian moment). -/
theorem heatKernel_expWeight_integral_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∫ y : Vec d, euclideanHeatKernel t y * Real.exp (euclideanNorm y) ≤ heatExpWeightConst d := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  calc ∫ y : Vec d, euclideanHeatKernel t y * Real.exp (euclideanNorm y)
      ≤ ∫ y : Vec d, 2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) * euclideanHeatKernel (2 * t) y :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun y =>
            mul_nonneg (euclideanHeatKernel_nonneg ht.le y) (Real.exp_pos _).le)
          ((integrable_euclideanHeatKernel (d := d) h2t).const_mul _)
          (Eventually.of_forall fun y => euclideanHeatKernel_mul_exp_norm_le ht y)
    _ = 2 ^ ((d : ℝ) / 2) * Real.exp (2 * t) := by
        rw [integral_const_mul, integral_euclideanHeatKernel h2t, mul_one]
    _ ≤ heatExpWeightConst d :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- `∫ Ψ(x) Φ(t, y - x) dx ≤ ‖Φ(t)‖_{L¹(e^{|·|})} Ψ(y) ≤ 2^{d/2} e² Ψ(y)` for `t ∈ (0, 1]`, from
`Ψ(x) ≤ Ψ(y) e^{|y - x|}`. -/
theorem lintegral_expWeight_mul_heatKernel_le_const {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (euclideanHeatKernel t (y - x)) ≤
      ENNReal.ofReal (heatExpWeightConst d) * ENNReal.ofReal (expWeight y) := by
  have hI := integrable_euclideanHeatKernel_mul_exp_norm (d := d) ht
  have h0 : ∀ z : Vec d, 0 ≤ euclideanHeatKernel t z * Real.exp (euclideanNorm z) := fun z =>
    mul_nonneg (euclideanHeatKernel_nonneg ht.le z) (Real.exp_pos _).le
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (euclideanHeatKernel t (y - x))
      ≤ ∫⁻ x, ENNReal.ofReal (expWeight y) * ENNReal.ofReal
          (euclideanHeatKernel t (y - x) * Real.exp (euclideanNorm (y - x))) :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_mul (expWeight_pos x).le, ← ENNReal.ofReal_mul (expWeight_pos y).le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc expWeight x * euclideanHeatKernel t (y - x)
              ≤ expWeight y * Real.exp (euclideanNorm (y - x)) * euclideanHeatKernel t (y - x) :=
                mul_le_mul_of_nonneg_right (expWeight_le_mul_exp y x)
                  (euclideanHeatKernel_nonneg ht.le _)
            _ = _ := by ring
    _ = ENNReal.ofReal (expWeight y) *
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel t z * Real.exp (euclideanNorm z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self
          (fun z => ENNReal.ofReal (euclideanHeatKernel t z * Real.exp (euclideanNorm z))) y]
    _ = ENNReal.ofReal (expWeight y) *
          ENNReal.ofReal (∫ z, euclideanHeatKernel t z * Real.exp (euclideanNorm z)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall h0)]
    _ ≤ ENNReal.ofReal (expWeight y) * ENNReal.ofReal (heatExpWeightConst d) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (heatKernel_expWeight_integral_le ht ht1)) _
    _ = _ := mul_comm _ _

/-! ## Young's inequality with the weight -/

/-- Departure from the printed proof (erratum E-4.143-t1): p. 178 prints
‖f_ε ∗ Φ(t)‖_{L^p(Ψ)} ≤ ‖f_ε‖_{L^p(Ψ)}‖Φ(t)‖_{L^1(Ψ)} for every t > 0; the weight on the kernel
must be e^{|y|} = 1/Ψ, bounded for t ≤ 1, which is every use.

**(4.143), Young's inequality for convolutions with the weight `Ψ`**: for `t ∈ (0, 1]`,
`p > 1` and a measurable `f`,
`∫ Ψ |f ∗ Φ(t)|^p ≤ ‖Φ(t)‖_{L¹(e^{|·|})} ∫ Ψ |f|^p ≤ 2^{d/2} e² ∫ Ψ |f|^p`.
(fill): Jensen's inequality in the probability kernel `Φ(t, · - x)`
(`lintegral_mul_kernel_rpow_le`), Fubini, and `lintegral_expWeight_mul_heatKernel_le_const`. -/
theorem lintegral_expWeight_heatAverage_rpow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {p : ℝ}
    (hp : 1 < p) {f : Vec d → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t f x| ^ p) ≤
      ENNReal.ofReal (heatExpWeightConst d) *
        ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (|f y| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hΦc : Continuous (euclideanHeatKernel (d := d) t) :=
    (contDiff_euclideanHeatKernel t).continuous
  have hpt : ∀ x, ENNReal.ofReal (|heatAverage t f x| ^ p) ≤
      ∫⁻ y, ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (euclideanHeatKernel t (y - x)) := by
    intro x
    have hle : ENNReal.ofReal |heatAverage t f x| ≤
        ∫⁻ y, ENNReal.ofReal |f y| * ENNReal.ofReal (euclideanHeatKernel t (y - x)) := by
      unfold heatAverage
      refine (ofReal_abs_integral_le_lintegral _).trans_eq (lintegral_congr fun y => ?_)
      rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le (y - x)),
        ENNReal.ofReal_mul (abs_nonneg _)]
    calc ENNReal.ofReal (|heatAverage t f x| ^ p)
        = ENNReal.ofReal |heatAverage t f x| ^ p :=
          (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le).symm
      _ ≤ (∫⁻ y, ENNReal.ofReal |f y| * ENNReal.ofReal (euclideanHeatKernel t (y - x))) ^ p :=
          ENNReal.rpow_le_rpow hle hp0.le
      _ ≤ ∫⁻ y, ENNReal.ofReal |f y| ^ p * ENNReal.ofReal (euclideanHeatKernel t (y - x)) :=
          lintegral_mul_kernel_rpow_le
            (ENNReal.measurable_ofReal.comp (hΦc.measurable.comp (measurable_id.sub_const x)))
            (lintegral_euclideanHeatKernel_sub ht x)
            (ENNReal.measurable_ofReal.comp hf.abs).aemeasurable hp
      _ = _ := lintegral_congr fun y => by
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hm : Measurable fun q : Vec d × Vec d => ENNReal.ofReal (expWeight q.1) *
      (ENNReal.ofReal (|f q.2| ^ p) * ENNReal.ofReal (euclideanHeatKernel t (q.2 - q.1))) :=
    (ENNReal.measurable_ofReal.comp (measurable_expWeight.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp ((hf.comp measurable_snd).abs.pow_const p)).mul
        (ENNReal.measurable_ofReal.comp (hΦc.measurable.comp (measurable_snd.sub measurable_fst))))
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t f x| ^ p)
      ≤ ∫⁻ x, ENNReal.ofReal (expWeight x) * ∫⁻ y, ENNReal.ofReal (|f y| ^ p) *
          ENNReal.ofReal (euclideanHeatKernel t (y - x)) :=
        lintegral_mono fun x => mul_le_mul_right (hpt x) _
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (euclideanHeatKernel t (y - x))) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (euclideanHeatKernel t (y - x))) :=
        lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (euclideanHeatKernel t (y - x))))
          hm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (|f y| ^ p) * ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ENNReal.ofReal (euclideanHeatKernel t (y - x)) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        ring
    _ ≤ ∫⁻ y, ENNReal.ofReal (|f y| ^ p) *
          (ENNReal.ofReal (heatExpWeightConst d) * ENNReal.ofReal (expWeight y)) :=
        lintegral_mono fun y =>
          mul_le_mul_right (lintegral_expWeight_mul_heatKernel_le_const ht ht1 y) _
    _ = ENNReal.ofReal (heatExpWeightConst d) *
          ∫⁻ y, ENNReal.ofReal (expWeight y) * ENNReal.ofReal (|f y| ^ p) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        ring

/-! ## The mollified field against the unit-ball energies -/

/-- The bound `(∫ ζ-profile)⁻¹` of the standard mollifier: `ζ_ε ≤ mollifierSup d · ε^{-d}`. -/
def mollifierSup (d : ℕ) : ℝ := (∫ y : Vec d, standardMollifierProfile y)⁻¹

theorem mollifierSup_pos : 0 < mollifierSup d :=
  inv_pos.2 integral_standardMollifierProfile_pos

theorem mollifierConv_congr_ae {ε : ℝ} {g g' : Vec d → ℝ} (h : g =ᵐ[volume] g') :
    mollifierConv ε g = mollifierConv ε g' := by
  funext x
  unfold mollifierConv
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem measurable_mollifierConv (ε : ℝ) {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable (mollifierConv ε g) := by
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  have h : StronglyMeasurable (fun q : Vec d × Vec d => scaledMollifier ε (q.1 - q.2) * g q.2) :=
    ((hζc.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- **The mollified field at a point** (the first inequality of the display after (4.143)): if
`g² ≤ A (1 + U(·/ε))` almost everywhere, then for every `x`
`(g ∗ ζ_ε)(x)² ≤ A (1 + C(d) ∫_{B₁(x/ε)} U)`. (fill): Jensen's inequality in the probability
kernel `ζ_ε(x - ·)`, the change of variables `y = εz`, and `ε^d ζ_ε ≤ C(d)` on `B_ε`. -/
theorem ofReal_mollifierConv_sq_le {ε : ℝ} (hε : 0 < ε) {g : Vec d → ℝ}
    (hg : AEStronglyMeasurable g volume) {U : Vec d → ℝ} (hU0 : ∀ y, 0 ≤ U y) {A : ℝ}
    (hA : 0 ≤ A)
    (hgU : ∀ᵐ y ∂(volume : Measure (Vec d)), g y ^ 2 ≤ A * (1 + U (ε⁻¹ • y))) (x : Vec d) :
    ENNReal.ofReal (mollifierConv ε g x ^ 2) ≤
      ENNReal.ofReal A * (1 + ENNReal.ofReal (mollifierSup d) *
        ∫⁻ z in ball (ε⁻¹ • x) 1, ENNReal.ofReal (U z)) := by
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  have hζm : Measurable fun y : Vec d => scaledMollifier ε (x - y) :=
    hζc.measurable.comp (measurable_const.sub measurable_id)
  have hk1 : ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier_sub hε x)
      (Eventually.of_forall fun y => scaledMollifier_nonneg hε _),
      integral_scaledMollifier_sub hε x, ENNReal.ofReal_one]
  have hsq : ∀ r : ℝ, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal |r| ^ (2 : ℝ) := fun r => by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg r) (by norm_num), Real.rpow_two, sq_abs]
  have hle : ENNReal.ofReal |mollifierConv ε g x| ≤
      ∫⁻ y, ENNReal.ofReal |g y| * ENNReal.ofReal (scaledMollifier ε (x - y)) := by
    unfold mollifierConv
    refine (ofReal_abs_integral_le_lintegral _).trans_eq (lintegral_congr fun y => ?_)
    rw [abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε _),
      ENNReal.ofReal_mul (scaledMollifier_nonneg hε _), mul_comm]
  have hrw := lintegral_weight_rescaled_eq hζm hε hU0 hA
  beta_reduce at hrw
  have hin : ∀ z : Vec d,
      ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) * ENNReal.ofReal (U z) ≤
        (ball (ε⁻¹ • x) 1).indicator
          (fun z => ENNReal.ofReal (mollifierSup d) * ENNReal.ofReal (U z)) z := by
    intro z
    have he : ε • z - x = ε • (z - ε⁻¹ • x) := by rw [smul_sub, smul_inv_smul₀ hε.ne']
    have hnorm : euclideanNorm (ε • z - x) = ε * euclideanNorm (z - ε⁻¹ • x) := by
      rw [he, euclideanNorm_smul, abs_of_pos hε]
    by_cases hz : euclideanNorm (z - ε⁻¹ • x) < 1
    · have hmem : z ∈ ball (ε⁻¹ • x) 1 := hz
      rw [Set.indicator_of_mem hmem]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hM : scaledMollifier ε (x - ε • z) ≤ mollifierSup d * (ε ^ d)⁻¹ :=
        scaledMollifier_le hε _
      have h := mul_le_mul_of_nonneg_left hM (pow_nonneg hε.le d)
      have e : ε ^ d * (mollifierSup d * (ε ^ d)⁻¹) = mollifierSup d := by
        field_simp
      rwa [e] at h
    · have hmem : z ∉ ball (ε⁻¹ • x) 1 := hz
      have hz' : ε ≤ euclideanNorm (ε • z - x) := by
        rw [hnorm]
        nlinarith [not_lt.mp hz]
      have h0 := scaledMollifier_sub_eq_zero_of_le hε hz'
      rw [Set.indicator_of_notMem hmem]
      simp [h0]
  have hI : ∫⁻ z, ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) * ENNReal.ofReal (U z) ≤
      ENNReal.ofReal (mollifierSup d) * ∫⁻ z in ball (ε⁻¹ • x) 1, ENNReal.ofReal (U z) := by
    calc ∫⁻ z, ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) * ENNReal.ofReal (U z)
        ≤ ∫⁻ z, (ball (ε⁻¹ • x) 1).indicator
            (fun z => ENNReal.ofReal (mollifierSup d) * ENNReal.ofReal (U z)) z :=
          lintegral_mono hin
      _ = ∫⁻ z in ball (ε⁻¹ • x) 1, ENNReal.ofReal (mollifierSup d) * ENNReal.ofReal (U z) :=
          lintegral_indicator (QSH.measurableSet_ball _ 1) _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (mollifierConv ε g x ^ 2)
      = ENNReal.ofReal |mollifierConv ε g x| ^ (2 : ℝ) := hsq _
    _ ≤ (∫⁻ y, ENNReal.ofReal |g y| * ENNReal.ofReal (scaledMollifier ε (x - y))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by norm_num)
    _ ≤ ∫⁻ y, ENNReal.ofReal |g y| ^ (2 : ℝ) * ENNReal.ofReal (scaledMollifier ε (x - y)) :=
        lintegral_mul_kernel_rpow_le (ENNReal.measurable_ofReal.comp hζm) hk1
          (ENNReal.measurable_ofReal.comp_aemeasurable
            (continuous_abs.measurable.comp_aemeasurable hg.aemeasurable)) (by norm_num)
    _ = ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ENNReal.ofReal (g y ^ 2) :=
        lintegral_congr fun y => by rw [← hsq, mul_comm]
    _ ≤ ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) *
          ENNReal.ofReal (A * (1 + U (ε⁻¹ • y))) :=
        lintegral_mono_ae (hgU.mono fun y hy => mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _)
    _ = ENNReal.ofReal A * (1 + ∫⁻ z, ENNReal.ofReal (ε ^ d * scaledMollifier ε (x - ε • z)) *
          ENNReal.ofReal (U z)) := by rw [hrw, hk1]
    _ ≤ _ := mul_le_mul_right (add_le_add_right hI _) _

/-! ## Lemma A.4 against `Ψ(x) dx` and the `p`-th root -/

/-- The constant of (4.143): `(2^{d/2} e² C_{s/p} ∫Ψ θ^{p/2})^{1/p}` with
`θ = A (1/(log 2)^{2/s} + C(d) C_E)`. -/
def mollifiedLpConst (d : ℕ) (s CE A p : ℝ) : ℝ :=
  (heatExpWeightConst d * (lemmaA4Const (s / 2 / (p / 2)) * ((∫ x : Vec d, expWeight x) *
    (A * (1 / Real.log 2 ^ (s / 2)⁻¹ + mollifierSup d * CE)) ^ (p / 2)))) ^ p⁻¹

theorem mollifiedLpConst_pos {s CE A p : ℝ} (hs : 0 < s) (hCE : 0 < CE) (hA : 0 < A)
    (hp : 0 < p) : 0 < mollifiedLpConst d s CE A p := by
  unfold mollifiedLpConst
  have hK : 0 < heatExpWeightConst d := lt_of_lt_of_le one_pos one_le_heatExpWeightConst
  have hL : 0 < lemmaA4Const (s / 2 / (p / 2)) :=
    lt_of_lt_of_le one_pos (one_le_lemmaA4Const (by positivity))
  have hI : 0 < ∫ x : Vec d, expWeight x := integral_expWeight_pos
  have hl : 0 < Real.log 2 ^ (s / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hM : 0 < mollifierSup d := mollifierSup_pos
  positivity

section Stochastic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The display after (4.143): Lemma A.4 and the `p`-th root.** If the energies `E(z)` are
`O_{s/2}(C_E)` at every centre (`s ≥ 2`), then there is `Z ≤ O_s(C)` such that, almost surely,
every measurable `f` with `f(x)² ≤ A (1 + C(d) E(x/ε))` for every `x` has
`∫ Ψ |f|^p ≤ Z^p` and `∫ Ψ |f ∗ Φ(t)|^p ≤ Z^p` for every `t ∈ (0, 1]`, `p ≥ 2`.
Following the printed proof: `|f(x)|^p ≤ (A (1 + C(d) E(x/ε)))^{p/2} ≤ O_{s/p}`, Lemma A.4
against `Ψ(x) dx` (`osBound_integral_lemmaA4`, the exponent `s/p` may be below one), the
`p`-th root, and Young's inequality with the weight
(`lintegral_expWeight_heatAverage_rpow_le`). -/
theorem exists_osBound_expWeight_Lp_of_unitBall [IsProbabilityMeasure P] {E : Vec d → Ω → ℝ}
    (hEm : Measurable (Function.uncurry E)) (hE0 : ∀ z ω, 0 ≤ E z ω) {s CE : ℝ} (hs : 2 ≤ s)
    (hE : ∀ z, OsBound P (E z) (s / 2) CE) {A : ℝ} (hA : 0 < A) {p : ℝ} (hp : 2 ≤ p) {ε : ℝ} :
    ∃ Z : Ω → ℝ, OsBound P Z s (mollifiedLpConst d s CE A p) ∧ (∀ ω, 0 ≤ Z ω) ∧
      ∀ᵐ ω ∂P, ∀ f : Vec d → ℝ, Measurable f →
        (∀ x, f x ^ 2 ≤ A * (1 + mollifierSup d * E (ε⁻¹ • x) ω)) →
        ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|f x| ^ p) ≤
            ENNReal.ofReal (Z ω ^ p) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 →
            ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t f x| ^ p) ≤
              ENNReal.ofReal (Z ω ^ p) := by
  have hp0 : 0 < p := by linarith
  have hσ : 1 ≤ s / 2 := by linarith
  have hσ0 : 0 < s / 2 := by linarith
  have hCE : 0 < CE := (hE 0).scale_pos
  have hM : 0 < mollifierSup d := mollifierSup_pos
  have hK1 : 1 ≤ heatExpWeightConst d := one_le_heatExpWeightConst
  have hK : 0 < heatExpWeightConst d := lt_of_lt_of_le one_pos hK1
  have hIΨ0 : 0 < ∫ x : Vec d, expWeight x := integral_expWeight_pos
  have hl : 0 < Real.log 2 ^ (s / 2)⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set θ : ℝ := A * (1 / Real.log 2 ^ (s / 2)⁻¹ + mollifierSup d * CE) with hθ
  have hθ0 : 0 < θ := by positivity
  -- the pointwise majorant and its powers
  let Y : Vec d → Ω → ℝ := fun x ω => A * (1 + mollifierSup d * E (ε⁻¹ • x) ω)
  have hY0 : ∀ x ω, 0 ≤ Y x ω := fun x ω =>
    mul_nonneg hA.le (add_nonneg zero_le_one (mul_nonneg hM.le (hE0 _ ω)))
  have hconst : OsBound P (fun _ => (1 : ℝ)) (s / 2) (1 / Real.log 2 ^ (s / 2)⁻¹) :=
    osBound_of_le_const measurable_const hσ0 one_pos (Eventually.of_forall fun _ => le_rfl)
  have hYo : ∀ x, OsBound P (Y x) (s / 2) θ := fun x =>
    (osBound_add hconst ((hE (ε⁻¹ • x)).const_mul hM) hσ).const_mul hA
  let X : Vec d → Ω → ℝ := fun x ω => Y x ω ^ (p / 2)
  have hX0 : ∀ x ω, 0 ≤ X x ω := fun x ω => Real.rpow_nonneg (hY0 x ω) _
  have hXo : ∀ x, OsBound P (X x) (s / 2 / (p / 2)) (θ ^ (p / 2)) := fun x =>
    (hYo x).rpow (hY0 x) (by positivity)
  have hXm : Measurable (Function.uncurry X) := by
    have h : Measurable fun q : Vec d × Ω =>
        (A * (1 + mollifierSup d * E (ε⁻¹ • q.1) q.2)) ^ (p / 2) :=
      (measurable_const.mul (measurable_const.add (measurable_const.mul
        (hEm.comp ((measurable_fst.const_smul ε⁻¹).prodMk measurable_snd))))).pow_const _
    exact h
  -- the measure `Ψ(x) dx`
  have hρm : Measurable fun x : Vec d => ENNReal.ofReal (expWeight x) :=
    ENNReal.measurable_ofReal.comp measurable_expWeight
  set μ : Measure (Vec d) := volume.withDensity (fun x => ENNReal.ofReal (expWeight x)) with hμ
  have hμu : μ Set.univ = ENNReal.ofReal (∫ x : Vec d, expWeight x) := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal integrable_expWeight
      (Eventually.of_forall fun x => (expWeight_pos x).le)).symm
  have : IsFiniteMeasure μ := ⟨by rw [hμu]; exact ENNReal.ofReal_lt_top⟩
  have hθint : ∫ _x : Vec d, θ ^ (p / 2) ∂μ = (∫ x : Vec d, expWeight x) * θ ^ (p / 2) := by
    rw [integral_const, smul_eq_mul]
    congr 1
    show (μ Set.univ).toReal = _
    rw [hμu, ENNReal.toReal_ofReal hIΨ0.le]
  have hpos : 0 < ∫ _x : Vec d, θ ^ (p / 2) ∂μ := by
    rw [hθint]
    positivity
  -- Lemma A.4 and the `p`-th root
  obtain ⟨hint, hA4⟩ := osBound_integral_lemmaA4 (P := P) (μ := μ) (X := X)
    (θ := fun _ => θ ^ (p / 2)) hXm hX0 measurable_const (integrable_const _) hpos hXo
  rw [hθint] at hA4
  have hI0 : ∀ ω, 0 ≤ ∫ x, X x ω ∂μ := fun ω => integral_nonneg fun x => hX0 x ω
  have hKI0 : ∀ ω, 0 ≤ heatExpWeightConst d * ∫ x, X x ω ∂μ := fun ω =>
    mul_nonneg hK.le (hI0 ω)
  have hZ := (hA4.const_mul hK).rpow hKI0 (inv_pos.mpr hp0)
  have hexp : s / 2 / (p / 2) / p⁻¹ = s := by
    field_simp
  rw [hexp] at hZ
  refine ⟨fun ω => (heatExpWeightConst d * ∫ x, X x ω ∂μ) ^ p⁻¹, hZ,
    fun ω => Real.rpow_nonneg (hKI0 ω) _, ?_⟩
  filter_upwards [hint] with ω hω f hfm hf
  have hpt : ∀ x, ENNReal.ofReal (|f x| ^ p) ≤ ENNReal.ofReal (X x ω) := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    have e : |f x| ^ p = (f x ^ 2) ^ (p / 2) := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow (sq_nonneg _) (hf x) (by positivity)
  have hbase : ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|f x| ^ p) ≤
      ENNReal.ofReal (∫ x, X x ω ∂μ) := by
    have hgm : Measurable fun x => ENNReal.ofReal (X x ω) :=
      ENNReal.measurable_ofReal.comp (hXm.comp (measurable_id.prodMk measurable_const))
    calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|f x| ^ p)
        ≤ ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (X x ω) :=
          lintegral_mono fun x => mul_le_mul_right (hpt x) _
      _ = ∫⁻ x, ENNReal.ofReal (X x ω) ∂μ :=
          (lintegral_withDensity_eq_lintegral_mul _ hρm hgm).symm
      _ = ENNReal.ofReal (∫ x, X x ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hω (Eventually.of_forall fun x => hX0 x ω)).symm
  have hZp : ((heatExpWeightConst d * ∫ x, X x ω ∂μ) ^ p⁻¹) ^ p =
      heatExpWeightConst d * ∫ x, X x ω ∂μ := by
    rw [← Real.rpow_mul (hKI0 ω), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hIK : ENNReal.ofReal (∫ x, X x ω ∂μ) ≤
      ENNReal.ofReal (heatExpWeightConst d * ∫ x, X x ω ∂μ) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (hI0 ω) hK1)
  refine ⟨?_, fun t ht ht1 => ?_⟩
  · show _ ≤ ENNReal.ofReal (((heatExpWeightConst d * ∫ x, X x ω ∂μ) ^ p⁻¹) ^ p)
    rw [hZp]
    exact hbase.trans hIK
  · show _ ≤ ENNReal.ofReal (((heatExpWeightConst d * ∫ x, X x ω ∂μ) ^ p⁻¹) ^ p)
    rw [hZp, ENNReal.ofReal_mul hK.le]
    exact (lintegral_expWeight_heatAverage_rpow_le ht ht1 (by linarith) hfm).trans
      (mul_le_mul_right hbase _)

end Stochastic

/-! ## (4.143) -/

section Estimate

variable {Λ : ℝ}

/-- Departure from the printed proof (erratum E-4.143-t1): p. 178 prints
‖f_ε ∗ Φ(t)‖_{L^p(Ψ)} ≤ ‖f_ε‖_{L^p(Ψ)}‖Φ(t)‖_{L^1(Ψ)} for every t > 0; the weight on the kernel
must be e^{|y|} = 1/Ψ, bounded for t ≤ 1, which is every use.

**(4.143), Theorem 4.24**, for `t ∈ (0, 1]`: there is `δ(d, Λ) > 0` such that, for every
`p ∈ [2, ∞)`, there is `C(d, Λ, p)` such that, for any homogenization data of any law, `|e| < 1`
and `ε > 0`, the mollified fields `f_ε = F_ε ∗ ζ_ε` (`F_ε` the components of `∇φ_e(·/ε)` and of
`a(·/ε)(e + ∇φ_e(·/ε)) - āe`) satisfy
`‖f_ε‖_{L^p(Ψ)} ≤ O_{2+δ}(C)` and `‖f_ε ∗ Φ(t)‖_{L^p(Ψ)} ≤ O_{2+δ}(C)` for every `t ∈ (0, 1]`,
with one random variable `Z ≤ O_{2+δ}(C)` for all components and all `t`.
Following the printed proof: Young's inequality for convolutions
(`lintegral_expWeight_heatAverage_rpow_le`, with the weight `e^{|y|}` on the kernel), then
`|f_ε(x)| ≤ C ‖∇φ‖_{L²(B₁(x/ε))}` (`ofReal_mollifierConv_sq_le`), (3.87) on the unit balls
`B₁(x/ε)` (`unitBallColumnEnergy_osBound`) and Lemma A.4 against `Ψ(x) dx`
(`exists_osBound_expWeight_Lp_of_unitBall`). -/
theorem mollifiedCorrector_expWeight_Lp_osBound (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε →
        ∃ Z : CoefficientField d Λ → ℝ, OsBound P Z (2 + δ) C ∧ (∀ a, 0 ≤ Z a) ∧
          ∀ᵐ a ∂P, ∀ j : Fin d,
            (∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal
                (|mollifierConv ε (rescaledGradient S e ε j a) x| ^ p) ≤ ENNReal.ofReal (Z a ^ p) ∧
              ∀ t : ℝ, 0 < t → t ≤ 1 →
                ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal
                  (|heatAverage t (mollifierConv ε (rescaledGradient S e ε j a)) x| ^ p) ≤
                  ENNReal.ofReal (Z a ^ p)) ∧
            (∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal
                (|mollifierConv ε (rescaledFlux S e ε j a) x| ^ p) ≤ ENNReal.ofReal (Z a ^ p) ∧
              ∀ t : ℝ, 0 < t → t ≤ 1 →
                ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal
                  (|heatAverage t (mollifierConv ε (rescaledFlux S e ε j a)) x| ^ p) ≤
                  ENNReal.ofReal (Z a ^ p)) := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound (d := d) (Λ := Λ) hd hΛ
  have hA : (0 : ℝ) < 2 * Λ ^ 2 := by positivity
  refine ⟨δ, hδ, fun p hp => ⟨mollifiedLpConst d (2 + δ) CE (2 * Λ ^ 2) p,
    mollifiedLpConst_pos (by linarith) hCE hA (by linarith), fun P hP S e he ε hε => ?_⟩⟩
  have := hP.1
  obtain ⟨hEo, hEae⟩ := hE P hP S
  obtain ⟨Z, hZ, hZ0, hZae⟩ := exists_osBound_expWeight_Lp_of_unitBall (P := P) (ε := ε)
    (measurable_unitBallColumnEnergy S) (unitBallColumnEnergy_nonneg S)
    (by linarith : (2 : ℝ) ≤ 2 + δ) hEo hA hp
  refine ⟨Z, hZ, hZ0, ?_⟩
  filter_upwards [hZae, hEae, ae_rescaled_sq_le hd hΛ hP S he hε] with a hgen h1 h2 j
  have hpt : ∀ g : Vec d → ℝ, AEStronglyMeasurable g volume →
      (∀ᵐ y ∂(volume : Measure (Vec d)),
        g y ^ 2 ≤ 2 * Λ ^ 2 * (1 + columnEnergy S a (ε⁻¹ • y))) →
      ∀ x, mollifierConv ε g x ^ 2 ≤
        2 * Λ ^ 2 * (1 + mollifierSup d * unitBallColumnEnergy S (ε⁻¹ • x) a) := by
    intro g hg hgU x
    have h := ofReal_mollifierConv_sq_le hε hg (columnEnergy_nonneg S a) hA.le hgU x
    have hE0 := unitBallColumnEnergy_nonneg S (ε⁻¹ • x) a
    have e : ENNReal.ofReal (2 * Λ ^ 2) * (1 + ENNReal.ofReal (mollifierSup d) *
        ENNReal.ofReal (unitBallColumnEnergy S (ε⁻¹ • x) a)) =
        ENNReal.ofReal (2 * Λ ^ 2 *
          (1 + mollifierSup d * unitBallColumnEnergy S (ε⁻¹ • x) a)) := by
      rw [ENNReal.ofReal_mul hA.le,
        ENNReal.ofReal_add zero_le_one (mul_nonneg mollifierSup_pos.le hE0), ENNReal.ofReal_one,
        ENNReal.ofReal_mul mollifierSup_pos.le]
    rw [h1 (ε⁻¹ • x), e] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA.le (add_nonneg zero_le_one
      (mul_nonneg mollifierSup_pos.le hE0)))).mp h
  have hGm : Measurable (rescaledGradient S e ε j a) := by
    have h : Measurable fun x => Function.uncurry (rescaledGradient S e ε j) (a, x) :=
      (measurable_rescaledGradient S e ε j).comp measurable_prodMk_left
    exact h
  have hFm : Measurable (mollifierConv ε (rescaledFlux S e ε j a)) := by
    rw [mollifierConv_congr_ae (rescaledFlux_ae_eq S e hε j a)]
    have h : Measurable fun x => Function.uncurry (rescaledFluxVersion S e ε j) (a, x) :=
      (measurable_rescaledFluxVersion S e ε j).comp measurable_prodMk_left
    exact measurable_mollifierConv ε h
  exact ⟨hgen _ (measurable_mollifierConv ε hGm)
      (hpt _ hGm.aestronglyMeasurable (h2.mono fun y hy => (hy j).1)),
    hgen _ hFm (hpt _ (aestronglyMeasurable_rescaledFlux S e hε j a)
      (h2.mono fun y hy => (hy j).2))⟩

end Estimate

end QSH
