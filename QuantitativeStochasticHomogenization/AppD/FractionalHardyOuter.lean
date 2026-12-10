import QuantitativeStochasticHomogenization.AppD.FractionalHardyChain
import QuantitativeStochasticHomogenization.AppD.RemarkD6Fractional

/-!
# The fractional Hardy inequality on `B₁` for `βq > 1`, part 2, and the zero extension

FILL (library, D6-frac repair (ii), card c52ii); see AppD/FractionalHardyChain.lean. With
`s = βq > 1` and `δ(x) = 1 - |x|`, the chain of AppD/FractionalHardyChain.lean, Hölder's inequality
with the weights `σ^k`, `σ = 2^{(s-1)/2}`, and Jensen's inequality give, for `x` with `δ(x) ≤ 1/4`,
* `δ^{-s} (⨍_{Q_0} |h(y) - h(x)|)^q ≤ |B₁|^{-1} ∫_{B₁} K(x, y) dy`
  (`ofReal_mul_outerFirst_rpow_le`), `K(x, y) = |h(x) - h(y)|^q / |x - y|^{d+s}`;
* `δ^{-s} (⨍_{Q_k} ⨍_{Q_{k+1}} |h(z) - h(y)|)^q ≤ C 2^{-ks} ∫_{Q_k(x)} δ(y)^{-d} ∫_{B₁} K(y, z)`
  (`ofReal_mul_outerStep_rpow_le`).
By Tonelli, the `x` with `y ∈ Q_k(x)` lie in a cone piece of a shell of volume `≤ C 2^k δ(y)^d`
(`lintegral_outerNear_outerBall_le`), so the `k`-th term is `≤ C σ^k 2^{-k(s-1)} [h]^q`, a
convergent series because `s > 1`. This gives `∫_{B₁} |h|^q δ^{-s} ≤ C (‖h‖^q + [h]^q)`
(`lintegral_hardy_weight_le_of_one_lt`), hence the zero extension bound for `βq > 1`
(`fractionalSeminorm_rpow_le_of_test_of_one_lt`), i.e. `ZeroExtensionBoundGT1 d`
(`zeroExtensionBoundGT1`), and (D.27) of Remark D.6 without hypothesis (`remarkD6_D27`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem continuous_euclideanNorm_fho : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem measurable_euclideanNorm_fho : Measurable (euclideanNorm : Vec d → ℝ) :=
  continuous_euclideanNorm_fho.measurable

private theorem volume_ball_ne_top_fho : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem volume_ball_ne_zero_fho : volume (ball (0 : Vec d) 1) ≠ 0 := by
  rw [ball_eq_euclideanBall 0 one_pos]
  exact (PDE.volume_euclideanBall_pos 0 one_pos).ne'

/-- The points of `B₁` within `1/4` of `∂B₁`. -/
def outerNear : Set (Vec d) := {x | euclideanNorm x < 1 ∧ 1 - euclideanNorm x ≤ 1 / 4}

/-- The Gagliardo integrand `|h(x) - h(y)|^q / |x - y|^{d+s}`. -/
def gagliardoKernel (h : Vec d → ℝ) (q s : ℝ) (x y : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (|h x - h y| ^ q / euclideanNorm (x - y) ^ ((d : ℝ) + s))

/-- The terms of the chain: `t_0 = ⨍_{Q_0} |h(y) - h(x)|`, `t_{k+1} = ⨍_{Q_k} ⨍_{Q_{k+1}} |h(z) - h(y)|`. -/
def outerTerm (h : Vec d → ℝ) (x : Vec d) : ℕ → ℝ≥0∞
  | 0 => outerFirst h x
  | k + 1 => outerStep h k x

theorem measurableSet_outerNear : MeasurableSet (outerNear (d := d)) :=
  (measurableSet_lt measurable_euclideanNorm_fho measurable_const).inter
    (measurableSet_le (measurable_const.sub measurable_euclideanNorm_fho) measurable_const)

theorem measurable_outerRadius (k : ℕ) : Measurable (outerRadius (d := d) k) := by
  unfold outerRadius
  exact (measurable_const.sub measurable_euclideanNorm_fho).div_const _

theorem measurable_outerCenter (k : ℕ) : Measurable (outerCenter (d := d) k) := by
  unfold outerCenter
  exact ((measurable_const.sub (measurable_outerRadius k)).div measurable_euclideanNorm_fho).smul
    measurable_id

theorem measurableSet_outerBall_pair (k : ℕ) :
    MeasurableSet {p : Vec d × Vec d | p.2 ∈ outerBall k p.1} :=
  measurableSet_lt (f := fun p : Vec d × Vec d => euclideanNorm (p.2 - outerCenter k p.1))
    (g := fun p : Vec d × Vec d => outerRadius k p.1 / 4)
    (measurable_euclideanNorm_fho.comp (measurable_snd.sub
      ((measurable_outerCenter k).comp measurable_fst)))
    (((measurable_outerRadius k).comp measurable_fst).div_const _)

theorem measurable_gagliardoKernel {h : Vec d → ℝ} (hh : Measurable h) (q s : ℝ) :
    Measurable (Function.uncurry (gagliardoKernel h q s)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact (((hh.comp measurable_fst).sub (hh.comp measurable_snd)).abs.pow_const q).div
    ((measurable_euclideanNorm_fho.comp (measurable_fst.sub measurable_snd)).pow_const _)

/-- `x ↦ ∫_{Q_k(x)} g` is measurable. -/
theorem measurable_lintegral_outerBall (k : ℕ) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x => ∫⁻ y in outerBall k x, g y := by
  set T := {p : Vec d × Vec d | p.2 ∈ outerBall k p.1} with hT
  have heq : (fun x => ∫⁻ y in outerBall k x, g y) =
      fun x => ∫⁻ y, T.indicator (fun p => g p.2) (x, y) := by
    funext x
    rw [← lintegral_indicator (measurableSet_outerBall k x)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ outerBall k x
    · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈ T from hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show (x, y) ∉ T from hy)]
  rw [heq]
  exact ((hg.comp measurable_snd).indicator (measurableSet_outerBall_pair k)).lintegral_prod_right'

/-- `‖a - b‖ₑ^q = |b - a|^q`. -/
theorem enorm_sub_rpow_eq {q : ℝ} (hq : 0 ≤ q) (a b : ℝ) :
    ‖a - b‖ₑ ^ q = ENNReal.ofReal (|b - a| ^ q) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq, abs_sub_comm]

/-- For `|y - z| < R`: `|h(y) - h(z)|^q ≤ R^{d+s} K(y, z)`. -/
theorem ofReal_rpow_le_gagliardoKernel {q s R : ℝ} (hq : 0 < q) (hs : 0 ≤ s) (h : Vec d → ℝ)
    {y z : Vec d} (hyz : euclideanNorm (y - z) < R) :
    ENNReal.ofReal (|h y - h z| ^ q) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) + s)) * gagliardoKernel h q s y z := by
  have he : 0 ≤ (d : ℝ) + s := add_nonneg (Nat.cast_nonneg d) hs
  rw [gagliardoKernel]
  set ρ := euclideanNorm (y - z) with hρ
  rcases (Real.sqrt_nonneg _ : (0 : ℝ) ≤ ρ).eq_or_lt with h0 | h0
  · have hyz' : y = z := sub_eq_zero.1 (PDE.vecEuclideanNorm_eq_zero_iff.1 h0.symm)
    rw [hyz', sub_self, abs_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero]
    exact bot_le
  have hρe : 0 < ρ ^ ((d : ℝ) + s) := Real.rpow_pos_of_pos h0 _
  have hle : ρ ^ ((d : ℝ) + s) ≤ R ^ ((d : ℝ) + s) := Real.rpow_le_rpow h0.le hyz.le he
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (h0.le.trans hyz.le) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |h y - h z| ^ q = |h y - h z| ^ q * 1 := (mul_one _).symm
    _ ≤ |h y - h z| ^ q * (R ^ ((d : ℝ) + s) / ρ ^ ((d : ℝ) + s)) :=
        mul_le_mul_of_nonneg_left ((one_le_div hρe).2 hle) (by positivity)
    _ = R ^ ((d : ℝ) + s) * (|h y - h z| ^ q / ρ ^ ((d : ℝ) + s)) := by ring

theorem inv_volume_outerBall {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1) :
    (volume (outerBall k x))⁻¹ =
      ENNReal.ofReal (((outerRadius k x / 4) ^ d)⁻¹) * (volume (ball (0 : Vec d) 1))⁻¹ := by
  have hr : 0 < outerRadius k x / 4 := by have := outerRadius_pos (k := k) hx; positivity
  rw [volume_outerBall hx, ENNReal.mul_inv (Or.inr volume_ball_ne_top_fho)
    (Or.inl ENNReal.ofReal_ne_top), ENNReal.ofReal_inv_of_pos (pow_pos hr d)]

/-- **The first term of the chain**: `δ^{-s} (⨍_{Q_0} |h(y) - h(x)|)^q ≤ |B₁|^{-1} ∫_{B₁} K(x, y)`
for `x` with `δ = 1 - |x| ≤ 1/4` (`|x - y| < δ/4` on `Q_0`). -/
theorem ofReal_mul_outerFirst_rpow_le {q s : ℝ} (hq : 1 < q) (hs : 0 ≤ s) {h : Vec d → ℝ}
    (hh : Measurable h) {x : Vec d} (hx : x ∈ outerNear) :
    ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * outerFirst h x ^ q ≤
      (volume (ball (0 : Vec d) 1))⁻¹ * ∫⁻ y in originBall d 1, gagliardoKernel h q s x y := by
  obtain ⟨hx1, hδ⟩ := hx
  have hq0 : 0 < q := by linarith
  have hδ0 : 0 < 1 - euclideanNorm x := by linarith
  have hJ : outerFirst h x ^ q ≤ (volume (outerBall 0 x))⁻¹ *
      ∫⁻ y in outerBall 0 x, ‖h y - h x‖ₑ ^ q :=
    setLAverage_rpow_le (volume_outerBall_ne_zero hx1) (volume_outerBall_ne_top 0 x) hq
      (hh.sub_const _).enorm.aemeasurable
  have hpt : ∀ y ∈ outerBall 0 x, ‖h y - h x‖ₑ ^ q ≤
      ENNReal.ofReal (((1 - euclideanNorm x) / 4) ^ ((d : ℝ) + s)) * gagliardoKernel h q s x y := by
    intro y hy
    rw [enorm_sub_rpow_eq hq0.le]
    exact ofReal_rpow_le_gagliardoKernel hq0 hs h
      (euclideanNorm_sub_lt_of_mem_outerBall_zero hx1 hδ hy)
  have hsub : outerBall 0 x ⊆ originBall d 1 := fun y hy => by
    obtain ⟨h1, -, -, -⟩ := outerCenter_facts hx1 hδ 0 hy
    have := outerRadius_pos (k := 0) hx1
    show euclideanNorm y < 1
    linarith
  have hinv := inv_volume_outerBall (k := 0) hx1
  rw [outerRadius_zero] at hinv
  set ω := volume (ball (0 : Vec d) 1) with hω
  set δ := 1 - euclideanNorm x with hδdef
  have hδ4 : 0 < δ / 4 := by linarith
  have hd4 : (δ / 4) ^ d ≠ 0 := pow_ne_zero _ hδ4.ne'
  have hds : δ ^ s ≠ 0 := (Real.rpow_pos_of_pos hδ0 s).ne'
  have h4s : 1 ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
  have key : δ ^ (-s) * ((δ / 4) ^ d)⁻¹ * (δ / 4) ^ ((d : ℝ) + s) ≤ 1 := by
    rw [Real.rpow_add hδ4, Real.rpow_natCast, Real.div_rpow hδ0.le (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_neg hδ0.le]
    calc (δ ^ s)⁻¹ * ((δ / 4) ^ d)⁻¹ * ((δ / 4) ^ d * (δ ^ s / 4 ^ s))
        = (((δ / 4) ^ d)⁻¹ * (δ / 4) ^ d) * ((δ ^ s)⁻¹ * δ ^ s) * ((4 : ℝ) ^ s)⁻¹ := by ring
      _ = ((4 : ℝ) ^ s)⁻¹ := by rw [inv_mul_cancel₀ hd4, inv_mul_cancel₀ hds, one_mul, one_mul]
      _ ≤ 1 := inv_le_one_of_one_le₀ h4s
  have hn1 : 0 ≤ δ ^ (-s) := Real.rpow_nonneg hδ0.le _
  have hn2 : 0 ≤ ((δ / 4) ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hδ4.le _)
  calc ENNReal.ofReal (δ ^ (-s)) * outerFirst h x ^ q
      ≤ ENNReal.ofReal (δ ^ (-s)) * ((volume (outerBall 0 x))⁻¹ *
          ∫⁻ y in outerBall 0 x, ENNReal.ofReal ((δ / 4) ^ ((d : ℝ) + s)) *
            gagliardoKernel h q s x y) :=
        mul_le_mul' le_rfl (hJ.trans (mul_le_mul' le_rfl
          (setLIntegral_mono' (measurableSet_outerBall 0 x) hpt)))
    _ = ENNReal.ofReal (δ ^ (-s) * ((δ / 4) ^ d)⁻¹ * (δ / 4) ^ ((d : ℝ) + s)) * ω⁻¹ *
          ∫⁻ y in outerBall 0 x, gagliardoKernel h q s x y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinv,
          ENNReal.ofReal_mul (mul_nonneg hn1 hn2), ENNReal.ofReal_mul hn1]
        ring
    _ ≤ 1 * ω⁻¹ * ∫⁻ y in originBall d 1, gagliardoKernel h q s x y :=
        mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_one.2 key) le_rfl) (lintegral_mono_set hsub)
    _ = _ := by rw [one_mul]

/-- The constant of a step: `δ^{-s} r^{d+s} (r/4)^{-d} (r/8)^{-d} = (2^{-s})^k 4^d 8^d r^{-d}` for
`r = 2^{-k} δ`. -/
private theorem outerStep_const_eq {δ r s : ℝ} (hδ : 0 < δ) (k : ℕ) (hr : r = δ / 2 ^ k) :
    δ ^ (-s) * r ^ ((d : ℝ) + s) * ((r / 4) ^ d)⁻¹ * ((r / 2 / 4) ^ d)⁻¹ =
      ((2 : ℝ) ^ (-s)) ^ k * (4 ^ d * 8 ^ d) * (r ^ d)⁻¹ := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrd : r ^ d ≠ 0 := pow_ne_zero _ hr0.ne'
  have e1 : ((2 : ℝ) ^ (-s)) ^ k = ((2 : ℝ) ^ ((k : ℝ) * s))⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have e2 : ((2 : ℝ) ^ k) ^ s = (2 : ℝ) ^ ((k : ℝ) * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hds : δ ^ s ≠ 0 := (Real.rpow_pos_of_pos hδ s).ne'
  have hr' : δ ^ (-s) * r ^ s = ((2 : ℝ) ^ (-s)) ^ k := by
    rw [hr, Real.div_rpow hδ.le (by positivity), e2, e1, Real.rpow_neg hδ.le, div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ hds, one_mul]
  calc δ ^ (-s) * r ^ ((d : ℝ) + s) * ((r / 4) ^ d)⁻¹ * ((r / 2 / 4) ^ d)⁻¹
      = (δ ^ (-s) * r ^ s) * (r ^ d * ((r / 4) ^ d)⁻¹ * ((r / 2 / 4) ^ d)⁻¹) := by
        rw [Real.rpow_add hr0, Real.rpow_natCast]
        ring
    _ = ((2 : ℝ) ^ (-s)) ^ k * ((r ^ d * (r ^ d)⁻¹) * (4 ^ d * 8 ^ d * (r ^ d)⁻¹)) := by
        rw [hr', show r / 2 / 4 = r / 8 by ring, div_pow, div_pow, inv_div, inv_div,
          div_eq_mul_inv, div_eq_mul_inv]
        ring
    _ = _ := by
        rw [mul_inv_cancel₀ hrd, one_mul]
        ring

/-- **A step of the chain**: for `x` with `δ = 1 - |x| ≤ 1/4`,
`δ^{-s} (⨍_{Q_k} ⨍_{Q_{k+1}} |h(z) - h(y)|)^q ≤
4^d 8^d (5/4)^d (2^{-s})^k |B₁|^{-2} ∫_{Q_k(x)} (1 - |y|)^{-d} ∫_{B₁} K(y, z) dz dy`
(Jensen twice, `|y - z| < r_k`, `|Q_k| = (r_k/4)^d |B₁|`, `r_k > (4/5)(1 - |y|)` on `Q_k`). -/
theorem ofReal_mul_outerStep_rpow_le {q s : ℝ} (hq : 1 < q) (hs : 0 ≤ s) {h : Vec d → ℝ}
    (hh : Measurable h) {x : Vec d} (hx : x ∈ outerNear) (k : ℕ) :
    ENNReal.ofReal ((1 - euclideanNorm x) ^ (-s)) * outerStep h k x ^ q ≤
      ENNReal.ofReal (4 ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k) *
        ((volume (ball (0 : Vec d) 1))⁻¹ * (volume (ball (0 : Vec d) 1))⁻¹) *
        ∫⁻ y in outerBall k x, ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) *
          ∫⁻ z in originBall d 1, gagliardoKernel h q s y z := by
  obtain ⟨hx1, hδ⟩ := hx
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < outerRadius k x := outerRadius_pos hx1
  have hrdef : outerRadius k x = (1 - euclideanNorm x) / 2 ^ k := rfl
  have hδ0 : 0 < 1 - euclideanNorm x := by linarith
  have hinvA := inv_volume_outerBall (k := k) hx1
  have hinvB := inv_volume_outerBall (k := k + 1) hx1
  rw [outerRadius_succ] at hinvB
  have hB'B : outerBall (k + 1) x ⊆ originBall d 1 := fun z hz => by
    obtain ⟨h1, -, -, -⟩ := outerCenter_facts hx1 hδ (k + 1) hz
    have := outerRadius_pos (k := k + 1) hx1
    show euclideanNorm z < 1
    linarith
  have hKm := measurable_gagliardoKernel hh q s
  have hFm : Measurable fun y => (volume (outerBall (k + 1) x))⁻¹ *
      ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ := by
    have : Measurable fun p : Vec d × Vec d => ‖h p.2 - h p.1‖ₑ :=
      ((hh.comp measurable_snd).sub (hh.comp measurable_fst)).enorm
    exact (this.lintegral_prod_right' (ν := volume.restrict (outerBall (k + 1) x))).const_mul _
  have hJ1 : outerStep h k x ^ q ≤ (volume (outerBall k x))⁻¹ * ∫⁻ y in outerBall k x,
      ((volume (outerBall (k + 1) x))⁻¹ * ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ) ^ q :=
    setLAverage_rpow_le (volume_outerBall_ne_zero hx1) (volume_outerBall_ne_top k x) hq
      hFm.aemeasurable
  have hJ2 : ∀ y, ((volume (outerBall (k + 1) x))⁻¹ *
      ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ) ^ q ≤
      (volume (outerBall (k + 1) x))⁻¹ * ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ ^ q :=
    fun y => setLAverage_rpow_le (volume_outerBall_ne_zero hx1)
      (volume_outerBall_ne_top (k + 1) x) hq (hh.sub_const _).enorm.aemeasurable
  have h3 : ∀ y ∈ outerBall k x, ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ ^ q ≤
      ENNReal.ofReal (outerRadius k x ^ ((d : ℝ) + s)) *
        ∫⁻ z in originBall d 1, gagliardoKernel h q s y z := by
    intro y hy
    calc ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ ^ q
        ≤ ∫⁻ z in outerBall (k + 1) x, ENNReal.ofReal (outerRadius k x ^ ((d : ℝ) + s)) *
            gagliardoKernel h q s y z :=
          setLIntegral_mono' (measurableSet_outerBall _ _) fun z hz => by
            rw [enorm_sub_rpow_eq hq0.le]
            exact ofReal_rpow_le_gagliardoKernel hq0 hs h
              (euclideanNorm_sub_lt_of_mem_outerBall hx1 hδ k hy hz)
      _ = ENNReal.ofReal (outerRadius k x ^ ((d : ℝ) + s)) *
            ∫⁻ z in outerBall (k + 1) x, gagliardoKernel h q s y z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hB'B)
  have hpt : ∀ y ∈ outerBall k x, ENNReal.ofReal ((outerRadius k x ^ d)⁻¹) *
      ∫⁻ z in originBall d 1, gagliardoKernel h q s y z ≤
      ENNReal.ofReal ((5 / 4) ^ d) * (ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) *
        ∫⁻ z in originBall d 1, gagliardoKernel h q s y z) := by
    intro y hy
    obtain ⟨h1, h2, -, -⟩ := outerCenter_facts hx1 hδ k hy
    have hm0 : 0 < 1 - euclideanNorm y := by linarith
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [Real.rpow_neg hm0.le, Real.rpow_natCast, ← inv_pow, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hr0.le) ?_ d
    calc (outerRadius k x)⁻¹ ≤ (4 / 5 * (1 - euclideanNorm y))⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
      _ = 5 / 4 * (1 - euclideanNorm y)⁻¹ := by rw [mul_inv]; norm_num
  set ω := volume (ball (0 : Vec d) 1) with hω
  set G : Vec d → ℝ≥0∞ := fun y => ∫⁻ z in originBall d 1, gagliardoKernel h q s y z with hG
  have hstep : outerStep h k x ^ q ≤ (volume (outerBall k x))⁻¹ *
      (volume (outerBall (k + 1) x))⁻¹ * ENNReal.ofReal (outerRadius k x ^ ((d : ℝ) + s)) *
        ∫⁻ y in outerBall k x, G y := by
    calc outerStep h k x ^ q
        ≤ (volume (outerBall k x))⁻¹ * ∫⁻ y in outerBall k x, (volume (outerBall (k + 1) x))⁻¹ *
            (ENNReal.ofReal (outerRadius k x ^ ((d : ℝ) + s)) * G y) :=
          hJ1.trans (mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_outerBall _ _)
            fun y hy => (hJ2 y).trans (mul_le_mul' le_rfl (h3 y hy))))
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volume_outerBall_ne_zero hx1)),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  set r := outerRadius k x with hr
  set δ := 1 - euclideanNorm x with hδdef
  have hδs : 0 ≤ δ ^ (-s) := Real.rpow_nonneg hδ0.le _
  have hrs : 0 ≤ r ^ ((d : ℝ) + s) := Real.rpow_nonneg hr0.le _
  have ha : 0 ≤ ((r / 4) ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hc0 : 0 ≤ ((2 : ℝ) ^ (-s)) ^ k * (4 ^ d * 8 ^ d) := by positivity
  calc ENNReal.ofReal (δ ^ (-s)) * outerStep h k x ^ q
      ≤ ENNReal.ofReal (δ ^ (-s)) * ((volume (outerBall k x))⁻¹ *
          (volume (outerBall (k + 1) x))⁻¹ * ENNReal.ofReal (r ^ ((d : ℝ) + s)) *
            ∫⁻ y in outerBall k x, G y) := mul_le_mul' le_rfl hstep
    _ = ENNReal.ofReal (δ ^ (-s) * r ^ ((d : ℝ) + s) * ((r / 4) ^ d)⁻¹ * ((r / 2 / 4) ^ d)⁻¹) *
          (ω⁻¹ * ω⁻¹) * ∫⁻ y in outerBall k x, G y := by
        rw [hinvA, hinvB, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hδs hrs) ha),
          ENNReal.ofReal_mul (mul_nonneg hδs hrs), ENNReal.ofReal_mul hδs]
        ring
    _ = ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ k * (4 ^ d * 8 ^ d)) * (ω⁻¹ * ω⁻¹) *
          ∫⁻ y in outerBall k x, ENNReal.ofReal ((r ^ d)⁻¹) * G y := by
        rw [outerStep_const_eq hδ0 k hrdef, ENNReal.ofReal_mul hc0,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-s)) ^ k * (4 ^ d * 8 ^ d)) * (ω⁻¹ * ω⁻¹) *
          ∫⁻ y in outerBall k x, ENNReal.ofReal ((5 / 4) ^ d) *
            (ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) * G y) :=
        mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_outerBall _ _) hpt)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          show (4 : ℝ) ^ d * 8 ^ d * (5 / 4) ^ d * ((2 : ℝ) ^ (-s)) ^ k =
            ((2 : ℝ) ^ (-s)) ^ k * (4 ^ d * 8 ^ d) * (5 / 4) ^ d by ring,
          ENNReal.ofReal_mul hc0]
        ring

/-- **The returning term, by Tonelli**: `∫_{δ(x) ≤ 1/4} ∫_{Q_k(x)} (1 - |y|)^{-d} G(y) dy dx ≤
d 2^d 2^{d-1} 2^k |B₁| ∫_{B₁} G`. For fixed `y`, the `x` with `y ∈ Q_k(x)` lie in the cone
`hardyCone (y/|y|) (2(1 - |y|))` and in the shell `2^k (4/5)(1 - |y|) < 1 - |x| < 2^k (4/3)(1 - |y|)`. -/
theorem lintegral_outerNear_outerBall_le (hd : 1 ≤ d) (k : ℕ) {G : Vec d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x in outerNear, ∫⁻ y in outerBall k x,
        ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) * G y ≤
      ENNReal.ofReal (d * 2 ^ d * 2 ^ (d - 1) * 2 ^ k) * volume (ball (0 : Vec d) 1) *
        ∫⁻ y in originBall d 1, G y := by
  set c : ℝ := d * 2 ^ d * 2 ^ (d - 1) * 2 ^ k with hc
  set ω := volume (ball (0 : Vec d) 1) with hω
  set g : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 - euclideanNorm y) ^ (-(d : ℝ))) * G y
    with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp
    ((measurable_const.sub measurable_euclideanNorm_fho).pow_const _)).mul hG
  set S := {p : Vec d × Vec d | p.1 ∈ outerNear} ∩ {p | p.2 ∈ outerBall k p.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_outerNear.preimage measurable_fst).inter (measurableSet_outerBall_pair k)
  set Ψ : Vec d × Vec d → ℝ≥0∞ := S.indicator fun p => g p.2 with hΨ
  have hΨm : Measurable Ψ := (hgm.comp measurable_snd).indicator hSm
  have hleft : ∫⁻ x in outerNear, ∫⁻ y in outerBall k x, g y = ∫⁻ x, ∫⁻ y, Ψ (x, y) := by
    rw [← lintegral_indicator measurableSet_outerNear]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ outerNear
    · rw [indicator_of_mem hx, ← lintegral_indicator (measurableSet_outerBall k x)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ outerBall k x
      · rw [indicator_of_mem hy, hΨ, indicator_of_mem (show (x, y) ∈ S from ⟨hx, hy⟩)]
      · rw [indicator_of_notMem hy, hΨ, indicator_of_notMem (fun hS' => hy hS'.2)]
    · rw [indicator_of_notMem hx]
      symm
      exact (lintegral_congr fun y =>
        indicator_of_notMem (fun hS' : (x, y) ∈ S => hx hS'.1) _).trans lintegral_zero
  have hpt : ∀ y, ∫⁻ x, Ψ (x, y) ≤
      (originBall d 1).indicator (fun y => ENNReal.ofReal c * ω * G y) y := by
    intro y
    set P := {x : Vec d | (x, y) ∈ S} with hP
    have hPm : MeasurableSet P := hSm.preimage (measurable_id.prodMk measurable_const)
    have heq : ∫⁻ x, Ψ (x, y) = ∫⁻ x in P, g y := by
      rw [← lintegral_indicator hPm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx, hΨ, indicator_of_mem (show (x, y) ∈ S from hx)]
      · rw [indicator_of_notMem hx, hΨ, indicator_of_notMem (show (x, y) ∉ S from hx)]
    rw [heq, setLIntegral_const]
    rcases P.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he, measure_empty, mul_zero]
      exact bot_le
    obtain ⟨⟨hx01, hx0δ⟩, hx0y⟩ := hx0
    obtain ⟨k1, k2, hy0, -⟩ := outerCenter_facts hx01 hx0δ k hx0y
    have hr0 := outerRadius_pos (k := k) hx01
    have hrle := outerRadius_le (k := k) hx01
    set m := 1 - euclideanNorm y with hm
    have hm0 : 0 < m := by linarith
    have hyB : y ∈ originBall d 1 := by show euclideanNorm y < 1; linarith
    rw [indicator_of_mem hyB]
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have hR0 : outerRadius k x0 * 2 ^ k = 1 - euclideanNorm x0 := div_mul_cancel₀ _ hpow.ne'
    have hmk : 2 ^ k * m < 5 / 16 := by
      have : 4 / 5 * m * 2 ^ k < outerRadius k x0 * 2 ^ k :=
        mul_lt_mul_of_pos_right (by linarith) hpow
      nlinarith
    set η := 2 * m with hη
    have hη0 : 0 < η := by linarith
    have hη1 : η < 1 := by nlinarith
    set a := 1 - 2 ^ k * (4 / 3) * m with ha
    set b := 1 - 2 ^ k * (4 / 5) * m with hb
    have ha0 : 0 < a := by nlinarith
    have hab : a ≤ b := by nlinarith
    have hb1 : b ≤ 1 := by nlinarith
    have hba : b - a ≤ 2 ^ k * m := by nlinarith
    set u : Vec d := (euclideanNorm y)⁻¹ • y with hu
    have hu1 : euclideanNorm u = 1 := by
      rw [hu, euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hy0), inv_mul_cancel₀ hy0.ne']
    have hsub : P ⊆ hardyCone u η ∩ {x | a ≤ euclideanNorm x ∧ euclideanNorm x < b} := by
      rintro x ⟨⟨hx1, hxδ⟩, hxy⟩
      obtain ⟨j1, j2, -, j4⟩ := outerCenter_facts hx1 hxδ k hxy
      have hRx : outerRadius k x * 2 ^ k = 1 - euclideanNorm x := div_mul_cancel₀ _ hpow.ne'
      have l1 : outerRadius k x * 2 ^ k < 4 / 3 * m * 2 ^ k :=
        mul_lt_mul_of_pos_right (by linarith) hpow
      have l2 : 4 / 5 * m * 2 ^ k < outerRadius k x * 2 ^ k :=
        mul_lt_mul_of_pos_right (by linarith) hpow
      refine ⟨j4, ?_, ?_⟩
      · rw [ha]; linarith
      · rw [hb]; linarith
    have hvol : volume P ≤ ENNReal.ofReal (d * (2 ^ k * m)) *
        ENNReal.ofReal (2 ^ d * η ^ (d - 1)) * ω := by
      refine (measure_mono hsub).trans ((volume_hardyCone_shell_le hd hu1 hη0 hη1 ha0 hab).trans ?_)
      gcongr
      exact (pow_sub_pow_le_mul_sub_of_le_one ha0.le hab hb1 d).trans
        (mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg d))
    have hreal : m ^ (-(d : ℝ)) * (d * (2 ^ k * m)) * (2 ^ d * η ^ (d - 1)) = c := by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      rw [hc, hη, Nat.add_sub_cancel, mul_pow, Real.rpow_neg hm0.le, Real.rpow_natCast, pow_succ]
      have hmn : m ^ n ≠ 0 := pow_ne_zero _ hm0.ne'
      field_simp
    calc g y * volume P
        ≤ g y * (ENNReal.ofReal (d * (2 ^ k * m)) * ENNReal.ofReal (2 ^ d * η ^ (d - 1)) * ω) :=
          mul_le_mul' le_rfl hvol
      _ = ENNReal.ofReal (m ^ (-(d : ℝ)) * (d * (2 ^ k * m)) * (2 ^ d * η ^ (d - 1))) * ω * G y := by
          have e : g y = ENNReal.ofReal (m ^ (-(d : ℝ))) * G y := rfl
          have hX : 0 ≤ m ^ (-(d : ℝ)) * (d * (2 ^ k * m)) :=
            mul_nonneg (Real.rpow_nonneg hm0.le _)
              (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hpow.le hm0.le))
          rw [e, ENNReal.ofReal_mul hX, ENNReal.ofReal_mul (Real.rpow_nonneg hm0.le _)]
          ring
      _ = ENNReal.ofReal c * ω * G y := by rw [hreal]
  rw [hleft, lintegral_lintegral_swap (show AEMeasurable (Function.uncurry fun x y => Ψ (x, y))
    ((volume : Measure (Vec d)).prod volume) from hΨm.aemeasurable)]
  calc ∫⁻ y, ∫⁻ x, Ψ (x, y)
      ≤ ∫⁻ y, (originBall d 1).indicator (fun y => ENNReal.ofReal c * ω * G y) y :=
        lintegral_mono hpt
    _ = ∫⁻ y in originBall d 1, ENNReal.ofReal c * ω * G y :=
        lintegral_indicator (measurableSet_lt measurable_euclideanNorm_fho measurable_const) _
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ball_ne_top_fho)

end QSH
