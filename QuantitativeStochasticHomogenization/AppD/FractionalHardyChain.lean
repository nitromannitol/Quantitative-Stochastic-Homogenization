import QuantitativeStochasticHomogenization.AppD.FractionalHardy

/-!
# The fractional Hardy inequality on `B₁` for `βq > 1`, part 1: the chain toward `∂B₁`

FILL (library, D6-frac repair (ii), card c52ii), for the zero extension bound behind
"This allows us to localize in (D.22)" in the proof of Remark D.6 (AKM.txt 30096-30097); see
AppD/FractionalZeroExtension.lean. For `x ∈ B₁` with `δ = 1 - |x| ≤ 1/4` and `k ∈ ℕ` let
`r_k = 2^{-k} δ` (`outerRadius`), `c_k = ((1 - r_k)/|x|) x` (`outerCenter`, so `c_0 = x`) and
`Q_k(x) = B(c_k, r_k/4)` (`outerBall`). The balls `Q_k(x)` go to `∂B₁` along the ray of `x`;
a test `h ∈ C_c^∞(B₁)` vanishes on `Q_N(x)` for `N` large, so the averages `a_k = ⨍_{Q_k} h`
telescope (`enorm_le_outerChain`):
`|h(x)| ≤ ⨍_{Q_0} |h(y) - h(x)| dy + ∑_{k<N} ⨍_{Q_k} ⨍_{Q_{k+1}} |h(z) - h(y)| dz dy`.
This file also records the geometry of `Q_k(x)` (`outerCenter_facts`), Jensen's inequality for
averages in `ℝ≥0∞` (`setLAverage_rpow_le`) and Hölder's inequality with geometric weights
(`rpow_sum_le_geometric`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The radius `r_k(x) = 2^{-k} (1 - |x|)`. -/
def outerRadius (k : ℕ) (x : Vec d) : ℝ := (1 - euclideanNorm x) / 2 ^ k

/-- The center `c_k(x) = ((1 - r_k(x))/|x|) x`, on the ray of `x` at distance `r_k(x)` from
`∂B₁`. -/
def outerCenter (k : ℕ) (x : Vec d) : Vec d :=
  ((1 - outerRadius k x) / euclideanNorm x) • x

/-- The ball `Q_k(x) = B(c_k(x), r_k(x)/4)`. -/
def outerBall (k : ℕ) (x : Vec d) : Set (Vec d) :=
  ball (outerCenter k x) (outerRadius k x / 4)

private theorem euclideanNorm_add_le_fhc (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y :=
  PDE.vecEuclideanNorm_add_le x y

private theorem euclideanNorm_sub_le_fhc (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have := euclideanNorm_add_le_fhc (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

private theorem euclideanNorm_sub_comm_fhc (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) :=
  PDE.vecEuclideanNorm_sub_comm x y

private theorem euclideanNorm_le_add_fhc (x y : Vec d) :
    euclideanNorm x ≤ euclideanNorm y + euclideanNorm (x - y) := by
  have := euclideanNorm_add_le_fhc y (x - y)
  rwa [add_sub_cancel] at this

theorem outerRadius_pos {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1) : 0 < outerRadius k x :=
  div_pos (by linarith) (by positivity)

theorem outerRadius_le {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1) :
    outerRadius k x ≤ 1 - euclideanNorm x :=
  div_le_self (by linarith) (one_le_pow₀ (by norm_num))

theorem outerRadius_succ (k : ℕ) (x : Vec d) : outerRadius (k + 1) x = outerRadius k x / 2 := by
  rw [outerRadius, outerRadius, pow_succ, div_div]

theorem outerRadius_zero (x : Vec d) : outerRadius 0 x = 1 - euclideanNorm x := by
  rw [outerRadius, pow_zero, div_one]

theorem outerCenter_zero {x : Vec d} (hx : 0 < euclideanNorm x) : outerCenter 0 x = x := by
  rw [outerCenter, outerRadius_zero, sub_sub_cancel, div_self hx.ne', one_smul]

/-- `|c_k(x)| = 1 - r_k(x)`. -/
theorem euclideanNorm_outerCenter {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1)
    (hδ : 1 - euclideanNorm x ≤ 1 / 4) :
    euclideanNorm (outerCenter k x) = 1 - outerRadius k x := by
  have hn : 0 < euclideanNorm x := by linarith
  have hr := outerRadius_le (k := k) hx
  rw [outerCenter, euclideanNorm_smul_abs, abs_of_nonneg (div_nonneg (by linarith) hn.le),
    div_mul_cancel₀ _ hn.ne']

/-- `|c_k(x) - c_{k+1}(x)| = r_k(x)/2`. -/
theorem euclideanNorm_outerCenter_sub {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1)
    (hδ : 1 - euclideanNorm x ≤ 1 / 4) :
    euclideanNorm (outerCenter k x - outerCenter (k + 1) x) = outerRadius k x / 2 := by
  have hn : 0 < euclideanNorm x := by linarith
  have hr : 0 < outerRadius k x := outerRadius_pos hx
  rw [outerCenter, outerCenter, outerRadius_succ, ← sub_smul, euclideanNorm_smul_abs,
    show (1 - outerRadius k x) / euclideanNorm x - (1 - outerRadius k x / 2) / euclideanNorm x =
      -(outerRadius k x / 2 / euclideanNorm x) by ring, abs_neg,
    abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']

/-- **The geometry of `Q_k(x)`**: for `x ∈ B₁` with `δ = 1 - |x| ≤ 1/4`, every `y ∈ Q_k(x)`
satisfies (1) `(3/4) r_k < 1 - |y| < (5/4) r_k`; (2) `|y| > 0`;
(3) `x ∈ hardyCone (y/|y|) (2 (1 - |y|))`. -/
theorem outerCenter_facts {x : Vec d} (hx : euclideanNorm x < 1)
    (hδ : 1 - euclideanNorm x ≤ 1 / 4) (k : ℕ) {y : Vec d} (hy : y ∈ outerBall k x) :
    3 / 4 * outerRadius k x < 1 - euclideanNorm y ∧
      1 - euclideanNorm y < 5 / 4 * outerRadius k x ∧ 0 < euclideanNorm y ∧
      x ∈ hardyCone ((euclideanNorm y)⁻¹ • y) (2 * (1 - euclideanNorm y)) := by
  have hy' : euclideanNorm (y - outerCenter k x) < outerRadius k x / 4 := hy
  have hcn : euclideanNorm (outerCenter k x) = 1 - outerRadius k x :=
    euclideanNorm_outerCenter hx hδ
  have hr0 : 0 < outerRadius k x := outerRadius_pos hx
  have hrδ : outerRadius k x ≤ 1 - euclideanNorm x := outerRadius_le hx
  set n := euclideanNorm x with hn
  set r := outerRadius k x with hr
  set c := outerCenter k x with hc
  have hn0 : 0 < n := by linarith
  have hyup : euclideanNorm y < 1 - r + r / 4 := by
    have := euclideanNorm_le_add_fhc y c
    linarith
  have hylow : 1 - r - r / 4 < euclideanNorm y := by
    have := euclideanNorm_le_add_fhc c y
    rw [euclideanNorm_sub_comm_fhc] at this
    linarith
  have hy0 : 0 < euclideanNorm y := by linarith
  refine ⟨by linarith, by linarith, hy0, ?_⟩
  set m := euclideanNorm y with hm
  show euclideanNorm (x - n • (m⁻¹ • y)) ≤ 2 * (1 - m) * n
  have h1r : 0 < 1 - r := by linarith
  have hne : 1 - r ≠ 0 := h1r.ne'
  have hn0' : n ≠ 0 := hn0.ne'
  have hxc : (n / (1 - r)) • c = x := by
    rw [hc, outerCenter, ← hr, ← hn, smul_smul,
      show n / (1 - r) * ((1 - r) / n) = 1 by field_simp, one_smul]
  have hxe : x - n • (m⁻¹ • y) = (n / (1 - r)) • (c - (1 - r) • (m⁻¹ • y)) := by
    rw [smul_sub, hxc, smul_smul (n / (1 - r)) (1 - r),
      show n / (1 - r) * (1 - r) = n by field_simp]
  have hyy : euclideanNorm (y - (1 - r) • (m⁻¹ • y)) = |m - (1 - r)| := by
    rw [smul_smul, show y - ((1 - r) * m⁻¹) • y = (1 - (1 - r) * m⁻¹) • y by
      rw [sub_smul, one_smul], euclideanNorm_smul_abs, ← hm]
    rw [show (1 - (1 - r) * m⁻¹) = (m - (1 - r)) / m by field_simp, abs_div, abs_of_pos hy0]
    field_simp
  have habs : |m - (1 - r)| < r / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hN : euclideanNorm (c - (1 - r) • (m⁻¹ • y)) < r / 2 := by
    have := euclideanNorm_sub_le_fhc c y ((1 - r) • (m⁻¹ • y))
    rw [hyy, euclideanNorm_sub_comm_fhc c y] at this
    linarith
  rw [hxe, euclideanNorm_smul_abs, abs_of_pos (div_pos hn0 h1r)]
  have hA : r / 2 ≤ 2 * (1 - m) * (1 - r) := by nlinarith
  calc n / (1 - r) * euclideanNorm (c - (1 - r) • (m⁻¹ • y)) ≤ n / (1 - r) * (r / 2) := by
        gcongr
    _ ≤ 2 * (1 - m) * n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1r]
        calc n * (r / 2) ≤ n * (2 * (1 - m) * (1 - r)) := mul_le_mul_of_nonneg_left hA hn0.le
          _ = 2 * (1 - m) * n * (1 - r) := by ring

/-- Two consecutive balls are close: `y ∈ Q_k(x)`, `z ∈ Q_{k+1}(x)` give `|y - z| < r_k(x)`. -/
theorem euclideanNorm_sub_lt_of_mem_outerBall {x : Vec d} (hx : euclideanNorm x < 1)
    (hδ : 1 - euclideanNorm x ≤ 1 / 4) (k : ℕ) {y z : Vec d} (hy : y ∈ outerBall k x)
    (hz : z ∈ outerBall (k + 1) x) : euclideanNorm (y - z) < outerRadius k x := by
  have hy' : euclideanNorm (y - outerCenter k x) < outerRadius k x / 4 := hy
  have hz' : euclideanNorm (z - outerCenter (k + 1) x) < outerRadius (k + 1) x / 4 := hz
  have hr0 : 0 < outerRadius k x := outerRadius_pos hx
  have h1 := euclideanNorm_sub_le_fhc y (outerCenter k x) z
  have h2 := euclideanNorm_sub_le_fhc (outerCenter k x) (outerCenter (k + 1) x) z
  rw [euclideanNorm_outerCenter_sub hx hδ, euclideanNorm_sub_comm_fhc (outerCenter (k + 1) x) z]
    at h2
  rw [outerRadius_succ] at hz'
  linarith

/-- The first ball is `Q_0(x) = B(x, δ/4)`: `y ∈ Q_0(x)` gives `|x - y| < (1 - |x|)/4`. -/
theorem euclideanNorm_sub_lt_of_mem_outerBall_zero {x : Vec d} (hx : euclideanNorm x < 1)
    (hδ : 1 - euclideanNorm x ≤ 1 / 4) {y : Vec d} (hy : y ∈ outerBall 0 x) :
    euclideanNorm (x - y) < (1 - euclideanNorm x) / 4 := by
  have hy' : euclideanNorm (y - outerCenter 0 x) < outerRadius 0 x / 4 := hy
  rw [outerCenter_zero (by linarith), outerRadius_zero] at hy'
  rwa [euclideanNorm_sub_comm_fhc]

private theorem continuous_euclideanNorm_fhc : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

theorem volume_outerBall {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1) :
    volume (outerBall k x) =
      ENNReal.ofReal ((outerRadius k x / 4) ^ d) * volume (ball (0 : Vec d) 1) := by
  have hr : 0 < outerRadius k x / 4 := by have := outerRadius_pos (k := k) hx; positivity
  rw [outerBall, ball_eq_euclideanBall _ hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos _ hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

theorem volume_outerBall_ne_zero {k : ℕ} {x : Vec d} (hx : euclideanNorm x < 1) :
    volume (outerBall k x) ≠ 0 := by
  have hr : 0 < outerRadius k x / 4 := by have := outerRadius_pos (k := k) hx; positivity
  rw [outerBall, ball_eq_euclideanBall _ hr]
  exact (PDE.volume_euclideanBall_pos _ hr).ne'

theorem volume_outerBall_ne_top (k : ℕ) (x : Vec d) : volume (outerBall k x) ≠ ⊤ := by
  rcases le_or_gt (outerRadius k x / 4) 0 with hr | hr
  · have : outerBall k x = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
      have hy' : euclideanNorm (y - outerCenter k x) < outerRadius k x / 4 := hy
      have : 0 ≤ euclideanNorm (y - outerCenter k x) := Real.sqrt_nonneg _
      linarith
    rw [this, measure_empty]
    exact ENNReal.zero_ne_top
  · rw [outerBall, ball_eq_euclideanBall _ hr]
    exact PDE.volume_euclideanBall_ne_top _ hr.le

theorem measurableSet_outerBall (k : ℕ) (x : Vec d) : MeasurableSet (outerBall k x) :=
  measurableSet_lt (continuous_euclideanNorm_fhc.comp (continuous_id.sub continuous_const)).measurable
    measurable_const

/-! ### Averages in `ℝ≥0∞` -/

/-- `|⨍_A g - c| ≤ |A|^{-1} ∫_A |g - c|`. -/
theorem enorm_setAverage_sub_le {A : Set (Vec d)} (hA0 : volume A ≠ 0) (hA : volume A ≠ ⊤)
    {g : Vec d → ℝ} (hg : IntegrableOn g A) (c : ℝ) :
    ‖(⨍ y in A, g y) - c‖ₑ ≤ (volume A)⁻¹ * ∫⁻ y in A, ‖g y - c‖ₑ := by
  have e : (⨍ y in A, g y) - c = ⨍ y in A, (g y - c) := by
    rw [setAverage_fun_sub hg (integrableOn_const hA), setAverage_const hA0 hA]
  rw [e, setAverage_eq']
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [lintegral_smul_measure, smul_eq_mul, le_refl]

/-- **Jensen's inequality for averages** in `ℝ≥0∞`: `(⨍_A f)^q ≤ ⨍_A f^q` for `q > 1`. -/
theorem setLAverage_rpow_le {A : Set (Vec d)} (hA0 : volume A ≠ 0) (hA : volume A ≠ ⊤) {q : ℝ}
    (hq : 1 < q) {f : Vec d → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict A)) :
    ((volume A)⁻¹ * ∫⁻ y in A, f y) ^ q ≤ (volume A)⁻¹ * ∫⁻ y in A, f y ^ q := by
  have hq0 : 0 < q := by linarith
  set ν : Measure (Vec d) := (volume A)⁻¹ • volume.restrict A with hν
  have hpq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hH : ∫⁻ a, ((f * fun _ : Vec d => (1 : ℝ≥0∞)) : Vec d → ℝ≥0∞) a ∂ν ≤
      (∫⁻ a, f a ^ q ∂ν) ^ (1 / q) *
      (∫⁻ _, (1 : ℝ≥0∞) ^ (q / (q - 1)) ∂ν) ^ (1 / (q / (q - 1))) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hf.smul_measure _) aemeasurable_const
  have h1 : ∫⁻ _, (1 : ℝ≥0∞) ^ (q / (q - 1)) ∂ν = 1 := by
    rw [ENNReal.one_rpow, lintegral_one]
    simp only [hν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hA0 hA
  have e0 : ∫⁻ a, ((f * fun _ : Vec d => (1 : ℝ≥0∞)) : Vec d → ℝ≥0∞) a ∂ν = ∫⁻ a, f a ∂ν := by
    simp only [Pi.mul_apply, mul_one]
  have e1 : ∫⁻ a, f a ∂ν = (volume A)⁻¹ * ∫⁻ y in A, f y := by
    simp only [hν, lintegral_smul_measure, smul_eq_mul]
  have e2 : ∫⁻ a, f a ^ q ∂ν = (volume A)⁻¹ * ∫⁻ y in A, f y ^ q := by
    simp only [hν, lintegral_smul_measure, smul_eq_mul]
  rw [h1, ENNReal.one_rpow, mul_one, e0, e1, e2] at hH
  calc ((volume A)⁻¹ * ∫⁻ y in A, f y) ^ q
      ≤ (((volume A)⁻¹ * ∫⁻ y in A, f y ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hH hq0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- **Hölder's inequality with geometric weights**: for `q > 1` and `σ > 1` there is `C < ∞`
with `(∑_{k<n} t_k)^q ≤ C ∑_{k<n} σ^k t_k^q`. -/
theorem rpow_sum_le_geometric {q σ : ℝ} (hq : 1 < q) (hσ : 1 < σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (t : ℕ → ℝ≥0∞) (n : ℕ),
      (∑ k ∈ Finset.range n, t k) ^ q ≤
        C * ∑ k ∈ Finset.range n, ENNReal.ofReal (σ ^ k) * t k ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  set θ : ℝ := σ ^ (-(q - 1)⁻¹) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hσ0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hσ (neg_neg_of_pos (inv_pos.2 hq1))
  have hθ1' : (1 - ENNReal.ofReal θ) ≠ 0 :=
    (tsub_pos_iff_lt.2 (ENNReal.ofReal_lt_one.2 hθ1)).ne'
  refine ⟨((1 - ENNReal.ofReal θ)⁻¹) ^ (q - 1),
    ENNReal.rpow_ne_top_of_nonneg hq1.le (ENNReal.inv_ne_top.2 hθ1'), fun t n => ?_⟩
  set w : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (θ ^ k) with hw
  have hw0 : ∀ k, w k ≠ 0 := fun k => by
    simp only [hw, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hθ0 k
  have hwt : ∀ k, w k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hwσ : ∀ k, w k ^ (1 - q) = ENNReal.ofReal (σ ^ k) := by
    intro k
    simp only [hw]
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hθ0 k)]
    congr 1
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hσ0.le, ← Real.rpow_mul hσ0.le,
      ← Real.rpow_natCast σ k]
    congr 1
    have : -(q - 1)⁻¹ * (k : ℝ) * (1 - q) = (k : ℝ) * ((q - 1)⁻¹ * (q - 1)) := by ring
    rw [this, inv_mul_cancel₀ hq1.ne', mul_one]
  have hwf : ∀ k, w k * (t k * (w k)⁻¹) = t k := fun k => by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (hw0 k) (hwt k), mul_one]
  have hterm : ∀ k, w k * (t k * (w k)⁻¹) ^ q = ENNReal.ofReal (σ ^ k) * t k ^ q := by
    intro k
    rw [← hwσ k, ENNReal.rpow_sub 1 q (hw0 k) (hwt k), ENNReal.rpow_one, div_eq_mul_inv,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.inv_rpow]
    ring
  have hsumw : ∑ k ∈ Finset.range n, w k ≤ (1 - ENNReal.ofReal θ)⁻¹ := by
    calc ∑ k ∈ Finset.range n, w k = ∑ k ∈ Finset.range n, (ENNReal.ofReal θ) ^ k := by
          simp only [hw, ENNReal.ofReal_pow hθ0.le]
      _ ≤ ∑' k, (ENNReal.ofReal θ) ^ k := ENNReal.sum_le_tsum _
      _ = _ := ENNReal.tsum_geometric _
  have hH := ENNReal.inner_le_weight_mul_Lp_of_nonneg (Finset.range n) hq.le w
    (fun k => t k * (w k)⁻¹)
  calc (∑ k ∈ Finset.range n, t k) ^ q
      = (∑ k ∈ Finset.range n, w k * (t k * (w k)⁻¹)) ^ q := by simp only [hwf]
    _ ≤ ((∑ k ∈ Finset.range n, w k) ^ (1 - q⁻¹) *
          (∑ k ∈ Finset.range n, w k * (t k * (w k)⁻¹) ^ q) ^ q⁻¹) ^ q :=
        ENNReal.rpow_le_rpow hH hq0.le
    _ = (∑ k ∈ Finset.range n, w k) ^ (q - 1) *
          ∑ k ∈ Finset.range n, w k * (t k * (w k)⁻¹) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
          show (1 - q⁻¹) * q = q - 1 by rw [sub_mul, one_mul, inv_mul_cancel₀ hq0.ne']]
    _ ≤ ((1 - ENNReal.ofReal θ)⁻¹) ^ (q - 1) *
          ∑ k ∈ Finset.range n, ENNReal.ofReal (σ ^ k) * t k ^ q := by
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hsumw hq1.le) le_rfl

/-! ### The telescoping chain -/

/-- **The telescoping bound** for sets `A_k` of finite positive measure with `h = 0` on `A_N`:
`|h(x)| ≤ ⨍_{A_0} |h(y) - h(x)| dy + ∑_{k<N} ⨍_{A_k} ⨍_{A_{k+1}} |h(z) - h(y)| dz dy`. -/
theorem enorm_le_chain {A : ℕ → Set (Vec d)} (hA0 : ∀ k, volume (A k) ≠ 0)
    (hA : ∀ k, volume (A k) ≠ ⊤) {h : Vec d → ℝ} (hh : Integrable h) (x : Vec d) {N : ℕ}
    (hN : ∀ y ∈ A N, h y = 0) :
    ‖h x‖ₑ ≤ (volume (A 0))⁻¹ * (∫⁻ y in A 0, ‖h y - h x‖ₑ) +
      ∑ k ∈ Finset.range N, (volume (A k))⁻¹ * ∫⁻ y in A k,
        (volume (A (k + 1)))⁻¹ * ∫⁻ z in A (k + 1), ‖h z - h y‖ₑ := by
  set a : ℕ → ℝ := fun k => ⨍ y in A k, h y with ha
  have haN : a N = 0 := by
    show ⨍ y in A N, h y = 0
    rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero hN, smul_zero]
  have htel : h x = (h x - a 0) + ∑ k ∈ Finset.range N, (a k - a (k + 1)) := by
    rw [Finset.sum_range_sub', haN]
    ring
  have h1 : ‖h x - a 0‖ₑ ≤ (volume (A 0))⁻¹ * ∫⁻ y in A 0, ‖h y - h x‖ₑ := by
    rw [enorm_sub_rev]
    exact enorm_setAverage_sub_le (hA0 0) (hA 0) hh.integrableOn (h x)
  have h2 : ∀ k, ‖a k - a (k + 1)‖ₑ ≤ (volume (A k))⁻¹ * ∫⁻ y in A k,
      (volume (A (k + 1)))⁻¹ * ∫⁻ z in A (k + 1), ‖h z - h y‖ₑ := by
    intro k
    refine (enorm_setAverage_sub_le (hA0 k) (hA k) hh.integrableOn (a (k + 1))).trans ?_
    refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
    rw [enorm_sub_rev]
    exact enorm_setAverage_sub_le (hA0 (k + 1)) (hA (k + 1)) hh.integrableOn (h y)
  calc ‖h x‖ₑ = ‖(h x - a 0) + ∑ k ∈ Finset.range N, (a k - a (k + 1))‖ₑ := by rw [← htel]
    _ ≤ ‖h x - a 0‖ₑ + ‖∑ k ∈ Finset.range N, (a k - a (k + 1))‖ₑ := enorm_add_le _ _
    _ ≤ ‖h x - a 0‖ₑ + ∑ k ∈ Finset.range N, ‖a k - a (k + 1)‖ₑ :=
        add_le_add le_rfl (enorm_sum_le _ _)
    _ ≤ _ := add_le_add h1 (Finset.sum_le_sum fun k _ => h2 k)

/-- The first term of the chain: `⨍_{Q_0(x)} |h(y) - h(x)| dy`. -/
def outerFirst (h : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  (volume (outerBall 0 x))⁻¹ * ∫⁻ y in outerBall 0 x, ‖h y - h x‖ₑ

/-- The `k`-th step of the chain: `⨍_{Q_k(x)} ⨍_{Q_{k+1}(x)} |h(z) - h(y)| dz dy`. -/
def outerStep (h : Vec d → ℝ) (k : ℕ) (x : Vec d) : ℝ≥0∞ :=
  (volume (outerBall k x))⁻¹ * ∫⁻ y in outerBall k x,
    (volume (outerBall (k + 1) x))⁻¹ * ∫⁻ z in outerBall (k + 1) x, ‖h z - h y‖ₑ

/-- A test `h ∈ C_c^∞(B₁)` vanishes near `∂B₁`: `h(y) = 0` for `|y| > 1 - ε`. -/
theorem exists_eq_zero_near_sphere {h : Vec d → ℝ} (hh : IsSpatialTest (originBall d 1) h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Vec d, 1 - ε < euclideanNorm y → h y = 0 := by
  rcases (tsupport h).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y _ =>
      image_eq_zero_of_notMem_tsupport (by rw [he]; exact notMem_empty y)⟩
  obtain ⟨x0, hx0, hmax⟩ :=
    (hh.2.1 : IsCompact (tsupport h)).exists_isMaxOn hne continuous_euclideanNorm_fhc.continuousOn
  have hr1 : euclideanNorm x0 < 1 := hh.2.2 hx0
  refine ⟨1 - euclideanNorm x0, by linarith, fun y hy => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hyt => ?_
  have : euclideanNorm y ≤ euclideanNorm x0 := hmax hyt
  linarith

/-- **The chain toward `∂B₁`** for a test `h ∈ C_c^∞(B₁)` and `x ∈ B₁` with `1 - |x| ≤ 1/4`:
for some `N`, `|h(x)| ≤ ⨍_{Q_0} |h(y) - h(x)| + ∑_{k<N} ⨍_{Q_k} ⨍_{Q_{k+1}} |h(z) - h(y)|`. -/
theorem enorm_le_outerChain {h : Vec d → ℝ} (hh : IsSpatialTest (originBall d 1) h) {x : Vec d}
    (hx : euclideanNorm x < 1) (hδ : 1 - euclideanNorm x ≤ 1 / 4) :
    ∃ N : ℕ, ‖h x‖ₑ ≤ outerFirst h x + ∑ k ∈ Finset.range N, outerStep h k x := by
  obtain ⟨ε, hε, hzero⟩ := exists_eq_zero_near_sphere hh
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (5 / 4 * (1 - euclideanNorm x) / ε)
    (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N, enorm_le_chain (A := fun k => outerBall k x) (fun k => volume_outerBall_ne_zero hx)
    (fun k => volume_outerBall_ne_top k x)
    (hh.1.continuous.integrable_of_hasCompactSupport hh.2.1) x (fun y hy => hzero y ?_)⟩
  obtain ⟨-, h2, -, -⟩ := outerCenter_facts hx hδ N hy
  have hlt : 5 / 4 * outerRadius N x < ε := by
    rw [outerRadius, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    linarith
  linarith

end QSH
