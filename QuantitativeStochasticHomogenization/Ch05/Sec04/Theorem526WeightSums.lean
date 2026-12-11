import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Weight
import QuantitativeStochasticHomogenization.Ch05.Sec02.SpatialGaussianSum
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight

/-!
# The Jensen bound after (5.124) in the proof of Theorem 5.26

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, the display after (5.124):
"By Jensen's inequality, the sum on the right-hand side above is bounded by
`C Σ_{z ∈ r^κ ℤ^d} r^{2κ} / r^{(d+2)η} ∫ f(x/r)² exp(-|x - z|²/(C r^{2η})) dx
≤ C r^{2κ} / r^{(d+2)η} r^{d(η-κ)} ∫ f(x/r)² dx`."

In the units of `abs_weight526_sub_le` (the kernel `Φ(4t, ·)`, `t ≍ r^{2η}`, the cubes of side
`a = r^κ`), the summand of (5.124) is `(L t^{-1/2} ∫ |f(x/r)| Φ(4t, x - z) dx)²`, with `L` a
bound for `|y - z|` times the constant of (5.123). The two facts behind the display are:
- Jensen's inequality against the probability density `Φ(s, · - z)`
  (`integrable_and_abs_integral_heat_le`);
- the lattice sum `Σ_{k ∈ ℤ^d} Φ(s, x - a k) ≤ (e⁵ / a)^d` for `a² ≤ 4s`
  (`sum_euclideanHeatKernel_lattice_le`): this is the factor `r^{-dκ} = r^{d(η-κ)} r^{-dη}`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- One coordinate of the lattice sum: for `δ = a / (2√s) ≤ 1`,
`exp(-(c - a m)²/(4s)) ≤ exp(-max(δ |m - ⌊c/a⌋| - 1, 0)²)`. -/
private theorem exp_neg_sq_le_scaledShiftedGaussian {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (has : a ^ 2 ≤ 4 * s) (c : ℝ) (m : ℤ) :
    Real.exp (-((c - a * m) * (c - a * m)) / (4 * s)) ≤
      scaledShiftedGaussian 1 (a / (2 * Real.sqrt s)) (m - ⌊c / a⌋) := by
  unfold scaledShiftedGaussian
  apply Real.exp_le_exp.mpr
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  set δ := a / (2 * Real.sqrt s) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    nlinarith [sq_nonneg (a - 2 * Real.sqrt s)]
  set v := Int.fract (c / a) with hv
  have hv0 : 0 ≤ v := Int.fract_nonneg _
  have hv1 : v < 1 := Int.fract_lt_one _
  set m' : ℝ := ((m - ⌊c / a⌋ : ℤ) : ℝ) with hm'
  have hcm : c - a * m = a * (v - m') := by
    rw [hv, hm', ← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  have key : (c - a * m) * (c - a * m) / (4 * s) = (δ * (v - m')) ^ 2 := by
    rw [hcm, hδ, mul_pow, div_pow, mul_pow, hsq]
    field_simp
    ring
  have hmax : max (δ * |m'| - 1) 0 ≤ |δ * (v - m')| := by
    refine max_le ?_ (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg hδ0, abs_sub_comm]
    have h1 : |m'| - v ≤ |m' - v| := by
      have := abs_sub_abs_le_abs_sub m' v
      rwa [abs_of_nonneg hv0] at this
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ0, mul_le_mul_of_nonneg_left hv1.le hδ0]
  have h2 := pow_le_pow_left₀ (le_max_right _ _) hmax 2
  rw [sq_abs] at h2
  rw [neg_div, key]
  linarith

/-- The one-dimensional lattice sum: `Σ_{m ∈ S} exp(-(c - a m)²/(4s)) ≤ e⁵ · 2√s / a`
for `a² ≤ 4s`. -/
theorem sum_exp_neg_sq_lattice_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (has : a ^ 2 ≤ 4 * s)
    (c : ℝ) (S : Finset ℤ) :
    ∑ m ∈ S, Real.exp (-((c - a * m) * (c - a * m)) / (4 * s)) ≤
      Real.exp 5 * (2 * Real.sqrt s / a) := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set δ := a / (2 * Real.sqrt s) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    nlinarith [sq_nonneg (a - 2 * Real.sqrt s), Real.sq_sqrt hs.le]
  have hsum := summable_scaledShiftedGaussian (b := 1) one_pos hδ0
  have hsum' : Summable fun m : ℤ => scaledShiftedGaussian 1 δ (m - ⌊c / a⌋) :=
    (Equiv.subRight ⌊c / a⌋).summable_iff.2 hsum
  calc ∑ m ∈ S, Real.exp (-((c - a * m) * (c - a * m)) / (4 * s))
      ≤ ∑ m ∈ S, scaledShiftedGaussian 1 δ (m - ⌊c / a⌋) :=
        Finset.sum_le_sum fun m _ => exp_neg_sq_le_scaledShiftedGaussian ha hs has c m
    _ ≤ ∑' m, scaledShiftedGaussian 1 δ (m - ⌊c / a⌋) :=
        hsum'.sum_le_tsum S fun _ _ => (Real.exp_pos _).le
    _ = ∑' m, scaledShiftedGaussian 1 δ m :=
        (Equiv.subRight ⌊c / a⌋).tsum_eq (scaledShiftedGaussian 1 δ)
    _ ≤ (2 * Real.exp (3 * 1) / (2 * 1 * Real.exp (-(2 * 1)))) * δ⁻¹ :=
        tsum_scaledShiftedGaussian_le one_pos hδ0 hδ1
    _ = Real.exp 5 * (2 * Real.sqrt s / a) := by
        have e5 : Real.exp 5 = Real.exp 3 / Real.exp (-2) := by
          rw [← Real.exp_sub]; norm_num
        rw [e5, hδ]
        field_simp

/-- `(4πs)^{-d/2} (2√s)^d ≤ 1`. -/
private theorem heatPrefactor_mul_le_one {s : ℝ} (hs : 0 < s) :
    (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * (2 * Real.sqrt s) ^ d ≤ 1 := by
  have hA : 0 < 4 * Real.pi * s := by positivity
  have hq : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) = ((Real.sqrt (4 * Real.pi * s))⁻¹) ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hA.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hA.le]
    congr 1
    ring
  have hsq : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
    rw [show 4 * Real.pi * s = 2 ^ 2 * Real.pi * s by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hq, ← mul_pow, hsq]
  apply pow_le_one₀ (by positivity)
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- **The lattice sum of the heat kernel**: for `a² ≤ 4s` and every finite set of lattice
points, `Σ_{k ∈ S} Φ(s, x - a k) ≤ (e⁵ / a)^d`. This is the factor `r^{d(η-κ)} r^{-dη}` of the
display after (5.124), with `a = r^κ` and `s ≍ r^{2η}`. -/
theorem sum_euclideanHeatKernel_lattice_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (has : a ^ 2 ≤ 4 * s) (x : Vec d) (S : Finset (LatticeIndex d)) :
    ∑ k ∈ S, euclideanHeatKernel s (x - a • latticeShift k) ≤ (Real.exp 5 / a) ^ d := by
  classical
  set P := (4 * Real.pi * s) ^ (-(d : ℝ) / 2) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  set e : Fin d → ℤ → ℝ := fun i m => Real.exp (-((x i - a * m) * (x i - a * m)) / (4 * s))
  have hΦ : ∀ k : LatticeIndex d,
      euclideanHeatKernel s (x - a • latticeShift k) = P * ∏ i, e i (k i) := fun k => by
    rw [euclideanHeatKernel_eq_prod]
    simp [e, latticeShift, hP]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, S ⊆ latticeBox d N := by
    refine ⟨S.sup fun k => Finset.univ.sup fun i => (k i).natAbs, fun k hk => ?_⟩
    refine mem_latticeBox.2 fun i => ?_
    have hki : (k i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (k j).natAbs) :=
      Finset.le_sup (f := fun j : Fin d => (k j).natAbs) (Finset.mem_univ i)
    have hkn : Finset.univ.sup (fun j : Fin d => (k j).natAbs) ≤
        S.sup fun k => Finset.univ.sup fun i => (k i).natAbs :=
      Finset.le_sup (f := fun k => Finset.univ.sup fun j => (k j).natAbs) hk
    have hcast : ((k i).natAbs : ℤ) ≤
        ((S.sup fun k => Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℤ) := by
      exact_mod_cast hki.trans hkn
    simpa only [Int.natCast_natAbs] using hcast
  calc ∑ k ∈ S, euclideanHeatKernel s (x - a • latticeShift k)
      ≤ ∑ k ∈ latticeBox d N, euclideanHeatKernel s (x - a • latticeShift k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => euclideanHeatKernel_nonneg hs.le _
    _ = P * ∏ i, ∑ m ∈ Finset.Icc (-(N : ℤ)) N, e i m := by
        simp only [hΦ, ← Finset.mul_sum]
        congr 1
        unfold latticeBox
        exact Finset.sum_prod_piFinset _ e
    _ ≤ P * ∏ _i : Fin d, Real.exp 5 * (2 * Real.sqrt s / a) := by
        gcongr with i
        exact sum_exp_neg_sq_lattice_le ha hs has (x i) _
    _ = P * (2 * Real.sqrt s) ^ d * (Real.exp 5 / a) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← mul_pow]
        congr 2
        ring
    _ ≤ 1 * (Real.exp 5 / a) ^ d := by
        gcongr
        exact heatPrefactor_mul_le_one hs
    _ = (Real.exp 5 / a) ^ d := one_mul _

/-- **The Jensen bound after (5.124)**: for `a² ≤ 4s` and `h ∈ L²`, the squares
`(∫ |h(x)| Φ(s, x - a k) dx)²` are summable over `k ∈ ℤ^d` and
`Σ_k (∫ |h(x)| Φ(s, x - a k) dx)² ≤ (e⁵ / a)^d ∫ h²`.
Jensen against `Φ(s, · - a k)` for each `k`, then the lattice sum of the kernels. -/
theorem summable_and_tsum_sq_integral_heat_lattice_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (has : a ^ 2 ≤ 4 * s) {h : Vec d → ℝ} (hh : AEStronglyMeasurable h volume)
    (hh2 : Integrable fun x => h x ^ 2) :
    Summable (fun k : LatticeIndex d =>
      (∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k)) ^ 2) ∧
    ∑' k : LatticeIndex d, (∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k)) ^ 2 ≤
      (Real.exp 5 / a) ^ d * ∫ x, h x ^ 2 := by
  have hint : ∀ z : Vec d, Integrable fun x => euclideanHeatKernel s (x - z) * h x ^ 2 :=
    fun z => hh2.bdd_mul (integrable_euclideanHeatKernel_sub_right hs z).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
        exact euclideanHeatKernel_le_prefactor hs _)
  have hJ : ∀ z : Vec d, (∫ x, |h x| * euclideanHeatKernel s (x - z)) ^ 2 ≤
      ∫ x, euclideanHeatKernel s (x - z) * h x ^ 2 := fun z => by
    have hj := (integrable_and_abs_integral_heat_le hs z hh (hint z)).2
    have h0 : 0 ≤ ∫ x, |h x| * euclideanHeatKernel s (x - z) :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg hs.le _)
    simp_rw [mul_comm (|h _|)] at h0 ⊢
    calc (∫ x, euclideanHeatKernel s (x - z) * |h x|) ^ 2
        ≤ Real.sqrt (∫ x, euclideanHeatKernel s (x - z) * h x ^ 2) ^ 2 :=
          pow_le_pow_left₀ h0 hj 2
      _ = _ := Real.sq_sqrt (integral_nonneg fun x =>
          mul_nonneg (euclideanHeatKernel_nonneg hs.le _) (sq_nonneg _))
  have hfin : ∀ S : Finset (LatticeIndex d),
      ∑ k ∈ S, (∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k)) ^ 2 ≤
        (Real.exp 5 / a) ^ d * ∫ x, h x ^ 2 := fun S => by
    calc ∑ k ∈ S, (∫ x, |h x| * euclideanHeatKernel s (x - a • latticeShift k)) ^ 2
        ≤ ∑ k ∈ S, ∫ x, euclideanHeatKernel s (x - a • latticeShift k) * h x ^ 2 :=
          Finset.sum_le_sum fun k _ => hJ _
      _ = ∫ x, (∑ k ∈ S, euclideanHeatKernel s (x - a • latticeShift k)) * h x ^ 2 := by
          rw [← integral_finsetSum _ fun k _ => hint _]
          simp_rw [Finset.sum_mul]
      _ ≤ ∫ x, (Real.exp 5 / a) ^ d * h x ^ 2 := by
          have hI : Integrable fun x =>
              (∑ k ∈ S, euclideanHeatKernel s (x - a • latticeShift k)) * h x ^ 2 := by
            simp_rw [Finset.sum_mul]
            exact integrable_finsetSum _ fun k _ => hint _
          refine integral_mono hI (hh2.const_mul _) fun x => ?_
          exact mul_le_mul_of_nonneg_right (sum_euclideanHeatKernel_lattice_le ha hs has x S)
            (sq_nonneg _)
      _ = (Real.exp 5 / a) ^ d * ∫ x, h x ^ 2 := integral_const_mul _ _
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin⟩

/-- **The display after (5.124)**, in the units of (5.123) (`abs_weight526_sub_le`): the
summands `(L t^{-1/2} ∫ |f(x/r)| Φ(4t, x - a k) dx)²`, `k ∈ ℤ^d`, are summable and
`Σ_k (L t^{-1/2} ∫ |f(x/r)| Φ(4t, x - a k) dx)² ≤ L² t⁻¹ (e⁵ / a)^d r^d ∫ f²`
for `a² ≤ 16 t`. With `a = r^κ`, `L ≍ r^κ` and `t ≍ r^{2η}` this is the book's
`C r^{2κ} r^{-(d+2)η} r^{d(η-κ)} ∫ f(x/r)² dx`. -/
theorem summable_and_tsum_sq_weight526_factor_le {f : Vec d → ℝ} (hf : Measurable f)
    (hf2 : Integrable fun x => f x ^ 2) {r t a : ℝ} (L : ℝ) (hr : 0 < r) (ht : 0 < t)
    (ha : 0 < a) (hat : a ^ 2 ≤ 16 * t) :
    Summable (fun k : LatticeIndex d => (L / Real.sqrt t *
      ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - a • latticeShift k)) ^ 2) ∧
    ∑' k : LatticeIndex d, (L / Real.sqrt t *
      ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - a • latticeShift k)) ^ 2 ≤
      L ^ 2 / t * (Real.exp 5 / a) ^ d * (r ^ d * ∫ x, f x ^ 2) := by
  have h4 : a ^ 2 ≤ 4 * (4 * t) := by linarith
  have hh : AEStronglyMeasurable (fun x : Vec d => f (r⁻¹ • x)) volume :=
    (hf.comp (measurable_const_smul _)).aestronglyMeasurable
  have hh2 : Integrable fun x : Vec d => f (r⁻¹ • x) ^ 2 :=
    hf2.comp_smul (inv_ne_zero hr.ne')
  obtain ⟨hS, hT⟩ := summable_and_tsum_sq_integral_heat_lattice_le ha
    (by positivity : (0 : ℝ) < 4 * t) h4 hh hh2
  have hsc : ∫ x : Vec d, f (r⁻¹ • x) ^ 2 = r ^ d * ∫ x, f x ^ 2 := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => f x ^ 2) hr.le,
      Module.finrank_fin_fun, smul_eq_mul]
  have hc : (L / Real.sqrt t) ^ 2 = L ^ 2 / t := by rw [div_pow, Real.sq_sqrt ht.le]
  simp_rw [mul_pow, hc]
  refine ⟨hS.mul_left _, ?_⟩
  rw [tsum_mul_left, ← hsc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hT (by positivity)

end QSH
