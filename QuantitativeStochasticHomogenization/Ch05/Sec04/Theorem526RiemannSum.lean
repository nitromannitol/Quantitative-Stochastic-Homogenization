import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526WeightSums
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution

/-!
# The Riemann sum of step 11 in the proof of Theorem 5.26

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26 (AKM 14738-14744): "Using (5.123) again, we find that
`|r^{-(1-κ)d} Σ_{z ∈ r^κ ℤ^d} g²(z, r) - r^{-d} ∫_{ℝ^d} g²(·, r)| ≤ C r^{-2(η-κ)}`."

With the mesh `a = r^κ` (so `r^{-(1-κ)d} = r^{-d} a^d`), the cells `□_{r^κ}(z)` are the cells
`latticeCell a k` of `a ℤ^d`, centred at `z = a k`. In the units of (5.123) (`t ≍ r^{2η}`),
`abs_riemannSum_weight526_sub_le` gives
`|a^d Σ_k g(a k)² - ∫ g²| ≤ C (a / √t) r^d ∫ f²`,
that is `C r^{-(η-κ)} ‖f‖²_{L²}` after the normalization `r^{-d}`. This is what (5.123) gives; the
printed exponent `2(η-κ)` is not needed, since only the limit is used (plan qa-147, step 11).

On each cell, by (5.123), `|g(z)² - g(y)²| ≤ |g(z) - g(y)| (2 |g(z)| + |g(y) - g(z)|)
≤ C (a/√t) G(z)²`, with `G(z) = ∫ |f(x/r)| Φ(4t, x - z) dx` and `|g(z)| ≤ 2^d G(z)`. The sum of
`a^d G(z)²` over the cells is the Jensen bound after (5.124)
(`summable_and_tsum_sq_integral_heat_lattice_le`).
-/

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The cells of `a ℤ^d` -/

theorem pairwise_disjoint_latticeCell_526 {L : ℝ} (hL : 0 < L) :
    Pairwise (Disjoint on fun k : LatticeIndex d => latticeCell L k) := by
  intro n m hnm
  refine Set.disjoint_left.mpr fun x hn hm => hnm ?_
  rw [mem_latticeCell_iff hL] at hn hm
  rw [← hn, ← hm]

theorem iUnion_latticeCell_526 {L : ℝ} (hL : 0 < L) :
    ⋃ k : LatticeIndex d, latticeCell L k = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨cellIndex L x, (mem_latticeCell_iff hL).mpr rfl⟩

theorem volume_latticeCell {L : ℝ} (hL : 0 < L) (k : LatticeIndex d) :
    volume (latticeCell L k) = ENNReal.ofReal (L ^ d) := by
  have e : latticeCell L k = Set.pi univ fun i => Ico (L * k i - L / 2) (L * k i + L / 2) := by
    ext x
    simp [latticeCell, Set.mem_pi]
  rw [e, Real.volume_pi_Ico]
  simp only [show ∀ i : Fin d, L * k i + L / 2 - (L * k i - L / 2) = L from fun i => by ring]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hL.le]

theorem measureReal_latticeCell {L : ℝ} (hL : 0 < L) (k : LatticeIndex d) :
    volume.real (latticeCell L k) = L ^ d := by
  rw [measureReal_def, volume_latticeCell hL, ENNReal.toReal_ofReal (by positivity)]

/-- A point of the cell centred at `L k` is at squared distance at most `d (L/2)²` from it. -/
theorem euclideanSq_sub_le_of_mem_latticeCell {L : ℝ} {k : LatticeIndex d} {y : Vec d}
    (hy : y ∈ latticeCell L k) : euclideanSq (y - L • latticeShift k) ≤ d * (L / 2) ^ 2 := by
  unfold euclideanSq dot
  calc ∑ i, (y - L • latticeShift k) i * (y - L • latticeShift k) i
      ≤ ∑ _i : Fin d, (L / 2) ^ 2 := Finset.sum_le_sum fun i _ => by
        obtain ⟨h1, h2⟩ := hy i
        simp only [Pi.sub_apply, Pi.smul_apply, latticeShift, smul_eq_mul]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]
    _ = d * (L / 2) ^ 2 := by simp

/-! ## The weight on one cell -/

private theorem euclideanSq_sub_comm' (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- `Φ(t, w) ≤ 2^d Φ(4t, w)`. -/
theorem euclideanHeatKernel_le_two_pow_mul {t : ℝ} (ht : 0 < t) (w : Vec d) :
    euclideanHeatKernel t w ≤ 2 ^ d * euclideanHeatKernel (4 * t) w := by
  rw [← gaussian_sixteen_eq ht, euclideanHeatKernel]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by positivity) _)
  have h0 := euclideanSq_nonneg w
  rw [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left h0 (by positivity) (by linarith))

private theorem integrable_abs_mul_heat {f : Vec d → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (r : ℝ) {s : ℝ} (hs : 0 < s) (y : Vec d) :
    Integrable (fun x => |f (r⁻¹ • x)| * euclideanHeatKernel s (x - y)) := by
  have hm : Measurable fun x : Vec d => f (r⁻¹ • x) := hf.comp (measurable_const_smul _)
  have hI := integrable_euclideanHeatKernel_sub_right hs y
  refine hI.mono' (hm.aestronglyMeasurable.norm.mul hI.1) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
  exact mul_le_of_le_one_left (euclideanHeatKernel_nonneg hs.le _) (hf1 _)

/-- `|g(y)| ≤ 2^d ∫ |f(x/r)| Φ(4t, x - y) dx`. -/
theorem abs_weight526_le {f : Vec d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (r : ℝ)
    {t : ℝ} (ht : 0 < t) (y : Vec d) :
    |weight526 f r t y| ≤ 2 ^ d * ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - y) := by
  rw [weight526, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg _)
    ((integrable_abs_mul_heat hf hf1 r (by positivity) y).const_mul _) (ae_of_all _ fun x => ?_))
  simp only
  rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
  calc |f (r⁻¹ • x)| * euclideanHeatKernel t (x - y)
      ≤ |f (r⁻¹ • x)| * (2 ^ d * euclideanHeatKernel (4 * t) (x - y)) :=
        mul_le_mul_of_nonneg_left (euclideanHeatKernel_le_two_pow_mul ht _) (abs_nonneg _)
    _ = _ := by ring

/-- The constant `3 e^{1/4} 2^d √d` of (5.123) on a cell of `a ℤ^d`. -/
def riemann526Const (d : ℕ) : ℝ := 3 * Real.exp (1 / 4) * 2 ^ d * Real.sqrt d

theorem riemann526Const_nonneg (d : ℕ) : 0 ≤ riemann526Const d := by
  unfold riemann526Const
  positivity

/-- **(5.123) on one cell**: for `y` in the cell of `a ℤ^d` centred at `z = a k`, with
`G = ∫ |f(x/r)| Φ(4t, x - z) dx`, `L = 3 e^{1/4} 2^d √d` and `a² ≤ t`, `d a² ≤ t`:
`|g(y)| ≤ (2^d + L) G` and `|g(z)² - g(y)²| ≤ L (2·2^d + L) (a/√t) G²`. -/
theorem weight526_cell_bounds {f : Vec d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (r : ℝ) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hat : a ^ 2 ≤ t) (hdat : d * a ^ 2 ≤ t)
    {k : LatticeIndex d} {y : Vec d} (hy : y ∈ latticeCell a k) :
    |weight526 f r t y| ≤ (2 ^ d + riemann526Const d) *
        ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - a • latticeShift k) ∧
      |weight526 f r t (a • latticeShift k) ^ 2 - weight526 f r t y ^ 2| ≤
        riemann526Const d * (2 * 2 ^ d + riemann526Const d) * (a / Real.sqrt t) *
          (∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - a • latticeShift k)) ^ 2 := by
  set z := a • latticeShift k with hz
  set G := ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - z) with hG
  set L := riemann526Const d with hL
  have hL0 : 0 ≤ L := riemann526Const_nonneg d
  have hG0 : 0 ≤ G := integral_nonneg fun x =>
    mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg (by positivity) _)
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hcell := euclideanSq_sub_le_of_mem_latticeCell hy
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcell' : euclideanSq (z - y) ≤ d * a ^ 2 := by
    rw [euclideanSq_sub_comm']
    nlinarith [sq_nonneg a]
  have hzy : euclideanSq (z - y) ≤ t := hcell'.trans hdat
  have hnorm : euclideanNorm (z - y) ≤ Real.sqrt d * a := by
    rw [euclideanNorm, show Real.sqrt d * a = Real.sqrt (d * a ^ 2) by
      rw [Real.sqrt_mul hd0, Real.sqrt_sq ha.le]]
    exact Real.sqrt_le_sqrt hcell'
  have hu1 : a / Real.sqrt t ≤ 1 := by
    rw [div_le_one hst]
    simpa [abs_of_pos ha] using Real.abs_le_sqrt hat
  have hu0 : 0 ≤ a / Real.sqrt t := by positivity
  have hD : |weight526 f r t y - weight526 f r t z| ≤ L * (a / Real.sqrt t) * G := by
    refine (abs_weight526_sub_le hf hf1 r ht z y hzy).trans ?_
    rw [← hG, hL, riemann526Const]
    have : euclideanNorm (z - y) / Real.sqrt t ≤ Real.sqrt d * a / Real.sqrt t :=
      div_le_div_of_nonneg_right hnorm hst.le
    calc 3 * Real.exp (1 / 4) * 2 ^ d * (euclideanNorm (z - y) / Real.sqrt t) * G
        ≤ 3 * Real.exp (1 / 4) * 2 ^ d * (Real.sqrt d * a / Real.sqrt t) * G := by gcongr
      _ = _ := by ring
  have hA : |weight526 f r t z| ≤ 2 ^ d * G := abs_weight526_le hf hf1 r ht z
  have hD' : |weight526 f r t y - weight526 f r t z| ≤ L * G := by
    refine hD.trans ?_
    calc L * (a / Real.sqrt t) * G ≤ L * 1 * G := by gcongr
      _ = L * G := by ring
  refine ⟨?_, ?_⟩
  · calc |weight526 f r t y|
        = |weight526 f r t z + (weight526 f r t y - weight526 f r t z)| := by ring_nf
      _ ≤ |weight526 f r t z| + |weight526 f r t y - weight526 f r t z| := abs_add_le _ _
      _ ≤ 2 ^ d * G + L * G := add_le_add hA hD'
      _ = (2 ^ d + L) * G := by ring
  · have hsum : |weight526 f r t z + weight526 f r t y| ≤ (2 * 2 ^ d + L) * G := by
      calc |weight526 f r t z + weight526 f r t y|
          = |2 * weight526 f r t z + (weight526 f r t y - weight526 f r t z)| := by ring_nf
        _ ≤ |2 * weight526 f r t z| + |weight526 f r t y - weight526 f r t z| := abs_add_le _ _
        _ ≤ 2 * (2 ^ d * G) + L * G := by
            rw [abs_mul, abs_two]
            exact add_le_add (mul_le_mul_of_nonneg_left hA zero_le_two) hD'
        _ = (2 * 2 ^ d + L) * G := by ring
    rw [sq_sub_sq, abs_mul, abs_sub_comm (weight526 f r t z)]
    calc |weight526 f r t z + weight526 f r t y| * |weight526 f r t y - weight526 f r t z|
        ≤ ((2 * 2 ^ d + L) * G) * (L * (a / Real.sqrt t) * G) :=
          mul_le_mul hsum hD (abs_nonneg _) (by positivity)
      _ = L * (2 * 2 ^ d + L) * (a / Real.sqrt t) * G ^ 2 := by ring

/-! ## The Riemann sum -/

/-- `g(·, r)` is measurable. -/
theorem stronglyMeasurable_weight526 {f : Vec d → ℝ} (hf : Measurable f) (r t : ℝ) :
    StronglyMeasurable (weight526 f r t) := by
  have hF : StronglyMeasurable (Function.uncurry fun x y : Vec d =>
      f (r⁻¹ • x) * euclideanHeatKernel t (x - y)) :=
    ((hf.comp ((measurable_const_smul r⁻¹).comp measurable_fst)).mul
      ((continuous_euclideanHeatKernel t).measurable.comp
        (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact hF.integral_prod_left

/-- **The Riemann sum of step 11** (AKM 14738-14744): for `|f| ≤ 1`, `f ∈ L²`, the mesh `a` with
`a² ≤ t` and `d a² ≤ t`: `Σ_k g(a k)²` converges, `g² ∈ L¹`, and
`|a^d Σ_k g(a k)² - ∫ g²| ≤ L (2·2^d + L) e^{5d} (a / √t) r^d ∫ f²`,
with `L = 3 e^{1/4} 2^d √d`. With `a = r^κ` and `t ≍ r^{2η}`, after the normalization `r^{-d}`
this is `|r^{-(1-κ)d} Σ_z g²(z, r) - r^{-d} ∫ g²(·, r)| ≤ C r^{-(η-κ)} ‖f‖²_{L²}`. -/
theorem abs_riemannSum_weight526_sub_le {f : Vec d → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (hf2 : Integrable fun x => f x ^ 2) {r t a : ℝ} (hr : 0 < r)
    (ht : 0 < t) (ha : 0 < a) (hat : a ^ 2 ≤ t) (hdat : d * a ^ 2 ≤ t) :
    Summable (fun k : LatticeIndex d => weight526 f r t (a • latticeShift k) ^ 2) ∧
    Integrable (fun y => weight526 f r t y ^ 2) ∧
    |a ^ d * ∑' k : LatticeIndex d, weight526 f r t (a • latticeShift k) ^ 2 -
        ∫ y, weight526 f r t y ^ 2| ≤
      riemann526Const d * (2 * 2 ^ d + riemann526Const d) * Real.exp 5 ^ d *
        (a / Real.sqrt t) * (r ^ d * ∫ x, f x ^ 2) := by
  set g := weight526 f r t with hg
  set L := riemann526Const d with hL
  have hL0 : 0 ≤ L := riemann526Const_nonneg d
  set G : LatticeIndex d → ℝ := fun k =>
    ∫ x, |f (r⁻¹ • x)| * euclideanHeatKernel (4 * t) (x - a • latticeShift k) with hGdef
  have hG0 : ∀ k, 0 ≤ G k := fun k => integral_nonneg fun x =>
    mul_nonneg (abs_nonneg _) (euclideanHeatKernel_nonneg (by positivity) _)
  have hh : AEStronglyMeasurable (fun x : Vec d => f (r⁻¹ • x)) volume :=
    (hf.comp (measurable_const_smul _)).aestronglyMeasurable
  have hh2 : Integrable fun x : Vec d => f (r⁻¹ • x) ^ 2 := hf2.comp_smul (inv_ne_zero hr.ne')
  obtain ⟨hGs, hGt⟩ := summable_and_tsum_sq_integral_heat_lattice_le ha
    (by positivity : (0 : ℝ) < 4 * t) (by nlinarith : a ^ 2 ≤ 4 * (4 * t)) hh hh2
  have hsc : ∫ x : Vec d, f (r⁻¹ • x) ^ 2 = r ^ d * ∫ x, f x ^ 2 := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => f x ^ 2) hr.le,
      Module.finrank_fin_fun, smul_eq_mul]
  rw [hsc] at hGt
  have hcell := fun {k : LatticeIndex d} {y : Vec d} (hy : y ∈ latticeCell a k) =>
    weight526_cell_bounds hf hf1 r ht ha hat hdat hy
  -- the lattice values
  have hgz : ∀ k, g (a • latticeShift k) ^ 2 ≤ (2 ^ d) ^ 2 * G k ^ 2 := fun k => by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_weight526_le hf hf1 r ht _) 2
  have hS : Summable fun k => g (a • latticeShift k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hgz (hGs.mul_left _)
  -- `g²` is integrable
  have hgm := stronglyMeasurable_weight526 hf r t
  have hgi : Integrable fun y => g y ^ 2 := by
    refine ⟨(hgm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    have hN : Summable fun k => a ^ d * ((2 ^ d + L) ^ 2 * G k ^ 2) :=
      (hGs.mul_left _).mul_left _
    have hle : ∫⁻ y, ‖g y ^ 2‖ₑ ≤
        ENNReal.ofReal (∑' k, a ^ d * ((2 ^ d + L) ^ 2 * G k ^ 2)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hG0 k; positivity) hN,
        ← setLIntegral_univ, ← iUnion_latticeCell_526 ha,
        lintegral_iUnion (fun k => measurableSet_latticeCell a k)
          (pairwise_disjoint_latticeCell_526 ha)]
      refine ENNReal.tsum_le_tsum fun k => ?_
      calc ∫⁻ y in latticeCell a k, ‖g y ^ 2‖ₑ
          ≤ ∫⁻ _ in latticeCell a k, ENNReal.ofReal ((2 ^ d + L) ^ 2 * G k ^ 2) := by
            refine setLIntegral_mono' (measurableSet_latticeCell a k) fun y hy => ?_
            rw [Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_pow, ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcell hy).1 2
        _ = ENNReal.ofReal (a ^ d * ((2 ^ d + L) ^ 2 * G k ^ 2)) := by
            rw [setLIntegral_const, volume_latticeCell ha, ← ENNReal.ofReal_mul (by positivity),
              mul_comm]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hS, hgi, ?_⟩
  -- the cell decomposition of both terms
  have h1 : HasSum (fun k => ∫ y in latticeCell a k, g y ^ 2) (∫ y, g y ^ 2) := by
    have h := hasSum_integral_iUnion (fun k => measurableSet_latticeCell a k)
      (pairwise_disjoint_latticeCell_526 ha) (f := fun y => g y ^ 2) (μ := volume)
      (by rw [iUnion_latticeCell_526 ha]; exact hgi.integrableOn)
    rwa [iUnion_latticeCell_526 ha, Measure.restrict_univ] at h
  have h2 : HasSum (fun k => ∫ _ in latticeCell a k, g (a • latticeShift k) ^ 2)
      (a ^ d * ∑' k, g (a • latticeShift k) ^ 2) := by
    simp only [setIntegral_const, measureReal_latticeCell ha, smul_eq_mul]
    exact hS.hasSum.mul_left _
  have hc : HasSum (fun k => ∫ y in latticeCell a k, (g (a • latticeShift k) ^ 2 - g y ^ 2))
      (a ^ d * ∑' k, g (a • latticeShift k) ^ 2 - ∫ y, g y ^ 2) := by
    refine (h2.sub h1).congr_fun fun k => ?_
    have hci :
        IntegrableOn (fun _ : Vec d => g (a • latticeShift k) ^ 2) (latticeCell a k) volume :=
      integrableOn_const (by rw [volume_latticeCell ha]; exact ENNReal.ofReal_ne_top) enorm_ne_top
    rw [integral_sub hci hgi.integrableOn]
  -- the bound on each cell
  set M := L * (2 * 2 ^ d + L) * (a / Real.sqrt t) with hM
  have hM0 : 0 ≤ M := by positivity
  have hb : HasSum (fun k => M * G k ^ 2 * a ^ d) (M * (∑' k, G k ^ 2) * a ^ d) :=
    (hGs.hasSum.mul_left M).mul_right _
  have hck : ∀ k, |∫ y in latticeCell a k, (g (a • latticeShift k) ^ 2 - g y ^ 2)| ≤
      M * G k ^ 2 * a ^ d := fun k => by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := latticeCell a k)
      (C := M * G k ^ 2) (f := fun y => g (a • latticeShift k) ^ 2 - g y ^ 2)
      (by rw [volume_latticeCell ha]; exact ENNReal.ofReal_lt_top)
      fun y hy => by rw [Real.norm_eq_abs]; exact (hcell hy).2
    rwa [Real.norm_eq_abs, measureReal_latticeCell ha] at this
  have hup := hasSum_le (fun k => (abs_le.1 (hck k)).2) hc hb
  have hlo := hasSum_le (fun k => (abs_le.1 (hck k)).1) hb.neg hc
  have htot : |a ^ d * ∑' k, g (a • latticeShift k) ^ 2 - ∫ y, g y ^ 2| ≤
      M * (∑' k, G k ^ 2) * a ^ d := abs_le.2 ⟨hlo, hup⟩
  refine htot.trans ?_
  have hea : (Real.exp 5 / a) ^ d * a ^ d = Real.exp 5 ^ d := by
    rw [← mul_pow, div_mul_cancel₀ _ ha.ne']
  calc M * (∑' k, G k ^ 2) * a ^ d
      ≤ M * ((Real.exp 5 / a) ^ d * (r ^ d * ∫ x, f x ^ 2)) * a ^ d := by gcongr
    _ = M * ((Real.exp 5 / a) ^ d * a ^ d) * (r ^ d * ∫ x, f x ^ 2) := by ring
    _ = L * (2 * 2 ^ d + L) * Real.exp 5 ^ d * (a / Real.sqrt t) * (r ^ d * ∫ x, f x ^ 2) := by
        rw [hea, hM]
        ring

end QSH
