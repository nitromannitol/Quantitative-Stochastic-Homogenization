import QuantitativeStochasticHomogenization.AppB.FracCapacity

/-!
# Remark B.12, α-uniform `L^{p*}` part: the fractional Sobolev inequality on `ℝ^d`

No printed proof: p. 469 (Remark B.12) cites [96, Sect. 10.2.3]. The route is
reconstructed and not compared with [96], Theorem 6;
`J(w) = gagliardoIntegral α p univ w`, `θ = αp/d`, `p* = dp/(d − αp)`.

* Theorem 6: for measurable `u` with `|{u ≠ 0}| < ∞`,
  `‖u‖^p_{L^{p*}} ≤ C_MS α(1−α)(d − αp)^{−(p−1)} J(u)`, `C_MS = 4^p C_cap`: `v = |u|`, the
  truncations `v_k = min((v − 2^k)^+, 2^k)` over `k ∈ ℤ` (Lemma 4), Lemma 5 for `v_k / 2^k`, the
  layer sum over `{2^{k+1} ≤ v < 2^{k+2}}` and `Σ b_k^q ≤ (Σ b_k)^q` (`q = p*/p ≥ 1`).

No finiteness of `‖u‖_{p*}` or of `J(u)` and no boundedness of `u` is used.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `C_MS = 4^p C_cap` (Theorem 6). -/
def sobolevUniformConst (d : ℕ) (p : ℝ) : ℝ := 4 ^ p * capacityConst d p

/-- Step 1 of Theorem 6: `J_U(|u|) ≤ J_U(u)`. -/
theorem gagliardoIntegral_abs_le (α p : ℝ) (hp : 0 ≤ p) (U : Set (Vec d)) (u : Vec d → ℝ) :
    gagliardoIntegral α p U (fun x => |u x|) ≤ gagliardoIntegral α p U u := by
  unfold gagliardoIntegral
  refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
    (abs_abs_sub_abs_le_abs_sub _ _) hp) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- Step 3 of Theorem 6: Lemma 5 for the truncation `min((v − c)^+, c) / c`, `c > 0`:
`c^p |{v ≥ 2c}|^{1−θ} ≤ C_cap α(1−α)(d − αp)^{−(p−1)} J(min((v − c)^+, c))`. -/
theorem rpow_mul_volume_le_slice (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hp : 1 ≤ p) (hαp : α * p < d) (v : Vec d → ℝ) (hv : Measurable v)
    (hG : volume {x | 0 < v x} ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c ^ p * volume {x | 2 * c ≤ v x} ^ (1 - α * p / d) ≤
      ENNReal.ofReal (capacityConst d p * α * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1))) *
        gagliardoIntegral α p univ (fun x => sliceFun c (2 * c) (v x)) := by
  have hsl : Continuous (sliceFun c (2 * c)) := by unfold sliceFun; fun_prop
  have hq : 0 ≤ 1 - α * p / d := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [(div_lt_one hd0).2 hαp]
  have hcap := isocapacitary hd α p hα hα1 hp hαp (fun x => c⁻¹ * sliceFun c (2 * c) (v x))
    ((hsl.measurable.comp hv).const_mul _)
    (fun x => mul_nonneg (inv_nonneg.2 hc.le) (le_min (le_max_right _ _) (by linarith)))
    (fun x => by rw [inv_mul_le_one₀ hc]; exact (min_le_right _ _).trans_eq (by ring))
    (ne_top_of_le_ne_top hG (measure_mono fun x (hx : 0 < c⁻¹ * sliceFun c (2 * c) (v x)) => by
      by_contra h
      have h0 : sliceFun c (2 * c) (v x) = 0 := by
        unfold sliceFun; rw [max_eq_right (by simp only [mem_ofPred_eq] at h; linarith)]
        exact min_eq_left (by linarith)
      rw [h0, mul_zero] at hx; exact lt_irrefl _ hx))
  rw [gagliardoIntegral_const_mul, abs_of_pos (inv_pos.2 hc)] at hcap
  have hsub : {x | 2 * c ≤ v x} ⊆ {x | c⁻¹ * sliceFun c (2 * c) (v x) = 1} := fun x hx => by
    simp only [mem_ofPred_eq] at hx ⊢
    unfold sliceFun
    rw [max_eq_left (by linarith), min_eq_right (by linarith), show 2 * c - c = c by ring,
      inv_mul_cancel₀ hc.ne']
  calc ENNReal.ofReal c ^ p * volume {x | 2 * c ≤ v x} ^ (1 - α * p / d)
      ≤ ENNReal.ofReal c ^ p * volume {x | c⁻¹ * sliceFun c (2 * c) (v x) = 1} ^
          (1 - α * p / d) := by gcongr
    _ ≤ ENNReal.ofReal c ^ p * (ENNReal.ofReal (capacityConst d p * α * (1 - α) *
          ((d : ℝ) - α * p) ^ (-(p - 1))) * (ENNReal.ofReal (c⁻¹ ^ p) *
            gagliardoIntegral α p univ (fun x => sliceFun c (2 * c) (v x)))) := by gcongr
    _ = _ := by
      have h1 : ENNReal.ofReal (c ^ p) * ENNReal.ofReal (c⁻¹ ^ p) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hc.le (by positivity),
          mul_inv_cancel₀ hc.ne', Real.one_rpow, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_rpow_of_nonneg hc.le (by linarith), mul_left_comm,
        ← mul_assoc (ENNReal.ofReal (c ^ p)), h1, one_mul]

/-- **Theorem 6 (α-uniform fractional Sobolev inequality on `ℝ^d`)**: for measurable `u` with
`|{u ≠ 0}| < ∞`, `‖u‖^p_{L^{p*}} ≤ C_MS α(1−α)(d − αp)^{−(p−1)} J(u)`, `p* = dp/(d − αp)`. -/
theorem fractionalSobolev_uniform (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hp : 1 ≤ p) (hαp : α * p < d) (u : Vec d → ℝ) (hu : Measurable u)
    (hG : volume {x | u x ≠ 0} ≠ ⊤) :
    eLpNorm u (ENNReal.ofReal (d * p / (d - α * p))) volume ^ p ≤
      ENNReal.ofReal (sobolevUniformConst d p * α * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1))) *
        gagliardoIntegral α p univ u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdαp : 0 < (d : ℝ) - α * p := by linarith
  have hp0 : 0 < p := by linarith
  set r := d * p / (d - α * p) with hr
  have hr0 : 0 < r := by positivity
  have hrp : 1 ≤ r / p := by
    rw [hr, le_div_iff₀ hp0, one_mul, le_div_iff₀ hdαp]
    nlinarith [mul_pos (mul_pos hα hp0) hp0]
  have hqr : (1 - α * p / d) * (r / p) = 1 := by
    rw [hr, one_sub_div hd0.ne', div_div, div_mul_div_comm,
      div_eq_one_iff_eq (mul_pos hd0 (mul_pos hdαp hp0)).ne']
    ring
  have hpr : p * (r / p) = r := by field_simp
  set K := ENNReal.ofReal (capacityConst d p * α * (1 - α) * ((d : ℝ) - α * p) ^ (-(p - 1))) with hK
  set v : Vec d → ℝ := fun x => |u x| with hvdef
  have hv : Measurable v := continuous_abs.measurable.comp hu
  have hvG : volume {x | 0 < v x} ≠ ⊤ := by simpa only [hvdef, abs_pos] using hG
  set c : ℤ → ℝ := fun k => (2 : ℝ) ^ k with hcdef
  have hc0 : ∀ k, 0 < c k := fun k => zpow_pos two_pos k
  have hc1 : ∀ k, c (k + 1) = 2 * c k := fun k => by
    simp only [hcdef, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  have hmono : Monotone c := fun k l h => zpow_le_zpow_right₀ one_le_two h
  set a : ℤ → ℝ≥0∞ := fun k => volume {x | c (k + 1) ≤ v x} with hadef
  set b : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (c k) ^ p * a k ^ (1 - α * p / d) with hbdef
  -- steps 2-3 and 6: `Σ_k b_k ≤ K Σ_k J(v_k) ≤ K J(v) ≤ K J(u)`
  have hdisj : Pairwise (Function.onFun Disjoint fun k => Ioc (c k) (c (k + 1))) :=
    fun i j hij => Set.disjoint_left.2 fun x hx hy => (lt_or_gt_of_ne hij).elim
      (fun h => (not_le.2 hy.1) (hx.2.trans (hmono (Int.lt_iff_add_one_le.1 h))))
      fun h => (not_le.2 hx.1) (hy.2.trans (hmono (Int.lt_iff_add_one_le.1 h)))
  have hJ : ∑' k, b k ≤ K * gagliardoIntegral α p univ u := by
    calc ∑' k, b k ≤ ∑' k, K * gagliardoIntegral α p univ (fun x => sliceFun (c k) (c (k + 1))
          (v x)) := ENNReal.tsum_le_tsum fun k => by
            simp only [hbdef, hadef, hc1]
            exact rpow_mul_volume_le_slice hd hα hα1 hp hαp v hv hvG (hc0 k)
      _ = K * ∑' k, gagliardoIntegral α p univ (fun x => sliceFun (c k) (c (k + 1)) (v x)) :=
          ENNReal.tsum_mul_left
      _ ≤ K * gagliardoIntegral α p univ u := by
          gcongr
          exact (tsum_gagliardoIntegral_sliceFun_le α p hp univ v c (fun k => c (k + 1))
            hdisj).trans (gagliardoIntegral_abs_le α p hp0.le univ u)
  -- step 4: the layer sum
  have hpt : ∀ x, ‖u x‖ₑ ^ r ≤
      ∑' k, {x | c (k + 1) ≤ v x}.indicator (fun _ => ENNReal.ofReal (4 * c k) ^ r) x := by
    intro x
    rcases (abs_nonneg (u x)).eq_or_lt with h | h
    · rw [Real.enorm_eq_ofReal_abs, ← h, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr0]
      exact zero_le
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow h one_lt_two
    refine le_trans ?_ (ENNReal.le_tsum (n - 1))
    have h4 : (2 : ℝ) ^ (n + 1) = 4 * c (n - 1) := by
      rw [hcdef, show n + 1 = n - 1 + 2 by ring, zpow_add₀ two_ne_zero]; norm_num [mul_comm]
    rw [indicator_of_mem (show x ∈ {x | c (n - 1 + 1) ≤ v x} by
      rw [mem_ofPred_eq, sub_add_cancel]; exact hn1),
      Real.enorm_eq_ofReal_abs, ← h4]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hn2.le) hr0.le
  have hterm : ∀ k, ENNReal.ofReal (4 * c k) ^ r * a k = ENNReal.ofReal 4 ^ r * b k ^ (r / p) :=
    fun k => by
      rw [hbdef, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, hqr, ENNReal.rpow_one, hpr, ENNReal.ofReal_mul (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ hr0.le, mul_assoc]
  have hint : ∫⁻ x, ‖u x‖ₑ ^ r ≤ ENNReal.ofReal 4 ^ r * (∑' k, b k) ^ (r / p) := by
    calc ∫⁻ x, ‖u x‖ₑ ^ r
        ≤ ∫⁻ x, ∑' k, {x | c (k + 1) ≤ v x}.indicator (fun _ => ENNReal.ofReal (4 * c k) ^ r) x :=
          lintegral_mono hpt
      _ = ∑' k, ENNReal.ofReal 4 ^ r * b k ^ (r / p) := by
          rw [lintegral_tsum fun k => (measurable_const.indicator
            (measurableSet_le measurable_const hv)).aemeasurable]
          refine tsum_congr fun k => ?_
          rw [lintegral_indicator_const (measurableSet_le measurable_const hv), ← hterm]
      _ ≤ ENNReal.ofReal 4 ^ r * (∑' k, b k) ^ (r / p) := by
          rw [ENNReal.tsum_mul_left]; gcongr; exact tsum_rpow_le_rpow_tsum b hrp
  -- step 5: `‖u‖^p_{p*} = (∫ |u|^{p*})^{p/p*} ≤ 4^p Σ_k b_k`
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
    hu.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul]
  calc (∫⁻ x, ‖u x‖ₑ ^ r) ^ (1 / r * p)
      ≤ (ENNReal.ofReal 4 ^ r * (∑' k, b k) ^ (r / p)) ^ (1 / r * p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal 4 ^ p * ∑' k, b k := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show r * (1 / r * p) = p by field_simp, show r / p * (1 / r * p) = 1 by field_simp,
          ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal 4 ^ p * (K * gagliardoIntegral α p univ u) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le, hK,
          ← ENNReal.ofReal_mul (by positivity), sobolevUniformConst]
        congr 2; ring

end QSH
