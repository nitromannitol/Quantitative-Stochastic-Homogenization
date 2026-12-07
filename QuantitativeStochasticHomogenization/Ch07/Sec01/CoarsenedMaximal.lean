import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Mollifier

/-!
# Section 7.1: elementary facts on the coarsened maximal function

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.1 (the definitions before Theorem 7.1).

For `δ : ℝ^d → ℝ` the coarsened maximal function is
`M_δ f(x) = sup_{r > δ(x)} ⨍_{B_r(x)} |f|` (`coarsenedMaximalFunction`, with values in `[0, ∞]`);
averages are written as `(volume B_r(x))⁻¹ * ∫⁻_{B_r(x)} ‖f‖ₑ`, as in the definition.

* `lowerSemicontinuous_coarsenedMaximalFunction`, `measurable_coarsenedMaximalFunction`: the
  function `M_δ f` is lower semicontinuous when `δ` is upper semicontinuous (measurable when `δ` is
  continuous), for every `f`;
* `coarsenedMaximalFunction_zero`, `coarsenedMaximalFunction_anti`,
  `coarsenedMaximalFunction_le_maximalFunction`: `M_0 f = M f` and monotonicity in `δ`;
* `average_ball_le_coarsenedMaximalFunction`: every average over `B_r(x)`, `r > δ(x)`, is at most
  `M_δ f(x)`; `average_ball_le_mul_coarsenedMaximalFunction` for `0 < r ≤ δ(x)` with the factor
  `(δ(x)/r)^d`;
* `coarsenedMaximalFunction_le_mul_coarsenedMaximalFunction` and
  `coarsenedMaximalFunction_const_le_mul`: the volume comparison
  `M_ε f(x) ≤ (δ(x)/ε)^d M_δ f(x)` for `0 < ε ≤ δ(x)`;
* `exists_ofReal_mollifierConv_le_coarsenedMaximalFunction` and
  `exists_ofReal_variableMollifierConv_le_coarsenedMaximalFunction`: `ζ_ε ∗ f ≤ C(d) M_ε f` and
  `ζ_{δ(·)} ∗ f ≤ C(d) M_δ f` for `f ≥ 0`, in `[0, ∞]`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Volumes of balls and lower semicontinuity of averages -/

/-- The volume of the ball `B_r(x)` is `r ^ d` times the volume of the unit ball. -/
theorem volume_ball_eq_ofReal_pow_mul (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall x hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

private theorem volume_ball_unit_ne_zero : volume (ball (0 : Vec d) 1) ≠ 0 := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact (PDE.volume_euclideanBall_pos 0 one_pos).ne'

private theorem volume_ball_unit_ne_top : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem volume_ball_ne_zero (x : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ 0 := by
  rw [volume_ball_eq_ofReal_pow_mul x hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne' volume_ball_unit_ne_zero

private theorem volume_ball_ne_top (x : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball x r) ≠ ⊤ := by
  rw [volume_ball_eq_ofReal_pow_mul x hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ball_unit_ne_top

/-- For a fixed radius `r > 0`, the average of `|f|` over `B_r(x)` is lower semicontinuous in the
center `x`. -/
theorem lowerSemicontinuous_average_ball (f : Vec d → ℝ) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous fun x : Vec d => (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ := by
  have hb : ∀ x : Vec d, ball x r = PDE.euclideanBall x r := fun x => ball_eq_euclideanBall x hr
  have hv : ∀ x : Vec d,
      volume (PDE.euclideanBall x r) = volume (PDE.euclideanBall (0 : Vec d) r) := fun x => by
    rw [PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
      PDE.volume_euclideanBall_eq_unit_mul_of_pos 0 hr]
  simp_rw [hb, hv]
  exact (ENNReal.continuous_const_mul
    (ENNReal.inv_ne_top.2 (PDE.volume_euclideanBall_pos 0 hr).ne')).comp_lowerSemicontinuous
    (lowerSemicontinuous_setLIntegral_euclideanBall (fun y => ‖f y‖ₑ) hr) fun a b hab => by
      dsimp only; gcongr

/-- **Comparison of averages on concentric balls**: for `0 < r ≤ s`,
`⨍_{B_r(x)} |f| ≤ (s/r)^d ⨍_{B_s(x)} |f|`. -/
theorem average_ball_le_mul_average_ball (f : Vec d → ℝ) (x : Vec d) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) :
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      ENNReal.ofReal ((s / r) ^ d) * ((volume (ball x s))⁻¹ * ∫⁻ y in ball x s, ‖f y‖ₑ) := by
  have hs : 0 < s := hr.trans_le hrs
  have hsub : ball x r ⊆ ball x s := fun y hy => lt_of_lt_of_le hy hrs
  have hX : volume (ball x s) = ENNReal.ofReal ((s / r) ^ d) * volume (ball x r) := by
    rw [volume_ball_eq_ofReal_pow_mul x hs, volume_ball_eq_ofReal_pow_mul x hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hs.le hr.le) d), ← mul_pow,
      div_mul_cancel₀ _ hr.ne']
  have hratio : (volume (ball x r))⁻¹ * volume (ball x s) = ENNReal.ofReal ((s / r) ^ d) := by
    rw [hX, mul_comm (ENNReal.ofReal _), ← mul_assoc,
      ENNReal.inv_mul_cancel (volume_ball_ne_zero x hr) (volume_ball_ne_top x hr), one_mul]
  calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ
      ≤ (volume (ball x r))⁻¹ * ∫⁻ y in ball x s, ‖f y‖ₑ :=
        mul_le_mul' le_rfl (lintegral_mono_set hsub)
    _ = ((volume (ball x r))⁻¹ * volume (ball x s)) *
          ((volume (ball x s))⁻¹ * ∫⁻ y in ball x s, ‖f y‖ₑ) := by
        rw [mul_assoc, ← mul_assoc (volume (ball x s)),
          ENNReal.mul_inv_cancel (volume_ball_ne_zero x hs) (volume_ball_ne_top x hs), one_mul]
    _ = _ := by rw [hratio]

/-! ## Basic properties of `M_δ` -/

/-- Every average over `B_r(x)` with `r > δ(x)` is at most `M_δ f(x)`. -/
theorem average_ball_le_coarsenedMaximalFunction (δ f : Vec d → ℝ) (x : Vec d) {r : ℝ}
    (hr : 0 < r) (hδ : δ x < r) :
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤ coarsenedMaximalFunction δ f x :=
  le_iSup₂_of_le r ⟨hr, hδ⟩ le_rfl

/-- **Volume comparison at the threshold**: for `0 < r ≤ δ(x)`,
`⨍_{B_r(x)} |f| ≤ (δ(x)/r)^d M_δ f(x)`; the radius `δ(x)` itself is compared with the balls of
radii just above `δ(x)`. -/
theorem average_ball_le_mul_coarsenedMaximalFunction (δ f : Vec d → ℝ) (x : Vec d) {r : ℝ}
    (hr : 0 < r) (hrδ : r ≤ δ x) :
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      ENNReal.ofReal ((δ x / r) ^ d) * coarsenedMaximalFunction δ f x := by
  have hδ0 : 0 < δ x := hr.trans_le hrδ
  have key : ∀ s : ℝ, δ x < s → (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      ENNReal.ofReal ((s / r) ^ d) * coarsenedMaximalFunction δ f x := fun s hs =>
    (average_ball_le_mul_average_ball f x hr (hrδ.trans hs.le)).trans
      (mul_le_mul' le_rfl (average_ball_le_coarsenedMaximalFunction δ f x (hδ0.trans hs) hs))
  have hne : ENNReal.ofReal ((δ x / r) ^ d) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos (div_pos hδ0 hr) d)).ne'
  have hlim : Tendsto (fun s : ℝ => ENNReal.ofReal ((s / r) ^ d) * coarsenedMaximalFunction δ f x)
      (𝓝[>] δ x) (𝓝 (ENNReal.ofReal ((δ x / r) ^ d) * coarsenedMaximalFunction δ f x)) :=
    ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.comp ((continuous_id.div_const r).pow d)).tendsto (δ x)
        |>.mono_left nhdsWithin_le_nhds) (Or.inl hne)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_iff.2 (Eventually.of_forall key))

/-- At the radius `r = δ(x) > 0` the average is at most `M_δ f(x)`. -/
theorem average_ball_le_coarsenedMaximalFunction_self (δ f : Vec d → ℝ) (x : Vec d)
    (hδ : 0 < δ x) :
    (volume (ball x (δ x)))⁻¹ * ∫⁻ y in ball x (δ x), ‖f y‖ₑ ≤ coarsenedMaximalFunction δ f x := by
  simpa [div_self hδ.ne'] using average_ball_le_mul_coarsenedMaximalFunction δ f x hδ le_rfl

/-- `M_0 f = M f`. -/
theorem coarsenedMaximalFunction_zero (f : Vec d → ℝ) :
    coarsenedMaximalFunction (0 : Vec d → ℝ) f = maximalFunction f := by
  funext x
  simp only [coarsenedMaximalFunction, maximalFunction, Pi.zero_apply, and_self]

/-- Monotonicity in the threshold: `δ(x) ≤ δ'(x)` gives `M_{δ'} f(x) ≤ M_δ f(x)`. -/
theorem coarsenedMaximalFunction_anti (f : Vec d → ℝ) {δ δ' : Vec d → ℝ} {x : Vec d}
    (h : δ x ≤ δ' x) : coarsenedMaximalFunction δ' f x ≤ coarsenedMaximalFunction δ f x :=
  iSup₂_le fun _ hr => le_iSup₂_of_le _ ⟨hr.1, h.trans_lt hr.2⟩ le_rfl

/-- `M_δ f(x) ≤ M f(x)` when `δ(x) ≥ 0`. -/
theorem coarsenedMaximalFunction_le_maximalFunction (f : Vec d → ℝ) {δ : Vec d → ℝ} {x : Vec d}
    (h : 0 ≤ δ x) : coarsenedMaximalFunction δ f x ≤ maximalFunction f x := by
  rw [← coarsenedMaximalFunction_zero]
  exact coarsenedMaximalFunction_anti f (δ := 0) h

/-- **Lower semicontinuity**: `M_δ f` is lower semicontinuous when `δ` is upper semicontinuous
(in particular when `δ` is continuous), for every `f`. -/
theorem lowerSemicontinuous_coarsenedMaximalFunction {δ : Vec d → ℝ} (hδ : UpperSemicontinuous δ)
    (f : Vec d → ℝ) : LowerSemicontinuous (coarsenedMaximalFunction δ f) := by
  intro x c hc
  unfold coarsenedMaximalFunction at hc
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 hc
  obtain ⟨⟨hr0, hδr⟩, hlt⟩ := lt_iSup_iff.1 hr
  have h1 : ∀ᶠ x' in 𝓝 x, δ x' < r := hδ x r hδr
  have h2 := lowerSemicontinuous_average_ball f hr0 x c hlt
  filter_upwards [h1, h2] with x' h1' h2'
  exact lt_of_lt_of_le h2' (average_ball_le_coarsenedMaximalFunction δ f x' hr0 h1')

/-- `M_δ f` is measurable when `δ` is continuous, for every `f`. -/
theorem measurable_coarsenedMaximalFunction {δ : Vec d → ℝ} (hδ : Continuous δ)
    (f : Vec d → ℝ) : Measurable (coarsenedMaximalFunction δ f) :=
  (lowerSemicontinuous_coarsenedMaximalFunction hδ.upperSemicontinuous f).measurable

/-! ## Volume comparison of two thresholds -/

/-- **Volume comparison**: for `0 < δ(x) ≤ δ'(x)`,
`M_δ f(x) ≤ (δ'(x)/δ(x))^d M_{δ'} f(x)`. Radii in `(δ(x), δ'(x)]` are compared with the balls of
radii just above `δ'(x)`. -/
theorem coarsenedMaximalFunction_le_mul_coarsenedMaximalFunction (f : Vec d → ℝ)
    {δ δ' : Vec d → ℝ} {x : Vec d} (hδ : 0 < δ x) (h : δ x ≤ δ' x) :
    coarsenedMaximalFunction δ f x ≤
      ENNReal.ofReal ((δ' x / δ x) ^ d) * coarsenedMaximalFunction δ' f x := by
  have hδ' : 0 < δ' x := hδ.trans_le h
  refine iSup₂_le fun r hr => ?_
  rcases le_or_gt r (δ' x) with hrδ' | hrδ'
  · calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ
        ≤ ENNReal.ofReal ((δ' x / r) ^ d) * coarsenedMaximalFunction δ' f x :=
          average_ball_le_mul_coarsenedMaximalFunction δ' f x hr.1 hrδ'
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (div_nonneg hδ'.le hr.1.le)
            (div_le_div_of_nonneg_left hδ'.le hδ hr.2.le) d)) le_rfl
  · refine (average_ball_le_coarsenedMaximalFunction δ' f x hr.1 hrδ').trans ?_
    exact le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.2 (one_le_pow₀ ((one_le_div hδ).2 h)))

/-- The volume comparison with the constant threshold `ε`: for `0 < ε ≤ δ(x)`,
`M_ε f(x) ≤ (δ(x)/ε)^d M_δ f(x)`. -/
theorem coarsenedMaximalFunction_const_le_mul (f : Vec d → ℝ) (δ : Vec d → ℝ) {ε : ℝ}
    (x : Vec d) (hε : 0 < ε) (h : ε ≤ δ x) :
    coarsenedMaximalFunction (fun _ => ε) f x ≤
      ENNReal.ofReal ((δ x / ε) ^ d) * coarsenedMaximalFunction δ f x :=
  coarsenedMaximalFunction_le_mul_coarsenedMaximalFunction f (δ := fun _ => ε) hε h

/-! ## Mollification is dominated by the maximal function -/

/-- **`ζ_ε ∗ f ≤ C(d) M_ε f`** for `f ≥ 0`, as an inequality in `[0, ∞]`, with `M_ε` the coarsened
maximal function with the constant threshold `ε`: `ζ_ε ≤ C ε^{-d}` and `ζ_ε` is supported in
`B_ε`. -/
theorem exists_ofReal_mollifierConv_le_coarsenedMaximalFunction :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (f : Vec d → ℝ), 0 < ε → (∀ y, 0 ≤ f y) → ∀ x : Vec d,
      ENNReal.ofReal (mollifierConv ε f x) ≤
        ENNReal.ofReal C * coarsenedMaximalFunction (fun _ => ε) f x := by
  set C0 : ℝ := (∫ y : Vec d, standardMollifierProfile y)⁻¹ with hC0def
  have hC0 : 0 < C0 := inv_pos.2 integral_standardMollifierProfile_pos
  have hVt := volume_ball_unit_ne_top (d := d)
  have hVpos : 0 < (volume (ball (0 : Vec d) 1)).toReal := by
    rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
    exact PDE.volume_euclideanBall_toReal_pos 0 one_pos
  refine ⟨C0 * (volume (ball (0 : Vec d) 1)).toReal, mul_pos hC0 hVpos, fun ε f hε hf x => ?_⟩
  have hCe : ENNReal.ofReal (C0 * (volume (ball (0 : Vec d) 1)).toReal) =
      ENNReal.ofReal C0 * volume (ball (0 : Vec d) 1) := by
    rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_toReal hVt]
  have hav := average_ball_le_coarsenedMaximalFunction_self (fun _ => ε) f x hε
  by_cases hint : Integrable (fun y => scaledMollifier ε (x - y) * f y)
  swap
  · unfold mollifierConv
    rw [integral_undef hint]
    simp
  set c : ℝ := C0 * (ε ^ d)⁻¹ with hc
  have hc0 : 0 ≤ c := mul_nonneg hC0.le (inv_nonneg.2 (pow_nonneg hε.le d))
  have hcε : ENNReal.ofReal c * ENNReal.ofReal (ε ^ d) = ENNReal.ofReal C0 := by
    rw [← ENNReal.ofReal_mul hc0, hc, mul_assoc, inv_mul_cancel₀ (pow_pos hε d).ne', mul_one]
  have hsupp : (fun y => ENNReal.ofReal (scaledMollifier ε (x - y) * f y)).support ⊆ ball x ε := by
    intro y hy
    by_contra hyb
    exact hy (by
      simp only [scaledMollifier_sub_eq_zero_of_le hε (not_lt.1 hyb), zero_mul,
        ENNReal.ofReal_zero])
  set A : ℝ≥0∞ := (volume (ball x ε))⁻¹ * ∫⁻ y in ball x ε, ‖f y‖ₑ with hA
  have hI : ∫⁻ y in ball x ε, ‖f y‖ₑ = volume (ball x ε) * A := by
    rw [hA, ← mul_assoc, ENNReal.mul_inv_cancel (volume_ball_ne_zero x hε)
      (volume_ball_ne_top x hε), one_mul]
  unfold mollifierConv
  rw [hCe, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hf y))]
  calc ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y) * f y)
      = ∫⁻ y in ball x ε, ENNReal.ofReal (scaledMollifier ε (x - y) * f y) :=
        (setLIntegral_eq_of_support_subset hsupp).symm
    _ ≤ ∫⁻ y in ball x ε, ENNReal.ofReal c * ‖f y‖ₑ := by
        refine lintegral_mono fun y => ?_
        rw [Real.enorm_eq_ofReal (hf y), ← ENNReal.ofReal_mul hc0]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (scaledMollifier_le hε _) (hf y))
    _ = ENNReal.ofReal c * ∫⁻ y in ball x ε, ‖f y‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal c * (volume (ball x ε) * A) := by rw [← hI]
    _ = ENNReal.ofReal c * (ENNReal.ofReal (ε ^ d) * volume (ball (0 : Vec d) 1) * A) := by
        rw [volume_ball_eq_ofReal_pow_mul x hε]
    _ = ENNReal.ofReal C0 * volume (ball (0 : Vec d) 1) * A := by
        rw [← hcε]
        ring
    _ ≤ _ := mul_le_mul' le_rfl hav

/-- **`ζ_{δ(·)} ∗ f ≤ C(d) M_δ f`** for `f ≥ 0` at every point where `δ(x) > 0`, in `[0, ∞]`
(`variableMollifierConv δ f x = (ζ_{δ(x)} ∗ f)(x)`). -/
theorem exists_ofReal_variableMollifierConv_le_coarsenedMaximalFunction :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ f : Vec d → ℝ), (∀ y, 0 ≤ f y) → ∀ x : Vec d, 0 < δ x →
      ENNReal.ofReal (variableMollifierConv δ f x) ≤
        ENNReal.ofReal C * coarsenedMaximalFunction δ f x := by
  obtain ⟨C, hC, h⟩ := exists_ofReal_mollifierConv_le_coarsenedMaximalFunction (d := d)
  exact ⟨C, hC, fun δ f hf x hδ => h (δ x) f hδ hf x⟩

end QSH
