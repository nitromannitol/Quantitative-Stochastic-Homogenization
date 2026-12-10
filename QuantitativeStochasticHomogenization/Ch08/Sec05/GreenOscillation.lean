import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition

/-!
# Section 8.5: the oscillation of the elliptic Green function, (8.58) and (8.59)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.5, AKM.txt 20183-20257: the Nash–Aronson bound (8.47) for the parabolic Green function `P`
gives, through the formulas (8.49)-(8.50) (`ellipticGreenOf`), bounds on the elliptic Green
function:

* (8.58), upper bound, `d > 2`: `0 ≤ G(x, y) ≤ C |x - y|^{2-d}`, from
  `G(x, y) = ∫_0^∞ P(t, x, y) dt` and `∫_0^∞ t^{-d/2} e^{-b/t} dt = Γ(d/2 - 1) b^{1-d/2}`;
* `d = 2`: the limit (8.50) exists for `x ≠ y` (the integrand is integrable on `(0, ∞)`), and for
  `x, x'` in a ball `B_ρ(x₀)` at distance `≥ δ` from `y`,
  `|G(x, y) - G(x', y)| ≤ 8Kρ²/(αδ²) + K_H/γ`, from (8.47) for `t ≤ ρ²` and Nash's Hölder estimate
  for `t ≥ ρ²` (the display of AKM.txt 20229-20243);
* (8.59): `osc_{B_{2r}(y) \ B_r(y)} G(·, y) ≤ C r^{2-d}` for every `d ≥ 2`, stated on the annuli
  `r ≤ |x - y| ≤ M r` for any `M ≥ 1`.

The lower bound of (8.58) uses the Nash–Aronson lower bound, which is not among the data of
Section 8.5, and is not used in the proof of Theorem 8.16; it is not stated here.

Filled gap (convergence of (8.50), erratum E11 of the plan): for `t ≥ 1`,
`|P(t, x, y) - (P(t, ·, y) ∗ Φ(1, ·))(0)| ≤ K_H t^{-1-γ/2} + 2K t^{-5/4} (|x| + 2e²)`, from
Nash's Hölder estimate at radius `t^{1/4}` and (8.47) outside that ball.

The covering step of (8.59) in `d = 2` (AKM.txt 20248-20249, "Covering `B_{2r} \ B_r` with `C`
many such balls") is done with the single ball `B_{2Mr}(y)` that contains the annulus: the display
above is proved on every ball whose points are at distance `≥ δ` from the pole, and Nash's Hölder
estimate (`NashHolderOscillation`) holds on every ball.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem euclideanNorm_sq_eq' (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

private theorem euclideanNorm_pos_of_ne {x y : Vec d} (hxy : x ≠ y) : 0 < euclideanNorm (x - y) :=
  PDE.vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)

private theorem euclideanNorm_sub_le_zero_sub (x z : Vec d) :
    euclideanNorm (z - x) ≤ euclideanNorm (0 - z) + euclideanNorm x := by
  rw [euclideanNorm_eq_norm, euclideanNorm_eq_norm, euclideanNorm_eq_norm, zero_sub,
    WithLp.toLp_sub, WithLp.toLp_neg, norm_neg]
  exact norm_sub_le _ _

private theorem euclideanNorm_sub_self' (x : Vec d) : euclideanNorm (x - x) = 0 := by
  rw [euclideanNorm_eq_norm, sub_self, WithLp.toLp_zero, norm_zero]

/-! ## Continuity of `P` in time and in space -/

private theorem continuousAt_greenTime {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x y : Vec d) : ContinuousAt (fun t => P t x y) t₀ :=
  (hcont.continuousAt (prod_mem_nhds (Ioi_mem_nhds ht₀) univ_mem)).comp
    (f := fun t : ℝ => (t, x, y)) (by fun_prop : Continuous fun t : ℝ => (t, x, y)).continuousAt

private theorem continuousOn_greenTime {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (x y : Vec d) : ContinuousOn (fun t => P t x y) (Ioi 0) :=
  fun _ ht => (continuousAt_greenTime hcont ht x y).continuousWithinAt

private theorem continuous_greenSlice {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (y : Vec d) : Continuous (fun z => P t z y) :=
  hcont.comp_continuous (f := fun z : Vec d => (t, z, y)) (by fun_prop) fun _ => ⟨ht, mem_univ _⟩

/-- (8.47) with the exponential written as `e^{-b/t}`, `b = α|x - y|²/4`. -/
private theorem abs_green_le_rpow {P : ℝ → Vec d → Vec d → ℝ} {α K : ℝ}
    (hNA : NashAronsonUpperBound P α K) {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    |P t x y| ≤ K * (t ^ (-((d : ℝ) / 2 - 1) - 1) *
      Real.exp (-(α * euclideanSq (x - y) / 4 / t))) := by
  have h := hNA t x y ht
  have h1 : t ^ (-(d : ℝ) / 2) = t ^ (-((d : ℝ) / 2 - 1) - 1) := by congr 1; ring
  have h2 : -(α * euclideanSq (x - y)) / (4 * t) = -(α * euclideanSq (x - y) / 4 / t) := by ring
  rw [h1, h2, mul_assoc] at h
  exact h

/-! ## (8.58): the upper bound for `d > 2` -/

/-- **(8.58), upper bound** (`d > 2`): for `x ≠ y`, `t ↦ P(t, x, y)` is integrable on `(0, ∞)`, and
`0 ≤ G(x, y) ≤ K Γ(d/2 - 1) (α/4)^{1-d/2} |x - y|^{2-d}` for `G = ellipticGreenOf P` (8.49).
AKM.txt 20195-20212. -/
theorem ellipticGreenOf_le_of_two_lt (hd : 2 < d) {P : ℝ → Vec d → Vec d → ℝ} {α K : ℝ}
    (hα : 0 < α)
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec d, 0 ≤ P t x y) (hNA : NashAronsonUpperBound P α K)
    {x y : Vec d} (hxy : x ≠ y) :
    IntegrableOn (fun t => P t x y) (Ioi 0) ∧ 0 ≤ ellipticGreenOf P x y ∧
      ellipticGreenOf P x y ≤ K * Real.Gamma ((d : ℝ) / 2 - 1) * (α / 4) ^ (1 - (d : ℝ) / 2) *
        euclideanNorm (x - y) ^ (2 - (d : ℝ)) := by
  have hn : 0 < euclideanNorm (x - y) := euclideanNorm_pos_of_ne hxy
  have hsq : euclideanSq (x - y) = euclideanNorm (x - y) ^ 2 := (euclideanNorm_sq_eq' _).symm
  have hc : 0 < (d : ℝ) / 2 - 1 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  set b := α * euclideanSq (x - y) / 4 with hb_def
  have hb : 0 < b := by rw [hb_def, hsq]; positivity
  obtain ⟨hgi, hgv⟩ := integrableOn_rpow_neg_mul_exp_neg_div hb hc
  have hPm : AEStronglyMeasurable (fun t => P t x y) (volume.restrict (Ioi 0)) :=
    (continuousOn_greenTime hcont x y).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      |P t x y| ≤ K * (t ^ (-((d : ℝ) / 2 - 1) - 1) * Real.exp (-(b / t))) :=
    fun t ht => abs_green_le_rpow hNA ht x y
  have hPi : IntegrableOn (fun t => P t x y) (Ioi 0) := by
    refine (hgi.const_mul K).mono' hPm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hbound t ht
  have hG : ellipticGreenOf P x y = ∫ t in Ioi 0, P t x y := by
    unfold ellipticGreenOf
    simp only [hd, ↓reduceIte]
  refine ⟨hPi, ?_, ?_⟩
  · rw [hG]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht => hnonneg t ht x y
  · rw [hG]
    calc ∫ t in Ioi 0, P t x y
        ≤ ∫ t in Ioi 0, K * (t ^ (-((d : ℝ) / 2 - 1) - 1) * Real.exp (-(b / t))) :=
          setIntegral_mono_on hPi (hgi.const_mul K) measurableSet_Ioi
            fun t ht => (le_abs_self _).trans (hbound t ht)
      _ = K * (Real.Gamma ((d : ℝ) / 2 - 1) * b ^ (-((d : ℝ) / 2 - 1))) := by
          rw [integral_const_mul, hgv]
      _ = _ := by
          have hb' : b = (α / 4) * euclideanNorm (x - y) ^ 2 := by rw [hb_def, hsq]; ring
          have he1 : -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 := by ring
          have hn2 : (euclideanNorm (x - y) ^ 2) ^ (1 - (d : ℝ) / 2) =
              euclideanNorm (x - y) ^ (2 - (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
            congr 1
            push_cast
            ring
          rw [hb', he1, Real.mul_rpow (by positivity) (by positivity), hn2]
          ring

/-- **(8.59) for `d > 2`**: `osc ≤ sup`, from (8.58) and `G ≥ 0`. For `x, x'` at distance `≥ r`
from `y`,
`|G(x, y) - G(x', y)| ≤ K Γ(d/2 - 1) (α/4)^{1-d/2} r^{2-d}`. -/
theorem ellipticGreenOf_sub_le_of_two_lt (hd : 2 < d) {P : ℝ → Vec d → Vec d → ℝ} {α K : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K)
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec d, 0 ≤ P t x y) (hNA : NashAronsonUpperBound P α K)
    {r : ℝ} (hr : 0 < r) {x x' y : Vec d} (hx : r ≤ euclideanNorm (x - y))
    (hx' : r ≤ euclideanNorm (x' - y)) :
    |ellipticGreenOf P x y - ellipticGreenOf P x' y| ≤
      K * Real.Gamma ((d : ℝ) / 2 - 1) * (α / 4) ^ (1 - (d : ℝ) / 2) * r ^ (2 - (d : ℝ)) := by
  have hne : ∀ {w : Vec d}, r ≤ euclideanNorm (w - y) → w ≠ y := by
    intro w hw hwy
    rw [hwy, euclideanNorm_sub_self'] at hw
    linarith
  have hC : 0 ≤ K * Real.Gamma ((d : ℝ) / 2 - 1) * (α / 4) ^ (1 - (d : ℝ) / 2) := by
    have : 0 ≤ (d : ℝ) / 2 - 1 := by
      have : (2 : ℝ) < d := by exact_mod_cast hd
      linarith
    have := Real.Gamma_nonneg_of_nonneg this
    positivity
  have hexp : 2 - (d : ℝ) ≤ 0 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  obtain ⟨-, h0, h1⟩ := ellipticGreenOf_le_of_two_lt hd hα hcont hnonneg hNA (hne hx)
  obtain ⟨-, h0', h1'⟩ := ellipticGreenOf_le_of_two_lt hd hα hcont hnonneg hNA (hne hx')
  have hm : ∀ {w : Vec d}, r ≤ euclideanNorm (w - y) →
      euclideanNorm (w - y) ^ (2 - (d : ℝ)) ≤ r ^ (2 - (d : ℝ)) :=
    fun hw => Real.rpow_le_rpow_of_nonpos hr hw hexp
  have k1 := mul_le_mul_of_nonneg_left (hm hx) hC
  have k2 := mul_le_mul_of_nonneg_left (hm hx') hC
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ## `d = 2`: the limit (8.50) -/

/-- `t^{-d/2} = t⁻¹` for `d = 2`. -/
private theorem rpow_neg_two_div_two (t : ℝ) : t ^ (-((2 : ℕ) : ℝ) / 2) = t⁻¹ := by
  rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- (8.47) in `d = 2`, without the exponential. -/
private theorem abs_green_two_le {P : ℝ → Vec 2 → Vec 2 → ℝ} {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hNA : NashAronsonUpperBound P α K) {t : ℝ} (ht : 0 < t) (x y : Vec 2) :
    |P t x y| ≤ K * t⁻¹ := by
  have h := hNA t x y ht
  rw [rpow_neg_two_div_two] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_))
  have := euclideanSq_nonneg (x - y)
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

private theorem integrable_greenSlice {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    {t : ℝ} (ht : 0 < t) (y : Vec d) : Integrable (fun z => P t z y) := by
  refine ⟨(continuous_greenSlice hcont ht y).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖P t z y‖ₑ < ∞
  simp_rw [Real.enorm_eq_ofReal_abs]
  rw [hmass t ht y]
  exact ENNReal.one_lt_top

private theorem integral_greenSlice {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec d, 0 ≤ P t x y)
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    {t : ℝ} (ht : 0 < t) (y : Vec d) : ∫ z, P t z y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => hnonneg t ht z y)
    (continuous_greenSlice hcont ht y).aestronglyMeasurable]
  have : ∀ z, ENNReal.ofReal (P t z y) = ENNReal.ofReal |P t z y| := fun z => by
    rw [abs_of_nonneg (hnonneg t ht z y)]
  simp_rw [this]
  rw [hmass t ht y, ENNReal.toReal_one]

private theorem continuous_heatOne_sub :
    Continuous (fun z : Vec d => euclideanHeatKernel 1 (0 - z)) :=
  (continuous_euclideanHeatKernel_weight 1).comp (continuous_const.sub continuous_id)

private theorem integrable_heatOne_sub :
    Integrable (fun z : Vec d => euclideanHeatKernel 1 (0 - z)) :=
  (integrable_euclideanHeatKernel (d := d) one_pos).comp_sub_left 0

private theorem integral_heatOne_sub : ∫ z : Vec d, euclideanHeatKernel 1 (0 - z) = 1 := by
  rw [integral_sub_left_eq_self (fun z : Vec d => euclideanHeatKernel 1 z) (μ := volume) 0]
  exact integral_euclideanHeatKernel one_pos

private theorem integrable_greenSlice_mul_heat {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    {t : ℝ} (ht : 0 < t) (y : Vec d) :
    Integrable (fun z => P t z y * euclideanHeatKernel 1 (0 - z)) := by
  refine ((integrable_greenSlice hcont hmass ht y).norm.mul_const
    ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2))).mono'
    ((continuous_greenSlice hcont ht y).mul continuous_heatOne_sub).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [norm_mul, Real.norm_of_nonneg (euclideanHeatKernel_nonneg zero_le_one _)]
  exact mul_le_mul_of_nonneg_left (euclideanHeatKernel_le_prefactor one_pos _) (norm_nonneg _)

/-- `|(P(t, ·, y) ∗ Φ(1, ·))(0)| ≤ (4π)^{-d/2}`, by (E.4). -/
private theorem abs_greenHeatMean_le {P : ℝ → Vec d → Vec d → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec d, 0 ≤ P t x y)
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    {t : ℝ} (ht : 0 < t) (y : Vec d) :
    |∫ z, P t z y * euclideanHeatKernel 1 (0 - z)| ≤ (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ z, P t z y * euclideanHeatKernel 1 (0 - z)‖
      ≤ ∫ z, P t z y * (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) := by
        refine norm_integral_le_of_norm_le
          ((integrable_greenSlice hcont hmass ht y).mul_const _) (Eventually.of_forall fun z => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hnonneg t ht z y),
          Real.norm_of_nonneg (euclideanHeatKernel_nonneg zero_le_one _)]
        exact mul_le_mul_of_nonneg_left (euclideanHeatKernel_le_prefactor one_pos _)
          (hnonneg t ht z y)
    _ = _ := by rw [integral_mul_const, integral_greenSlice hcont hnonneg hmass ht y, one_mul]

/-- `t ↦ (P(t, ·, y) ∗ Φ(1, ·))(0)` is continuous on `(0, ∞)` (dominated convergence with
(8.47)). -/
private theorem continuousOn_greenHeatMean {P : ℝ → Vec d → Vec d → ℝ} {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K)
    (hcont : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hNA : NashAronsonUpperBound P α K) (y : Vec d) :
    ContinuousOn (fun t => ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀' : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have hnhds : Ioi (t₀ / 2) ∈ 𝓝 t₀ := Ioi_mem_nhds (by linarith)
  refine continuousAt_of_dominated
    (bound := fun z => K * (t₀ / 2) ^ (-(d : ℝ) / 2) * euclideanHeatKernel 1 (0 - z)) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with t ht
    have htpos : 0 < t := lt_trans (by linarith) ht
    exact ((continuous_greenSlice hcont htpos y).mul continuous_heatOne_sub).aestronglyMeasurable
  · filter_upwards [hnhds] with t ht
    have ht2 : t₀ / 2 < t := ht
    have htpos : 0 < t := lt_trans (by linarith) ht2
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (euclideanHeatKernel_nonneg zero_le_one _)]
    refine mul_le_mul_of_nonneg_right ?_ (euclideanHeatKernel_nonneg zero_le_one _)
    have hexp : Real.exp (-(α * euclideanSq (z - y)) / (4 * t)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
      have := euclideanSq_nonneg (z - y)
      nlinarith
    have hd0 : -(d : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    calc |P t z y| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - y)) / (4 * t)) :=
          hNA t z y htpos
      _ ≤ K * t ^ (-(d : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ K * (t₀ / 2) ^ (-(d : ℝ) / 2) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) ht2.le hd0) hK
  · exact integrable_heatOne_sub.const_mul _
  · refine Eventually.of_forall fun z => ?_
    exact (continuousAt_greenTime hcont ht₀' z y).mul continuousAt_const

/-- **The renormalized integrand of (8.50) for `t ≥ 1`** (filled gap, erratum E11 of the plan):
`|P(t, x, y) - (P(t, ·, y) ∗ Φ(1, ·))(0)| ≤ K_H t^{-1-γ/2} + 2K t^{-5/4} (|x| + 2e²)`, by
Nash's Hölder estimate on `B_{t^{1/4}}(x)` and (8.47) outside it. -/
private theorem abs_green_sub_heatMean_le {P : ℝ → Vec 2 → Vec 2 → ℝ} {α K γ KH : ℝ}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hKH : 0 ≤ KH)
    (hcont : ContinuousOn (fun p : ℝ × Vec 2 × Vec 2 => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec 2, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    (hNA : NashAronsonUpperBound P α K) (hH : NashHolderOscillation P γ KH)
    {t : ℝ} (ht : 1 ≤ t) (x y : Vec 2) :
    |P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)| ≤
      KH * t ^ (-γ / 2 - 1) + 2 * K * (euclideanNorm x + 2 * Real.exp 2) * t ^ (-(5 : ℝ) / 4) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  set ρ := t ^ (1 / 4 : ℝ) with hρ_def
  have hρ : 0 < ρ := Real.rpow_pos_of_pos ht0 _
  have hρ2 : ρ ^ 2 = t ^ (1 / 2 : ℝ) := by
    rw [hρ_def, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hρt : ρ ^ 2 ≤ t := by
    rw [hρ2]
    calc t ^ (1 / 2 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = t := Real.rpow_one t
  have hA : (ρ ^ 2 / t) ^ γ * t ^ (-((2 : ℕ) : ℝ) / 2) = t ^ (-γ / 2 - 1) := by
    rw [hρ2, rpow_neg_two_div_two, div_eq_mul_inv, ← Real.rpow_neg_one t,
      ← Real.rpow_add ht0, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    congr 1
    ring
  have hB : t⁻¹ * ρ⁻¹ = t ^ (-(5 : ℝ) / 4) := by
    rw [hρ_def, ← Real.rpow_neg_one t, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
    congr 1
    ring
  set A := KH * t ^ (-γ / 2 - 1) with hA_def
  set B := 2 * K * t ^ (-(5 : ℝ) / 4) with hB_def
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  -- the pointwise bound
  have hpt : ∀ z : Vec 2, |P t x y - P t z y| ≤
      A + B * (Real.exp (euclideanNorm (0 - z) / 1) + euclideanNorm x) := by
    intro z
    have hxz := euclideanNorm_sub_le_zero_sub x z
    have hez : euclideanNorm (0 - z) ≤ Real.exp (euclideanNorm (0 - z) / 1) := by
      rw [div_one]
      linarith [Real.add_one_le_exp (euclideanNorm (0 - z))]
    rcases lt_or_ge (euclideanNorm (z - x)) ρ with hzx | hzx
    · have hxb : x ∈ ball x ρ := by
        show euclideanNorm (x - x) < ρ
        rw [euclideanNorm_sub_self']
        exact hρ
      have h := hH t ρ x y hρ hρt x hxb z hzx
      rw [mul_assoc, hA] at h
      have : 0 ≤ B * (Real.exp (euclideanNorm (0 - z) / 1) + euclideanNorm x) :=
        mul_nonneg hB0 (add_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      linarith
    · have h1 := abs_green_two_le hα hK hNA ht0 x y
      have h2 := abs_green_two_le hα hK hNA ht0 z y
      have hq : 1 ≤ euclideanNorm (z - x) / ρ := (one_le_div hρ).mpr hzx
      have hKt : 0 ≤ K * t⁻¹ := by positivity
      calc |P t x y - P t z y| ≤ |P t x y| + |P t z y| := abs_sub _ _
        _ ≤ 2 * (K * t⁻¹) := by linarith
        _ ≤ 2 * (K * t⁻¹) * (euclideanNorm (z - x) / ρ) :=
            le_mul_of_one_le_right (by positivity) hq
        _ = B * euclideanNorm (z - x) := by
            rw [hB_def, ← hB]
            field_simp
        _ ≤ B * (Real.exp (euclideanNorm (0 - z) / 1) + euclideanNorm x) :=
            mul_le_mul_of_nonneg_left (by linarith) hB0
        _ ≤ A + B * (Real.exp (euclideanNorm (0 - z) / 1) + euclideanNorm x) := by linarith
  -- the representation as an integral against `Φ(1, ·)`
  have hPi := integrable_greenSlice_mul_heat hcont hmass ht0 y
  have hrep : P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z) =
      ∫ z, (P t x y - P t z y) * euclideanHeatKernel 1 (0 - z) := by
    have h1 : ∫ z : Vec 2, P t x y * euclideanHeatKernel 1 (0 - z) = P t x y := by
      rw [integral_const_mul, integral_heatOne_sub, mul_one]
    simp_rw [sub_mul]
    rw [integral_sub (integrable_heatOne_sub.const_mul _) hPi, h1]
  have hexpi : Integrable (fun z : Vec 2 =>
      euclideanHeatKernel 1 (0 - z) * Real.exp (euclideanNorm (0 - z) / 1)) :=
    (integrable_euclideanHeatKernel_mul_exp (d := 2) one_pos one_pos).comp_sub_left 0
  have hDi : Integrable (fun z : Vec 2 =>
      (A + B * euclideanNorm x) * euclideanHeatKernel 1 (0 - z) +
      B * (euclideanHeatKernel 1 (0 - z) * Real.exp (euclideanNorm (0 - z) / 1))) :=
    (integrable_heatOne_sub.const_mul _).add (hexpi.const_mul _)
  have hexpv : ∫ z : Vec 2, euclideanHeatKernel 1 (0 - z) * Real.exp (euclideanNorm (0 - z) / 1) ≤
      2 * Real.exp 2 := by
    rw [integral_sub_left_eq_self (fun w : Vec 2 => euclideanHeatKernel 1 w *
      Real.exp (euclideanNorm w / 1)) (μ := volume) 0]
    have h := integral_euclideanHeatKernel_mul_exp_le (d := 2) one_pos one_pos
    have h2 : (2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) * Real.exp (2 * 1 / 1 ^ 2) = 2 * Real.exp 2 := by
      norm_num
    linarith
  rw [hrep, ← Real.norm_eq_abs]
  calc ‖∫ z, (P t x y - P t z y) * euclideanHeatKernel 1 (0 - z)‖
      ≤ ∫ z : Vec 2, ((A + B * euclideanNorm x) * euclideanHeatKernel 1 (0 - z) +
          B * (euclideanHeatKernel 1 (0 - z) * Real.exp (euclideanNorm (0 - z) / 1))) := by
        refine norm_integral_le_of_norm_le hDi (Eventually.of_forall fun z => ?_)
        have hΦ := euclideanHeatKernel_nonneg (d := 2) zero_le_one (0 - z)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hΦ]
        calc |P t x y - P t z y| * euclideanHeatKernel 1 (0 - z)
            ≤ (A + B * (Real.exp (euclideanNorm (0 - z) / 1) + euclideanNorm x)) *
                euclideanHeatKernel 1 (0 - z) := mul_le_mul_of_nonneg_right (hpt z) hΦ
          _ = _ := by ring
    _ = (A + B * euclideanNorm x) +
          B * ∫ z : Vec 2,
            euclideanHeatKernel 1 (0 - z) * Real.exp (euclideanNorm (0 - z) / 1) := by
        rw [integral_add (integrable_heatOne_sub.const_mul _) (hexpi.const_mul _),
          integral_const_mul, integral_const_mul, integral_heatOne_sub, mul_one]
    _ ≤ (A + B * euclideanNorm x) + B * (2 * Real.exp 2) := by gcongr
    _ = _ := by rw [hA_def, hB_def]; ring

/-- **The limit (8.50) exists** (`d = 2`, `x ≠ y`): the integrand
`t ↦ P(t, x, y) - (P(t, ·, y) ∗ Φ(1, ·))(0)` is integrable on `(0, ∞)`, its integrals over `(0, T)`
tend
to `G(x, y) = ellipticGreenOf P x y`, and `G(x, y)` is its integral over `(0, ∞)`. -/
theorem tendsto_ellipticGreenOf_two {P : ℝ → Vec 2 → Vec 2 → ℝ} {α K γ KH : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hγ : 0 < γ) (hKH : 0 ≤ KH)
    (hcont : ContinuousOn (fun p : ℝ × Vec 2 × Vec 2 => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec 2, 0 ≤ P t x y)
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec 2, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    (hNA : NashAronsonUpperBound P α K) (hH : NashHolderOscillation P γ KH)
    {x y : Vec 2} (hxy : x ≠ y) :
    IntegrableOn (fun t => P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) (Ioi 0) ∧
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
        (P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z))) atTop
        (𝓝 (ellipticGreenOf P x y)) ∧
      ellipticGreenOf P x y =
        ∫ t in Ioi 0, (P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) := by
  set g : ℝ → ℝ := fun t => P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z) with hg_def
  have hgc : ContinuousOn g (Ioi 0) :=
    (continuousOn_greenTime hcont x y).sub (continuousOn_greenHeatMean hα.le hK hcont hNA y)
  have hint : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · -- `t ∈ (0, 1]`: (8.47) and the bound on the mean
      have hsq : 0 < euclideanSq (x - y) := by
        rw [← euclideanNorm_sq_eq']
        exact pow_pos (euclideanNorm_pos_of_ne hxy) 2
      set b := α * euclideanSq (x - y) / 4 with hb_def
      have hb : 0 < b := by positivity
      obtain ⟨hgi, -⟩ := integrableOn_rpow_neg_mul_exp_neg_div hb one_pos
      have hbd : IntegrableOn (fun t : ℝ => K * (t ^ (-(1 : ℝ) - 1) * Real.exp (-(b / t))) +
          (4 * Real.pi * 1) ^ (-((2 : ℕ) : ℝ) / 2)) (Ioc 0 1) :=
        (IntegrableOn.mono_set (hgi.const_mul K) Ioc_subset_Ioi_self).add
          (integrableOn_const measure_Ioc_lt_top.ne)
      refine hbd.mono' ((hgc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, hg_def]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_greenHeatMean_le hcont hnonneg hmass ht0 y))
      have h := abs_green_le_rpow hNA ht0 x y
      have he : -(((2 : ℕ) : ℝ) / 2 - 1) - 1 = -(1 : ℝ) := by norm_num
      rw [he, Real.rpow_neg_one] at h
      refine h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hK)
      rw [show (-(1 : ℝ) - 1) = -2 by norm_num, Real.rpow_neg ht0.le, Real.rpow_two]
      rw [inv_le_inv₀ ht0 (by positivity)]
      nlinarith [ht.2]
    · -- `t > 1`: the bound of `abs_green_sub_heatMean_le`
      have hbd : IntegrableOn (fun t : ℝ => KH * t ^ (-γ / 2 - 1) +
          2 * K * (euclideanNorm x + 2 * Real.exp 2) * t ^ (-(5 : ℝ) / 4)) (Ioi 1) :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul KH).add
          ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _)
      refine hbd.mono' ((hgc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs, hg_def]
      exact abs_green_sub_heatMean_le hα.le hK hKH hcont hmass hNA hH (le_of_lt ht) x y
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hG : ellipticGreenOf P x y = ∫ t in Ioi 0, g t := by
    unfold ellipticGreenOf
    simp only [lt_irrefl, ↓reduceIte]
    exact ht.limUnder_eq
  refine ⟨hint, ?_, hG⟩
  rw [hG]
  exact ht

/-! ## `d = 2`: the oscillation on balls away from the pole -/

/-- **The oscillation display of AKM.txt 20229-20243** (`d = 2`), on any ball: for
`x, x' ∈ B_ρ(x₀)` at
distance `≥ δ` from `y`, `|G(x, y) - G(x', y)| ≤ 8Kρ²/(αδ²) + K_H/γ`. The time integral is split at
`t = ρ²`: (8.47) below, Nash's Hölder estimate above. -/
theorem ellipticGreenOf_two_sub_le_of_ball {P : ℝ → Vec 2 → Vec 2 → ℝ} {α K γ KH : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hγ : 0 < γ) (hKH : 0 ≤ KH)
    (hcont : ContinuousOn (fun p : ℝ × Vec 2 × Vec 2 => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec 2, 0 ≤ P t x y)
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec 2, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    (hNA : NashAronsonUpperBound P α K) (hH : NashHolderOscillation P γ KH)
    {y x₀ x x' : Vec 2} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hx : x ∈ ball x₀ ρ) (hx' : x' ∈ ball x₀ ρ)
    (hxy : δ ≤ euclideanNorm (x - y)) (hx'y : δ ≤ euclideanNorm (x' - y)) :
    |ellipticGreenOf P x y - ellipticGreenOf P x' y| ≤ 8 * K * ρ ^ 2 / (α * δ ^ 2) + KH / γ := by
  have hne : ∀ {w : Vec 2}, δ ≤ euclideanNorm (w - y) → w ≠ y := by
    intro w hw hwy
    rw [hwy, euclideanNorm_sub_self'] at hw
    linarith
  obtain ⟨hix, -, hGx⟩ :=
    tendsto_ellipticGreenOf_two hα hK hγ hKH hcont hnonneg hmass hNA hH (hne hxy)
  obtain ⟨hix', -, hGx'⟩ :=
    tendsto_ellipticGreenOf_two hα hK hγ hKH hcont hnonneg hmass hNA hH (hne hx'y)
  set h : ℝ → ℝ := fun t => P t x y - P t x' y with hh_def
  have hhi : IntegrableOn h (Ioi 0) :=
    (hix.sub hix').congr_fun (fun t _ => by simp only [hh_def, Pi.sub_apply]; ring)
      measurableSet_Ioi
  have hdiff : ellipticGreenOf P x y - ellipticGreenOf P x' y = ∫ t in Ioi 0, h t := by
    rw [hGx, hGx', ← integral_sub hix hix']
    congr 1
    ext t
    simp only [hh_def]
    ring
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hsplit : ∫ t in Ioi 0, h t = (∫ t in Ioc 0 (ρ ^ 2), h t) + ∫ t in Ioi (ρ ^ 2), h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hρ2.le]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hhi.mono_set Ioc_subset_Ioi_self) (hhi.mono_set (Ioi_subset_Ioi hρ2.le))
  -- small times: (8.47)
  set b := α * δ ^ 2 / 4 with hb_def
  have hb : 0 < b := by positivity
  obtain ⟨hgi, hgv⟩ := integrableOn_rpow_neg_mul_exp_neg_div hb one_pos
  have hsmall : ∀ w : Vec 2, δ ≤ euclideanNorm (w - y) → ∀ t ∈ Ioc (0 : ℝ) (ρ ^ 2),
      |P t w y| ≤ K * ρ ^ 2 * (t ^ (-(1 : ℝ) - 1) * Real.exp (-(b / t))) := by
    intro w hw t ht
    have ht0 : 0 < t := ht.1
    have h := abs_green_le_rpow hNA ht0 w y
    have he : -(((2 : ℕ) : ℝ) / 2 - 1) - 1 = -(1 : ℝ) := by norm_num
    rw [he, Real.rpow_neg_one] at h
    have hexp : Real.exp (-(α * euclideanSq (w - y) / 4 / t)) ≤ Real.exp (-(b / t)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ ht0.le))
      rw [hb_def, ← euclideanNorm_sq_eq']
      have : δ ^ 2 ≤ euclideanNorm (w - y) ^ 2 := pow_le_pow_left₀ hδ.le hw 2
      have := mul_le_mul_of_nonneg_left this hα.le
      linarith
    have htinv : t⁻¹ ≤ ρ ^ 2 * t ^ (-(1 : ℝ) - 1) := by
      rw [show (-(1 : ℝ) - 1) = -2 by norm_num, Real.rpow_neg ht0.le, Real.rpow_two,
        ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : t⁻¹ * t ^ 2 = t := by field_simp
      rw [this]
      exact ht.2
    calc |P t w y| ≤ K * (t⁻¹ * Real.exp (-(α * euclideanSq (w - y) / 4 / t))) := h
      _ ≤ K * (ρ ^ 2 * t ^ (-(1 : ℝ) - 1) * Real.exp (-(b / t))) := by
          gcongr
      _ = _ := by ring
  have hI1 : |∫ t in Ioc 0 (ρ ^ 2), h t| ≤ 8 * K * ρ ^ 2 / (α * δ ^ 2) := by
    have hbdi : IntegrableOn (fun t : ℝ => 2 * (K * ρ ^ 2 *
        (t ^ (-(1 : ℝ) - 1) * Real.exp (-(b / t))))) (Ioi 0) :=
      (hgi.const_mul _).const_mul _
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Ioc 0 (ρ ^ 2), h t‖
        ≤ ∫ t in Ioc 0 (ρ ^ 2), 2 * (K * ρ ^ 2 * (t ^ (-(1 : ℝ) - 1) * Real.exp (-(b / t)))) := by
          refine norm_integral_le_of_norm_le (hbdi.mono_set Ioc_subset_Ioi_self) ?_
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
          rw [Real.norm_eq_abs, hh_def]
          refine (abs_sub _ _).trans ?_
          linarith [hsmall x hxy t ht, hsmall x' hx'y t ht]
      _ ≤ ∫ t in Ioi 0, 2 * (K * ρ ^ 2 * (t ^ (-(1 : ℝ) - 1) * Real.exp (-(b / t)))) := by
          refine setIntegral_mono_set hbdi ?_ Ioc_subset_Ioi_self.eventuallyLE
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
          have ht0 : (0 : ℝ) < t := ht
          positivity
      _ = 2 * (K * ρ ^ 2 * (Real.Gamma 1 * b ^ (-(1 : ℝ)))) := by
          rw [integral_const_mul, integral_const_mul, hgv]
      _ = 8 * K * ρ ^ 2 / (α * δ ^ 2) := by
          rw [Real.Gamma_one, Real.rpow_neg_one, hb_def]
          field_simp
          ring
  -- large times: Nash's Hölder estimate
  have hI2 : |∫ t in Ioi (ρ ^ 2), h t| ≤ KH / γ := by
    have hbdi : IntegrableOn (fun t : ℝ => KH * (ρ ^ 2) ^ γ * t ^ (-γ - 1)) (Ioi (ρ ^ 2)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hρ2).const_mul _
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in Ioi (ρ ^ 2), h t‖ ≤ ∫ t in Ioi (ρ ^ 2), KH * (ρ ^ 2) ^ γ * t ^ (-γ - 1) := by
          refine norm_integral_le_of_norm_le hbdi ?_
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
          have ht' : ρ ^ 2 < t := ht
          have ht0 : 0 < t := hρ2.trans ht'
          rw [Real.norm_eq_abs, hh_def]
          have hHt := hH t ρ x₀ y hρ ht'.le x hx x' hx'
          rw [rpow_neg_two_div_two] at hHt
          have heq : (ρ ^ 2 / t) ^ γ * t⁻¹ = (ρ ^ 2) ^ γ * t ^ (-γ - 1) := by
            rw [Real.div_rpow hρ2.le ht0.le, ← Real.rpow_neg_one t, div_eq_mul_inv,
              ← Real.rpow_neg ht0.le, mul_assoc, ← Real.rpow_add ht0]
            congr 2
          calc |P t x y - P t x' y| ≤ KH * (ρ ^ 2 / t) ^ γ * t⁻¹ := hHt
            _ = KH * (ρ ^ 2) ^ γ * t ^ (-γ - 1) := by rw [mul_assoc, heq, ← mul_assoc]
      _ = KH * (ρ ^ 2) ^ γ * (-(ρ ^ 2) ^ (-γ - 1 + 1) / (-γ - 1 + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hρ2]
      _ = KH / γ := by
          have hcancel : (ρ ^ 2) ^ γ * (ρ ^ 2) ^ (-γ) = 1 := by
            rw [← Real.rpow_add hρ2, add_neg_cancel, Real.rpow_zero]
          rw [show -γ - 1 + 1 = -γ by ring]
          field_simp
          linear_combination KH * hcancel
  rw [hdiff, hsplit]
  calc |(∫ t in Ioc 0 (ρ ^ 2), h t) + ∫ t in Ioi (ρ ^ 2), h t|
      ≤ |∫ t in Ioc 0 (ρ ^ 2), h t| + |∫ t in Ioi (ρ ^ 2), h t| := abs_add_le _ _
    _ ≤ _ := add_le_add hI1 hI2

/-- **The printed display, AKM.txt 20229-20243** (`d = 2`): for `y₀` with `r ≤ |y₀ - y|` (in
particular `y₀ ∈ B_{2r}(y) \ B_r(y)`), `osc_{B_{r/2}(y₀)} G(·, y) ≤ 8K/α + K_H/γ`. -/
theorem ellipticGreenOf_two_osc_ball_le {P : ℝ → Vec 2 → Vec 2 → ℝ} {α K γ KH : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hγ : 0 < γ) (hKH : 0 ≤ KH)
    (hcont : ContinuousOn (fun p : ℝ × Vec 2 × Vec 2 => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec 2, 0 ≤ P t x y)
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec 2, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    (hNA : NashAronsonUpperBound P α K) (hH : NashHolderOscillation P γ KH)
    {r : ℝ} (hr : 0 < r) {y y₀ : Vec 2} (hy₀ : r ≤ euclideanNorm (y₀ - y))
    {x x' : Vec 2} (hx : x ∈ ball y₀ (r / 2)) (hx' : x' ∈ ball y₀ (r / 2)) :
    |ellipticGreenOf P x y - ellipticGreenOf P x' y| ≤ 8 * K / α + KH / γ := by
  have hfar : ∀ {w : Vec 2}, w ∈ ball y₀ (r / 2) → r / 2 ≤ euclideanNorm (w - y) := by
    intro w hw
    have hw' : euclideanNorm (w - y₀) < r / 2 := hw
    have := euclideanNorm_sub_le_add y₀ w y
    rw [euclideanNorm_sub_comm_weight y₀ w] at this
    linarith
  have h := ellipticGreenOf_two_sub_le_of_ball hα hK hγ hKH hcont hnonneg hmass hNA hH
    (by positivity : 0 < r / 2) (by positivity : 0 < r / 2) hx hx' (hfar hx) (hfar hx')
  have he : 8 * K * (r / 2) ^ 2 / (α * (r / 2) ^ 2) = 8 * K / α := by
    field_simp
  rwa [he] at h

/-! ## (8.59) -/

/-- **(8.59)**, `d ≥ 2`: there is `C(d, α, K, γ, K_H, M)` such that for every parabolic Green
function `P` with the Nash–Aronson bound (8.47) (`α`, `K`) and Nash's Hölder estimate (`γ`, `K_H`),
every `y`, every
`r > 0` and all `x, x'` with `r ≤ |x - y|, |x' - y| ≤ M r`,
`|G(x, y) - G(x', y)| ≤ C r^{2-d}` for `G = ellipticGreenOf P`. With `M = 2` this is
`osc_{B_{2r}(y) \ B_r(y)} G(·, y) ≤ C r^{2-d}` (AKM.txt 20248-20252). For `d > 2` it is
`osc ≤ sup` and
(8.58); for `d = 2` it is the display on the ball `B_{2Mr}(y)` with `δ = r`. -/
theorem ellipticGreenOf_osc_annulus_le {Λ α K γ KH M : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hK : 0 ≤ K)
    (hγ : 0 < γ) (hKH : 0 ≤ KH) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP → NashAronsonUpperBound P α K →
      NashHolderOscillation P γ KH →
      ∀ (y : Vec d) (r : ℝ), 0 < r → ∀ x x' : Vec d,
        r ≤ euclideanNorm (x - y) → euclideanNorm (x - y) ≤ M * r →
        r ≤ euclideanNorm (x' - y) → euclideanNorm (x' - y) ≤ M * r →
        |ellipticGreenOf P x y - ellipticGreenOf P x' y| ≤ C * r ^ (2 - (d : ℝ)) := by
  set C₃ := K * Real.Gamma ((d : ℝ) / 2 - 1) * (α / 4) ^ (1 - (d : ℝ) / 2) with hC₃
  set C₂ := 32 * K * M ^ 2 / α + KH / γ with hC₂
  have hC₃0 : 0 ≤ C₃ := by
    have : 0 ≤ (d : ℝ) / 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have := Real.Gamma_nonneg_of_nonneg this
    positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₃ + C₂ + 1, by positivity, ?_⟩
  intro a P DxP DyP hP hNA hH y r hr x x' hx1 hx2 hx'1 hx'2
  have hrpow : 0 ≤ r ^ (2 - (d : ℝ)) := (Real.rpow_pos_of_pos hr _).le
  rcases hd.lt_or_eq with hd3 | hd2
  · have h := ellipticGreenOf_sub_le_of_two_lt hd3 hα hK hP.continuousOn hP.nonneg hNA hr hx1 hx'1
    have : C₃ * r ^ (2 - (d : ℝ)) ≤ (C₃ + C₂ + 1) * r ^ (2 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hrpow
    linarith
  · subst hd2
    have hr0 : r ^ (2 - ((2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hr0, mul_one]
    have hMr : 0 < M * r := by positivity
    have hball : ∀ {w : Vec 2}, euclideanNorm (w - y) ≤ M * r → w ∈ ball y (2 * M * r) := by
      intro w hw
      show euclideanNorm (w - y) < 2 * M * r
      linarith
    have h := ellipticGreenOf_two_sub_le_of_ball hα hK hγ hKH hP.continuousOn hP.nonneg
      hP.mass_fst hNA hH (by positivity : 0 < 2 * M * r) hr (hball hx2) (hball hx'2) hx1 hx'1
    have he : 8 * K * (2 * M * r) ^ 2 / (α * r ^ 2) = 32 * K * M ^ 2 / α := by
      field_simp
      ring
    rw [he] at h
    linarith

end QSH
