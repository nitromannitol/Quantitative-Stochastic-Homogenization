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
many such balls") as printed: two points of the annulus `r ≤ |x - y| ≤ M r` are joined by a chain
of at most `3(⌊16M⌋ + 1)` balls `B_{r/2}(y_i)` with centres in the annulus, consecutive ones
intersecting (a radial segment and at most two arcs of a circle), and the display bounds the
oscillation on each ball (`ellipticGreenOf_two_sub_le_of_annulus`). Filled gap: the book does not
construct the chain.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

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

/-! ## The covering step of (8.59) in `d = 2`: chains of balls `B_{r/2}` in the annulus -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- **Chaining.** If consecutive points of `z 0, …, z N` are at distance `< r/2`, the earlier
one outside `B_r`, and `h` changes by at most `C₀` between such points, then
`|h (z 0) - h (z N)| ≤ N C₀`. -/
private theorem abs_sub_le_of_chain {h : E → ℝ} {r C₀ : ℝ}
    (hstep : ∀ v v' : E, r ≤ ‖v‖ → ‖v' - v‖ < r / 2 → |h v - h v'| ≤ C₀)
    (z : ℕ → E) (N : ℕ) (hz : ∀ k < N, r ≤ ‖z k‖ ∧ ‖z (k + 1) - z k‖ < r / 2) :
    |h (z 0) - h (z N)| ≤ N * C₀ := by
  have htel : h (z 0) - h (z N) = ∑ k ∈ Finset.range N, (h (z k) - h (z (k + 1))) :=
    (Finset.sum_range_sub' (fun k => h (z k)) N).symm
  rw [htel]
  calc |∑ k ∈ Finset.range N, (h (z k) - h (z (k + 1)))|
      ≤ ∑ k ∈ Finset.range N, |h (z k) - h (z (k + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, C₀ := Finset.sum_le_sum fun k hk => by
        have hk' := Finset.mem_range.1 hk
        exact hstep _ _ (hz k hk').1 (hz k hk').2
    _ = N * C₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [InnerProductSpace ℝ E] in
/-- **Chaining along a path.** For an `L`-Lipschitz path `γ : [0, 1] → E` outside `B_r` and
`2L < N r`, the points `γ(k/N)` form a chain of the previous lemma. -/
private theorem abs_sub_le_of_path {h : E → ℝ} {r C₀ L : ℝ}
    (hstep : ∀ v v' : E, r ≤ ‖v‖ → ‖v' - v‖ < r / 2 → |h v - h v'| ≤ C₀)
    (γ : ℝ → E) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t‖)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ s - γ t‖ ≤ L * |s - t|)
    {N : ℕ} (hN : 2 * L < N * r) :
    |h (γ 0) - h (γ 1)| ≤ N * C₀ := by
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have h01 := hL 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
      norm_num at hN h01
      linarith [norm_nonneg (γ 0 - γ 1)]
    · exact_mod_cast h0
  have hmem : ∀ k : ℕ, k ≤ N → (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hk)⟩
  have h := abs_sub_le_of_chain hstep (fun k => γ ((k : ℝ) / N)) N fun k hk => by
    refine ⟨hγ _ (hmem k hk.le), ?_⟩
    have hle := hL _ (hmem (k + 1) hk) _ (hmem k hk.le)
    have hdiff : |((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N| = 1 / N := by
      rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left,
        abs_of_pos (by positivity)]
    rw [hdiff] at hle
    calc ‖γ (((k + 1 : ℕ) : ℝ) / N) - γ ((k : ℝ) / N)‖ ≤ L * (1 / N) := hle
      _ < r / 2 := by
        rw [mul_one_div, div_lt_iff₀ hNpos]
        linarith
  simpa [Nat.cast_zero, zero_div, div_self hNpos.ne'] using h

/-- The normalization `v ↦ (R/|v|) v` is `2R/m`-Lipschitz on `{|v| ≥ m}`. -/
private theorem norm_normalize_sub_le {R m : ℝ} (hR : 0 ≤ R) (hm : 0 < m) {v w : E}
    (hv : m ≤ ‖v‖) (hw : m ≤ ‖w‖) :
    ‖(R / ‖v‖) • v - (R / ‖w‖) • w‖ ≤ 2 * R / m * ‖v - w‖ := by
  have hv0 : 0 < ‖v‖ := hm.trans_le hv
  have hw0 : 0 < ‖w‖ := hm.trans_le hw
  have hsplit : (R / ‖v‖) • v - (R / ‖w‖) • w =
      (R / ‖v‖) • (v - w) + (R * (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖)) • w := by
    have hc : R / ‖v‖ - R / ‖w‖ = R * (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖) := by
      rw [div_sub_div _ _ hv0.ne' hw0.ne']
      ring
    rw [← hc, smul_sub, sub_smul]
    abel
  have h1 : ‖(R / ‖v‖) • (v - w)‖ = R / ‖v‖ * ‖v - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hv0.le)]
  have h2 : ‖(R * (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖)) • w‖ ≤ R / ‖v‖ * ‖v - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR,
      abs_of_pos (mul_pos hv0 hw0)]
    have hd : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v w
    calc R * |‖w‖ - ‖v‖| / (‖v‖ * ‖w‖) * ‖w‖ = R / ‖v‖ * |‖w‖ - ‖v‖| := by
          field_simp
      _ ≤ R / ‖v‖ * ‖v - w‖ := mul_le_mul_of_nonneg_left hd (div_nonneg hR hv0.le)
  have h3 : R / ‖v‖ ≤ R / m := div_le_div_of_nonneg_left hR hm hv
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (v - w))
  rw [hsplit]
  calc ‖(R / ‖v‖) • (v - w) + (R * (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖)) • w‖
      ≤ ‖(R / ‖v‖) • (v - w)‖ + ‖(R * (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖)) • w‖ := norm_add_le _ _
    _ ≤ R / m * ‖v - w‖ + R / m * ‖v - w‖ := by linarith
    _ = 2 * R / m * ‖v - w‖ := by ring

/-- **The arc.** For `|A| = |B| = R ≥ r` with `⟨A, B⟩ ≥ 0`, the path `(R/|w_t|) w_t`,
`w_t = A + t (B - A)`, lies on the sphere of radius `R` and is `8R`-Lipschitz; so
`|h A - h B| ≤ N C₀` when `16 R < N r`. -/
private theorem abs_sub_le_of_arc {h : E → ℝ} {r C₀ : ℝ} (hr : 0 < r)
    (hstep : ∀ v v' : E, r ≤ ‖v‖ → ‖v' - v‖ < r / 2 → |h v - h v'| ≤ C₀)
    {R : ℝ} (hrR : r ≤ R) {A B : E} (hA : ‖A‖ = R) (hB : ‖B‖ = R) (hAB : 0 ≤ ⟪A, B⟫)
    {N : ℕ} (hN : 16 * R < N * r) :
    |h A - h B| ≤ N * C₀ := by
  have hR : 0 < R := hr.trans_le hrR
  set w : ℝ → E := fun t => A + t • (B - A) with hw_def
  have hwlow : ∀ t ∈ Icc (0 : ℝ) 1, R / 2 ≤ ‖w t‖ := by
    intro t ht
    have he : w t = (1 - t) • A + t • B := by
      simp only [hw_def, smul_sub, sub_smul, one_smul]
      abel
    have hsq : ‖w t‖ ^ 2 = (1 - t) ^ 2 * R ^ 2 + t ^ 2 * R ^ 2 + 2 * (t * (1 - t)) * ⟪A, B⟫ := by
      rw [he, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hA, hB, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have hge : (R / 2) ^ 2 ≤ ‖w t‖ ^ 2 := by
      rw [hsq]
      have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
      nlinarith [mul_nonneg h1 hAB, mul_nonneg (sq_nonneg (2 * t - 1)) (sq_nonneg R)]
    nlinarith [norm_nonneg (w t)]
  set γ : ℝ → E := fun t => (R / ‖w t‖) • w t with hγ_def
  have hγnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = R := by
    intro t ht
    have hpos : 0 < ‖w t‖ := (half_pos hR).trans_le (hwlow t ht)
    rw [hγ_def, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hpos.le),
      div_mul_cancel₀ R hpos.ne']
  have hBA : ‖B - A‖ ≤ 2 * R := by
    calc ‖B - A‖ ≤ ‖B‖ + ‖A‖ := norm_sub_le B A
      _ = 2 * R := by rw [hA, hB]; ring
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ s - γ t‖ ≤ 8 * R * |s - t| := by
    intro s hs t ht
    have h := norm_normalize_sub_le hR.le (half_pos hR) (hwlow s hs) (hwlow t ht)
    have hst : w s - w t = (s - t) • (B - A) := by
      simp only [hw_def, sub_smul]
      abel
    rw [hst, norm_smul, Real.norm_eq_abs] at h
    calc ‖γ s - γ t‖ ≤ 2 * R / (R / 2) * (|s - t| * ‖B - A‖) := h
      _ = 4 * (|s - t| * ‖B - A‖) := by field_simp; ring
      _ ≤ 4 * (|s - t| * (2 * R)) := by gcongr
      _ = 8 * R * |s - t| := by ring
  have h := abs_sub_le_of_path hstep γ (fun t ht => (hγnorm t ht).symm ▸ hrR) hlip
    (by linarith : 2 * (8 * R) < N * r)
  have h0 : γ 0 = A := by
    rw [hγ_def]
    simp only [hw_def, zero_smul, add_zero, hA]
    rw [div_self hR.ne', one_smul]
  have h1 : γ 1 = B := by
    rw [hγ_def]
    simp only [hw_def, one_smul, add_sub_cancel, hB]
    rw [div_self hR.ne', one_smul]
  rwa [h0, h1] at h

/-- **The radial segment.** For `r ≤ |A|, R ≤ M r`, the segment from `A` to `(R/|A|) A` stays
outside `B_r`; so `|h A - h ((R/|A|) A)| ≤ N C₀` when `2 M < N`. -/
private theorem abs_sub_le_of_radial {h : E → ℝ} {r C₀ M : ℝ} (hr : 0 < r)
    (hstep : ∀ v v' : E, r ≤ ‖v‖ → ‖v' - v‖ < r / 2 → |h v - h v'| ≤ C₀)
    {A : E} {R : ℝ} (hA1 : r ≤ ‖A‖) (hA2 : ‖A‖ ≤ M * r) (hR1 : r ≤ R) (hR2 : R ≤ M * r)
    {N : ℕ} (hN : 2 * M < N) :
    |h A - h ((R / ‖A‖) • A)| ≤ N * C₀ := by
  have hA0 : 0 < ‖A‖ := hr.trans_le hA1
  set c := R / ‖A‖ with hc
  set γ : ℝ → E := fun t => ((1 - t) + t * c) • A with hγ_def
  have hcA : c * ‖A‖ = R := div_mul_cancel₀ R hA0.ne'
  have hc0 : 0 ≤ c := div_nonneg (hr.le.trans hR1) hA0.le
  have hγnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = (1 - t) * ‖A‖ + t * R := by
    intro t ht
    have hnn : 0 ≤ (1 - t) + t * c := by nlinarith [ht.1, ht.2]
    rw [hγ_def, norm_smul, Real.norm_of_nonneg hnn, ← hcA]
    ring
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ s - γ t‖ ≤ (M * r) * |s - t| := by
    intro s _ t _
    have he : γ s - γ t = ((s - t) * (c - 1)) • A := by
      simp only [hγ_def, ← sub_smul]
      congr 1
      ring
    have hk : |(s - t) * (c - 1)| * ‖A‖ = |s - t| * |R - ‖A‖| := by
      rw [abs_mul, mul_assoc, ← abs_of_pos hA0, ← abs_mul, abs_of_pos hA0, sub_mul, hcA,
        one_mul]
    have hRA : |R - ‖A‖| ≤ M * r := by
      rw [abs_le]
      constructor <;> linarith
    rw [he, norm_smul, Real.norm_eq_abs, hk]
    calc |s - t| * |R - ‖A‖| ≤ |s - t| * (M * r) := mul_le_mul_of_nonneg_left hRA (abs_nonneg _)
      _ = M * r * |s - t| := by ring
  have h := abs_sub_le_of_path hstep γ
    (fun t ht => by rw [hγnorm t ht]; nlinarith [ht.1, ht.2]) hlip
    (by nlinarith : 2 * (M * r) < N * r)
  have h0 : γ 0 = A := by simp [hγ_def]
  have h1 : γ 1 = c • A := by simp [hγ_def]
  rwa [h0, h1] at h

end Chain

/-- **The annulus in the plane.** In `ℝ²`, if `h` changes by at most `C₀` between points at
distance `< r/2`, the first one outside `B_r`, then `|h A - h B| ≤ 3 N C₀` for `A`, `B` in the
annulus `r ≤ |·| ≤ M r`, `N = ⌊16 M⌋ + 1`: a radial segment to the circle of radius `|B|` and at
most two arcs of it, cut into steps of length `< r/2`. -/
private theorem abs_sub_le_of_annulus_two {h : EuclideanSpace ℝ (Fin 2) → ℝ} {r C₀ M : ℝ}
    (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hM : 1 ≤ M)
    (hstep : ∀ v v' : EuclideanSpace ℝ (Fin 2), r ≤ ‖v‖ → ‖v' - v‖ < r / 2 →
      |h v - h v'| ≤ C₀)
    {A B : EuclideanSpace ℝ (Fin 2)} (hA1 : r ≤ ‖A‖) (hA2 : ‖A‖ ≤ M * r) (hB1 : r ≤ ‖B‖)
    (hB2 : ‖B‖ ≤ M * r) :
    |h A - h B| ≤ 3 * ((⌊16 * M⌋₊ : ℝ) + 1) * C₀ := by
  set N : ℕ := ⌊16 * M⌋₊ + 1 with hN_def
  have hN : 16 * M < N := by
    rw [hN_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hNcast : ((⌊16 * M⌋₊ : ℝ) + 1) = N := by rw [hN_def, Nat.cast_add, Nat.cast_one]
  rw [hNcast]
  set R := ‖B‖ with hR_def
  have hR : 0 < R := hr.trans_le hB1
  have hA0 : 0 < ‖A‖ := hr.trans_le hA1
  set A' := (R / ‖A‖) • A with hA'_def
  have hA'n : ‖A'‖ = R := by
    rw [hA'_def, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hA0.le),
      div_mul_cancel₀ R hA0.ne']
  have h1 := abs_sub_le_of_radial hr hstep hA1 hA2 hB1 hB2 (by linarith : 2 * M < N)
  have hNr : 16 * R < N * r := by nlinarith
  have hNC : 0 ≤ (N : ℝ) * C₀ := by positivity
  have h2 : |h A' - h B| ≤ 2 * (N * C₀) := by
    by_cases hAB : 0 ≤ ⟪A', B⟫
    · have := abs_sub_le_of_arc hr hstep hB1 hA'n rfl hAB hNr
      linarith
    · -- a quarter turn of `A'`
      set J : EuclideanSpace ℝ (Fin 2) := !₂[-(A' 1), A' 0] with hJ_def
      have hJn : ‖J‖ = R := by
        rw [← hA'n, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [hJ_def, Fin.sum_univ_two]
        ring
      have hJi : ⟪A', J⟫ = 0 := by
        rw [hJ_def, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RCLike.inner_apply, conj_trivial]
        ring
      obtain ⟨C, hCn, hAC, hCB⟩ : ∃ C : EuclideanSpace ℝ (Fin 2), ‖C‖ = R ∧ 0 ≤ ⟪A', C⟫ ∧
          0 ≤ ⟪C, B⟫ := by
        by_cases hJB : 0 ≤ ⟪J, B⟫
        · exact ⟨J, hJn, hJi.ge, hJB⟩
        · refine ⟨-J, by rw [norm_neg, hJn], by rw [inner_neg_right, hJi, neg_zero], ?_⟩
          rw [inner_neg_left]
          linarith
      have h3 := abs_sub_le_of_arc hr hstep hB1 hA'n hCn hAC hNr
      have h4 := abs_sub_le_of_arc hr hstep hB1 hCn rfl hCB hNr
      calc |h A' - h B| = |(h A' - h C) + (h C - h B)| := by ring_nf
        _ ≤ |h A' - h C| + |h C - h B| := abs_add_le _ _
        _ ≤ 2 * (N * C₀) := by linarith
  calc |h A - h B| = |(h A - h A') + (h A' - h B)| := by ring_nf
    _ ≤ |h A - h A'| + |h A' - h B| := abs_add_le _ _
    _ ≤ 3 * N * C₀ := by linarith

/-- **The covering step of (8.59), `d = 2`** (AKM.txt 20248-20252): for `x, x'` in the annulus
`r ≤ |· - y| ≤ M r`, `|G(x, y) - G(x', y)| ≤ 3(⌊16M⌋ + 1)(8K/α + K_H/γ)`. The two points are
joined by a chain of at most `3(⌊16M⌋ + 1)` balls `B_{r/2}(y_i)` with centres in the annulus,
consecutive ones intersecting, and the display (`ellipticGreenOf_two_osc_ball_le`) bounds the
oscillation on each. -/
theorem ellipticGreenOf_two_sub_le_of_annulus {P : ℝ → Vec 2 → Vec 2 → ℝ} {α K γ KH M : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hγ : 0 < γ) (hKH : 0 ≤ KH) (hM : 1 ≤ M)
    (hcont : ContinuousOn (fun p : ℝ × Vec 2 × Vec 2 => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hnonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec 2, 0 ≤ P t x y)
    (hmass : ∀ t : ℝ, 0 < t → ∀ y : Vec 2, ∫⁻ x, ENNReal.ofReal |P t x y| = 1)
    (hNA : NashAronsonUpperBound P α K) (hH : NashHolderOscillation P γ KH)
    {r : ℝ} (hr : 0 < r) {y x x' : Vec 2}
    (hx1 : r ≤ euclideanNorm (x - y)) (hx2 : euclideanNorm (x - y) ≤ M * r)
    (hx'1 : r ≤ euclideanNorm (x' - y)) (hx'2 : euclideanNorm (x' - y) ≤ M * r) :
    |ellipticGreenOf P x y - ellipticGreenOf P x' y| ≤
      3 * ((⌊16 * M⌋₊ : ℝ) + 1) * (8 * K / α + KH / γ) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => ellipticGreenOf P (WithLp.ofLp v + y) y
    with hg_def
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), euclideanNorm (WithLp.ofLp v) = ‖v‖ := by
    intro v
    rw [euclideanNorm_eq_norm, WithLp.toLp_ofLp]
  have hstep : ∀ v v' : EuclideanSpace ℝ (Fin 2), r ≤ ‖v‖ → ‖v' - v‖ < r / 2 →
      |g v - g v'| ≤ 8 * K / α + KH / γ := by
    intro v v' hv hvv'
    refine ellipticGreenOf_two_osc_ball_le hα hK hγ hKH hcont hnonneg hmass hNA hH hr
      (y₀ := WithLp.ofLp v + y) ?_ ?_ ?_
    · rw [add_sub_cancel_right, hnorm]
      exact hv
    · show euclideanNorm (WithLp.ofLp v + y - (WithLp.ofLp v + y)) < r / 2
      rw [sub_self, ← WithLp.ofLp_zero 2, hnorm, norm_zero]
      positivity
    · show euclideanNorm (WithLp.ofLp v' + y - (WithLp.ofLp v + y)) < r / 2
      rw [add_sub_add_right_eq_sub, ← WithLp.ofLp_sub, hnorm]
      exact hvv'
  have hC₀ : 0 ≤ 8 * K / α + KH / γ := by positivity
  have hpt : ∀ z : Vec 2, WithLp.ofLp (WithLp.toLp 2 (z - y)) + y = z := by
    intro z
    rw [WithLp.ofLp_toLp, sub_add_cancel]
  have hn : ∀ z : Vec 2, ‖WithLp.toLp 2 (z - y)‖ = euclideanNorm (z - y) := fun z =>
    (euclideanNorm_eq_norm _).symm
  have h := abs_sub_le_of_annulus_two hr hC₀ hM hstep (A := WithLp.toLp 2 (x - y))
    (B := WithLp.toLp 2 (x' - y)) (by rw [hn]; exact hx1) (by rw [hn]; exact hx2)
    (by rw [hn]; exact hx'1) (by rw [hn]; exact hx'2)
  simpa only [hg_def, hpt] using h

/-! ## (8.59) -/

/-- **(8.59)**, `d ≥ 2`: there is `C(d, α, K, γ, K_H, M)` such that for every parabolic Green
function `P` with the Nash–Aronson bound (8.47) (`α`, `K`) and Nash's Hölder estimate (`γ`, `K_H`),
every `y`, every
`r > 0` and all `x, x'` with `r ≤ |x - y|, |x' - y| ≤ M r`,
`|G(x, y) - G(x', y)| ≤ C r^{2-d}` for `G = ellipticGreenOf P`. With `M = 2` this is
`osc_{B_{2r}(y) \ B_r(y)} G(·, y) ≤ C r^{2-d}` (AKM.txt 20248-20252). For `d > 2` it is
`osc ≤ sup` and
(8.58); for `d = 2` it is the display on balls `B_{r/2}(y_i)` chained across the annulus
(`ellipticGreenOf_two_sub_le_of_annulus`). -/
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
  set C₂ := 3 * ((⌊16 * M⌋₊ : ℝ) + 1) * (8 * K / α + KH / γ) with hC₂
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
    have h := ellipticGreenOf_two_sub_le_of_annulus hα hK hγ hKH hM hP.continuousOn hP.nonneg
      hP.mass_fst hNA hH hr hx1 hx2 hx'1 hx'2
    linarith

end QSH
