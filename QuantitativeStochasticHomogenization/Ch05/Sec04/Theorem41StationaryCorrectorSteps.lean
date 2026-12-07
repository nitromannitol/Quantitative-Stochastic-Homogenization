import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LargeScale
import QuantitativeStochasticHomogenization.AppC.BallLebesgueDifferentiation
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound

/-!
# Theorem 4.1, (4.5): a jointly measurable potential built from the gradient

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.1, Step 2, `d ≥ 3`: the candidate `φ_e − (φ_e)_∞` for the stationary corrector.
The potential `φ_e(a)` of the structure `Corrector` is fixed by `∇φ_e(a)` only up to an additive
constant, which need not depend measurably on `a`. Here a potential is rebuilt from the gradient
alone, as a jointly measurable function of `(a, x)`:

* `gradPotentialApprox g n y = (Φ(sₙ) ∗ f)(y) − (Φ(1) ∗ f)(0)`, `sₙ = 1/(n+2)`, through the
  increments `gradHeatIncrement g` of the heat calculus (C5), which only involve `g = ∇f`;
* its averages over the Euclidean balls `B_{r_k}(x)`, `r_k = 1/(k+2)`, converge as `n → ∞` for
  every `x` (`Φ(s) ∗ f → f` in `L²(B_ρ)`), and the limits, divided by `|B_{r_k}|`, converge as
  `k → ∞` to `f(x) − (Φ(1) ∗ f)(0)` at every Lebesgue point `x` of `f`
  (`HeatCalculusData.ae_gradPotential_eq`);
* each step is a limit of measurable functions (`StronglyMeasurable.limUnder`), so
  `(ω, x) ↦ gradPotential (G ω) x` is measurable when `(ω, x) ↦ G ω x` is
  (`measurable_gradPotential`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The scales -/

/-- The sequence `1/(n+2)`, used both for the heat times and for the radii. -/
private def invAddTwo (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem invAddTwo_pos (n : ℕ) : 0 < invAddTwo n := by
  unfold invAddTwo
  positivity

private theorem invAddTwo_lt_one (n : ℕ) : invAddTwo n < 1 := by
  unfold invAddTwo
  rw [div_lt_one (by positivity)]
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

private theorem tendsto_invAddTwo : Tendsto invAddTwo atTop (𝓝 0) := by
  unfold invAddTwo
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-! ## The approximations and their limits -/

/-- `(Φ(sₙ) ∗ f)(y) − (Φ(1) ∗ f)(0)`, `sₙ = 1/(n+2)`, written through the gradient `g` of `f`
alone (`HeatCalculusData.gradPotentialApprox_eq`). -/
def gradPotentialApprox (g : Vec d → Vec d) (n : ℕ) (y : Vec d) : ℝ :=
  gradHeatIncrement g (invAddTwo n / 2) (invAddTwo n) y -
    gradHeatIncrement g (invAddTwo n / 2) 1 0

/-- The integral of `gradPotentialApprox g n` over the Euclidean ball `B_{r_k}(x)`. -/
def gradBallApprox (g : Vec d → Vec d) (k n : ℕ) (x : Vec d) : ℝ :=
  ∫ y in ball x (invAddTwo k), gradPotentialApprox g n y

/-- The limit in `n` of `gradBallApprox g k n x` (`limUnder`). -/
def gradBallLimit (g : Vec d → Vec d) (k : ℕ) (x : Vec d) : ℝ :=
  limUnder atTop fun n => gradBallApprox g k n x

/-- **The potential rebuilt from the gradient**: the limit in `k` of `|B_{r_k}|⁻¹` times
`gradBallLimit g k x`. For a potential `f` of `g` with the heat calculus it is almost everywhere
`f − (Φ(1) ∗ f)(0)` (`HeatCalculusData.ae_gradPotential_eq`). -/
def gradPotential (g : Vec d → Vec d) (x : Vec d) : ℝ :=
  limUnder atTop fun k =>
    (volume.real (ball (0 : Vec d) (invAddTwo k)))⁻¹ * gradBallLimit g k x

/-! ## Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → Vec d}

theorem measurable_gradPotentialApprox (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (n : ℕ) : Measurable fun p : Ω × Vec d => gradPotentialApprox (G p.1) n p.2 := by
  have h1 := measurable_gradHeatIncrement hG (invAddTwo n / 2) (invAddTwo n)
  have h0 : Measurable fun p : Ω × Vec d => (p.1, (0 : Vec d)) :=
    measurable_fst.prodMk measurable_const
  have h2 := (measurable_gradHeatIncrement hG (invAddTwo n / 2) 1).comp h0
  exact h1.sub h2

theorem measurable_gradBallApprox (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (k n : ℕ) : Measurable fun p : Ω × Vec d => gradBallApprox (G p.1) k n p.2 := by
  have hM := measurable_gradPotentialApprox hG n
  have hset : MeasurableSet {q : (Ω × Vec d) × Vec d |
      euclideanNorm (q.2 - q.1.2) < invAddTwo k} :=
    measurableSet_lt ((continuous_euclideanNorm'.measurable).comp
      (measurable_snd.sub (measurable_snd.comp measurable_fst))) measurable_const
  have hF : Measurable fun q : (Ω × Vec d) × Vec d =>
      {q : (Ω × Vec d) × Vec d | euclideanNorm (q.2 - q.1.2) < invAddTwo k}.indicator
        (fun q => gradPotentialApprox (G q.1.1) n q.2) q :=
    (hM.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator hset
  have hI := (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable
  convert hI using 1
  funext p
  simp only [gradBallApprox]
  rw [← integral_indicator (measurableSet_ball p.2 _)]
  rfl

theorem measurable_gradBallLimit (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (k : ℕ) :
    Measurable fun p : Ω × Vec d => gradBallLimit (G p.1) k p.2 :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : Ω × Vec d) => gradBallApprox (G p.1) k n p.2)
    fun n => (measurable_gradBallApprox hG k n).stronglyMeasurable).measurable

/-- **Joint measurability of the rebuilt potential**: if `(ω, y) ↦ G ω y` is measurable, so is
`(ω, x) ↦ gradPotential (G ω) x`. -/
theorem measurable_gradPotential (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) :
    Measurable fun p : Ω × Vec d => gradPotential (G p.1) p.2 :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun k (p : Ω × Vec d) =>
      (volume.real (ball (0 : Vec d) (invAddTwo k)))⁻¹ * gradBallLimit (G p.1) k p.2)
    fun k => ((measurable_gradBallLimit hG k).const_mul _).stronglyMeasurable).measurable

end Measurability

/-! ## Identification with the potential -/

namespace HeatCalculusData

variable {f : Vec d → ℝ} {g : Vec d → Vec d}

theorem gradPotentialApprox_eq (H : HeatCalculusData f g) (n : ℕ) (y : Vec d) :
    gradPotentialApprox g n y = heatSmooth (invAddTwo n) f y - heatSmooth 1 f 0 := by
  have h0 := invAddTwo_pos n
  have h1 := invAddTwo_lt_one n
  unfold gradPotentialApprox
  rw [← H.heatSmooth_sub_heatSmooth_eq (by linarith) (by linarith) y,
    ← H.heatSmooth_sub_heatSmooth_eq (by linarith) (by linarith) 0]
  ring

/-- For every `k` and `x`, `∫_{B_{r_k}(x)} (Φ(sₙ) ∗ f − (Φ(1) ∗ f)(0)) → ∫_{B_{r_k}(x)} (f −
(Φ(1) ∗ f)(0))`: `Φ(s) ∗ f → f` in `L²(B_ρ)`, hence in `L¹(B_{r_k}(x))`. -/
theorem tendsto_gradBallApprox (H : HeatCalculusData f g) (k : ℕ) (x : Vec d) :
    Tendsto (fun n => gradBallApprox g k n x) atTop
      (𝓝 (∫ y in ball x (invAddTwo k), (f y - heatSmooth 1 f 0))) := by
  set c := heatSmooth 1 f 0 with hc
  set r := invAddTwo k with hr
  set ρ := euclideanNorm x + 1 with hρdef
  have hρ : 0 < ρ := by have := euclideanNorm_nonneg x; linarith
  have hsub : ball x r ⊆ ball 0 ρ := by
    intro y hy
    have hy' : euclideanNorm (y - x) < r := hy
    have h1 := euclideanNorm_sub_le_add y x 0
    have hr1 := invAddTwo_lt_one k
    show euclideanNorm (y - 0) < ρ
    rw [sub_zero] at h1 ⊢
    rw [sub_zero] at h1
    linarith
  set μ := (volume : Measure (Vec d)).restrict (ball 0 ρ) with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_ball_lt_top 0 ρ).ne
  have hfB : IntegrableOn f (ball x r) :=
    IntegrableOn.mono_set ((H.memLp_ball ρ hρ).integrable one_le_two) hsub
  have hsB : ∀ n, IntegrableOn (heatSmooth (invAddTwo n) f) (ball x r) := fun n =>
    IntegrableOn.mono_set ((H.memLp_heatSmooth_ball (invAddTwo_pos n) hρ).integrable one_le_two)
      hsub
  have hcB : IntegrableOn (fun _ : Vec d => c) (ball x r) :=
    integrableOn_const (volume_ball_lt_top x r).ne
  set D : ℕ → Vec d → ℝ := fun n y => heatSmooth (invAddTwo n) f y - f y with hD
  have heq : ∀ n, gradBallApprox g k n x - ∫ y in ball x r, (f y - c) =
      ∫ y in ball x r, D n y := by
    intro n
    have e1 : gradBallApprox g k n x = ∫ y in ball x r, (heatSmooth (invAddTwo n) f y - c) := by
      unfold gradBallApprox
      exact integral_congr_ae (Eventually.of_forall fun y => H.gradPotentialApprox_eq n y)
    rw [e1, ← integral_sub (f := fun y => heatSmooth (invAddTwo n) f y - c)
      (g := fun y => f y - c) ((hsB n).sub hcB) (hfB.sub hcB)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hD]
    ring
  have hL2 := H.tendsto_eLpNorm_heatSmooth_sub hρ invAddTwo_pos tendsto_invAddTwo
  set κ : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hκ
  have hκt : κ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    exact measure_ne_top μ _
  have hB : Tendsto (fun n => eLpNorm (D n) 2 μ * κ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hL2 (Or.inr hκt)
    rwa [zero_mul] at h
  have hle : ∀ n, ‖∫ y in ball x r, D n y‖ₑ ≤ eLpNorm (D n) 2 μ * κ := by
    intro n
    have hDm : AEStronglyMeasurable (D n) μ :=
      ((H.memLp_heatSmooth_ball (invAddTwo_pos n) hρ).sub (H.memLp_ball ρ hρ)).aestronglyMeasurable
    calc ‖∫ y in ball x r, D n y‖ₑ ≤ ∫⁻ y in ball x r, ‖D n y‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ‖D n y‖ₑ ∂μ := lintegral_mono_set hsub
      _ = eLpNorm (D n) 1 μ := (eLpNorm_one_eq_lintegral_enorm hDm).symm
      _ ≤ eLpNorm (D n) 2 μ * κ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hDm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [heq]
  have hB' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
  rw [ENNReal.toReal_zero] at hB'
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hB'
  filter_upwards [hB.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with n hn
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (ne_top_of_lt hn) (hle n)

/-- **The rebuilt potential is the potential up to a constant**: for a potential `f` of `g` with
the heat calculus, `gradPotential g = f − (Φ(1) ∗ f)(0)` almost everywhere (Lebesgue
differentiation on Euclidean balls). -/
theorem ae_gradPotential_eq (hd : 0 < d) (H : HeatCalculusData f g) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), gradPotential g x = f x - heatSmooth 1 f 0 := by
  have hloc : LocallyIntegrable f volume :=
    locallyIntegrableOn_univ.mp (H.weak_gradient ⟨0, hd⟩).1
  filter_upwards [ae_tendsto_ballAverage_abs_sub hloc] with x hx
  set c := heatSmooth 1 f 0 with hc
  have hlim : ∀ k, gradBallLimit g k x = ∫ y in ball x (invAddTwo k), (f y - c) :=
    fun k => (H.tendsto_gradBallApprox k x).limUnder_eq
  have hr : Tendsto invAddTwo atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_invAddTwo
      (Eventually.of_forall invAddTwo_pos)
  have hx' := hx.comp hr
  have hT : Tendsto (fun k => (volume.real (ball (0 : Vec d) (invAddTwo k)))⁻¹ *
      gradBallLimit g k x) atTop (𝓝 (f x - c)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hx'
    set r := invAddTwo k with hr
    have hr0 : 0 < r := invAddTwo_pos k
    have hV : volume.real (ball (0 : Vec d) r) = volume.real (ball x r) := by
      rw [volume_real_ball_eq_mul 0 hr0, volume_real_ball_eq_mul x hr0]
    have hVpos := volume_real_ball_pos x hr0
    have hfin : volume (ball x r) ≠ ⊤ := (volume_ball_lt_top x r).ne
    have hfB : IntegrableOn f (ball x r) :=
      (hloc.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
        (ball_subset_closedBall x r)
    have hcB : ∀ κ : ℝ, IntegrableOn (fun _ : Vec d => κ) (ball x r) :=
      fun κ => integrableOn_const hfin
    have e1 : ∫ y in ball x r, (f y - c) = (∫ y in ball x r, f y) - volume.real (ball x r) * c := by
      rw [integral_sub hfB (hcB c), setIntegral_const, smul_eq_mul]
    have e2 : ∫ y in ball x r, (f y - f x) =
        (∫ y in ball x r, f y) - volume.real (ball x r) * f x := by
      rw [integral_sub hfB (hcB (f x)), setIntegral_const, smul_eq_mul]
    have e3 : (volume.real (ball x r))⁻¹ * ((∫ y in ball x r, f y) -
        volume.real (ball x r) * c) - (f x - c) =
        (volume.real (ball x r))⁻¹ * ∫ y in ball x r, (f y - f x) := by
      rw [e2]
      field_simp
      ring
    show ‖(volume.real (ball (0 : Vec d) r))⁻¹ * gradBallLimit g k x - (f x - c)‖ ≤
      ⨍ y in ball x r, |f y - f x|
    rw [hlim k, hV, e1, e3, setAverage_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hVpos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hVpos).le
    exact abs_integral_le_integral_abs
  exact hT.limUnder_eq

end HeatCalculusData

end QSH
