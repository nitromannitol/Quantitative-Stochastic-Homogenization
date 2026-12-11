import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatKernelMass

/-!
# Space-time `L¹` bounds of `∇_yP` from (E.8)

Library FILL for `semigroupSolution_regular_statement` (batch b16, AKM.txt 21516–21526), first
piece. The solution (9.2) of (9.1), `u(t, x) = -∫ g(y) · ∇_yP(t, x, y) dy`, is controlled through
space-time integrals of `∇_yP`. These come from the bound (E.8) of Proposition E.1 on backward
cylinders, `r ‖∇_yP(·, x, ·)‖_{L̲²(Q_r(t, y))} ≤ C t^{-d/2} exp(-α|x - y|²/(4t))` for
`r ≤ √t/2` (`HasGradYCylinderBound`), by Hölder's inequality and an average over the centers of the
cylinders:

* `lintegral_gradY_cylinder_le`:
  `∫_{Q_r(t, y)} |∇_yP(·, x, ·)| ≤ |B₁| r^{d+1} C t^{-d/2} e^{-α|x-y|²/(4t)}`;
* `lintegral_gradY_slab_le`: on the slab `ℝ^d × (3t/4, t)`, a bound uniform in `x`;
* `lintegral_lintegral_gradY_cylinder_le`: integrated in the first variable `x` over `ℝ^d`, a
  bound uniform in the center `y` of the cylinder.

The kernel is that of one coefficient field. Nothing here uses the equation.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace SemigroupRegularity

variable {d : ℕ}

/-- **The bound (E.8) for `∇_yP`** (AKM.txt 30204–30258, Proposition E.1) with constants `C`, `α`,
for one kernel `DyG t x y = ∇_yP(t, x, y)`: for every `t > 0`, `x, y` and `r ∈ (0, √t/2]`,
`r ‖∇_yP(·, x, ·)‖_{L̲²(Q_r(t, y))} ≤ C t^{-d/2} exp(-α|x - y|²/(4t))`. This is the second term of
(E.8); `greenBounds_of_propositionE1` gives it for every parabolic Green function. -/
def HasGradYCylinderBound (DyG : ℝ → Vec d → Vec d → Vec d) (C α : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x y : Vec d, ∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
    ENNReal.ofReal r * spaceTimeMeanLpNorm (backwardCylinder y t r) 2
        (fun z => euclideanNorm (DyG z.2 x z.1)) ≤
      ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))

/-! ## Balls and cylinders -/

/-- The ball of `Vec d` (Euclidean norm) is measurable. -/
theorem measurableSet_ball' (y : Vec d) (r : ℝ) : MeasurableSet (ball y r) :=
  measurableSet_lt
    (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).measurable
    measurable_const

/-- `|B_r(y)| = r^d |B₁|`. -/
private theorem volume_ball_eq_unit (y : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball y r) = ENNReal.ofReal (r ^ d) * volume (PDE.euclideanBall (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall y hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos y hr]

/-- `|Q_r(t, y)| = r^{d+2} |B₁|`. -/
private theorem volume_backwardCylinder_eq (y : Vec d) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (backwardCylinder y t r) =
      ENNReal.ofReal (r ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) := by
  rw [backwardCylinder, Measure.volume_eq_prod, Measure.prod_prod, volume_ball_eq_unit y hr,
    Real.volume_Ioo, sub_sub_cancel, pow_add, ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Average over the centers of balls**: for a measurable `F ≥ 0` on `ℝ^d × ℝ` and a measurable
set of times `S`, `∫_{ℝ^d} ∫_{B_r(y) × S} F dy = |B_r| ∫_{ℝ^d × S} F` (Tonelli: a point `z` lies in
`B_r(y)` exactly for `y ∈ B_r(z)`). -/
theorem lintegral_average_balls {r : ℝ} (hr : 0 < r) {S : Set ℝ} (hS : MeasurableSet S)
    {F : Vec d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y : Vec d, ∫⁻ z in ball y r ×ˢ S, F z =
      volume (ball (0 : Vec d) r) * ∫⁻ z in univ ×ˢ S, F z := by
  set A : Set (Vec d × (Vec d × ℝ)) := {p | p.2 ∈ ball p.1 r ×ˢ S} with hA
  have hAm : MeasurableSet A := by
    have h1 : MeasurableSet {p : Vec d × (Vec d × ℝ) | euclideanNorm (p.2.1 - p.1) < r} :=
      measurableSet_lt (PDE.continuous_vecEuclideanNorm.comp
        (continuous_snd.fst.sub continuous_fst)).measurable measurable_const
    exact h1.inter (hS.preimage measurable_snd.snd)
  have hslice : ∀ y : Vec d, MeasurableSet (ball y r ×ˢ S) := fun y =>
    hAm.preimage (measurable_const.prodMk measurable_id)
  have hind : Measurable (A.indicator fun p : Vec d × (Vec d × ℝ) => F p.2) :=
    (hF.comp measurable_snd).indicator hAm
  calc ∫⁻ y : Vec d, ∫⁻ z in ball y r ×ˢ S, F z
      = ∫⁻ y : Vec d, ∫⁻ z, A.indicator (fun p => F p.2) (y, z) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_indicator (hslice y)]
        rfl
    _ = ∫⁻ z, ∫⁻ y : Vec d, A.indicator (fun p => F p.2) (y, z) :=
        lintegral_lintegral_swap hind.aemeasurable
    _ = ∫⁻ z, (univ ×ˢ S).indicator F z * volume (ball (0 : Vec d) r) := by
        refine lintegral_congr fun z => ?_
        have hfun : (fun y : Vec d => A.indicator (fun p => F p.2) (y, z)) =
            (ball z.1 r).indicator (fun _ => (univ ×ˢ S).indicator F z) := by
          funext y
          by_cases hz : z.2 ∈ S
          · by_cases hy : euclideanNorm (y - z.1) < r
            · have h1 : (y, z) ∈ A := ⟨(PDE.vecEuclideanNorm_sub_comm z.1 y).trans_lt hy, hz⟩
              have h2 : y ∈ ball z.1 r := hy
              rw [indicator_of_mem h1, indicator_of_mem h2,
                indicator_of_mem (show z ∈ univ ×ˢ S from ⟨mem_univ _, hz⟩)]
            · have h1 : (y, z) ∉ A := fun h => hy (by
                have h' : euclideanNorm (z.1 - y) < r := h.1
                exact (PDE.vecEuclideanNorm_sub_comm y z.1).trans_lt h')
              have h2 : y ∉ ball z.1 r := hy
              rw [indicator_of_notMem h1, indicator_of_notMem h2]
          · have h1 : (y, z) ∉ A := fun h => hz h.2
            rw [indicator_of_notMem h1,
              indicator_of_notMem (show z ∉ univ ×ˢ S from fun h => hz h.2)]
            simp
        rw [hfun, lintegral_indicator_const (measurableSet_ball' z.1 r),
          volume_ball_eq_unit z.1 hr, volume_ball_eq_unit 0 hr]
    _ = volume (ball (0 : Vec d) r) * ∫⁻ z in univ ×ˢ S, F z := by
        rw [lintegral_mul_const _ (hF.indicator (MeasurableSet.univ.prod hS)),
          lintegral_indicator (MeasurableSet.univ.prod hS), mul_comm]

/-! ## The Gaussian integral -/

/-- `∫_{ℝ^d} exp(-α|x - y|²/(4t)) dx = (4πt/α)^{d/2}`. -/
theorem lintegral_exp_neg_euclideanSq_sub {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (y : Vec d) :
    ∫⁻ x : Vec d, ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * t))) =
      ENNReal.ofReal ((4 * Real.pi * t / α) ^ ((d : ℝ) / 2)) := by
  have hb : 0 < α / (4 * t) := by positivity
  have hfun : (fun x : Vec d => Real.exp (-α * euclideanSq (x - y) / (4 * t))) =
      fun x => Real.exp (-(α / (4 * t)) * euclideanSq (x - y)) := by
    funext x; congr 1; ring
  have hint : Integrable (fun x : Vec d => Real.exp (-(α / (4 * t)) * euclideanSq (x - y))) :=
    (integrable_exp_neg_mul_euclideanSq hb).comp_sub_right y
  have h1 : ∫⁻ x : Vec d, ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * t))) =
      ∫⁻ x : Vec d, ENNReal.ofReal (Real.exp (-(α / (4 * t)) * euclideanSq (x - y))) :=
    lintegral_congr fun x => by rw [congrFun hfun x]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => (Real.exp_pos _).le),
    integral_sub_right_eq_self (fun x => Real.exp (-(α / (4 * t)) * euclideanSq x)) y,
    integral_exp_neg_mul_euclideanSq hb]
  congr 2
  field_simp

/-- `t^{-d/2} (4πt/α)^{d/2} = (4π/α)^{d/2}`. -/
private theorem rpow_neg_mul_gaussian_mass {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    t ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2) =
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  rw [show 4 * Real.pi * t / α = 4 * Real.pi / α * t by ring,
    Real.mul_rpow (by positivity) ht.le, neg_div, Real.rpow_neg ht.le, mul_comm,
    mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', mul_one]

/-! ## The bounds -/

/-- **`L¹` bound of `∇_yP(·, x, ·)` on a backward cylinder**, from (E.8) and Hölder's inequality
`‖f‖_{L̲¹(Q)} ≤ ‖f‖_{L̲²(Q)}`: for `r ∈ (0, √t/2]`,
`∫_{Q_r(t, y)} |∇_yP(s, x, y')| ≤ r^{d+1} C t^{-d/2} exp(-α|x - y|²/(4t)) |B₁|`. -/
theorem lintegral_gradY_cylinder_le {DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}
    (hB : HasGradYCylinderBound DyG C α)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : 0 < t) (x y : Vec d) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    ∫⁻ z in backwardCylinder y t r, ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ≤
      ENNReal.ofReal (r ^ (d + 1) *
        (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))) *
        volume (PDE.euclideanBall (0 : Vec d) 1) := by
  have hr0 : 0 < r := hr.1
  set Q := backwardCylinder y t r with hQdef
  set f : Vec d × ℝ → ℝ := fun z => euclideanNorm (DyG z.2 x z.1) with hf
  have hfm : Measurable f :=
    PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))
  have hQ := volume_backwardCylinder_eq y t hr0
  have hω0 : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ 0 :=
    (PDE.volume_euclideanBall_pos 0 one_pos).ne'
  have hωtop : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ ⊤ :=
    PDE.volume_euclideanBall_ne_top 0 zero_le_one
  have hQ0 : volume Q ≠ 0 := by
    rw [hQ]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hω0
  have hQtop : volume Q ≠ ⊤ := by
    rw [hQ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωtop
  set μ : Measure (Vec d × ℝ) := (volume Q)⁻¹ • volume.restrict Q with hμ
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hQ0 hQtop]⟩
  have h12 : eLpNorm f 1 μ ≤ eLpNorm f 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hint : ∫⁻ z in Q, ENNReal.ofReal (f z) = volume Q * eLpNorm f 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm, hμ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hQ0 hQtop, one_mul]
    · refine lintegral_congr fun z => ?_
      exact (Real.enorm_eq_ofReal (Real.sqrt_nonneg _)).symm
    · exact hfm.aestronglyMeasurable
  have hB' : ENNReal.ofReal r * eLpNorm f 2 μ ≤
      ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :=
    hB t ht x y r hr
  calc ∫⁻ z in Q, ENNReal.ofReal (f z) = volume Q * eLpNorm f 1 μ := hint
    _ ≤ volume Q * eLpNorm f 2 μ := by gcongr
    _ = ENNReal.ofReal (r ^ (d + 1)) * volume (PDE.euclideanBall (0 : Vec d) 1) *
          (ENNReal.ofReal r * eLpNorm f 2 μ) := by
        rw [hQ, show d + 2 = (d + 1) + 1 by ring, pow_succ, ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (r ^ (d + 1)) * volume (PDE.euclideanBall (0 : Vec d) 1) *
          ENNReal.ofReal
            (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ (d + 1))]
        ring

/-- **`L¹` bound of `∇_yP(·, x, ·)` on the slab `ℝ^d × (t - (√t/2)², t)`, uniform in `x`**:
`∫_{t - t/4}^{t} ∫_{ℝ^d} |∇_yP(s, x, y)| dy ds ≤ (√t/2) C (4π/α)^{d/2}`. By the average over the
centers (`lintegral_average_balls`) the left side is `|B_r|⁻¹ ∫_y ∫_{Q_r(t, y)}`, `r = √t/2`, and
the Gaussian of `lintegral_gradY_cylinder_le` integrates to `(4πt/α)^{d/2}`. -/
theorem lintegral_gradY_slab_le {DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}
    (hB : HasGradYCylinderBound DyG C α)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫⁻ z in univ ×ˢ Ioo (t - (Real.sqrt t / 2) ^ 2) t,
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ≤
      ENNReal.ofReal (Real.sqrt t / 2 * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) := by
  set r : ℝ := Real.sqrt t / 2 with hrdef
  have hr0 : 0 < r := by positivity
  set F : Vec d × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) with hF
  have hFm : Measurable F :=
    ENNReal.measurable_ofReal.comp (PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))))
  set ω := volume (PDE.euclideanBall (0 : Vec d) 1) with hω
  have hω0 : ω ≠ 0 := (PDE.volume_euclideanBall_pos 0 one_pos).ne'
  have hωtop : ω ≠ ⊤ := PDE.volume_euclideanBall_ne_top 0 zero_le_one
  set K : ℝ := r ^ (d + 1) * C * t ^ (-(d : ℝ) / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have havg := lintegral_average_balls hr0 measurableSet_Ioo hFm
    (S := Ioo (t - r ^ 2) t)
  have hloc : ∀ y : Vec d, ∫⁻ z in ball y r ×ˢ Ioo (t - r ^ 2) t, F z ≤
      ENNReal.ofReal K * ω *
        ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
    intro y
    refine (lintegral_gradY_cylinder_le hB hm ht x y ⟨hr0, le_rfl⟩).trans (le_of_eq ?_)
    rw [show r ^ (d + 1) * (C * t ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t))) =
        K * Real.exp (-α * euclideanSq (x - y) / (4 * t)) by rw [hK]; ring,
      ENNReal.ofReal_mul hK0]
    ring
  have hgauss : ∫⁻ y : Vec d, ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * t))) =
      ENNReal.ofReal ((4 * Real.pi * t / α) ^ ((d : ℝ) / 2)) := by
    rw [← lintegral_exp_neg_euclideanSq_sub hα ht x]
    refine lintegral_congr fun y => ?_
    rw [euclideanSq_sub_comm]
  have hmain : volume (ball (0 : Vec d) r) *
      ∫⁻ z in univ ×ˢ Ioo (t - r ^ 2) t, F z ≤
      volume (ball (0 : Vec d) r) *
        ENNReal.ofReal (r * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) := by
    rw [← havg]
    calc ∫⁻ y : Vec d, ∫⁻ z in ball y r ×ˢ Ioo (t - r ^ 2) t, F z
        ≤ ∫⁻ y : Vec d, ENNReal.ofReal K * ω *
            ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * t))) :=
          lintegral_mono hloc
      _ = ENNReal.ofReal K * ω * ENNReal.ofReal ((4 * Real.pi * t / α) ^ ((d : ℝ) / 2)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωtop), hgauss]
      _ = volume (ball (0 : Vec d) r) *
            ENNReal.ofReal (r * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) := by
          rw [volume_ball_eq_unit 0 hr0, ← hω, mul_right_comm, ← ENNReal.ofReal_mul hK0]
          rw [show K * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2) =
              r ^ d * (r * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) by
            rw [hK, mul_assoc, rpow_neg_mul_gaussian_mass hα ht, pow_succ]; ring,
            ENNReal.ofReal_mul (by positivity)]
          ring
  have hb0 : volume (ball (0 : Vec d) r) ≠ 0 := by
    rw [volume_ball_eq_unit 0 hr0]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hω0
  have hbtop : volume (ball (0 : Vec d) r) ≠ ⊤ := by
    rw [volume_ball_eq_unit 0 hr0]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωtop
  calc ∫⁻ z in univ ×ˢ Ioo (t - r ^ 2) t, F z
      = (volume (ball (0 : Vec d) r))⁻¹ *
          (volume (ball (0 : Vec d) r) * ∫⁻ z in univ ×ˢ Ioo (t - r ^ 2) t, F z) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbtop, one_mul]
    _ ≤ (volume (ball (0 : Vec d) r))⁻¹ *
          (volume (ball (0 : Vec d) r) *
            ENNReal.ofReal (r * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2))) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbtop, one_mul]

/-- **`L¹` bound of `∇_yP` integrated in the first variable**, uniform in the center of the
cylinder: `∫_{ℝ^d} ∫_{Q_r(t, y)} |∇_yP(s, x, y')| dx ≤ r^{d+1} C (4π/α)^{d/2} |B₁|`,
`r = √t/2`. -/
theorem lintegral_lintegral_gradY_cylinder_le {DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}
    (hB : HasGradYCylinderBound DyG C α)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫⁻ x : Vec d, ∫⁻ z in backwardCylinder y t (Real.sqrt t / 2),
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ≤
      ENNReal.ofReal ((Real.sqrt t / 2) ^ (d + 1) * C * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
        volume (PDE.euclideanBall (0 : Vec d) 1) := by
  set r : ℝ := Real.sqrt t / 2 with hrdef
  have hr0 : 0 < r := by positivity
  set K : ℝ := r ^ (d + 1) * C * t ^ (-(d : ℝ) / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  calc ∫⁻ x : Vec d, ∫⁻ z in backwardCylinder y t r,
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1))
      ≤ ∫⁻ x : Vec d, ENNReal.ofReal K * volume (PDE.euclideanBall (0 : Vec d) 1) *
          ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
        refine lintegral_mono fun x => ?_
        refine (lintegral_gradY_cylinder_le hB hm ht x y ⟨hr0, le_rfl⟩).trans (le_of_eq ?_)
        rw [show r ^ (d + 1) * (C * t ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) =
            K * Real.exp (-α * euclideanSq (x - y) / (4 * t)) by rw [hK]; ring,
          ENNReal.ofReal_mul hK0]
        ring
    _ = ENNReal.ofReal K * volume (PDE.euclideanBall (0 : Vec d) 1) *
          ENNReal.ofReal ((4 * Real.pi * t / α) ^ ((d : ℝ) / 2)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (PDE.volume_euclideanBall_ne_top 0 zero_le_one)),
          lintegral_exp_neg_euclideanSq_sub hα ht y]
    _ = _ := by
        rw [mul_comm (ENNReal.ofReal K), mul_assoc, ← ENNReal.ofReal_mul hK0, hK,
          show r ^ (d + 1) * C * t ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2) =
            r ^ (d + 1) * C * (t ^ (-(d : ℝ) / 2) * (4 * Real.pi * t / α) ^ ((d : ℝ) / 2)) by ring,
          rpow_neg_mul_gaussian_mass hα ht]
        ring

end SemigroupRegularity

end QSH
