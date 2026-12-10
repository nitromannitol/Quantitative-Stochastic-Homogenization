import QuantitativeStochasticHomogenization.Ch08.Sec05.HeatKernelLayerCake
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg

/-!
# Lemma 8.19, Step 4: the `B_{r√t}(x)` branch

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.5, Lemma 8.19, (8.60), Step 4 of the proof (AKM.txt 20538-20603), plan row M9b.

Step 4 proves (8.60) with the balls `B_{r√t}(x)` in `Γ_p`. With
`g̃(z) = exp(-(β - α)|z - y|²/(4s)) |g(z)|` and `h(z) = Φ(s/α, y - z) F(z) / Φ(t/β, x - z)`, where
`F` is `|P(t, x, ·)|` or `t^{1/2} |∇_y P(t, x, ·)|`,
`Φ(s/β, y - z) |g(z)| F(z) = C Φ(t/β, x - z) g̃(z) h(z)`, and then:

* (8.61) at the centre `x` and scale `t`, and Hölder's inequality, give (8.66)
  (`lintegral_heatKernel_mul_le_holder_far` for `p < ∞`, `lintegral_heatKernel_mul_le_sup_far` for
  `p = ∞`: Hölder with `q = 1`, plan E7);
* a bound `⨍_{B_R(x)} h^q ≤ M ⨍_{B_R(x)} Φ(σ, · - y)` for `R ≥ √t`, (8.62) and the semigroup
  property of `Φ` close the estimate (`lintegral_average_le_heatKernel_far`), "by the same argument
  as in the end of Step 3".

For the term with `P(t, x, ·)`, the print says (AKM 20461-20462, Step 3) that it has the same
estimate "using directly the Nash–Aronson bound": `|P(t, x, z)| ≤ K (4π/β)^{d/2} Φ(t/β, x - z)`
since `α₁ ≥ β`, so `h ≤ C Φ(s/α, y - z)` pointwise (`lemma819_far_green_finite`,
`lemma819_far_green_top`).

The exponent `p(β - α)/4` that Hölder's inequality gives is replaced by the printed `p(β - α)/8`,
a weaker bound (plan E7).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Measurability in the radius -/

section Radius

theorem monotone_setLIntegral_ball_far (x : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : Vec d → ℝ≥0∞) :
    Monotone fun r : ℝ => ∫⁻ w in ball x (r * ρ), f w := fun r r' hrr' =>
  lintegral_mono_set fun w (hw : euclideanNorm (w - x) < r * ρ) =>
    (show euclideanNorm (w - x) < r' * ρ from
      lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right hrr' hρ))

theorem antitone_inv_volume_ball_far (x : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Antitone fun r : ℝ => (volume (ball x (r * ρ)))⁻¹ := fun r r' hrr' =>
  ENNReal.inv_le_inv.2 (measure_mono fun w (hw : euclideanNorm (w - x) < r * ρ) =>
    (show euclideanNorm (w - x) < r' * ρ from
      lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right hrr' hρ)))

theorem measurable_average_ball_far (x : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : Vec d → ℝ≥0∞) :
    Measurable fun r : ℝ =>
      (volume (ball x (r * ρ)))⁻¹ * ∫⁻ w in ball x (r * ρ), f w :=
  (antitone_inv_volume_ball_far x hρ).measurable.mul
    (monotone_setLIntegral_ball_far x hρ f).measurable

theorem measurable_normalizedLqNorm_far (x : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (f : Vec d → ℝ≥0∞) :
    Measurable fun r : ℝ => normalizedLqNorm (ball x (r * ρ)) q f := by
  unfold normalizedLqNorm
  exact (measurable_average_ball_far x hρ fun w => f w ^ q).pow_const _

theorem measurable_radialWeight_far (a : ℝ) :
    Measurable fun r : ℝ => ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(a * r ^ 2) / 4)) :=
  (by fun_prop : Continuous fun r : ℝ => r ^ (d + 1) * Real.exp (-(a * r ^ 2) / 4)).measurable
    |>.ennreal_ofReal

end Radius

/-! ## The Gaussian -/

section Gaussian

theorem euclideanHeatKernel_pos_far {t : ℝ} (ht : 0 < t) (v : Vec d) :
    0 < euclideanHeatKernel t v := by
  unfold euclideanHeatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem euclideanSq_sub_comm_far (x y : Vec d) : euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem euclideanHeatKernel_sub_comm_far (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  unfold euclideanHeatKernel
  rw [euclideanSq_sub_comm_far]

theorem continuous_euclideanHeatKernel_sub_far (t : ℝ) (c : Vec d) :
    Continuous fun z : Vec d => euclideanHeatKernel t (c - z) := by
  unfold euclideanHeatKernel euclideanSq dot
  fun_prop

theorem continuous_euclideanHeatKernel_sub_right_far (t : ℝ) (c : Vec d) :
    Continuous fun z : Vec d => euclideanHeatKernel t (z - c) := by
  unfold euclideanHeatKernel euclideanSq dot
  fun_prop

/-- **The semigroup property of `Φ` in `[0, ∞]`**:
`∫ Φ(a, x - w) Φ(b, w - y) dw = Φ(a + b, x - y)`. -/
theorem lintegral_euclideanHeatKernel_mul_far {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Vec d) :
    ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel a (x - w)) *
        ENNReal.ofReal (euclideanHeatKernel b (w - y)) =
      ENNReal.ofReal (euclideanHeatKernel (a + b) (x - y)) := by
  have hint :
      Integrable (fun w => euclideanHeatKernel a (x - w) * euclideanHeatKernel b (w - y)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_euclideanHeatKernel_mul ha hb x y]
    exact (euclideanHeatKernel_pos_far (by linarith) _).ne'
  rw [← integral_euclideanHeatKernel_mul ha hb x y,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w =>
      mul_nonneg (euclideanHeatKernel_nonneg ha.le _) (euclideanHeatKernel_nonneg hb.le _))]
  exact lintegral_congr fun w => (ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ha.le _)).symm

/-- `Φ(s/β, v) = (β/α)^{d/2} exp(-(β - α)|v|²/(4s)) Φ(s/α, v)`: the factorization of Step 4
(AKM 20556-20562). -/
theorem euclideanHeatKernel_div_eq_far {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (v : Vec d) :
    euclideanHeatKernel (s / β) v =
      (β / α) ^ ((d : ℝ) / 2) * Real.exp (-((β - α) * euclideanSq v) / (4 * s)) *
        euclideanHeatKernel (s / α) v := by
  unfold euclideanHeatKernel
  have hpre : (4 * Real.pi * (s / β)) ^ (-(d : ℝ) / 2) =
      (β / α) ^ ((d : ℝ) / 2) * (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) := by
    have e : 4 * Real.pi * (s / β) = (α / β) * (4 * Real.pi * (s / α)) := by
      field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div]
  have hexp : Real.exp (-euclideanSq v / (4 * (s / β))) =
      Real.exp (-((β - α) * euclideanSq v) / (4 * s)) *
        Real.exp (-euclideanSq v / (4 * (s / α))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hpre, hexp]
  ring

/-- `Φ(u/γ, v) = (4π/γ)^{-d/2} u^{-d/2} exp(-γ|v|²/(4u))`. -/
theorem euclideanHeatKernel_div_eq_rpow_far {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) (v : Vec d) :
    euclideanHeatKernel (u / γ) v =
      (4 * Real.pi / γ) ^ (-(d : ℝ) / 2) * u ^ (-(d : ℝ) / 2) *
        Real.exp (-(γ * euclideanSq v) / (4 * u)) := by
  unfold euclideanHeatKernel
  rw [show 4 * Real.pi * (u / γ) = (4 * Real.pi / γ) * u by ring,
    Real.mul_rpow (by positivity) hu.le]
  congr 2
  field_simp

/-- `Φ(s/α, v)^q = q^{-d/2} (4πs/α)^{-(q-1)d/2} Φ(s/(qα), v)`. -/
theorem euclideanHeatKernel_rpow_far {s α q : ℝ} (hs : 0 < s) (hα : 0 < α) (hq : 0 < q)
    (v : Vec d) :
    euclideanHeatKernel (s / α) v ^ q =
      q ^ (-(d : ℝ) / 2) * (4 * Real.pi * (s / α)) ^ (-((q - 1) * d) / 2) *
        euclideanHeatKernel (s / (q * α)) v := by
  have hA : 0 < 4 * Real.pi * (s / α) := by positivity
  unfold euclideanHeatKernel
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.exp_pos _).le, ← Real.rpow_mul hA.le,
    ← Real.exp_mul]
  have e1 : 4 * Real.pi * (s / (q * α)) = (4 * Real.pi * (s / α)) * q⁻¹ := by ring
  rw [e1, Real.mul_rpow hA.le (inv_nonneg.2 hq.le), Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
  have e2 : -euclideanSq v / (4 * (s / α)) * q = -euclideanSq v / (4 * (s / (q * α))) := by
    field_simp
  have e3 : (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2 * q) =
      (4 * Real.pi * (s / α)) ^ (-((q - 1) * d) / 2) *
        (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hA]
    congr 1
    ring
  have e4 : q ^ (-(d : ℝ) / 2) * q ^ (-(-(d : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hq, show -(d : ℝ) / 2 + -(-(d : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  rw [e2, e3]
  calc (4 * Real.pi * (s / α)) ^ (-((q - 1) * d) / 2) * (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq v / (4 * (s / (q * α))))
      = (q ^ (-(d : ℝ) / 2) * q ^ (-(-(d : ℝ) / 2))) *
        ((4 * Real.pi * (s / α)) ^ (-((q - 1) * d) / 2) *
          (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) *
          Real.exp (-euclideanSq v / (4 * (s / (q * α))))) := by rw [e4, one_mul]
    _ = _ := by ring

/-- **The Nash–Aronson bound against `Φ(t/β)`**: for `β ≤ α₁`,
`|P(t, x, z)| ≤ K (4π/β)^{d/2} Φ(t/β, x - z)`. -/
theorem abs_le_heatKernel_of_nashAronson_far {P : ℝ → Vec d → Vec d → ℝ} {α₁ K β : ℝ}
    (hNA : NashAronsonUpperBound P α₁ K) (hK : 0 ≤ K) (hβ : 0 < β) (hβα : β ≤ α₁) {t : ℝ}
    (ht : 0 < t) (x z : Vec d) :
    |P t x z| ≤ K * (4 * Real.pi / β) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / β) (x - z) := by
  refine (hNA t x z ht).trans ?_
  have hS := euclideanSq_nonneg (x - z)
  have e1 : (4 * Real.pi / β) ^ ((d : ℝ) / 2) * (4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) =
      t ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (t / β) = (4 * Real.pi / β) * t by ring,
      Real.mul_rpow (by positivity) ht.le, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have e2 : Real.exp (-(α₁ * euclideanSq (x - z)) / (4 * t)) ≤
      Real.exp (-euclideanSq (x - z) / (4 * (t / β))) := by
    refine Real.exp_le_exp.2 ?_
    rw [show -euclideanSq (x - z) / (4 * (t / β)) = -(β * euclideanSq (x - z)) / (4 * t) by
      field_simp]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  unfold euclideanHeatKernel
  calc K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - z)) / (4 * t))
      ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (x - z) / (4 * (t / β))) :=
        mul_le_mul_of_nonneg_left e2 (mul_nonneg hK (Real.rpow_nonneg ht.le _))
    _ = _ := by rw [← e1]; ring

end Gaussian

/-! ## Hölder's inequality, (8.64) and (8.66) -/

section Holder

/-- Hölder's inequality for the normalized norms on a set. -/
theorem setLIntegral_mul_le_normalizedLqNorm_far (U : Set (Vec d)) {p q : ℝ}
    (hpq : p.HolderConjugate q) {G H : Vec d → ℝ≥0∞} (hG : AEMeasurable G volume)
    (hH : AEMeasurable H volume) :
    (volume U)⁻¹ * ∫⁻ w in U, G w * H w ≤ normalizedLqNorm U p G * normalizedLqNorm U q H := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((volume U)⁻¹ • volume.restrict U) hpq
    (hG.restrict.smul_measure _) (hH.restrict.smul_measure _)
  simp only [lintegral_smul_measure, Pi.mul_apply, smul_eq_mul] at h
  unfold normalizedLqNorm
  exact h

/-- The weight `r^{d+1} e^{-βr²/4}` is the product of `(r^{d+1} e^{-p(β-α)r²/4})^{1/p}` and
`(r^{d+1} e^{-qαr²/4})^{1/q}`. -/
theorem radialWeight_split_far {p q : ℝ} (hpq : p.HolderConjugate q) (α β : ℝ) {r : ℝ}
    (hr : 0 < r) :
    (r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)) ^ (1 / p) *
        (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) ^ (1 / q) =
      r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hr' : 0 < r ^ (d + 1) := pow_pos hr _
  have h1 : 1 / p + 1 / q = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  rw [Real.mul_rpow hr'.le (Real.exp_pos _).le, Real.mul_rpow hr'.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have e1 : (r ^ (d + 1)) ^ (1 / p) * (r ^ (d + 1)) ^ (1 / q) = r ^ (d + 1) := by
    rw [← Real.rpow_add hr', h1, Real.rpow_one]
  have ep : p * (1 / p) = 1 := mul_one_div_cancel hp.ne'
  have eq' : q * (1 / q) = 1 := mul_one_div_cancel hq.ne'
  have e2 : -(p * (β - α) * r ^ 2) / 4 * (1 / p) + -(q * α * r ^ 2) / 4 * (1 / q) =
      -(β * r ^ 2) / 4 := by
    calc -(p * (β - α) * r ^ 2) / 4 * (1 / p) + -(q * α * r ^ 2) / 4 * (1 / q)
        = -((β - α) * r ^ 2) / 4 * (p * (1 / p)) + -(α * r ^ 2) / 4 * (q * (1 / q)) := by ring
      _ = -(β * r ^ 2) / 4 := by rw [ep, eq']; ring
  calc (r ^ (d + 1)) ^ (1 / p) * Real.exp (-(p * (β - α) * r ^ 2) / 4 * (1 / p)) *
        ((r ^ (d + 1)) ^ (1 / q) * Real.exp (-(q * α * r ^ 2) / 4 * (1 / q)))
      = ((r ^ (d + 1)) ^ (1 / p) * (r ^ (d + 1)) ^ (1 / q)) *
        Real.exp (-(p * (β - α) * r ^ 2) / 4 * (1 / p) + -(q * α * r ^ 2) / 4 * (1 / q)) := by
        rw [Real.exp_add]; ring
    _ = _ := by rw [e1, e2]

/-- Hölder's inequality in the radius (the second inequality of (8.64)/(8.66)). -/
theorem setLIntegral_radial_mul_le_far {p q : ℝ} (hpq : p.HolderConjugate q) (α β : ℝ)
    {A B : ℝ → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
        (A r * B r) ≤
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          B r ^ q) ^ (1 / q) *
        (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(p * (β - α) * r ^ 2) / 4)) * A r ^ p) ^ (1 / p) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hFm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (d + 1) *
      Real.exp (-(p * (β - α) * r ^ 2) / 4)) ^ (1 / p) * A r :=
    ((measurable_radialWeight_far (d := d) (p * (β - α))).pow_const _).mul hA
  have hGm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (d + 1) *
      Real.exp (-(q * α * r ^ 2) / 4)) ^ (1 / q) * B r :=
    ((measurable_radialWeight_far (d := d) (q * α)).pow_const _).mul hB
  have hsplit : ∀ r ∈ Ioi (1 : ℝ),
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) * (A r * B r) =
        (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)) ^ (1 / p) * A r) *
          (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) ^ (1 / q) * B r) := by
    intro r hr
    have hr0 : 0 < r := lt_trans one_pos hr
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos (pow_pos hr0 _) (Real.exp_pos _)).le
        (one_div_nonneg.2 hp.le),
      ENNReal.ofReal_rpow_of_nonneg (mul_pos (pow_pos hr0 _) (Real.exp_pos _)).le
        (one_div_nonneg.2 hq.le),
      ← radialWeight_split_far hpq α β hr0,
      ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos (pow_pos hr0 _) (Real.exp_pos _)).le _)]
    ring
  have hFp : ∀ r : ℝ, (ENNReal.ofReal (r ^ (d + 1) *
      Real.exp (-(p * (β - α) * r ^ 2) / 4)) ^ (1 / p) * A r) ^ p =
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)) * A r ^ p :=
    fun r => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        ENNReal.rpow_one]
  have hGq : ∀ r : ℝ, (ENNReal.ofReal (r ^ (d + 1) *
      Real.exp (-(q * α * r ^ 2) / 4)) ^ (1 / q) * B r) ^ q =
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) * B r ^ q :=
    fun r => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
        ENNReal.rpow_one]
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
        (A r * B r)
      = ∫⁻ r in Ioi (1 : ℝ),
          (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)) ^ (1 / p) *
            A r) *
          (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) ^ (1 / q) * B r) :=
        setLIntegral_congr_fun measurableSet_Ioi hsplit
    _ ≤ (∫⁻ r in Ioi (1 : ℝ),
          (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)) ^ (1 / p) *
            A r) ^ p) ^ (1 / p) *
        (∫⁻ r in Ioi (1 : ℝ),
          (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) ^ (1 / q) *
            B r) ^ q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hFm.aemeasurable hGm.aemeasurable
    _ = _ := by simp only [hFp, hGq]; ring

/-- `r^{d+1} e^{-p(β-α)r²/4} ≤ r^{d+1} e^{-p(β-α)r²/8}` for `r ≥ 0` (plan E7: the printed `/8` is
the weaker bound). -/
theorem radialWeight_four_le_eight_far {a : ℝ} (ha : 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(a * r ^ 2) / 4)) ≤
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(a * r ^ 2) / 8)) := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (pow_nonneg hr _))
  have : 0 ≤ a * r ^ 2 := mul_nonneg ha (sq_nonneg r)
  linarith

/-- **(8.64)/(8.66), `p < ∞`**: (8.61) at the centre `c` and scale `τ`, then Hölder's
inequality in space (on each ball) and in the radius:
`∫ Φ(τ/β, c - z) |g(z)| H(z) dz ≤ C (∫_1^∞ r^{d+1} e^{-qαr²/4} ‖H‖^q_{L̲^q(B_{r√τ}(c))} dr)^{1/q}
  (∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√τ}(c))} dr)^{1/p}`, `C = C(β, d)`. -/
theorem lintegral_heatKernel_mul_le_holder_far (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ (c : Vec d) (g : Vec d → ℝ), Measurable g →
      ∀ H : Vec d → ℝ≥0∞, AEMeasurable H volume →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z) ≤
        ENNReal.ofReal C *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            normalizedLqNorm (ball c (r * Real.sqrt τ)) q H ^ q) ^ (1 / q) *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
              Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
            normalizedLqNorm (ball c (r * Real.sqrt τ)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) := by
  have hβ : 0 < β := hα.trans hαβ
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨C, C', -, hC', hlc⟩ := heatKernel_layerCake d β hd hβ
  refine ⟨C', hC', fun τ hτ c g hg H hH => ?_⟩
  have hsτ : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  set H' := hH.mk H with hH'
  have hHm : Measurable H' := hH.measurable_mk
  have hHe : H =ᵐ[volume] H' := hH.ae_eq_mk
  have e0 : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z) =
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H' z) :=
    lintegral_congr_ae (by filter_upwards [hHe] with z hz; rw [hz])
  have eN : ∀ r : ℝ, normalizedLqNorm (ball c (r * Real.sqrt τ)) q H =
      normalizedLqNorm (ball c (r * Real.sqrt τ)) q H' := fun r => by
    have : ∫⁻ w in ball c (r * Real.sqrt τ), H w ^ q =
        ∫⁻ w in ball c (r * Real.sqrt τ), H' w ^ q :=
      lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hHe] with z hz; rw [hz]))
    unfold normalizedLqNorm
    rw [this]
  rw [e0]
  simp_rw [eN]
  set G : Vec d → ℝ≥0∞ := fun z => ‖g z‖ₑ with hGdef
  have hGm : Measurable G := hg.enorm
  have h1 := (hlc τ hτ (fun z => G z * H' z) (hGm.mul hHm) c).2
  refine h1.trans ?_
  rw [mul_assoc (ENNReal.ofReal C')]
  refine mul_le_mul_right ?_ _
  set NG : ℝ → ℝ≥0∞ := fun r => normalizedLqNorm (ball c (r * Real.sqrt τ)) p G with hNG
  set NH : ℝ → ℝ≥0∞ := fun r => normalizedLqNorm (ball c (r * Real.sqrt τ)) q H' with hNH
  have hstep : ∀ r ∈ Ioi (1 : ℝ),
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball c (r * Real.sqrt τ)))⁻¹ *
            ∫⁻ w in ball c (r * Real.sqrt τ), G w * H' w) ≤
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) * (NG r * NH r) :=
    fun r _ => mul_le_mul_right (setLIntegral_mul_le_normalizedLqNorm_far _ hpq
      hGm.aemeasurable hHm.aemeasurable) _
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
        ((volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), G w * H' w)
      ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          (NG r * NH r) := setLIntegral_mono' measurableSet_Ioi hstep
    _ ≤ (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
          NH r ^ q) ^ (1 / q) *
        (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(p * (β - α) * r ^ 2) / 4)) * NG r ^ p) ^ (1 / p) :=
        setLIntegral_radial_mul_le_far hpq α β
          (measurable_normalizedLqNorm_far c hsτ p G) (measurable_normalizedLqNorm_far c hsτ q H')
    _ ≤ _ := by
        refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hp.le)) _
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => mul_le_mul_left ?_ _
        exact radialWeight_four_le_eight_far (by nlinarith [hpq.pos]) (lt_trans one_pos hr).le

/-- **(8.64)/(8.66), `p = ∞`** (Hölder with `q = 1`, plan E7):
`∫ Φ(τ/β, c - z) |g(z)| H(z) dz ≤ C (∫_1^∞ r^{d+1} e^{-αr²/4} ⨍_{B_{r√τ}(c)} H dr)
  sup_{r ≥ 1} e^{-(β-α)r²/8} ‖g‖_{L^∞(B_{r√τ}(c))}`, `C = C(β, d)`. -/
theorem lintegral_heatKernel_mul_le_sup_far (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ (c : Vec d) (g : Vec d → ℝ), Measurable g →
      ∀ H : Vec d → ℝ≥0∞, AEMeasurable H volume →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z) ≤
        ENNReal.ofReal C *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
            ((volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), H w)) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ))) := by
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨C, C', -, hC', hlc⟩ := heatKernel_layerCake d β hd hβ
  refine ⟨C', hC', fun τ hτ c g hg H hH => ?_⟩
  have hsτ : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  set H' := hH.mk H with hH'
  have hHm : Measurable H' := hH.measurable_mk
  have hHe : H =ᵐ[volume] H' := hH.ae_eq_mk
  have e0 : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H z) =
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (τ / β) (c - z)) * (‖g z‖ₑ * H' z) :=
    lintegral_congr_ae (by filter_upwards [hHe] with z hz; rw [hz])
  have eI : ∀ r : ℝ, ∫⁻ w in ball c (r * Real.sqrt τ), H w =
      ∫⁻ w in ball c (r * Real.sqrt τ), H' w := fun r =>
    lintegral_congr_ae (ae_restrict_of_ae (by filter_upwards [hHe] with z hz; rw [hz]))
  rw [e0]
  simp_rw [eI]
  set S : ℝ≥0∞ := ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
    eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ))) with hS
  have h1 := (hlc τ hτ (fun z => ‖g z‖ₑ * H' z) (hg.enorm.mul hHm) c).2
  refine h1.trans ?_
  rw [mul_assoc (ENNReal.ofReal C')]
  refine mul_le_mul_right ?_ _
  set av : ℝ → ℝ≥0∞ := fun r =>
    (volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), H' w with hav
  have hstep : ∀ r ∈ Ioi (1 : ℝ),
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball c (r * Real.sqrt τ)))⁻¹ *
            ∫⁻ w in ball c (r * Real.sqrt τ), ‖g w‖ₑ * H' w) ≤
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) * av r * S := by
    intro r hr
    have hr0 : 0 ≤ r := (lt_trans one_pos hr).le
    set E : ℝ≥0∞ := eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ))) with hE
    have hin : ∫⁻ w in ball c (r * Real.sqrt τ), ‖g w‖ₑ * H' w ≤
        E * ∫⁻ w in ball c (r * Real.sqrt τ), H' w := by
      rw [← lintegral_const_mul'' E hHm.aemeasurable.restrict]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_le_eLpNormEssSup (μ := volume.restrict (ball c (r * Real.sqrt τ)))
        (f := g)] with w hw
      exact mul_le_mul_left (hw.trans eLpNormEssSup_le_eLpNorm_top) _
    have hw : ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) ≤
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
          ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr0 _) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hr0 _)
      have : 0 ≤ (β - α) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
      linarith
    have hES : ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) * E ≤ S :=
      le_iSup₂_of_le (f := fun (r : ℝ) (_ : 1 ≤ r) =>
        ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
          eLpNorm g ∞ (volume.restrict (ball c (r * Real.sqrt τ)))) r (le_of_lt hr) le_rfl
    calc ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball c (r * Real.sqrt τ)))⁻¹ *
            ∫⁻ w in ball c (r * Real.sqrt τ), ‖g w‖ₑ * H' w)
        ≤ (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
            ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8))) *
          ((volume (ball c (r * Real.sqrt τ)))⁻¹ * (E * ∫⁻ w in ball c (r * Real.sqrt τ), H' w)) :=
          mul_le_mul' hw (mul_le_mul_right hin _)
      _ = ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) * av r *
          (ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) * E) := by
          simp only [hav]; ring
      _ ≤ _ := mul_le_mul_right hES _
  have hm : Measurable fun r : ℝ =>
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) * av r :=
    (measurable_radialWeight_far (d := d) α).mul (measurable_average_ball_far c hsτ H')
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
        ((volume (ball c (r * Real.sqrt τ)))⁻¹ * ∫⁻ w in ball c (r * Real.sqrt τ), ‖g w‖ₑ * H' w)
      ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
          av r * S := setLIntegral_mono' measurableSet_Ioi hstep
    _ = (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
          av r) * S := lintegral_mul_const'' S hm.aemeasurable

end Holder

/-! ## The end of Step 3: (8.62) and the semigroup property -/

section Closing

/-- **The closing step** ("using once more (8.61) and the semigroup property", AKM 20519-20537;
"the same argument as in the end of Step 3", AKM 20603): if, on every ball `B_{r√t}(x)` with
`r > 1`, `⨍ F ≤ M ⨍ Φ(σ, · - y)`, then
`∫_1^∞ r^{d+1} e^{-γr²/4} ⨍_{B_{r√t}(x)} F dr ≤ C M Φ(t/γ + σ, x - y)`, `C = C(γ, d)`: by (8.62)
the right side with `F = Φ(σ, · - y)` and `r ∈ (0, ∞)` is `C (Φ(t/γ, ·) ∗ Φ(σ, ·))(x - y)`. -/
theorem lintegral_average_le_heatKernel_far (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ (x y : Vec d) (σ : ℝ), 0 < σ →
      ∀ (F : Vec d → ℝ≥0∞) (M : ℝ≥0∞),
      (∀ r : ℝ, 1 < r →
        (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w ≤
          M * ((volume (ball x (r * Real.sqrt t)))⁻¹ *
            ∫⁻ w in ball x (r * Real.sqrt t), ENNReal.ofReal (euclideanHeatKernel σ (w - y)))) →
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w) ≤
        M * ENNReal.ofReal C * ENNReal.ofReal (euclideanHeatKernel (t / γ + σ) (x - y)) := by
  obtain ⟨C₀, C₀', hC₀, -, hlc⟩ := heatKernel_layerCake d γ hd hγ
  refine ⟨C₀⁻¹, inv_pos.2 hC₀, fun t ht x y σ hσ F M hFM => ?_⟩
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hΨm : Measurable fun w : Vec d => ENNReal.ofReal (euclideanHeatKernel σ (w - y)) :=
    (continuous_euclideanHeatKernel_sub_right_far σ y).measurable.ennreal_ofReal
  have heq := (hlc t ht (fun w => ENNReal.ofReal (euclideanHeatKernel σ (w - y))) hΨm x).1
  rw [lintegral_euclideanHeatKernel_mul_far (div_pos ht hγ) hσ x y] at heq
  have hc0 : ENNReal.ofReal C₀ ≠ 0 := (ENNReal.ofReal_pos.2 hC₀).ne'
  have hI : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
      ((volume (ball x (r * Real.sqrt t)))⁻¹ *
        ∫⁻ w in ball x (r * Real.sqrt t), ENNReal.ofReal (euclideanHeatKernel σ (w - y))) =
      ENNReal.ofReal C₀⁻¹ * ENNReal.ofReal (euclideanHeatKernel (t / γ + σ) (x - y)) := by
    rw [heq, ENNReal.ofReal_inv_of_pos hC₀, ← mul_assoc, ENNReal.inv_mul_cancel hc0
      ENNReal.ofReal_ne_top, one_mul]
  have hm : Measurable fun r : ℝ =>
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
        ((volume (ball x (r * Real.sqrt t)))⁻¹ *
          ∫⁻ w in ball x (r * Real.sqrt t), ENNReal.ofReal (euclideanHeatKernel σ (w - y))) :=
    (measurable_radialWeight_far (d := d) γ).mul (measurable_average_ball_far x hst _)
  calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
        ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w)
      ≤ ∫⁻ r in Ioi (1 : ℝ), M *
          (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ *
              ∫⁻ w in ball x (r * Real.sqrt t),
                ENNReal.ofReal (euclideanHeatKernel σ (w - y)))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        calc ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
              ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), F w)
            ≤ ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
              (M * ((volume (ball x (r * Real.sqrt t)))⁻¹ *
                ∫⁻ w in ball x (r * Real.sqrt t),
                  ENNReal.ofReal (euclideanHeatKernel σ (w - y)))) :=
              mul_le_mul_right (hFM r hr) _
          _ = _ := by ring
    _ = M * ∫⁻ r in Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ *
              ∫⁻ w in ball x (r * Real.sqrt t), ENNReal.ofReal (euclideanHeatKernel σ (w - y))) :=
        lintegral_const_mul'' M hm.aemeasurable
    _ ≤ M * ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(γ * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ *
              ∫⁻ w in ball x (r * Real.sqrt t), ENNReal.ofReal (euclideanHeatKernel σ (w - y))) :=
        mul_le_mul_right (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) _
    _ = _ := by rw [hI, mul_assoc]

/-- The exponent bookkeeping at the end of Step 3/Step 4:
`(A s^{-(q-1)d/2} u^{-d/2} E^q)^{1/q} = A^{1/q} (u^{-d/2} E) (u/s)^{d/(2p)}` for conjugate
`p, q`. -/
theorem rpow_closing_far {p q : ℝ} (hpq : p.HolderConjugate q) {A s u E : ℝ} (hA : 0 ≤ A)
    (hs : 0 < s) (hu : 0 < u) (hE : 0 ≤ E) :
    (A * s ^ (-((q - 1) * d) / 2) * u ^ (-(d : ℝ) / 2) * E ^ q) ^ (1 / q) =
      A ^ (1 / q) * (u ^ (-(d : ℝ) / 2) * E) * (u / s) ^ ((d : ℝ) / (2 * p)) := by
  have hq := hpq.symm.pos
  have hpq' : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hs' : 0 ≤ s ^ (-((q - 1) * d) / 2) := Real.rpow_nonneg hs.le _
  have hu' : 0 ≤ u ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hu.le _
  have hEq : 0 ≤ E ^ q := Real.rpow_nonneg hE _
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg hA hs') hu') hEq,
    Real.mul_rpow (mul_nonneg hA hs') hu', Real.mul_rpow hA hs',
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hu.le, ← Real.rpow_mul hE,
    mul_one_div_cancel hq.ne', Real.rpow_one, Real.div_rpow hu.le hs.le]
  have h1 : (q - 1) * q⁻¹ = p⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hq.ne', one_mul]
    linarith
  have e1 : -((q - 1) * d) / 2 * (1 / q) = -((d : ℝ) / (2 * p)) := by
    calc -((q - 1) * d) / 2 * (1 / q) = -((d : ℝ) / 2) * ((q - 1) * q⁻¹) := by ring
      _ = -((d : ℝ) / 2) * p⁻¹ := by rw [h1]
      _ = -((d : ℝ) / (2 * p)) := by ring
  have e2 : -(d : ℝ) / 2 * (1 / q) = -(d : ℝ) / 2 + (d : ℝ) / (2 * p) := by
    have hq' : q⁻¹ = 1 - p⁻¹ := by linarith
    calc -(d : ℝ) / 2 * (1 / q) = -(d : ℝ) / 2 * q⁻¹ := by ring
      _ = -(d : ℝ) / 2 * (1 - p⁻¹) := by rw [hq']
      _ = -(d : ℝ) / 2 + (d : ℝ) / (2 * p) := by ring
  rw [e1, e2, Real.rpow_add hu, Real.rpow_neg hs.le, div_eq_mul_inv]
  ring

end Closing

/-! ## The term with `P(t, x, ·)` in the `B_{r√t}(x)` branch -/

section GreenTerm

/-- `‖h‖_{L̲^q(U)}^q = ⨍_U h^q`. -/
theorem normalizedLqNorm_rpow_self_far (U : Set (Vec d)) {q : ℝ} (hq : 0 < q)
    (h : Vec d → ℝ≥0∞) :
    normalizedLqNorm U q h ^ q = (volume U)⁻¹ * ∫⁻ w in U, h w ^ q := by
  unfold normalizedLqNorm
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

theorem normalizedLqNorm_mono_far (U : Set (Vec d)) {p : ℝ} (hp : 0 ≤ p) {G G' : Vec d → ℝ≥0∞}
    (h : ∀ z, G z ≤ G' z) : normalizedLqNorm U p G ≤ normalizedLqNorm U p G' := by
  unfold normalizedLqNorm
  exact ENNReal.rpow_le_rpow (mul_le_mul_right (lintegral_mono fun z =>
    ENNReal.rpow_le_rpow (h z) hp) _) (one_div_nonneg.2 hp)

theorem abs_exp_mul_le_far {a : ℝ} (ha : a ≤ 0) (b : ℝ) : |Real.exp a * b| ≤ |b| := by
  rw [abs_mul, abs_of_pos (Real.exp_pos a)]
  exact mul_le_of_le_one_left (abs_nonneg b) (Real.exp_le_one_iff.2 ha)

theorem enorm_exp_mul_le_far {a : ℝ} (ha : a ≤ 0) (b : ℝ) : ‖Real.exp a * b‖ₑ ≤ ‖b‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_exp_mul_le_far ha b)

theorem exponent_nonpos_far {α β s : ℝ} (hαβ : α < β) (hs : 0 < s) (v : Vec d) :
    -((β - α) * euclideanSq v) / (4 * s) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (mul_nonneg (by linarith) (euclideanSq_nonneg v))) (by positivity)

/-- **The factorization of Step 4** (AKM 20556-20562):
`Φ(s/β, y - z) |g(z)| F = Φ(t/β, x - z) g̃(z) h(z)` with
`g̃(z) = exp(-(β - α)|z - y|²/(4s)) g(z)` and
`h(z) = (β/α)^{d/2} Φ(s/α, y - z) F / Φ(t/β, x - z)`. -/
theorem heatKernel_mul_eq_far {α β s t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (ht : 0 < t)
    (x y z : Vec d) (gz F : ℝ) :
    ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |gz| * F) =
      ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) *
        (‖Real.exp (-((β - α) * euclideanSq (z - y)) / (4 * s)) * gz‖ₑ *
          ENNReal.ofReal ((β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - z) * F /
            euclideanHeatKernel (t / β) (x - z))) := by
  have hΦ := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - z)
  have hΦ' := hΦ.ne'
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul hΦ.le]
  congr 1
  rw [abs_mul, abs_of_pos (Real.exp_pos _), euclideanHeatKernel_div_eq_far hα hβ hs,
    euclideanSq_sub_comm_far z y]
  field_simp

/-- **The `P` term of Step 4, `p ∈ [2, ∞)`** ("the term involving `P(t, x, ·)` has the same estimate
using directly the Nash–Aronson bound", AKM 20461-20462): with `q = p/(p - 1)`,
`∫ Φ(s/β, y - z) |g(z)| |P(t, x, z)| dz ≤ C ((t+s)/s)^{d/(2p)} (t + s)^{-d/2} e^{-α|x-y|²/(4(t+s))}
  (∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√t}(x))} dr)^{1/p}`.
The Nash–Aronson bound with `α₁ ≥ β` gives `h ≤ C Φ(s/α, y - ·)` pointwise, so that
`⨍_{B_R(x)} h^q ≤ C s^{-(q-1)d/2} ⨍_{B_R(x)} Φ(s/(qα), · - y)` (the conclusion of (8.67)), and the
closing step applies with `γ = qα`, `σ = s/(qα)`. -/
theorem lemma819_far_green_finite (hd : 1 ≤ d) {α β α₁ K p q : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβα₁ : β ≤ α₁) (hK : 0 < K) (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ → Vec d → Vec d → ℝ, NashAronsonUpperBound P α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → AEMeasurable (fun z => P t x z) volume →
      ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p))) *
            (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
                Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
              normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p)) := by
  have hβ : 0 < β := hα.trans hαβ
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hqα : 0 < q * α := mul_pos hq hα
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_holder_far hd hα hαβ hpq
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far hd hqα
  set c₁ : ℝ := (β / α) ^ ((d : ℝ) / 2) * (K * (4 * Real.pi / β) ^ ((d : ℝ) / 2)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set A₀ : ℝ := c₁ ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) * CB *
    (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  refine ⟨CA * A₀ ^ (1 / q), by positivity, fun P hNA x y t s ht hs hPm g hg => ?_⟩
  have hu : 0 < t + s := by linarith
  set gt : Vec d → ℝ := fun z => Real.exp (-((β - α) * euclideanSq (z - y)) / (4 * s)) * g z
    with hgt
  have hgtm : Measurable gt :=
    ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - α) * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  set H : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal ((β / α) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (s / α) (y - z) * |P t x z| / euclideanHeatKernel (t / β) (x - z))
    with hH
  have hHm : AEMeasurable H volume :=
    ((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far (s / α) y)).measurable
      |>.aemeasurable).mul (continuous_abs.measurable.comp_aemeasurable hPm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable).ennreal_ofReal
  set Mreal : ℝ := c₁ ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi * (s / α)) ^ (-((q - 1) * d) / 2)
    with hMreal
  have hM0 : 0 ≤ Mreal := by positivity
  -- the pointwise bound `h^q ≤ M Φ(s/(qα), · - y)`
  have hpt : ∀ w, H w ^ q ≤
      ENNReal.ofReal Mreal * ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y)) := by
    intro w
    have hΦt := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - w)
    have hΦs0 := euclideanHeatKernel_nonneg (d := d) (div_pos hs hα).le (y - w)
    have hPw := abs_le_heatKernel_of_nashAronson_far hNA hK.le hβ hβα₁ ht x w
    have hr0 : 0 ≤ (β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) * |P t x w| /
        euclideanHeatKernel (t / β) (x - w) :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) hΦs0) (abs_nonneg _)) hΦt.le
    have hrle : (β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) * |P t x w| /
        euclideanHeatKernel (t / β) (x - w) ≤ c₁ * euclideanHeatKernel (s / α) (y - w) := by
      rw [mul_div_assoc]
      calc (β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) *
            (|P t x w| / euclideanHeatKernel (t / β) (x - w))
          ≤ (β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) *
            (K * (4 * Real.pi / β) ^ ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ hΦt.le (by positivity) hPw)
              (mul_nonneg (by positivity) hΦs0)
        _ = c₁ * euclideanHeatKernel (s / α) (y - w) := by rw [hc₁]; ring
    show ENNReal.ofReal ((β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) *
        |P t x w| / euclideanHeatKernel (t / β) (x - w)) ^ q ≤ _
    rw [ENNReal.ofReal_rpow_of_nonneg hr0 hq.le, ← ENNReal.ofReal_mul hM0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) * |P t x w| /
          euclideanHeatKernel (t / β) (x - w)) ^ q
        ≤ (c₁ * euclideanHeatKernel (s / α) (y - w)) ^ q := Real.rpow_le_rpow hr0 hrle hq.le
      _ = c₁ ^ q * euclideanHeatKernel (s / α) (y - w) ^ q := Real.mul_rpow hc₁0.le hΦs0
      _ = Mreal * euclideanHeatKernel (s / (q * α)) (w - y) := by
          rw [euclideanHeatKernel_rpow_far hs hα hq, euclideanHeatKernel_sub_comm_far _ y w,
            hMreal]
          ring
  have hball : ∀ r : ℝ, 1 < r →
      (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ^ q ≤
        ENNReal.ofReal Mreal * ((volume (ball x (r * Real.sqrt t)))⁻¹ *
          ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y))) := by
    intro r _
    calc (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ^ q
        ≤ (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal Mreal * ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y)) :=
          mul_le_mul_right (lintegral_mono hpt) _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
  have hX : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) q H ^ q ≤
      ENNReal.ofReal Mreal * ENNReal.ofReal CB *
        ENNReal.ofReal (euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y)) := by
    simp_rw [normalizedLqNorm_rpow_self_far _ hq H]
    exact hB t ht x y (s / (q * α)) (div_pos hs hqα) (fun w => H w ^ q) (ENNReal.ofReal Mreal)
      hball
  have hY : (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
        Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖gt z‖ₑ) ^ p) ^ (1 / p) ≤
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
        Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun r => mul_le_mul_right (ENNReal.rpow_le_rpow
      (normalizedLqNorm_mono_far _ hp.le fun z =>
        enorm_exp_mul_le_far (exponent_nonpos_far hαβ hs (z - y)) (g z)) hp.le) _)
      (one_div_nonneg.2 hp.le)
  -- the exponents
  have hΦ : euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) =
      (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q := by
    rw [show t / (q * α) + s / (q * α) = (t + s) / (q * α) by ring,
      euclideanHeatKernel_div_eq_rpow_far hqα hu, ← Real.exp_mul]
    congr 2
    ring
  have hMs : Mreal = c₁ ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) *
      s ^ (-((q - 1) * d) / 2) := by
    rw [hMreal, show 4 * Real.pi * (s / α) = (4 * Real.pi / α) * s by ring,
      Real.mul_rpow (by positivity) hs.le]
    ring
  have hprod : Mreal * CB * euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) =
      A₀ * s ^ (-((q - 1) * d) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q := by
    rw [hMs, hΦ, hA₀]
    ring
  have hW0 : 0 ≤ CA * A₀ ^ (1 / q) * (t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) := by positivity
  have hΦ0 : 0 ≤ euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) :=
    euclideanHeatKernel_nonneg (by positivity) _
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|)
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖gt z‖ₑ * H z) :=
        lintegral_congr fun z => heatKernel_mul_eq_far hα hβ hs ht x y z (g z) |P t x z|
    _ ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) q H ^ q) ^ (1 / q) *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
              Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖gt z‖ₑ) ^ p) ^ (1 / p) :=
        hA t ht x gt hgtm H hHm
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal Mreal * ENNReal.ofReal CB *
          ENNReal.ofReal (euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y))) ^ (1 / q) *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
              Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) :=
        mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hX (one_div_nonneg.2 hq.le)) _) hY
    _ = _ := by
        rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (mul_nonneg hM0 hCB.le),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hM0 hCB.le) hΦ0)
            (one_div_nonneg.2 hq.le),
          hprod, rpow_closing_far hpq hA₀0.le hs hu (Real.exp_pos _).le,
          ← mul_assoc (ENNReal.ofReal (CA * A₀ ^ (1 / q) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))),
          ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

/-- **The `P` term of Step 4, `p = ∞`** (Hölder with `q = 1`, plan E7):
`∫ Φ(s/β, y - z) |g(z)| |P(t, x, z)| dz ≤ C (t + s)^{-d/2} e^{-α|x-y|²/(4(t+s))}
  sup_{r ≥ 1} e^{-(β-α)r²/8} ‖g‖_{L^∞(B_{r√t}(x))}`. -/
theorem lemma819_far_green_top (hd : 1 ≤ d) {α β α₁ K : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβα₁ : β ≤ α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ → Vec d → Vec d → ℝ, NashAronsonUpperBound P α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → AEMeasurable (fun z => P t x z) volume →
      ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) := by
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_sup_far hd hα hαβ
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far hd hα
  set c₁ : ℝ := (β / α) ^ ((d : ℝ) / 2) * (K * (4 * Real.pi / β) ^ ((d : ℝ) / 2)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨CA * c₁ * CB * (4 * Real.pi / α) ^ (-(d : ℝ) / 2), by positivity,
    fun P hNA x y t s ht hs hPm g hg => ?_⟩
  have hu : 0 < t + s := by linarith
  set gt : Vec d → ℝ := fun z => Real.exp (-((β - α) * euclideanSq (z - y)) / (4 * s)) * g z
    with hgt
  have hgtm : Measurable gt :=
    ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - α) * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  set H : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal ((β / α) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (s / α) (y - z) * |P t x z| / euclideanHeatKernel (t / β) (x - z))
    with hH
  have hHm : AEMeasurable H volume :=
    ((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far (s / α) y)).measurable
      |>.aemeasurable).mul (continuous_abs.measurable.comp_aemeasurable hPm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable).ennreal_ofReal
  have hpt : ∀ w, H w ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (euclideanHeatKernel (s / α) (w - y)) := by
    intro w
    have hΦt := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - w)
    have hΦs0 := euclideanHeatKernel_nonneg (d := d) (div_pos hs hα).le (y - w)
    have hPw := abs_le_heatKernel_of_nashAronson_far hNA hK.le hβ hβα₁ ht x w
    show ENNReal.ofReal ((β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) *
        |P t x w| / euclideanHeatKernel (t / β) (x - w)) ≤ _
    rw [← ENNReal.ofReal_mul hc₁0.le, euclideanHeatKernel_sub_comm_far _ w y]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]
    calc (β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) *
          (|P t x w| / euclideanHeatKernel (t / β) (x - w))
        ≤ (β / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α) (y - w) *
          (K * (4 * Real.pi / β) ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ hΦt.le (by positivity) hPw)
            (mul_nonneg (by positivity) hΦs0)
      _ = c₁ * euclideanHeatKernel (s / α) (y - w) := by rw [hc₁]; ring
  have hball : ∀ r : ℝ, 1 < r →
      (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ≤
        ENNReal.ofReal c₁ * ((volume (ball x (r * Real.sqrt t)))⁻¹ *
          ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal (euclideanHeatKernel (s / α) (w - y))) := by
    intro r _
    calc (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w
        ≤ (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal c₁ * ENNReal.ofReal (euclideanHeatKernel (s / α) (w - y)) :=
          mul_le_mul_right (lintegral_mono hpt) _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
  have hX := hB t ht x y (s / α) (div_pos hs hα) H (ENNReal.ofReal c₁) hball
  have hS : (⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
        eLpNorm gt ∞ (volume.restrict (ball x (r * Real.sqrt t)))) ≤
      ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
        eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
    iSup₂_mono fun r _ => mul_le_mul_right (eLpNorm_mono hgtm.aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_exp_mul_le_far (exponent_nonpos_far hαβ hs (z - y)) (g z)) _
  have hΦ : euclideanHeatKernel (t / α + s / α) (x - y) =
      (4 * Real.pi / α) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) := by
    rw [show t / α + s / α = (t + s) / α by ring, euclideanHeatKernel_div_eq_rpow_far hα hu]
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|)
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖gt z‖ₑ * H z) :=
        lintegral_congr fun z => heatKernel_mul_eq_far hα hβ hs ht x y z (g z) |P t x z|
    _ ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w)) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm gt ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
        hA t ht x gt hgtm H hHm
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal c₁ * ENNReal.ofReal CB *
          ENNReal.ofReal (euclideanHeatKernel (t / α + s / α) (x - y))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
        mul_le_mul' (mul_le_mul_right hX _) hS
    _ = _ := by
        rw [hΦ, ← ENNReal.ofReal_mul hc₁0.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

/-- **The `P` term of the `B_{r√t}(x)` branch, `p ∈ [2, ∞]`**, with `Γ_p`'s second term
`((t+s)/s)^{d/(2p)} greenTailLpNorm p (β - α) √t x g` (the prefactor is `1` for `p = ∞`). -/
theorem lemma819_far_green (hd : 1 ≤ d) {α β α₁ K : ℝ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hα : 0 < α)
    (hαβ : α < β) (hβα₁ : β ≤ α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ → Vec d → Vec d → ℝ, NashAronsonUpperBound P α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → AEMeasurable (fun z => P t x z) volume →
      ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
            greenTailLpNorm p (β - α) (Real.sqrt t) x g) := by
  by_cases hpt : p = ∞
  · subst hpt
    obtain ⟨C, hC, h⟩ := lemma819_far_green_top hd hα hαβ hβα₁ hK
    refine ⟨C, hC, fun P hNA x y t s ht hs hPm g hg => ?_⟩
    have e : ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * (∞ : ℝ≥0∞).toReal))) = 1 := by
      simp
    rw [e, one_mul]
    unfold greenTailLpNorm
    simp only [↓reduceIte]
    exact h P hNA x y t s ht hs hPm g hg
  · have hp' : 2 ≤ p.toReal := by
      have := ENNReal.toReal_mono hpt hp2
      simpa using this
    have hpq : p.toReal.HolderConjugate (Real.conjExponent p.toReal) :=
      Real.HolderConjugate.conjExponent (by linarith)
    obtain ⟨C, hC, h⟩ := lemma819_far_green_finite hd hα hαβ hβα₁ hK hpq
    refine ⟨C, hC, fun P hNA x y t s ht hs hPm g hg => ?_⟩
    unfold greenTailLpNorm
    simp only [hpt, ↓reduceIte]
    exact h P hNA x y t s ht hs hPm g hg

end GreenTerm

end QSH
