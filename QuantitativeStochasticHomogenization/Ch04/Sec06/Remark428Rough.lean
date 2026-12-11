import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Kernel
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLogSteps
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41EnergyDensity
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient

/-!
# Remark 4.28, (4.169): the small times `t < 1` on unit balls
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH

namespace Remark428

/-! ## A weighted variance identity -/

section Variance

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {k h : α → ℝ}

/-- `∫ k (h − m)² = ∫ k h² − m²` for `∫ k = 1` and `m = ∫ k h`. -/
theorem integral_mul_sub_sq_eq (hk1 : ∫ y, k y ∂μ = 1) (hk : Integrable k μ)
    (hkh : Integrable (fun y => k y * h y) μ) (hkh2 : Integrable (fun y => k y * h y ^ 2) μ) :
    Integrable (fun y => k y * (h y - ∫ y', k y' * h y' ∂μ) ^ 2) μ ∧
      ∫ y, k y * (h y - ∫ y', k y' * h y' ∂μ) ^ 2 ∂μ =
        (∫ y, k y * h y ^ 2 ∂μ) - (∫ y, k y * h y ∂μ) ^ 2 := by
  set m := ∫ y', k y' * h y' ∂μ with hm
  have e : (fun y => k y * (h y - m) ^ 2) =
      fun y => (k y * h y ^ 2 - (2 * m) * (k y * h y)) + m ^ 2 * k y := by
    funext y
    ring
  have i1 : Integrable (fun y => k y * h y ^ 2 - (2 * m) * (k y * h y)) μ :=
    hkh2.sub (hkh.const_mul _)
  have i2 : Integrable (fun y => m ^ 2 * k y) μ := hk.const_mul _
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_sub hkh2 (hkh.const_mul _), integral_const_mul,
    integral_const_mul, hk1, ← hm]
  ring

/-- **Jensen's inequality** for a probability density: `(∫ k h)² ≤ ∫ k h²`. -/
theorem sq_integral_mul_le (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y ∂μ = 1) (hk : Integrable k μ)
    (hkh : Integrable (fun y => k y * h y) μ) (hkh2 : Integrable (fun y => k y * h y ^ 2) μ) :
    (∫ y, k y * h y ∂μ) ^ 2 ≤ ∫ y, k y * h y ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ y, k y * (h y - ∫ y', k y' * h y' ∂μ) ^ 2 ∂μ :=
    integral_nonneg fun y => mul_nonneg (hk0 y) (sq_nonneg _)
  rw [(integral_mul_sub_sq_eq hk1 hk hkh hkh2).2] at h0
  linarith

end Variance

/-! ## The Gaussian Poincaré inequality at time `2` -/

section Poincare

variable {d : ℕ} {u : Vec d → ℝ} {G : Vec d → Vec d}

/-- `Φ_{w,r} u²` is integrable for a potential with the heat calculus: `Φ(r², · − w) ≤ C Ψ_1`. -/
theorem integrable_heatKernel_mul_sq (H : HeatCalculusData u G) (w : Vec d) {r : ℝ}
    (hr : 0 < r) : Integrable (fun y => heatKernel w r y * u y ^ 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  set C : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp (2 * r ^ 2 / 1 ^ 2) *
    (4 * Real.pi * (2 * r ^ 2)) ^ (-(d : ℝ) / 2) * Real.exp (euclideanNorm w / 1) with hC
  have hb : ∀ y, heatKernel w r y ≤ C * expMask d 1 y := by
    intro y
    have h1 := one_le_expMask_mul (d := d) one_pos w y
    have h2 := euclideanHeatKernel_mul_exp_le (d := d) hr2 one_pos (y - w)
    have h3 := euclideanHeatKernel_le_prefactor (d := d) (t := 2 * r ^ 2) (by positivity) (y - w)
    rw [euclideanNorm_sub_comm_weight w y, Real.one_rpow, one_mul] at h1
    have hK0 := euclideanHeatKernel_nonneg (d := d) hr2.le (y - w)
    have hE0 := (expMask_pos (d := d) one_pos y).le
    simp only [heatKernel]
    calc euclideanHeatKernel (r ^ 2) (y - w)
        ≤ euclideanHeatKernel (r ^ 2) (y - w) * (expMask d 1 y *
            (Real.exp (euclideanNorm w / 1) * Real.exp (euclideanNorm (y - w) / 1))) :=
          le_mul_of_one_le_right hK0 h1
      _ = (euclideanHeatKernel (r ^ 2) (y - w) * Real.exp (euclideanNorm (y - w) / 1)) *
            Real.exp (euclideanNorm w / 1) * expMask d 1 y := by ring
      _ ≤ (2 ^ ((d : ℝ) / 2) * Real.exp (2 * r ^ 2 / 1 ^ 2) *
            (4 * Real.pi * (2 * r ^ 2)) ^ (-(d : ℝ) / 2)) *
            Real.exp (euclideanNorm w / 1) * expMask d 1 y := by
          have hA := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)
            hE0
      _ = C * expMask d 1 y := by rw [hC]
  have hi := (integrable_expMask_mul_sq H.aestronglyMeasurable (H.lintegral_expMask_lt_top 1
    one_pos) one_pos).const_mul C
  refine hi.mono' ((measurable_heatKernel w r).aestronglyMeasurable.mul
    (H.aestronglyMeasurable.pow 2)) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg w r y) (sq_nonneg _)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)

/-- The Gaussian energy `∫ Φ(2, y − w) |G(y)|² dy` of a vector field at the centre `w`. -/
def gaussEnergy (G : Vec d → Vec d) (w : Vec d) : ℝ :=
  ∫ y, heatKernel w (Real.sqrt 2) y * euclideanSq (G y)

theorem gaussEnergy_nonneg (G : Vec d → Vec d) (w : Vec d) : 0 ≤ gaussEnergy G w :=
  integral_nonneg fun _ => mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)

theorem heatKernel_sqrt_two (w y : Vec d) :
    heatKernel w (Real.sqrt 2) y = euclideanHeatKernel 2 (y - w) := by
  simp only [heatKernel, Real.sq_sqrt zero_le_two]

/-- **The Gaussian Poincaré inequality at time `2`** (heat variance identity):
`∫ Φ(2, y − w) (u(y) − (Φ(2) ∗ u)(w))² dy ≤ 4 ∫ Φ(2, y − w) |∇u(y)|² dy`. -/
theorem integral_heatKernel_mul_sub_sq_le (H : HeatCalculusData u G)
    (hG2 : ∀ R : ℝ, 0 < R → MemLp G 2 (volume.restrict (ball 0 R))) (hGm : Measurable G)
    (w : Vec d) (hE : Integrable (fun y => heatKernel w (Real.sqrt 2) y * euclideanSq (G y))) :
    Integrable (fun y => heatKernel w (Real.sqrt 2) y * (u y - heatSmooth 2 u w) ^ 2) ∧
      ∫ y, heatKernel w (Real.sqrt 2) y * (u y - heatSmooth 2 u w) ^ 2 ≤ 4 * gaussEnergy G w := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hK := integrable_heatKernel w hs2
  have hK1 := integral_heatKernel w hs2
  have hKu := H.integrable_heatKernel_mul w hs2
  have hKu2 := integrable_heatKernel_mul_sq H w hs2
  have hm : heatSmooth 2 u w = ∫ y, heatKernel w (Real.sqrt 2) y * u y := by
    rw [integral_heatKernel_mul_eq_heatSmooth, Real.sq_sqrt zero_le_two]
  obtain ⟨hint, heq⟩ := integral_mul_sub_sq_eq hK1 hK hKu hKu2
  rw [← hm] at hint heq
  refine ⟨hint, ?_⟩
  have hum : MemLp u 2 (volume.withDensity fun x =>
      ENNReal.ofReal (heatKernel w (Real.sqrt 2) x)) := by
    have hmk := memLp_two_gaussWeight w (Real.sqrt 2) H.aestronglyMeasurable.measurable_mk
      (hKu2.congr (by
        filter_upwards [H.aestronglyMeasurable.ae_eq_mk] with y hy
        rw [hy]))
    exact hmk.ae_eq ((withDensity_absolutelyContinuous _ _).ae_eq
      H.aestronglyMeasurable.ae_eq_mk.symm)
  have hloc : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp G 2 (volume.restrict (ball 0 R)) := fun R hR => ⟨H.memLp_ball R hR, hG2 R hR⟩
  obtain ⟨-, -, -, hvar⟩ :=
    heatVariance_eq_of_weakGradient (T := 2) two_pos w H.weak_gradient hloc hum hGm hE
  have h0 : Integrable (fun x => heatKernel w (Real.sqrt 2) x *
      euclideanSq ((fun _ : Vec d => (0 : Vec d)) x)) := by
    simp only [euclideanSq, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact integrable_zero _ _ _
  have hE' : Integrable (fun x => heatKernel w (Real.sqrt 2) x *
      euclideanSq (G x - (fun _ : Vec d => (0 : Vec d)) x)) := by
    simpa only [sub_zero] using hE
  have hconv := (heatVectorConvolution_sub_energy_le (T := 2) two_pos w hGm measurable_const
    hE h0 hE').2
  have hz : ∀ p, heatVectorConvolution (fun _ : Vec d => (0 : Vec d)) p = 0 := fun p => by
    simp [heatVectorConvolution]
  simp only [hz, sub_zero] at hconv
  simp only [integral_gaussWeight] at hvar
  rw [heq, hm, hvar]
  unfold gaussEnergy
  linarith

end Poincare


/-! ## Unit balls in `d = 2` -/

section UnitBall

theorem euclideanHeatKernel_two_eq (t : ℝ) (v : Vec 2) :
    euclideanHeatKernel t v = (4 * Real.pi * t)⁻¹ * Real.exp (-(euclideanSq v) / (4 * t)) := by
  unfold euclideanHeatKernel
  rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- `Φ(2, y − w) ≥ (8π)⁻¹ e^{-1/8}` on `B_1(w)`. -/
theorem le_heatKernel_sqrt_two {w y : Vec 2} (hy : y ∈ ball w 1) :
    (8 * Real.pi)⁻¹ * Real.exp (-(1 / 8)) ≤ heatKernel w (Real.sqrt 2) y := by
  have hy' : euclideanNorm (y - w) < 1 := hy
  have hq : euclideanSq (y - w) < 1 := by
    rw [euclideanSq_eq_euclideanNorm_sq]
    nlinarith [euclideanNorm_nonneg' (y - w)]
  rw [heatKernel_sqrt_two, euclideanHeatKernel_two_eq, show 4 * Real.pi * 2 = 8 * Real.pi by ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith

/-- **The kernel on a unit ball**: for `0 < s ≤ 1`,
`∫_{B_1(w)} Φ(s, y − z) dz ≤ 8π e^{5/4} Φ(2, y − w)`. Far from the ball (`|y − w|² ≥ 10`) the
kernel is pointwise `≤ 8π e^{5/4} Φ(2, y − w) Φ(1, w − z)`; near it, the mass `1` suffices. -/
theorem lintegral_ball_euclideanHeatKernel_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (w y : Vec 2) :
    ∫⁻ z in ball w 1, ENNReal.ofReal (euclideanHeatKernel s (y - z)) ≤
      ENNReal.ofReal (8 * Real.pi * Real.exp (5 / 4) * euclideanHeatKernel 2 (y - w)) := by
  set q := euclideanSq (y - w) with hq
  have hπ : 0 < Real.pi := Real.pi_pos
  have hK2 : euclideanHeatKernel 2 (y - w) = (8 * Real.pi)⁻¹ * Real.exp (-q / 8) := by
    rw [euclideanHeatKernel_two_eq, show 4 * Real.pi * 2 = 8 * Real.pi by ring,
      show 4 * (2 : ℝ) = 8 by norm_num]
  rcases lt_or_ge q 10 with hq10 | hq10
  · calc ∫⁻ z in ball w 1, ENNReal.ofReal (euclideanHeatKernel s (y - z))
        ≤ ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel s (y - z)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, euclideanHeatKernel s (y - z)) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel_sub hs y)
            (Eventually.of_forall fun z => euclideanHeatKernel_nonneg hs.le _)).symm
      _ ≤ _ := by
          rw [integral_euclideanHeatKernel_sub hs y]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hK2, show 8 * Real.pi * Real.exp (5 / 4) * ((8 * Real.pi)⁻¹ * Real.exp (-q / 8)) =
            Real.exp (5 / 4 + -q / 8) by rw [Real.exp_add]; field_simp]
          exact Real.one_le_exp (by linarith)
  · have hpt : ∀ z ∈ ball w 1, euclideanHeatKernel s (y - z) ≤
        8 * Real.pi * Real.exp (5 / 4) * euclideanHeatKernel 2 (y - w) *
          euclideanHeatKernel 1 (w - z) := by
      intro z hz
      set p := euclideanSq (y - z) with hp
      set a := euclideanSq (w - z) with ha
      have hz' : euclideanNorm (z - w) < 1 := hz
      have ha1 : a < 1 := by
        rw [ha, euclideanSq_eq_euclideanNorm_sq, euclideanNorm_sub_comm_weight]
        nlinarith [euclideanNorm_nonneg' (z - w)]
      have hqp : q ≤ 2 * p + 2 * a := by
        have h := euclideanSq_sub_le_two_mul_add (y - z) (w - z)
        rwa [show y - z - (w - z) = y - w by abel] at h
      have hp4 : 4 ≤ p := by linarith [euclideanSq_nonneg (w - z)]
      have hv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1
      have hkey : s⁻¹ * Real.exp (-p / (4 * s)) ≤ Real.exp (-p / 4) := by
        have h1 : s⁻¹ ≤ Real.exp (p / 4 * (s⁻¹ - 1)) := by
          have h := Real.add_one_le_exp (s⁻¹ - 1)
          rw [sub_add_cancel] at h
          exact h.trans (Real.exp_le_exp.mpr (by nlinarith))
        calc s⁻¹ * Real.exp (-p / (4 * s))
            ≤ Real.exp (p / 4 * (s⁻¹ - 1)) * Real.exp (-p / (4 * s)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-p / 4) := by
              rw [← Real.exp_add]
              congr 1
              field_simp
              ring
      rw [hK2, euclideanHeatKernel_two_eq, euclideanHeatKernel_two_eq, ← hp, ← ha,
        show (4 * Real.pi * 1) = 4 * Real.pi by ring, show (4 : ℝ) * 1 = 4 by norm_num,
        mul_inv, show (4 * Real.pi)⁻¹ * s⁻¹ * Real.exp (-p / (4 * s)) =
          (4 * Real.pi)⁻¹ * (s⁻¹ * Real.exp (-p / (4 * s))) by ring]
      calc (4 * Real.pi)⁻¹ * (s⁻¹ * Real.exp (-p / (4 * s)))
          ≤ (4 * Real.pi)⁻¹ * Real.exp (-p / 4) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ ≤ (4 * Real.pi)⁻¹ * Real.exp (5 / 4 + -q / 8 + -a / 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = _ := by
            rw [Real.exp_add, Real.exp_add]
            field_simp
    have hK0 : 0 ≤ 8 * Real.pi * Real.exp (5 / 4) * euclideanHeatKernel 2 (y - w) := by
      have := euclideanHeatKernel_nonneg (d := 2) zero_le_two (y - w)
      positivity
    calc ∫⁻ z in ball w 1, ENNReal.ofReal (euclideanHeatKernel s (y - z))
        ≤ ∫⁻ z in ball w 1, ENNReal.ofReal (8 * Real.pi * Real.exp (5 / 4) *
            euclideanHeatKernel 2 (y - w)) * ENNReal.ofReal (euclideanHeatKernel 1 (w - z)) :=
          setLIntegral_mono' (measurableSet_ball w 1) fun z hz => by
            rw [← ENNReal.ofReal_mul hK0]
            exact ENNReal.ofReal_le_ofReal (hpt z hz)
      _ ≤ ∫⁻ z, ENNReal.ofReal (8 * Real.pi * Real.exp (5 / 4) *
            euclideanHeatKernel 2 (y - w)) * ENNReal.ofReal (euclideanHeatKernel 1 (w - z)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (8 * Real.pi * Real.exp (5 / 4) * euclideanHeatKernel 2 (y - w)) *
            ENNReal.ofReal (∫ z, euclideanHeatKernel 1 (w - z)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel_sub one_pos w)
              (Eventually.of_forall fun z => euclideanHeatKernel_nonneg zero_le_one _)]
      _ = _ := by rw [integral_euclideanHeatKernel_sub one_pos w, ENNReal.ofReal_one, mul_one]

/-- The constant of the unit-ball estimate, `8 (8π e^{1/8} + 8π e^{5/4})`. -/
def roughConst : ℝ := 8 * (8 * Real.pi * Real.exp (1 / 8) + 8 * Real.pi * Real.exp (5 / 4))

theorem roughConst_pos : 0 < roughConst := by
  unfold roughConst
  have := Real.pi_pos
  positivity

end UnitBall


/-! ## `φ − Φ(s) ∗ φ` on unit balls -/

section BallEstimate

variable {u : Vec 2 → ℝ} {G : Vec 2 → Vec 2}

/-- **Jensen against `Φ(s, z − ·)`**: `((Φ(s) ∗ u)(z) − m)² ≤ ∫ Φ(s, y − z) (u(y) − m)² dy`. -/
theorem sq_heatSmooth_sub_le (H : HeatCalculusData u G) {s : ℝ} (hs : 0 < s) (m : ℝ)
    (z : Vec 2) :
    Integrable (fun y => heatKernel z (Real.sqrt s) y * (u y - m) ^ 2) ∧
      (heatSmooth s u z - m) ^ 2 ≤ ∫ y, heatKernel z (Real.sqrt s) y * (u y - m) ^ 2 := by
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hk := integrable_heatKernel z hs'
  have hku := H.integrable_heatKernel_mul z hs'
  have hku2 := integrable_heatKernel_mul_sq H z hs'
  have hkh : Integrable (fun y => heatKernel z (Real.sqrt s) y * (u y - m)) :=
    (hku.sub (hk.mul_const m)).congr (Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]; ring)
  have hkh2 : Integrable (fun y => heatKernel z (Real.sqrt s) y * (u y - m) ^ 2) :=
    ((hku2.sub (hku.const_mul (2 * m))).add (hk.mul_const (m ^ 2))).congr
      (Eventually.of_forall fun y => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  refine ⟨hkh2, ?_⟩
  have he : heatSmooth s u z - m = ∫ y, heatKernel z (Real.sqrt s) y * (u y - m) := by
    have h1 := integral_heatKernel_mul_eq_heatSmooth z (Real.sqrt s) u
    rw [Real.sq_sqrt hs.le] at h1
    rw [← h1, ← sub_eq_zero]
    have h2 : ∫ y, heatKernel z (Real.sqrt s) y * (u y - m) =
        (∫ y, heatKernel z (Real.sqrt s) y * u y) - (∫ y, heatKernel z (Real.sqrt s) y) * m := by
      rw [← integral_mul_const, ← integral_sub hku (hk.mul_const m)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
    rw [h2, integral_heatKernel z hs']
    ring
  rw [he]
  exact sq_integral_mul_le (fun y => heatKernel_nonneg _ _ _) (integral_heatKernel z hs') hk hkh
    hkh2

/-- **The unit-ball estimate**: for `0 < s ≤ 1`,
`∫_{B_1(w)} (u − Φ(s) ∗ u)² ≤ C ∫ Φ(2, y − w) |∇u(y)|² dy`, with the absolute `C = roughConst`.
With `m = (Φ(2) ∗ u)(w)`: the Gaussian Poincaré inequality at time `2` bounds
`V = ∫ Φ(2, y − w) (u − m)²` by `4 ∫ Φ(2, y − w) |∇u|²`; `Φ(2, · − w) ≥ (8π)⁻¹ e^{-1/8}` on the ball
gives `∫_{B_1(w)} (u − m)² ≤ 8π e^{1/8} V`, and Jensen with `lintegral_ball_euclideanHeatKernel_le`
gives `∫_{B_1(w)} (Φ(s) ∗ u − m)² ≤ 8π e^{5/4} V`. -/
theorem lintegral_ball_sub_heatSmooth_sq_le (H : HeatCalculusData u G)
    (hG2 : ∀ R : ℝ, 0 < R → MemLp G 2 (volume.restrict (ball 0 R))) (hGm : Measurable G)
    (w : Vec 2) (hE : Integrable (fun y => heatKernel w (Real.sqrt 2) y * euclideanSq (G y)))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫⁻ z in ball w 1, ENNReal.ofReal ((u z - heatSmooth s u z) ^ 2) ≤
      ENNReal.ofReal (roughConst * gaussEnergy G w) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set m := heatSmooth 2 u w with hm
  obtain ⟨hVi, hV⟩ := integral_heatKernel_mul_sub_sq_le H hG2 hGm w hE
  rw [← hm] at hVi hV
  set V := ∫ y, heatKernel w (Real.sqrt 2) y * (u y - m) ^ 2 with hVdef
  have hV0 : 0 ≤ V := integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _)
  set c₁ : ℝ := 8 * Real.pi * Real.exp (1 / 8) with hc₁
  set c₂ : ℝ := 8 * Real.pi * Real.exp (5 / 4) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hum : AEMeasurable u volume := H.aestronglyMeasurable.aemeasurable
  -- the potential against the constant `m`
  have hA : ∫⁻ z in ball w 1, ENNReal.ofReal ((u z - m) ^ 2) ≤ ENNReal.ofReal (c₁ * V) := by
    calc ∫⁻ z in ball w 1, ENNReal.ofReal ((u z - m) ^ 2)
        ≤ ∫⁻ z in ball w 1, ENNReal.ofReal (c₁ * (heatKernel w (Real.sqrt 2) z * (u z - m) ^ 2)) :=
          setLIntegral_mono' (measurableSet_ball w 1) fun z hz => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hk := le_heatKernel_sqrt_two hz
            have h1 : 1 ≤ c₁ * heatKernel w (Real.sqrt 2) z := by
              calc (1 : ℝ) = c₁ * ((8 * Real.pi)⁻¹ * Real.exp (-(1 / 8))) := by
                    rw [hc₁, Real.exp_neg]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left hk hc₁0
            nlinarith [sq_nonneg (u z - m)]
      _ ≤ ∫⁻ z, ENNReal.ofReal (c₁ * (heatKernel w (Real.sqrt 2) z * (u z - m) ^ 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (c₁ * V) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hVi.const_mul c₁)
            (Eventually.of_forall fun z => mul_nonneg hc₁0
              (mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _))), integral_const_mul]
  -- the smoothed potential against `m`
  have hB : ∫⁻ z in ball w 1, ENNReal.ofReal ((heatSmooth s u z - m) ^ 2) ≤
      ENNReal.ofReal (c₂ * V) := by
    have hJ : ∀ z, ENNReal.ofReal ((heatSmooth s u z - m) ^ 2) ≤
        ∫⁻ y, ENNReal.ofReal ((u y - m) ^ 2) *
          ENNReal.ofReal (euclideanHeatKernel s (y - z)) := by
      intro z
      obtain ⟨hi, hle⟩ := sq_heatSmooth_sub_le H hs m z
      refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y =>
        mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _))]
      refine lintegral_congr fun y => ?_
      rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
      simp only [heatKernel, Real.sq_sqrt hs.le]
    have hF : AEMeasurable (Function.uncurry fun (z y : Vec 2) =>
        ENNReal.ofReal ((u y - m) ^ 2) * ENNReal.ofReal (euclideanHeatKernel s (y - z)))
        ((volume.restrict (ball w 1)).prod volume) := by
      have h1 : AEMeasurable (fun p : Vec 2 × Vec 2 => u p.2)
          ((volume.restrict (ball w 1)).prod volume) :=
        hum.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h2 : Measurable (fun p : Vec 2 × Vec 2 => euclideanHeatKernel s (p.2 - p.1)) :=
        (continuous_euclideanHeatKernel s).measurable.comp (measurable_snd.sub measurable_fst)
      exact (ENNReal.measurable_ofReal.comp_aemeasurable ((h1.sub_const m).pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp h2).aemeasurable
    calc ∫⁻ z in ball w 1, ENNReal.ofReal ((heatSmooth s u z - m) ^ 2)
        ≤ ∫⁻ z in ball w 1, ∫⁻ y, ENNReal.ofReal ((u y - m) ^ 2) *
            ENNReal.ofReal (euclideanHeatKernel s (y - z)) := lintegral_mono fun z => hJ z
      _ = ∫⁻ y, ∫⁻ z in ball w 1, ENNReal.ofReal ((u y - m) ^ 2) *
            ENNReal.ofReal (euclideanHeatKernel s (y - z)) := lintegral_lintegral_swap hF
      _ = ∫⁻ y, ENNReal.ofReal ((u y - m) ^ 2) *
            ∫⁻ z in ball w 1, ENNReal.ofReal (euclideanHeatKernel s (y - z)) := by
          refine lintegral_congr fun y => ?_
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((continuous_euclideanHeatKernel s).measurable.comp (measurable_const.sub measurable_id)))
      _ ≤ ∫⁻ y, ENNReal.ofReal ((u y - m) ^ 2) *
            ENNReal.ofReal (c₂ * euclideanHeatKernel 2 (y - w)) :=
          lintegral_mono fun y => mul_le_mul_of_nonneg_left
            (lintegral_ball_euclideanHeatKernel_le hs hs1 w y) zero_le
      _ = ∫⁻ y, ENNReal.ofReal (c₂ * (heatKernel w (Real.sqrt 2) y * (u y - m) ^ 2)) := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), heatKernel_sqrt_two]
          congr 1
          ring
      _ = ENNReal.ofReal (c₂ * V) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hVi.const_mul c₂)
            (Eventually.of_forall fun z => mul_nonneg hc₂0
              (mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _))), integral_const_mul]
  -- the triangle inequality
  have hm1 : AEMeasurable (fun z => ENNReal.ofReal (2 * (u z - m) ^ 2))
      (volume.restrict (ball w 1)) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (((hum.sub_const m).pow_const 2).const_mul 2)).restrict
  calc ∫⁻ z in ball w 1, ENNReal.ofReal ((u z - heatSmooth s u z) ^ 2)
      ≤ ∫⁻ z in ball w 1, (ENNReal.ofReal (2 * (u z - m) ^ 2) +
          ENNReal.ofReal (2 * (heatSmooth s u z - m) ^ 2)) := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u z + heatSmooth s u z - 2 * m)])
    _ = 2 * (∫⁻ z in ball w 1, ENNReal.ofReal ((u z - m) ^ 2)) +
          2 * ∫⁻ z in ball w 1, ENNReal.ofReal ((heatSmooth s u z - m) ^ 2) := by
        rw [lintegral_add_left' hm1]
        simp only [ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal (c₁ * V) + 2 * ENNReal.ofReal (c₂ * V) :=
        add_le_add (mul_le_mul_of_nonneg_left hA zero_le)
          (mul_le_mul_of_nonneg_left hB zero_le)
    _ = ENNReal.ofReal (2 * (c₁ + c₂) * V) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (roughConst * gaussEnergy G w) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [roughConst, ← hc₁, ← hc₂]
        nlinarith

/-- `‖u − Φ(s) ∗ u‖_{L²(B_1(w))} ≤ (C ∫ Φ(2, y − w) |∇u|²)^{1/2}` for `0 < s ≤ 1`. -/
theorem eLpNorm_ball_sub_heatSmooth_le (H : HeatCalculusData u G)
    (hG2 : ∀ R : ℝ, 0 < R → MemLp G 2 (volume.restrict (ball 0 R))) (hGm : Measurable G)
    (w : Vec 2) (hE : Integrable (fun y => heatKernel w (Real.sqrt 2) y * euclideanSq (G y)))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    eLpNorm (fun z => u z - heatSmooth s u z) 2 (volume.restrict (ball w 1)) ≤
      ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy G w)) := by
  have hm : AEStronglyMeasurable (fun z => u z - heatSmooth s u z) (volume.restrict (ball w 1)) :=
    (H.aestronglyMeasurable.sub (H.differentiable_heatSmooth hs).continuous.aestronglyMeasurable)
      |>.restrict
  rw [eLpNorm_two_eq_lintegral_ofReal_sq _ hm, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg roughConst_pos.le (gaussEnergy_nonneg G w))
      (by norm_num)]
  exact ENNReal.rpow_le_rpow (lintegral_ball_sub_heatSmooth_sq_le H hG2 hGm w hE hs hs1)
    (by norm_num)

end BallEstimate

end Remark428

end QSH

end
