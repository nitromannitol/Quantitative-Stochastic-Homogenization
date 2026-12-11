import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Kernel
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLogSteps
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41EnergyDensity
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient

/-!
# Remark 4.28, (4.169): the small times `t < 1` on unit balls

Armstrong–Kuusi–Mourrat, Section 4.6, Remark 4.28, the piece `t ∈ (0, 1)` of the heat-flow
splitting of `∫ g φ_e`, `g = f_r(x − ·) − Φ_{x,r}`, in `d = 2`.

Filled gap (E-4.28-f, lc-chk2 aside): the printed bound on t ∈ (0, r²) uses (4.2) at scale √t,
valid only for √t ⩾ 1 (AKM 12118-12130, 8250); the piece t < 1, ∫ g(φ − φ ∗ Φ(1)), is bounded on
unit balls by the Gaussian Poincaré inequality at T = 1 with (4.4), (4.133), the d = 2 Sobolev
inequality W^{1,1} ⊂ L² on unit balls, and Lemma A.4 over the centres; the same estimates give
the a.s. existence of the convolutions and the a.e. measurability.

In this file the Gaussian Poincaré step is taken at time `2` around `m = (Φ(2) ∗ u)(w)`
(`integral_heatKernel_mul_sub_sq_le`), and Jensen (`sq_weightedIntegral_le`) with the kernel
bound `lintegral_unitBall_euclideanHeatKernel_le` controls `Φ(s) ∗ u − m` on `B_1(w)`; this
yields, for every `s ∈ (0, 1]` at once,
`∫_{B_1(w)} (u − Φ(s) ∗ u)² ≤ C ∫ Φ(2, y − w) |∇u|²` (`lintegral_ball_sub_heatSmooth_sq_le`),
so the average of `Φ(s) ∗ u` over `B_1(w)` is not needed and (4.133) does not enter. The random
input is (4.4) at radius `√2` (`exists_osBound_sqrt_gaussEnergy`).

* `lintegral_enorm_mul_le_ball`: Hölder on `B_1(w)` and the average over the centres,
  `|B_1| ∫ |g||h| ≤ ∫ ‖g‖_{L²(B_1(w))} ‖h‖_{L²(B_1(w))} dw`.
* `exists_osBound_lintegral_ball`: Lemma A.4 in `w` on the measurable majorant
  `θ(w) (∫ Φ(2, y − w)|∇φ_e|²)^{1/2}`, `θ(w) = ‖g‖_{L²(B_1(w))} + Φ(1, w)`.
* `exists_osBound_rough`: for `t ∈ (0, 1]`, `∫ |g (φ_e − Φ(t) ∗ φ_e)| ≤ Z ≤ O_s(K c A)` almost
  surely, `A = ‖f‖_{L¹} + ‖∇f‖_{L¹} + 9`, through the unit-ball Sobolev sum
  `exists_lintegral_eLpNorm_ball_le`; at `t = 1` this is `I₀`.
* `tendsto_lintegral_mul_sub_heatSmooth`: `∫ |g||u − Φ(sₙ) ∗ u| → 0` for `sₙ → 0` when the
  majorant is finite (the limit for the measurability).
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
theorem sq_weightedIntegral_le (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y ∂μ = 1) (hk : Integrable k μ)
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
theorem lintegral_unitBall_euclideanHeatKernel_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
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
  exact sq_weightedIntegral_le (fun y => heatKernel_nonneg _ _ _) (integral_heatKernel z hs') hk hkh
    hkh2

/-- **The unit-ball estimate**: for `0 < s ≤ 1`,
`∫_{B_1(w)} (u − Φ(s) ∗ u)² ≤ C ∫ Φ(2, y − w) |∇u(y)|² dy`, with the absolute `C = roughConst`.
With `m = (Φ(2) ∗ u)(w)`: the Gaussian Poincaré inequality at time `2` bounds
`V = ∫ Φ(2, y − w) (u − m)²` by `4 ∫ Φ(2, y − w) |∇u|²`; `Φ(2, · − w) ≥ (8π)⁻¹ e^{-1/8}` on the ball
gives `∫_{B_1(w)} (u − m)² ≤ 8π e^{1/8} V`, and Jensen with
`lintegral_unitBall_euclideanHeatKernel_le`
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
            ((continuous_euclideanHeatKernel s).measurable.comp
              (measurable_const.sub measurable_id)))
      _ ≤ ∫⁻ y, ENNReal.ofReal ((u y - m) ^ 2) *
            ENNReal.ofReal (c₂ * euclideanHeatKernel 2 (y - w)) :=
          lintegral_mono fun y => mul_le_mul_of_nonneg_left
            (lintegral_unitBall_euclideanHeatKernel_le hs hs1 w y) zero_le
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


/-! ## The average over the centres -/

section Centres

/-- `w ↦ ‖h‖_{L²(B_1(w))}` is measurable. -/
theorem measurable_eLpNorm_ball {h : Vec 2 → ℝ} (hh : AEStronglyMeasurable h volume) :
    Measurable (fun w => eLpNorm h 2 (volume.restrict (ball w 1))) := by
  have e : (fun w => eLpNorm h 2 (volume.restrict (ball w 1))) = fun w =>
      (∫⁻ z in ball w 1, ‖hh.mk h z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    funext w
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hh.ae_eq_mk),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hh.stronglyMeasurable_mk.aestronglyMeasurable.restrict]
    simp
  rw [e]
  exact (measurable_lintegral_ball (hh.stronglyMeasurable_mk.measurable.enorm.pow_const _) 1)
    |>.pow_const _

/-- **Hölder on unit balls and the average over the centres**: if `‖h‖_{L²(B_1(w))} ≤ Y(w)` for
every `w`, then `|B_1| ∫ |g||h| ≤ ∫ ‖g‖_{L²(B_1(w))} Y(w) dw`. -/
theorem lintegral_enorm_mul_le_ball {g h : Vec 2 → ℝ} (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume) {Y : Vec 2 → ℝ≥0∞}
    (hY : ∀ w, eLpNorm h 2 (volume.restrict (ball w 1)) ≤ Y w) :
    volume (ball (0 : Vec 2) 1) * ∫⁻ z, ‖g z‖ₑ * ‖h z‖ₑ ≤
      ∫⁻ w, eLpNorm g 2 (volume.restrict (ball w 1)) * Y w := by
  have hF : AEMeasurable (fun z => ‖g z‖ₑ * ‖h z‖ₑ) volume := hg.enorm.mul hh.enorm
  rw [lintegral_congr_ae hF.ae_eq_mk, ← lintegral_lintegral_ball _ hF.measurable_mk one_pos]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_congr_ae (ae_restrict_of_ae hF.ae_eq_mk)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hY w) zero_le)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball w 1))
    Real.HolderConjugate.two_two hg.enorm.restrict hh.enorm.restrict
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg.restrict,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh.restrict]
  simpa using hH

variable {u : Vec 2 → ℝ} {G : Vec 2 → Vec 2}

/-- **The small times, pathwise**: for `0 < s ≤ 1`,
`|B_1| ∫ |g||u − Φ(s) ∗ u| ≤ ∫ ‖g‖_{L²(B_1(w))} (C ∫ Φ(2, y − w)|∇u|²)^{1/2} dw`. -/
theorem lintegral_mul_sub_heatSmooth_le (H : HeatCalculusData u G)
    (hG2 : ∀ R : ℝ, 0 < R → MemLp G 2 (volume.restrict (ball 0 R))) (hGm : Measurable G)
    (hE : ∀ w, Integrable (fun y => heatKernel w (Real.sqrt 2) y * euclideanSq (G y)))
    {g : Vec 2 → ℝ} (hg : AEStronglyMeasurable g volume) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    volume (ball (0 : Vec 2) 1) * ∫⁻ z, ‖g z‖ₑ * ‖u z - heatSmooth s u z‖ₑ ≤
      ∫⁻ w, eLpNorm g 2 (volume.restrict (ball w 1)) *
        ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy G w)) :=
  lintegral_enorm_mul_le_ball hg
    (H.aestronglyMeasurable.sub (H.differentiable_heatSmooth hs).continuous.aestronglyMeasurable)
    fun w => eLpNorm_ball_sub_heatSmooth_le H hG2 hGm w (hE w) hs hs1

/-- **The limit `s → 0`, pathwise**: if the majorant of `lintegral_mul_sub_heatSmooth_le` is
finite and `g ∈ L²`, then `∫ |g||u − Φ(sₙ) ∗ u| → 0` for `0 < sₙ ≤ 1`, `sₙ → 0` (dominated
convergence over the centres; `Φ(sₙ) ∗ u → u` in `L²` of every ball). -/
theorem tendsto_lintegral_mul_sub_heatSmooth (H : HeatCalculusData u G)
    (hG2 : ∀ R : ℝ, 0 < R → MemLp G 2 (volume.restrict (ball 0 R))) (hGm : Measurable G)
    (hE : ∀ w, Integrable (fun y => heatKernel w (Real.sqrt 2) y * euclideanSq (G y)))
    {g : Vec 2 → ℝ} (hgm : AEStronglyMeasurable g volume) (hg : MemLp g 2 volume)
    (hfin : ∫⁻ w, eLpNorm g 2 (volume.restrict (ball w 1)) *
      ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy G w)) ≠ ⊤)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs1 : ∀ n, s n ≤ 1) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ‖g z‖ₑ * ‖u z - heatSmooth (s n) u z‖ₑ) atTop (𝓝 0) := by
  set V := volume (ball (0 : Vec 2) 1) with hV
  have hV0 : V ≠ 0 := (volume_ball_pos 0 one_pos).ne'
  have hVt : V ≠ ⊤ := volume_ball_ne_top' 0 1
  have hd : ∀ n, AEStronglyMeasurable (fun z => u z - heatSmooth (s n) u z) volume := fun n =>
    H.aestronglyMeasurable.sub (H.differentiable_heatSmooth (hs0 n)).continuous.aestronglyMeasurable
  set A : ℕ → Vec 2 → ℝ≥0∞ := fun n w => eLpNorm g 2 (volume.restrict (ball w 1)) *
    eLpNorm (fun z => u z - heatSmooth (s n) u z) 2 (volume.restrict (ball w 1)) with hA
  have hAm : ∀ n, AEMeasurable (A n) volume := fun n =>
    ((measurable_eLpNorm_ball hgm).mul (measurable_eLpNorm_ball (hd n))).aemeasurable
  have hlim : ∀ w, Tendsto (fun n => A n w) atTop (𝓝 0) := by
    intro w
    set ρ := euclideanNorm w + 1 with hρ
    have hsub : ball w 1 ⊆ ball (0 : Vec 2) ρ := fun z hz => by
      show euclideanNorm (z - 0) < ρ
      rw [sub_zero]
      have hz' : euclideanNorm (z - w) < 1 := hz
      have := euclideanNorm_add_le_add (z - w) w
      rw [sub_add_cancel] at this
      linarith
    have hρ0 : 0 < ρ := by have := euclideanNorm_nonneg w; linarith
    have hT := H.tendsto_eLpNorm_heatSmooth_sub hρ0 hs0 hst
    have hT' : Tendsto (fun n => eLpNorm (fun z => u z - heatSmooth (s n) u z) 2
        (volume.restrict (ball w 1))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
        (fun n => zero_le) fun n => ?_
      show eLpNorm (u - heatSmooth (s n) u) 2 _ ≤ _
      rw [eLpNorm_sub_comm]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    have hgt : eLpNorm g 2 (volume.restrict (ball w 1)) ≠ ⊤ :=
      (lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) hg).ne
    simpa using ENNReal.Tendsto.const_mul hT' (Or.inr hgt)
  have hdom := tendsto_lintegral_of_dominated_convergence' _ hAm
    (fun n => Eventually.of_forall fun w => mul_le_mul_of_nonneg_left
      (eLpNorm_ball_sub_heatSmooth_le H hG2 hGm w (hE w) (hs0 n) (hs1 n)) zero_le) hfin
    (Eventually.of_forall hlim)
  rw [lintegral_zero] at hdom
  have hup : Tendsto (fun n => V⁻¹ * ∫⁻ w, A n w) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hdom (Or.inr (ENNReal.inv_ne_top.mpr hV0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => zero_le) fun n => ?_
  have h := lintegral_enorm_mul_le_ball hgm (hd n) (Y := fun w =>
    eLpNorm (fun z => u z - heatSmooth (s n) u z) 2 (volume.restrict (ball w 1))) fun w => le_rfl
  calc ∫⁻ z, ‖g z‖ₑ * ‖u z - heatSmooth (s n) u z‖ₑ
      = V⁻¹ * (V * ∫⁻ z, ‖g z‖ₑ * ‖u z - heatSmooth (s n) u z‖ₑ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
    _ ≤ V⁻¹ * ∫⁻ w, A n w := mul_le_mul_of_nonneg_left h zero_le

end Centres


/-! ## Lemma A.4 over the centres -/

section Random

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-- Almost surely, the Gaussian energies `∫ Φ_{w,r} |∇φ_e|²` are finite at every centre and
radius (Caccioppoli for the element `e·x + φ_e` of `A₁`). -/
theorem ae_integrable_heatKernel_mul_euclideanSq_correctorGrad (hΛ : 1 ≤ Λ) (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (w : Vec 2) (r : ℝ), 0 < r →
      Integrable (fun y => heatKernel w r y * euclideanSq (φ.grad a y)) := by
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic, φ.sublinear]
    with a h1 h2 h3 h4
  obtain ⟨W, -, hWg⟩ := exists_harmonicA1_of_corrector a e h1 h2 h3 h4
  intro w r hr
  have hE := W.integrable_heatKernel_mul_euclideanSq_grad hΛ w hr
  rw [hWg] at hE
  have hgm : Measurable (φ.grad a) := φ.measurable_grad.comp (measurable_const.prodMk measurable_id)
  refine ((hE.const_mul 2).add ((integrable_heatKernel w hr).mul_const (2 * euclideanSq e))).mono'
    ((measurable_heatKernel w r).mul (measurable_euclideanSq.comp hgm)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hK0 := heatKernel_nonneg w r y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (euclideanSq_nonneg _))]
  have h := euclideanSq_sub_le_two_mul_add (e + φ.grad a y) e
  rw [add_sub_cancel_left] at h
  calc heatKernel w r y * euclideanSq (φ.grad a y)
      ≤ heatKernel w r y * (2 * euclideanSq (e + φ.grad a y) + 2 * euclideanSq e) :=
        mul_le_mul_of_nonneg_left h hK0
    _ = _ := by simp only [Pi.add_apply]; ring

/-- `(w, a) ↦ ∫ Φ(2, y − w) |∇φ_e(a, y)|² dy` is jointly measurable. -/
theorem measurable_gaussEnergy (φ : Corrector P e) :
    Measurable (fun p : Vec 2 × CoefficientField 2 Λ => gaussEnergy (φ.grad p.2) p.1) := by
  have hK : Measurable fun q : (Vec 2 × CoefficientField 2 Λ) × Vec 2 =>
      heatKernel q.1.1 (Real.sqrt 2) q.2 :=
    measurable_heatKernel_center_radius.comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)
  have hG : Measurable fun q : (Vec 2 × CoefficientField 2 Λ) × Vec 2 => φ.grad q.1.2 q.2 :=
    φ.measurable_grad.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm : StronglyMeasurable (Function.uncurry fun (p : Vec 2 × CoefficientField 2 Λ)
      (y : Vec 2) => heatKernel p.1 (Real.sqrt 2) y * euclideanSq (φ.grad p.2 y)) :=
    (hK.mul (measurable_euclideanSq.comp hG)).stronglyMeasurable
  exact (hm.integral_prod_right (ν := volume)).measurable

private theorem heatKernel_pos' (w : Vec 2) (y : Vec 2) : 0 < heatKernel w 1 y :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- **Lemma A.4 over the centres** (filled gap (E-4.28-f, lc-chk2 aside)): if
`(∫ Φ(2, y − w) |∇φ_e|²)^{1/2} ≤ O_s(c)` at every centre (`s ≥ 1`) and `g ∈ L²` has
`∫ ‖g‖_{L²(B_1(w))} dw < ∞`, then there is `Z ≤ O_s(√C c (∫ ‖g‖_{L²(B_1(w))} dw + 1))` with,
almost surely, `∫ ‖g‖_{L²(B_1(w))} (C ∫ Φ(2, y − w) |∇φ_e|²)^{1/2} dw ≤ Z`. The majorant is
measurable in `a`; `φ_e` itself is not. -/
theorem exists_osBound_lintegral_ball [IsProbabilityMeasure P] (φ : Corrector P e) {s c : ℝ}
    (hs : 1 ≤ s) (hE : ∀ w, OsBound P (fun a => Real.sqrt (gaussEnergy (φ.grad a) w)) s c)
    {g : Vec 2 → ℝ} (hgm : AEStronglyMeasurable g volume) (hg2 : MemLp g 2 volume)
    (hfin : ∫⁻ w, eLpNorm g 2 (volume.restrict (ball w 1)) ≠ ⊤) :
    ∃ Z : CoefficientField 2 Λ → ℝ, OsBound P Z s (Real.sqrt roughConst * c *
        ((∫⁻ w, eLpNorm g 2 (volume.restrict (ball w 1))).toReal + 1)) ∧ (∀ a, 0 ≤ Z a) ∧
      ∀ᵐ a ∂P, ∫⁻ w, eLpNorm g 2 (volume.restrict (ball w 1)) *
        ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy (φ.grad a) w)) ≤
          ENNReal.ofReal (Z a) := by
  set N : Vec 2 → ℝ≥0∞ := fun w => eLpNorm g 2 (volume.restrict (ball w 1)) with hN
  have hNm : Measurable N := measurable_eLpNorm_ball hgm
  have hNt : ∀ w, N w ≠ ⊤ := fun w =>
    (lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) hg2).ne
  set θ : Vec 2 → ℝ := fun w => (N w).toReal + heatKernel 0 1 w with hθ
  have hθ0 : ∀ w, 0 < θ w := fun w => by
    have := heatKernel_pos' 0 w
    have := ENNReal.toReal_nonneg (a := N w)
    simp only [hθ]
    linarith
  have hθm : Measurable θ := hNm.ennreal_toReal.add (measurable_heatKernel 0 1)
  have hN1 : Integrable (fun w => (N w).toReal) :=
    integrable_toReal_of_lintegral_ne_top hNm.aemeasurable hfin
  have hθi : Integrable θ := hN1.add (integrable_heatKernel 0 one_pos)
  have hθint : ∫ w, θ w = (∫⁻ w, N w).toReal + 1 := by
    rw [integral_add hN1 (integrable_heatKernel 0 one_pos), integral_heatKernel 0 one_pos,
      integral_toReal hNm.aemeasurable (Eventually.of_forall fun w => (hNt w).lt_top)]
  set X : Vec 2 → CoefficientField 2 Λ → ℝ := fun w a =>
    θ w * Real.sqrt (gaussEnergy (φ.grad a) w) with hX
  have hXm : Measurable (Function.uncurry X) :=
    (hθm.comp measurable_fst).mul (measurable_gaussEnergy φ).sqrt
  have hX0 : ∀ w a, 0 ≤ X w a := fun w a => mul_nonneg (hθ0 w).le (Real.sqrt_nonneg _)
  have hXb : ∀ w, OsBound P (X w) s (θ w * c) := fun w => (hE w).const_mul (hθ0 w)
  have hc : 0 < c := (hE 0).2.2.1
  have hθc : 0 < ∫ w, θ w * c := by
    rw [integral_mul_const, hθint]
    exact mul_pos (by positivity) hc
  obtain ⟨hae, hY⟩ := osBound_integral hs hXm hX0 (hθm.mul_const c) (hθi.mul_const c) hθc hXb
  have hrc : 0 < Real.sqrt roughConst := Real.sqrt_pos.2 roughConst_pos
  refine ⟨fun a => Real.sqrt roughConst * ∫ w, X w a, ?_,
    fun a => mul_nonneg hrc.le (integral_nonneg fun w => hX0 w a), ?_⟩
  · refine (hY.const_mul hrc).mono_scale (le_of_eq ?_)
    rw [integral_mul_const, hθint]
    ring
  · filter_upwards [hae] with a ha
    calc ∫⁻ w, N w * ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy (φ.grad a) w))
        ≤ ∫⁻ w, ENNReal.ofReal (Real.sqrt roughConst * X w a) := lintegral_mono fun w => by
          rw [← ENNReal.ofReal_toReal (hNt w), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            Real.sqrt_mul roughConst_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (N w).toReal ≤ θ w := by
            have := heatKernel_pos' 0 w
            simp only [hθ]
            linarith
          have h2 := mul_nonneg hrc.le (Real.sqrt_nonneg (gaussEnergy (φ.grad a) w))
          simp only [hX]
          nlinarith
      _ = ENNReal.ofReal (Real.sqrt roughConst * ∫ w, X w a) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (ha.const_mul _)
            (Eventually.of_forall fun w => mul_nonneg hrc.le (hX0 w a))]

end Random


/-! ## The input (4.4) at scale `√2` -/

section Energy

variable {Λ : ℝ}

/-- **`(∫ Φ(2, y − w) |∇φ_e|²)^{1/2} ≤ O_s(c)`** for `s ∈ [1, 2)`, uniformly in the law, `S`,
`e ∈ B₁` and `w`: (4.4) at radius `√2` with the exponent `s/2 < 1`, the ellipticity
`|ξ|² ≤ ξ·aξ` and `e·āe ≤ Λ` give `∫ Φ |∇φ_e|² ≤ 4 D + 2Λ + 2` with `D ≤ O_{s/2}(C)`, and the
square root lands in `O_s`. At `Λ = 1`, `∇φ_e = 0` almost surely. -/
theorem exists_osBound_sqrt_gaussEnergy (hΛ : 1 ≤ Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 → ∀ w : Vec 2,
        OsBound P (fun a => Real.sqrt (gaussEnergy ((S.corrector e).grad a) w)) s c := by
  have hs0 : 0 < s := by linarith
  rcases hΛ.eq_or_lt with h | h
  · subst h
    refine ⟨1, one_pos, fun P hP S e he w => ?_⟩
    have := hP.1
    set φ := S.corrector e
    have hm : Measurable (fun a => Real.sqrt (gaussEnergy (φ.grad a) w)) :=
      ((measurable_gaussEnergy φ).comp (measurable_const.prodMk measurable_id)).sqrt
    refine (osBound_zero hs0 one_pos).of_le_ae hm ?_
    filter_upwards [φ.ae_grad_eq_zero_of_unit_ellipticity le_rfl] with a ha
    have h0 : gaussEnergy (φ.grad a) w = 0 := by
      unfold gaussEnergy
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
        filter_upwards [ha] with y hy
        simp [hy, euclideanSq, dot]), integral_zero]
    rw [h0, Real.sqrt_zero]
  · obtain ⟨C, hC, hen⟩ := theorem_4_1_energy (d := 2) le_rfl h (s := s / 2) (by linarith)
      (by linarith)
    have hs2' : Real.sqrt 2 ^ (-((2 : ℕ) : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    set Cr : ℝ := C * (Real.sqrt 2)⁻¹ with hCr
    have hCr0 : 0 < Cr := by positivity
    have hK0 : 0 < Real.sqrt (2 * Λ + 2) := Real.sqrt_pos.2 (by linarith)
    refine ⟨2 * Cr ^ (1 / 2 : ℝ) + Real.sqrt (2 * Λ + 2) / Real.log 2 ^ s⁻¹,
      by have := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) s⁻¹; positivity,
      fun P hP S e he w => ?_⟩
    have := hP.1
    set φ := S.corrector e
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
    have hs2p : 0 < Real.sqrt 2 := by positivity
    obtain ⟨hint, hD⟩ := hen P hP S e he w (Real.sqrt 2) hsq2
    rw [hs2'] at hD
    set D : CoefficientField 2 Λ → ℝ := fun a => |∫ y, heatKernel w (Real.sqrt 2) y *
      ((1 / 2 : ℝ) * dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y)) -
        (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))| with hDdef
    obtain ⟨Y₀, hDY₀, hY₀⟩ := hD.exists_osBound
    set Y : CoefficientField 2 Λ → ℝ := fun a => max (Y₀ a) 0 with hYdef
    have hY0 : ∀ a, 0 ≤ Y a := fun a => le_max_right _ _
    have hY : OsBound P Y (s / 2) Cr := by
      refine ⟨hY₀.1.max measurable_const, hY₀.2.1, hY₀.2.2.1, ?_⟩
      simpa only [hYdef, max_eq_left (le_max_right _ (0 : ℝ))] using hY₀.2.2.2
    have hDY : D =ᵐ[P] Y := by
      filter_upwards [hDY₀] with a ha
      show D a = max (Y₀ a) 0
      rw [← ha, max_eq_left (show 0 ≤ D a from abs_nonneg _)]
    have hYs := (hY.rpow hY0 (t := 1 / 2) (by norm_num)).const_mul two_pos
    rw [show s / 2 / (1 / 2) = s by ring] at hYs
    have hcst := osBound_of_le_const (P := P) (X := fun _ => Real.sqrt (2 * Λ + 2))
      measurable_const hs0 hK0 (Eventually.of_forall fun _ => le_rfl)
    have hsum := osBound_add hYs hcst hs1
    have hm : Measurable (fun a => Real.sqrt (gaussEnergy (φ.grad a) w)) :=
      ((measurable_gaussEnergy φ).comp (measurable_const.prodMk measurable_id)).sqrt
    refine hsum.of_le_ae hm ?_
    have hA := S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
    have he1 := euclideanSq_le_one_of_euclideanNorm_lt_one he
    have hq : dot e (S.homogenized.mulVec e) ≤ Λ := (hA e).2.trans (by nlinarith)
    filter_upwards [hint, hDY, ae_integrable_heatKernel_mul_euclideanSq_correctorGrad hΛ φ]
      with a ha hDa hEa
    have hK := integrable_heatKernel w hs2p
    have hK1 := integral_heatKernel w hs2p
    set A := ∫ y, heatKernel w (Real.sqrt 2) y *
      dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y)) with hAdef
    have hsplit : ∫ y, heatKernel w (Real.sqrt 2) y *
        ((1 / 2 : ℝ) * dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y)) -
          (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)) =
        (1 / 2 : ℝ) * A - (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e) := by
      have e1 : (fun y => heatKernel w (Real.sqrt 2) y *
          ((1 / 2 : ℝ) * dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y)) -
            (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))) = fun y =>
          (1 / 2 : ℝ) * (heatKernel w (Real.sqrt 2) y *
            dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y))) -
          ((1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)) * heatKernel w (Real.sqrt 2) y := by
        funext y
        ring
      rw [e1, integral_sub (ha.const_mul _) (hK.const_mul _), integral_const_mul,
        integral_const_mul, hK1, mul_one]
    have hAD : A ≤ 2 * D a + dot e (S.homogenized.mulVec e) := by
      have := le_abs_self (∫ y, heatKernel w (Real.sqrt 2) y *
        ((1 / 2 : ℝ) * dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y)) -
          (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e)))
      rw [hsplit] at this
      simp only [hDdef]
      rw [hsplit]
      linarith
    have hEA : gaussEnergy (φ.grad a) w ≤ 2 * A + 2 := by
      unfold gaussEnergy
      calc ∫ y, heatKernel w (Real.sqrt 2) y * euclideanSq (φ.grad a y)
          ≤ ∫ y, (2 * (heatKernel w (Real.sqrt 2) y *
              dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y))) +
              2 * heatKernel w (Real.sqrt 2) y) :=
            integral_mono (hEa w _ hs2p) ((ha.const_mul 2).add (hK.const_mul 2)) fun y => by
              have hK0 := heatKernel_nonneg w (Real.sqrt 2) y
              have h1 := euclideanSq_sub_le_two_mul_add (e + φ.grad a y) e
              rw [add_sub_cancel_left] at h1
              have h2 := (a.elliptic y (e + φ.grad a y)).1
              have h3 : heatKernel w (Real.sqrt 2) y * euclideanSq (φ.grad a y) ≤
                  heatKernel w (Real.sqrt 2) y *
                    (2 * dot (e + φ.grad a y) ((a y).mulVec (e + φ.grad a y)) + 2) :=
                mul_le_mul_of_nonneg_left (by linarith) hK0
              linarith
        _ = 2 * A + 2 := by
            rw [integral_add (ha.const_mul 2) (hK.const_mul 2), integral_const_mul,
              integral_const_mul, hK1]
            ring
    have hE0 := gaussEnergy_nonneg (φ.grad a) w
    have hD0 : 0 ≤ D a := abs_nonneg _
    rw [← Real.sqrt_eq_rpow]
    have hle : gaussEnergy (φ.grad a) w ≤ 4 * Y a + (2 * Λ + 2) := by rw [← hDa]; linarith
    calc Real.sqrt (gaussEnergy (φ.grad a) w)
        ≤ Real.sqrt (4 * Y a + (2 * Λ + 2)) := Real.sqrt_le_sqrt hle
      _ ≤ Real.sqrt (4 * Y a) + Real.sqrt (2 * Λ + 2) := by
          have hY4 : 0 ≤ 4 * Y a := by have := hY0 a; positivity
          have h1 := Real.sq_sqrt hY4
          have h2 := Real.sq_sqrt (show 0 ≤ 2 * Λ + 2 by linarith)
          have h3 := Real.sqrt_nonneg (4 * Y a)
          have h4 := Real.sqrt_nonneg (2 * Λ + 2)
          have h5 : 4 * Y a + (2 * Λ + 2) ≤
              (Real.sqrt (4 * Y a) + Real.sqrt (2 * Λ + 2)) ^ 2 := by nlinarith
          calc Real.sqrt (4 * Y a + (2 * Λ + 2))
              ≤ Real.sqrt ((Real.sqrt (4 * Y a) + Real.sqrt (2 * Λ + 2)) ^ 2) :=
                Real.sqrt_le_sqrt h5
            _ = _ := Real.sqrt_sq (by positivity)
      _ = 2 * Real.sqrt (Y a) + Real.sqrt (2 * Λ + 2) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

end Energy


/-! ## The kernel `g = f_r(x − ·) − Φ_{x,r}` -/

section Kernel

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-- The constant of the unit-ball Sobolev sum (`exists_lintegral_eLpNorm_ball_le`). -/
def ballSobolevConst : ℝ≥0∞ := exists_lintegral_eLpNorm_ball_le.choose

/-- The absolute constant of `exists_osBound_rough`. -/
def roughKernelConst : ℝ :=
  (volume (ball (0 : Vec 2) 1)).toReal⁻¹ * Real.sqrt roughConst * (ballSobolevConst.toReal + 1)

/-- **The small times `t ∈ (0, 1]`** (filled gap (E-4.28-f, lc-chk2 aside)): for
`g = f_r(x − ·) − Φ_{x,r}`, `r ≥ 1`, and `(∫ Φ(2, y − w)|∇φ_e|²)^{1/2} ≤ O_s(c)` at every
centre, there is `Z ≤ O_s(K c (‖f‖_{L¹} + ‖∇f‖_{L¹} + 9))` (`K = roughKernelConst`, absolute)
with, almost surely, for every `t ∈ (0, 1]`, `g (φ_e − Φ(t) ∗ φ_e)` integrable and
`∫ |g (φ_e − Φ(t) ∗ φ_e)| ≤ Z`; at `t = 1` this bounds `I₀ = ∫ g (φ_e − φ_e ∗ Φ(1))`. The
majorant over the centres is almost surely finite (used for the limit `t → 0`). -/
theorem exists_osBound_rough [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) (φ : Corrector P e)
    {s c : ℝ} (hs : 1 ≤ s)
    (hE : ∀ w, OsBound P (fun a => Real.sqrt (gaussEnergy (φ.grad a) w)) s c)
    {f : Vec 2 → ℝ} {g : List (Fin 2) → Vec 2 → ℝ}
    (hw : HasWeakGradient univ f (fun y i => g [i] y)) (hf : Integrable f)
    (hf2 : MemLp f 2 volume) (hg : ∀ i : Fin 2, Integrable (g [i])) {r : ℝ} (hr : 1 ≤ r)
    (x : Vec 2) :
    ∃ Z : CoefficientField 2 Λ → ℝ,
      OsBound P Z s (roughKernelConst * c * ((∫ y, |f y|) + (∑ i : Fin 2, ∫ y, |g [i] y|) + 9)) ∧
      ∀ᵐ a ∂P, (∫⁻ w, eLpNorm (kernelDiff f r x) 2 (volume.restrict (ball w 1)) *
          ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy (φ.grad a) w)) ≠ ⊤) ∧
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          Integrable (fun z => kernelDiff f r x z *
            (φ.potential a z - heatSmooth t (φ.potential a) z)) ∧
          ∫ z, |kernelDiff f r x z * (φ.potential a z - heatSmooth t (φ.potential a) z)| ≤
            Z a := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hCS, hS⟩ := exists_lintegral_eLpNorm_ball_le.choose_spec
  set kd := kernelDiff f r x with hkd
  have hkdi := integrable_kernelDiff hf hr0 x
  have hkdm : AEStronglyMeasurable kd volume := hkdi.aestronglyMeasurable
  have hkd2 := memLp_kernelDiff hf hf2 hr0 x
  have hB := hS kd (kernelDiffGrad g r x) (hasWeakGradient_kernelDiff hw hr0 x) hkd2 hkdi
    fun i => (integral_abs_kernelDiffGrad_le hg hr0 x i).1
  set A : ℝ := (∫ y, |f y|) + (∑ i : Fin 2, ∫ y, |g [i] y|) + 9 with hA
  have hf0 : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ => abs_nonneg _
  have hg0 : ∀ i : Fin 2, 0 ≤ ∫ y, |g [i] y| := fun i => integral_nonneg fun _ => abs_nonneg _
  have hA1 : 1 ≤ A := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i
    linarith
  have hR : (∫⁻ z, ‖kd z‖ₑ) + ∑ i, ∫⁻ z, ‖kernelDiffGrad g r x z i‖ₑ ≤ ENNReal.ofReal A := by
    have h1 : ∫⁻ z, ‖kd z‖ₑ ≤ ENNReal.ofReal ((∫ y, |f y|) + 1) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm hkdi]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [Real.norm_eq_abs] using integral_abs_kernelDiff_le hf hr0 x)
    have h2 : ∀ i : Fin 2, ∫⁻ z, ‖kernelDiffGrad g r x z i‖ₑ ≤
        ENNReal.ofReal ((∫ y, |g [i] y|) + 4) := by
      intro i
      obtain ⟨hi, hle⟩ := integral_abs_kernelDiffGrad_le hg hr0 x i
      rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Real.norm_eq_abs]
      have hri : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
      have := hg0 i
      nlinarith [inv_pos.mpr hr0]
    calc (∫⁻ z, ‖kd z‖ₑ) + ∑ i, ∫⁻ z, ‖kernelDiffGrad g r x z i‖ₑ
        ≤ ENNReal.ofReal ((∫ y, |f y|) + 1) + ∑ i : Fin 2, ENNReal.ofReal ((∫ y, |g [i] y|) + 4) :=
          add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
      _ = ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hg0 i; positivity),
            ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => by
              have := hg0 i; positivity)]
          congr 1
          rw [hA, Fin.sum_univ_two, Fin.sum_univ_two]
          ring
  have hBA := hB.trans (mul_le_mul_of_nonneg_left hR zero_le)
  have hfin : ∫⁻ w, eLpNorm kd 2 (volume.restrict (ball w 1)) ≠ ⊤ :=
    (hBA.trans_lt (ENNReal.mul_lt_top hCS.lt_top ENNReal.ofReal_lt_top)).ne
  have hN : (∫⁻ w, eLpNorm kd 2 (volume.restrict (ball w 1))).toReal ≤
      ballSobolevConst.toReal * A := by
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hCS ENNReal.ofReal_ne_top) hBA).trans
      (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    rfl
  obtain ⟨Z, hZ, hZ0, hZae⟩ := exists_osBound_lintegral_ball φ hs hE hkdm hkd2 hfin
  set V := volume (ball (0 : Vec 2) 1) with hV
  have hV0 : V ≠ 0 := (volume_ball_pos 0 one_pos).ne'
  have hVt : V ≠ ⊤ := volume_ball_ne_top' 0 1
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  have hc : 0 < c := (hE 0).2.2.1
  have hrc : 0 < Real.sqrt roughConst := Real.sqrt_pos.2 roughConst_pos
  refine ⟨fun a => V.toReal⁻¹ * Z a, ?_, ?_⟩
  · refine (hZ.const_mul (inv_pos.mpr hVr)).mono_scale ?_
    have hCS0 := ENNReal.toReal_nonneg (a := ballSobolevConst)
    have hN1 : (∫⁻ w, eLpNorm kd 2 (volume.restrict (ball w 1))).toReal + 1 ≤
        (ballSobolevConst.toReal + 1) * A := by nlinarith
    calc V.toReal⁻¹ * (Real.sqrt roughConst * c *
          ((∫⁻ w, eLpNorm kd 2 (volume.restrict (ball w 1))).toReal + 1))
        ≤ V.toReal⁻¹ * (Real.sqrt roughConst * c * ((ballSobolevConst.toReal + 1) * A)) := by
          gcongr
      _ = roughKernelConst * c * A := by rw [roughKernelConst, ← hV]; ring
  · filter_upwards [hZae, φ.ae_heatCalculusData hΛ, φ.locally_square_integrable,
      ae_integrable_heatKernel_mul_euclideanSq_correctorGrad hΛ φ] with a hZa H hloc hEa
    have hGm : Measurable (φ.grad a) :=
      φ.measurable_grad.comp (measurable_const.prodMk measurable_id)
    refine ⟨(hZa.trans_lt ENNReal.ofReal_lt_top).ne, fun t ht ht1 => ?_⟩
    have hp := lintegral_mul_sub_heatSmooth_le H (fun R hR => (hloc R hR).2) hGm
      (fun w => hEa w _ (Real.sqrt_pos.2 two_pos)) hkdm ht ht1
    have hdm : AEStronglyMeasurable (fun z => kd z *
        (φ.potential a z - heatSmooth t (φ.potential a) z)) volume :=
      hkdm.mul (H.aestronglyMeasurable.sub
        (H.differentiable_heatSmooth ht).continuous.aestronglyMeasurable)
    have hL : ∫⁻ z, ‖kd z * (φ.potential a z - heatSmooth t (φ.potential a) z)‖ₑ ≤
        ENNReal.ofReal (V.toReal⁻¹ * Z a) := by
      simp only [enorm_mul]
      calc ∫⁻ z, ‖kd z‖ₑ * ‖φ.potential a z - heatSmooth t (φ.potential a) z‖ₑ
          = V⁻¹ * (V * ∫⁻ z, ‖kd z‖ₑ * ‖φ.potential a z - heatSmooth t (φ.potential a) z‖ₑ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
        _ ≤ V⁻¹ * ENNReal.ofReal (Z a) := mul_le_mul_of_nonneg_left (hp.trans hZa) zero_le
        _ = ENNReal.ofReal (V.toReal⁻¹ * Z a) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hVr.le), ENNReal.ofReal_inv_of_pos hVr,
              ENNReal.ofReal_toReal hVt]
    refine ⟨⟨hdm, hL.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
    have h := integral_norm_eq_lintegral_enorm hdm
    simp only [Real.norm_eq_abs] at h
    rw [h]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans (le_of_eq ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hVr.le) (hZ0 a))

end Kernel

end Remark428

end QSH

end
