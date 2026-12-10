import QuantitativeStochasticHomogenization.Ch03.Sec04.Remark319Stationary
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LargeScale
import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements

/-!
# Lemma 9.15: the identity for `K − Q` and the local term (Remark 3.19)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.15 (AKM.txt 23289-23312). This file has the first line
of the printed proof and the part of "Theorem 4.1 and Remark 3.19" that uses Remark 3.19.

* `twoScaleFirstMoment_sub`: "`K(t, x, y) − Q(t, x, y) = ∑_k (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y))
  ∂_{x_k}Q(t, x, y)`" (AKM.txt 23293-23296), the definition (9.59).
* `local_term`: Filled gap (the book only says "Theorem 4.1 and Remark 3.19"): the bound of
  `φ_{e_k}(x) − (φ_{e_k} ∗ Φ_{x,1})(x)` by `O_s(C)`, `s < d`. Remark 3.19 at the centre `x`
  (`remark_3_19_stationary`) bounds the oscillation of `φ_{e_k}` on `B_r(x)` by `C r` for
  `r ≥ X(x)`, almost everywhere on the ball and hence everywhere on it, the potential being the
  continuous version (`forall_mem_ball_of_ae`); so `|φ(x) − φ(z)| ≤ 2C(X(x) + |z − x| + 1)` for
  every `z`, and the first moment of the Gaussian (`integrable_heatKernel_mul_euclideanNorm_sub`)
  with `X(x) ≥ 1`, `X(x) ≤ O_s(C_s)` gives the bound.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

namespace Lemma915

variable {d : ℕ}

/-! ## Elementary facts -/

theorem continuous_euclideanNorm_915 : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)

theorem euclideanNorm_nonneg_915 (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

theorem euclideanNorm_neg_915 (x : Vec d) : euclideanNorm (-x) = euclideanNorm x := by
  simp only [euclideanNorm, euclideanSq, dot, Pi.neg_apply, neg_mul_neg]

theorem euclideanNorm_sub_comm_915 (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [← euclideanNorm_neg_915, neg_sub]

theorem euclideanNorm_sub_le_915 (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have h := euclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem isOpen_ball_915 (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (continuous_euclideanNorm_915.comp (continuous_id.sub continuous_const))
    continuous_const

/-- An almost-everywhere bound on an open ball holds everywhere on it for a continuous function. -/
theorem forall_mem_ball_of_ae {f : Vec d → ℝ} (hf : Continuous f) {x : Vec d} {r m M : ℝ}
    (h : ∀ᵐ z ∂(volume.restrict (ball x r)), |f z - m| ≤ M) :
    ∀ z ∈ ball x r, |f z - m| ≤ M := by
  have hS : IsOpen (ball x r ∩ {z | M < |f z - m|}) :=
    (isOpen_ball_915 x r).inter
      (isOpen_lt continuous_const ((hf.sub continuous_const).abs))
  rw [ae_restrict_iff' (isOpen_ball_915 x r).measurableSet] at h
  have h0 : volume (ball x r ∩ {z | M < |f z - m|}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with z hz hzS
    exact absurd (hz hzS.1) (not_le.2 hzS.2)
  have he := hS.eq_empty_of_measure_zero h0
  intro z hz
  by_contra hc
  have hzS : z ∈ ball x r ∩ {z | M < |f z - m|} := ⟨hz, lt_of_not_ge hc⟩
  rw [he] at hzS
  exact hzS

/-- An almost surely vanishing random variable is `O_s(θ)` for every `s, θ > 0`. -/
theorem aeOsBound_of_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : X =ᵐ[P] 0) {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    AEOsBound P X s θ := by
  refine ⟨aemeasurable_zero.congr hX.symm, hs, hθ, ?_⟩
  calc (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω) 0) ^ s)) ∂P)
      = ∫⁻ _, ENNReal.ofReal 1 ∂P := lintegral_congr_ae (hX.mono fun ω hω => by
        simp only [hω, Pi.zero_apply, max_self, mul_zero, Real.zero_rpow hs.ne', Real.exp_zero])
    _ ≤ 2 := by simp

/-! ## The identity for `K − Q` -/

/-- **The first line of the proof of Lemma 9.15** (AKM.txt 23293-23296), from the definition
(9.59) of `K`: `K − Q = ∑_k (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}Q`. -/
theorem twoScaleFirstMoment_sub (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (t : ℝ) (x y : Vec d) :
    twoScaleFirstMoment A G φ t x y - firstMomentHeatKernel A G t x y =
      ∑ k : Fin d, (φ k x - correctorHeatAverage (φ k) t y) *
        coordinateDerivative k (fun x' => firstMomentHeatKernel A G t x' y) x := by
  unfold twoScaleFirstMoment
  ring

/-- `(φ ∗ Φ(t, ·))(y) = ∫ Φ_{y,√t}(z) φ(z) dz` for `t ≥ 0`. -/
theorem correctorHeatAverage_eq (φ : Vec d → ℝ) {t : ℝ} (ht : 0 ≤ t) (y : Vec d) :
    correctorHeatAverage φ t y = ∫ z, heatKernel y (Real.sqrt t) z * φ z := by
  unfold correctorHeatAverage heatKernel
  rw [Real.sq_sqrt ht]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [mul_comm, ← euclideanHeatKernel_neg, neg_sub]

/-! ## The local term -/

/-- **The local term** (Filled gap; Remark 3.19 at the centre `x`): for `s ∈ (0, d)` there is
`C` such that, for every law, every family `φ_k` of correctors of slopes `e_k` with jointly
measurable, almost surely continuous potentials, every `k` and `x`,
`|φ_k(x) − (φ_k ∗ Φ_{x,1})(x)| ≤ O_s(C)`. -/
theorem local_term (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin d) (x : Vec d),
        AEOsBound P (fun a => |(φ k).potential a x -
          ∫ z, heatKernel x 1 z * (φ k).potential a z|) s C := by
  obtain ⟨β, C, hβ, hC, h⟩ := remark_3_19_stationary d hd Λ hΛ
  obtain ⟨Cs, hCs, h'⟩ := h s hs0 hsd
  set m₁ : ℝ := 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * 1 with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  set K : ℝ := 2 * C * (2 + m₁) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K * Cs, mul_pos hK0 hCs, fun P hP φ hφm hφc k x => ?_⟩
  have := hP.1
  obtain ⟨X, -, hXos, hXae⟩ := h' P hP φ
  have hγ : 1 - β * ((d : ℝ) - s) ≤ 1 := by
    have : 0 ≤ β * ((d : ℝ) - s) := mul_nonneg hβ.le (by linarith)
    linarith
  obtain ⟨hmi, hmb⟩ := integrable_heatKernel_mul_euclideanNorm_sub x (d := d) one_pos
  -- the pointwise bound
  have hpt : ∀ᵐ a ∂P, |(φ k).potential a x - ∫ z, heatKernel x 1 z * (φ k).potential a z| ≤
      K * X x a := by
    filter_upwards [hXae, hφc k, (φ k).ae_heatCalculus hΛ] with a ha hc hH
    obtain ⟨hX1, hXr⟩ := ha x
    set f := (φ k).potential a with hf
    have hosc : ∀ z, |f x - f z| ≤ 2 * C * (X x a + euclideanNorm (z - x) + 1) := by
      intro z
      set r := X x a + euclideanNorm (z - x) + 1 with hr
      have hn := euclideanNorm_nonneg_915 (z - x)
      have hr1 : 1 ≤ r := by linarith
      obtain ⟨-, hae⟩ := hXr r (by linarith) k
      have hall := forall_mem_ball_of_ae hc hae
      have hxb : x ∈ ball x r := by
        show euclideanNorm (x - x) < r
        rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
        linarith
      have hzb : z ∈ ball x r := by show euclideanNorm (z - x) < r; linarith
      have hrp : r ^ (1 - β * ((d : ℝ) - s)) ≤ r := by
        calc r ^ (1 - β * ((d : ℝ) - s)) ≤ r ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hr1 hγ
          _ = r := Real.rpow_one r
      have h1 := hall x hxb
      have h2 := hall z hzb
      have hCr := mul_le_mul_of_nonneg_left hrp hC.le
      calc |f x - f z| ≤ |f x - ⨍ w in ball x r, f w| + |f z - ⨍ w in ball x r, f w| := by
            rw [abs_sub_comm (f z)]
            exact abs_sub_le _ _ _
        _ ≤ 2 * C * r := by linarith
    have hi1 : Integrable (fun z => heatKernel x 1 z) := integrable_heatKernel x one_pos
    have hi2 : Integrable (fun z => heatKernel x 1 z * f z) := hH.2.1 x 1 one_pos
    have heq : f x - ∫ z, heatKernel x 1 z * f z = ∫ z, heatKernel x 1 z * (f x - f z) := by
      simp only [mul_sub]
      rw [integral_sub (hi1.mul_const _) hi2, integral_mul_const, integral_heatKernel x one_pos,
        one_mul]
    have hg : Integrable (fun z => heatKernel x 1 z *
        (2 * C * (X x a + euclideanNorm (z - x) + 1))) := by
      have e : (fun z => heatKernel x 1 z * (2 * C * (X x a + euclideanNorm (z - x) + 1))) =
          fun z => (2 * C * (X x a + 1)) * heatKernel x 1 z +
            (2 * C) * (heatKernel x 1 z * euclideanNorm (z - x)) := by
        funext z; ring
      rw [e]
      exact (hi1.const_mul _).add (hmi.const_mul _)
    have hgv : ∫ z, heatKernel x 1 z * (2 * C * (X x a + euclideanNorm (z - x) + 1)) ≤
        2 * C * (X x a + 1) + 2 * C * m₁ := by
      have e : (fun z => heatKernel x 1 z * (2 * C * (X x a + euclideanNorm (z - x) + 1))) =
          fun z => (2 * C * (X x a + 1)) * heatKernel x 1 z +
            (2 * C) * (heatKernel x 1 z * euclideanNorm (z - x)) := by
        funext z; ring
      rw [e, integral_add (hi1.const_mul _) (hmi.const_mul _), integral_const_mul,
        integral_const_mul, integral_heatKernel x one_pos, mul_one]
      have := mul_le_mul_of_nonneg_left hmb (by positivity : (0 : ℝ) ≤ 2 * C)
      rw [hm₁]
      linarith
    rw [heq]
    calc |∫ z, heatKernel x 1 z * (f x - f z)|
        ≤ ∫ z, heatKernel x 1 z * (2 * C * (X x a + euclideanNorm (z - x) + 1)) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_left (hosc z) (heatKernel_nonneg _ _ _)
      _ ≤ 2 * C * (X x a + 1) + 2 * C * m₁ := hgv
      _ ≤ K * X x a := by
          rw [hK]
          nlinarith [mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ 2 * C * (1 + m₁))]
  -- measurability of the left side
  have hmeas : Measurable (fun a => |(φ k).potential a x -
      ∫ z, heatKernel x 1 z * (φ k).potential a z|) := by
    have h1 : Measurable (fun a => (φ k).potential a x) :=
      (hφm k).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun a => ∫ z, heatKernel x 1 z * (φ k).potential a z) :=
      ((((measurable_heatKernel x 1).comp measurable_snd).mul
        (hφm k)).stronglyMeasurable.integral_prod_right'
          (ν := (volume : Measure (Vec d)))).measurable
    exact (h1.sub h2).abs
  have hos := ((hXos x).const_mul hK0).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  exact hos.of_le_ae hmeas.aemeasurable hpt

end Lemma915

end QSH
