import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421BridgeTranslate
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStatement
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch04.Sec04.GaussianGramComparison
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedSpanEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorLocalizationHypotheses
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallGrowthLocalization
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedEnergyJointMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatShellGrowth
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatGram
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1Quadratic
import QuantitativeStochasticHomogenization.Ch03.Sec03.DimensionA1
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317

/-!
# Lemma 4.22 from Lemma 4.21 as printed: the bridge to `FlucApproximationEstimates`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.22 and its proof (pp. 162–163): "the minimum over a perturbed subspace", (4.15),
Lemma 4.21 ((4.91), proved as `lemma_4_21_printed`) and (4.104),
`sup_{u ∈ A₁(Φ_r)} ∫_{Φ_r − Φ_r^δ} |∇u|² ≤ C ∧ O_s(exp(−c r^{2δ}))`, "an easy consequence of
(3.86), (3.101) and (4.25)".

* `approximation_of_distance491`: the two approximation properties of the proof ("we can thus
  find `u ∈ A₁` and `w ∈ V_r^δ`", pp. 162–163), at the radius `2L + 1` of the library's
  perturbation lemma, from (4.91) by homogeneity.
  Filled gap: the norms of `L²(Φ_r^δ)` and of the library's rescaled tuples (the sup norm over the
  `d` components) are compared (`norm_le_norm_toLp_bridge`, `norm_toLp_le_bridge`), and the full
  heat-kernel norm of `A₁(Φ_r)` is compared with the truncated one by the outer/inner bound `κ`
  ((4.104)).
* `localizationApproximationAtUniform_of_distance491`: Lemma 4.22 at the origin on the event
  where the correctors are controlled (the perturbation lemma
  `LocalizationApproximationAtUniform.of_gaussianGram`); `κ` is (4.104) from the Gaussian energies
  of the corrected coordinates and their Gram bound.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The norms: sup over the components and `L²(Φ_r^δ)` -/

section Norms

variable {T r : ℝ}

/-- The sup norm of a tuple of `L²(B_T)` classes is at most its `ℓ²` norm. -/
theorem norm_le_norm_toLp_bridge (f : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T)) :
    ‖f‖ ≤ ‖(WithLp.toLp 2 f : GradL2 d T)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k =>
    PiLp.norm_apply_le (WithLp.toLp 2 f : GradL2 d T) k

/-- The `ℓ²` norm of a tuple of `L²(B_T)` classes is at most `√d` times its sup norm. -/
theorem norm_toLp_le_bridge (f : Fin d → Lp ℝ 2 (ballMeasure (0 : Vec d) T)) :
    ‖(WithLp.toLp 2 f : GradL2 d T)‖ ≤ Real.sqrt d * ‖f‖ := by
  have h : ‖(WithLp.toLp 2 f : GradL2 d T)‖ ^ 2 ≤ (Real.sqrt d * ‖f‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ k, ‖(WithLp.toLp 2 f : GradL2 d T) k‖ ^ 2 ≤ ∑ _k : Fin d, ‖f‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f k) 2
      _ = d * ‖f‖ ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem euclideanSq_smul_bridge (k : ℝ) (v : Vec d) :
    euclideanSq (k • v) = k ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem truncatedHeatSq_smul_bridge (k : ℝ) (f : Vec d → Vec d) :
    truncatedHeatSq r T (fun x => k • f x) = k ^ 2 * truncatedHeatSq r T f := by
  unfold truncatedHeatSq
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [euclideanSq_smul_bridge]; ring)

theorem sqrt_truncatedHeatSq_smul_bridge {k : ℝ} (hk : 0 ≤ k) (f : Vec d → Vec d) :
    Real.sqrt (truncatedHeatSq r T (fun x => k • f x)) = k * Real.sqrt (truncatedHeatSq r T f) := by
  rw [truncatedHeatSq_smul_bridge, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

theorem localizedGradient_smul_bridge {a : CoefficientField d Λ} {S σ θ C : ℝ}
    (B : LocalizedBasis a 0 T S σ θ C) (k : ℝ) (c : Vec d) (x : Vec d) :
    localizedGradient B (k • c) x = k • localizedGradient B c x := by
  simp only [localizedGradient, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]

/-- The rescaled tuple of `∇w − ∇(∑ c_i w_i)` in the sup norm is at most its `L²(Φ_r^δ)` norm. -/
theorem norm_tuple_sub_le_bridge {a : CoefficientField d Λ} (hr : r ≠ 0) {S σ θ C : ℝ}
    (B : LocalizedBasis a 0 T S σ θ C) (w : HarmonicA1 a) (c : Vec d) :
    ‖(fun k => scaleLp hr (w.ballGrad 0 T k)) -
      (fun k => scaleLp hr (pairCombination (fun i => (B.coordinate i).toPair) c k))‖ ≤
      Real.sqrt (truncatedHeatSq r T fun x => w.grad x - localizedGradient B c x) := by
  refine (norm_le_norm_toLp_bridge _).trans (le_of_eq ?_)
  have e : (WithLp.toLp 2 ((fun k => scaleLp hr (w.ballGrad 0 T k)) -
      (fun k => scaleLp hr (pairCombination (fun i => (B.coordinate i).toPair) c k))) :
        GradL2 d T) = heatTuple hr (w.ballGrad 0 T -
          pairCombination (fun i => (B.coordinate i).toPair) c) := by
    rw [heatTuple_sub]
    rfl
  rw [e, ← sqrt_truncatedHeatSq_eq hr]
  intro k
  filter_upwards [Lp.coeFn_sub (w.ballGrad 0 T k)
      (pairCombination (fun i => (B.coordinate i).toPair) c k), w.ballGrad_ae k,
    pairCombination_ae B c k] with x h1 h2 h3
  rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]

theorem sqrt_truncatedHeatSq_le_tuple_bridge {a : CoefficientField d Λ} (hr : r ≠ 0)
    (w : HarmonicA1 a) :
    Real.sqrt (truncatedHeatSq r T w.grad) ≤
      Real.sqrt d * ‖(fun k => scaleLp hr (w.ballGrad 0 T k))‖ := by
  rw [sqrt_truncatedHeatSq_eq hr w.ballGrad_ae]
  exact norm_toLp_le_bridge _

theorem sqrt_truncatedHeatSq_le_tuple_coord_bridge {a : CoefficientField d Λ} (hr : r ≠ 0)
    {S σ θ C : ℝ} (B : LocalizedBasis a 0 T S σ θ C) (c : Vec d) :
    Real.sqrt (truncatedHeatSq r T (localizedGradient B c)) ≤
      Real.sqrt d * ‖(fun k => scaleLp hr
        (pairCombination (fun i => (B.coordinate i).toPair) c k))‖ := by
  rw [sqrt_truncatedHeatSq_eq hr (pairCombination_ae B c)]
  exact norm_toLp_le_bridge _

end Norms

/-! ## The two approximation properties from (4.91), by homogeneity -/

section Approximation

variable {T r : ℝ}

/-- **The approximation properties of the proof of Lemma 4.22 from (4.91)** (pp. 162–163, "we
can thus find `u ∈ A₁` and `w ∈ V_r^δ`"): if the left side of (4.91) is at most `D`, the Gaussian
energies of `A₁` are integrable and satisfy the outer/inner bound `κ` ((4.104)), then every
`w ∈ A₁` of rescaled norm at most `ρ` is within `√(1+κ) √d ρ (D + τ)` of `V_r^δ`, and every
element of `V_r^δ` of rescaled norm at most `ρ` is within the same distance of `A₁`, for every
`τ > 0`. Filled gap: the conversion between the sup norm of the library's tuples and
`L²(Φ_r^δ)` costs `√d`; the full heat-kernel norm of `A₁(Φ_r)` is at most `(1 + κ)` times the
truncated one. -/
theorem approximation_of_distance491 {a : CoefficientField d Λ} (hd : 0 < d) (hr : 0 < r)
    {S σ θ C₀ : ℝ} (B : LocalizedBasis a 0 T S σ θ C₀) {D τ κ ρ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hdist : localizationDistance491 B r ≤ ENNReal.ofReal D)
    (hint : ∀ w : HarmonicA1 a, Integrable (fun x => heatKernel 0 r x * euclideanSq (w.grad x)))
    (hout : ∀ w : HarmonicA1 a,
      ∫ x in (ball (0 : Vec d) T)ᶜ, heatKernel 0 r x * euclideanSq (w.grad x) ≤
        κ * ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (w.grad x)) :
    (∀ w : HarmonicA1 a, ‖(fun k => scaleLp hr.ne' (w.ballGrad 0 T k))‖ ≤ ρ →
      ∃ c : Vec d, ‖(fun k => scaleLp hr.ne' (w.ballGrad 0 T k)) -
        (fun k => scaleLp hr.ne' (pairCombination (fun i => (B.coordinate i).toPair) c k))‖ ≤
          Real.sqrt (1 + κ) * Real.sqrt d * ρ * (D + τ)) ∧
    (∀ c : Vec d,
      ‖(fun k => scaleLp hr.ne' (pairCombination (fun i => (B.coordinate i).toPair) c k))‖ ≤ ρ →
      ∃ w : HarmonicA1 a,
        ‖(fun k => scaleLp hr.ne' (pairCombination (fun i => (B.coordinate i).toPair) c k)) -
          (fun k => scaleLp hr.ne' (w.ballGrad 0 T k))‖ ≤
          Real.sqrt (1 + κ) * Real.sqrt d * ρ * (D + τ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdR
  have hsκ : 1 ≤ Real.sqrt (1 + κ) := Real.one_le_sqrt.2 (by linarith)
  have hDτ : 0 < D + τ := by linarith
  rw [localizationDistance491] at hdist
  have hd1 := le_trans le_self_add hdist
  have hd2 := le_trans le_add_self hdist
  refine ⟨fun w hw => ?_, fun c hc => ?_⟩
  · set M := Real.sqrt (1 + κ) * Real.sqrt d * ρ with hM
    have hM0 : 0 < M := by positivity
    have hMsq : M ^ 2 = (1 + κ) * d * ρ ^ 2 := by
      rw [hM, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hdR.le]
    -- the truncated norm of `∇w`
    have hN : truncatedHeatSq r T w.grad ≤ d * ρ ^ 2 := by
      have h1 := (sqrt_truncatedHeatSq_le_tuple_bridge hr.ne' (T := T) w).trans
        (mul_le_mul_of_nonneg_left hw hsd.le)
      have h2 := (Real.sqrt_le_iff.1 h1).2
      rwa [mul_pow, Real.sq_sqrt hdR.le] at h2
    -- the full heat-kernel norm, by (4.104)
    have hfull : ∫ x, heatKernel 0 r x * euclideanSq (w.grad x) ≤
        (1 + κ) * truncatedHeatSq r T w.grad := by
      rw [← integral_add_compl (measurableSet_ball (0 : Vec d) T) (hint w)]
      have := hout w
      unfold truncatedHeatSq
      linarith
    set w' := w.smul M⁻¹ with hw'
    have hlin : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (w'.grad x)) ≤ 1 := by
      have e : ∀ x, heatKernel 0 r x * euclideanSq (w'.grad x) =
          M⁻¹ ^ 2 * (heatKernel 0 r x * euclideanSq (w.grad x)) := fun x => by
        rw [hw', HarmonicA1.smul_grad, euclideanSq_smul_bridge]
        ring
      simp_rw [e]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hint w).const_mul _)
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
          (mul_nonneg (heatKernel_pos_of_ne 0 hr.ne' x).le (zero_le_euclideanSq _)))]
      refine ENNReal.ofReal_le_one.2 ?_
      rw [integral_const_mul]
      calc M⁻¹ ^ 2 * ∫ x, heatKernel 0 r x * euclideanSq (w.grad x)
          ≤ M⁻¹ ^ 2 * ((1 + κ) * (d * ρ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hfull.trans
              (mul_le_mul_of_nonneg_left hN (by linarith))) (sq_nonneg _)
        _ = 1 := by
            rw [show (1 + κ) * ((d : ℝ) * ρ ^ 2) = M ^ 2 by rw [hMsq]; ring, inv_pow,
              inv_mul_cancel₀ (pow_ne_zero 2 hM0.ne')]
    have hinf : (⨅ c : Vec d, ENNReal.ofReal (Real.sqrt
        (truncatedHeatSq r T fun x => w'.grad x - localizedGradient B c x))) ≤
          ENNReal.ofReal D :=
      le_trans (le_iSup₂_of_le (f := fun (u : HarmonicA1 a)
        (_ : ∫⁻ x, ENNReal.ofReal (heatKernel 0 r x * euclideanSq (u.grad x)) ≤ 1) =>
          ⨅ c : Vec d, ENNReal.ofReal (Real.sqrt
            (truncatedHeatSq r T fun x => u.grad x - localizedGradient B c x))) w' hlin le_rfl)
        hd1
    obtain ⟨c, hc⟩ := iInf_lt_iff.1
      (hinf.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hDτ).2 (by linarith)))
    have hc' := (ENNReal.ofReal_lt_ofReal_iff hDτ).1 hc
    refine ⟨M • c, (norm_tuple_sub_le_bridge hr.ne' B w (M • c)).trans ?_⟩
    have e : (fun x => w.grad x - localizedGradient B (M • c) x) =
        fun x => M • (w'.grad x - localizedGradient B c x) := by
      funext x
      rw [localizedGradient_smul_bridge, hw', HarmonicA1.smul_grad, smul_sub, smul_smul,
        mul_inv_cancel₀ hM0.ne', one_smul]
    rw [e, sqrt_truncatedHeatSq_smul_bridge hM0.le]
    exact mul_le_mul_of_nonneg_left hc'.le hM0.le
  · set M₂ := Real.sqrt d * ρ with hM₂
    have hM₂0 : 0 < M₂ := by positivity
    have hN : truncatedHeatSq r T (localizedGradient B c) ≤ M₂ ^ 2 :=
      (Real.sqrt_le_iff.1 ((sqrt_truncatedHeatSq_le_tuple_coord_bridge hr.ne' B c).trans
        (mul_le_mul_of_nonneg_left hc hsd.le))).2
    set c' := M₂⁻¹ • c with hc'def
    have e1 : localizedGradient B c' = fun x => M₂⁻¹ • localizedGradient B c x :=
      funext (localizedGradient_smul_bridge B _ c)
    have hc1 : truncatedHeatSq r T (localizedGradient B c') ≤ 1 := by
      rw [e1, truncatedHeatSq_smul_bridge]
      calc M₂⁻¹ ^ 2 * truncatedHeatSq r T (localizedGradient B c) ≤ M₂⁻¹ ^ 2 * M₂ ^ 2 :=
            mul_le_mul_of_nonneg_left hN (sq_nonneg _)
        _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hM₂0.ne')]
    have hinf : (⨅ u : HarmonicA1 a, ENNReal.ofReal (Real.sqrt
        (truncatedHeatSq r T fun x => u.grad x - localizedGradient B c' x))) ≤
          ENNReal.ofReal D :=
      le_trans (le_iSup₂_of_le (f := fun (c : Vec d)
        (_ : truncatedHeatSq r T (localizedGradient B c) ≤ 1) =>
          ⨅ u : HarmonicA1 a, ENNReal.ofReal (Real.sqrt
            (truncatedHeatSq r T fun x => u.grad x - localizedGradient B c x))) c' hc1 le_rfl)
        hd2
    obtain ⟨u, hu⟩ := iInf_lt_iff.1
      (hinf.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hDτ).2 (by linarith)))
    have hu' := (ENNReal.ofReal_lt_ofReal_iff hDτ).1 hu
    refine ⟨u.smul M₂, ?_⟩
    rw [norm_sub_rev]
    refine (norm_tuple_sub_le_bridge hr.ne' B (u.smul M₂) c).trans ?_
    have e : (fun x => (u.smul M₂).grad x - localizedGradient B c x) =
        fun x => M₂ • (u.grad x - localizedGradient B c' x) := by
      funext x
      rw [hc'def, localizedGradient_smul_bridge, HarmonicA1.smul_grad, smul_sub, smul_smul,
        mul_inv_cancel₀ hM₂0.ne', one_smul]
    rw [e, sqrt_truncatedHeatSq_smul_bridge hM₂0.le]
    have hMM : M₂ ≤ Real.sqrt (1 + κ) * Real.sqrt d * ρ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left hM₂0.le hsκ
    calc M₂ * Real.sqrt (truncatedHeatSq r T fun x => u.grad x - localizedGradient B c' x)
        ≤ M₂ * (D + τ) := mul_le_mul_of_nonneg_left hu'.le hM₂0.le
      _ ≤ Real.sqrt (1 + κ) * Real.sqrt d * ρ * (D + τ) :=
          mul_le_mul_of_nonneg_right hMM hDτ.le

end Approximation


/-! ## Lemma 4.22 at the origin on the event of the correctors -/

section AtOrigin

variable {T r : ℝ}

theorem compl_ball_zero_radius_bridge : (ball (0 : Vec d) 0)ᶜ = Set.univ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_univ, iff_true]
  intro hx
  have h : euclideanNorm (x - 0) < 0 := hx
  linarith [zero_le_euclideanNorm (x - 0)]

/-- **Lemma 4.22 at the origin, deterministic** (pp. 162–163): on a realization where the
gradients of `A₁` are the combinations of the corrected coordinates `e_i + ∇φ_{e_i}`, the
correctors are small on `B_r` (so that their Gaussian Gram matrix inside `B_T` is at least
`heatGramConstant d`), their Gaussian energies at scale `√2 r` are at most `E`, and the left side
of (4.91) is at most `D`, the almost sure hypotheses of the perturbation lemma hold with
`κ = 2^{d/2} e^{−T²/(8r²)} d E / heatGramConstant d` ((4.104): the outer Gaussian energy of `A₁`
against the inner one) and `η = √(1+κ) √d (2L+1) (D + τ)`. -/
theorem localizationApproximationAtUniform_of_distance491 {a : CoefficientField d Λ}
    (hΛ : 0 ≤ Λ) (hd : 0 < d) (hr : 0 < r) (hrT : r ≤ T) {S σ θ C₀ : ℝ}
    {B : LocalizedBasis a 0 T S σ θ C₀} {p q : Vec d} {E ε D τ Zv : ℝ}
    (hsmall : linearCoefficient d Λ p q ^ 2 / 2 *
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2))) ≤ 1 / 4)
    (φ : Fin d → Vec d → ℝ) (g : Fin d → Vec d → Vec d)
    (hφg : ∀ i, HasWeakGradient Set.univ (φ i) (g i))
    (hloc : ∀ i, ∀ R : ℝ, 0 < R → MemLp (φ i) 2 (volume.restrict (ball 0 R)) ∧
      MemLp (g i) 2 (volume.restrict (ball 0 R)))
    (harm : ∀ i, HasWeakDivergence Set.univ (fun x => (a x).mulVec (unitVector i + g i x))
      (fun _ => 0))
    (c : Fin d → ℝ)
    (hosc : ∀ i, ∫ x in ball (0 : Vec d) r, (φ i x - c i) ^ 2 ≤
      ε ^ 2 * r ^ 2 * volume.real (ball (0 : Vec d) r))
    (hε : (d : ℝ) * ε ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16) (hE0 : 0 ≤ E)
    (hW : ∀ i, Integrable (fun x => heatKernel 0 (Real.sqrt 2 * r) x *
      euclideanSq (unitVector i + g i x)))
    (hE : ∀ i, ∫ x, heatKernel 0 (Real.sqrt 2 * r) x * euclideanSq (unitVector i + g i x) ≤ E)
    (hrep : ∀ w : HarmonicA1 a, ∃ ξ : Vec d,
      ∀ᵐ x, w.grad x = ∑ i, ξ i • (unitVector i + g i x))
    (hD : 0 ≤ D) (hτ : 0 < τ) (hdist : localizationDistance491 B r ≤ ENNReal.ofReal D)
    (hZ : localizationErrorBound d Λ p q
      (Real.sqrt (1 + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) *
        (d * E / heatGramConstant d)) * Real.sqrt d * (2 * linearCoefficient d Λ p q + 1) *
          (D + τ))
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) *
        (d * E / heatGramConstant d)) T r ≤ Zv) :
    LocalizationApproximationAtUniform a 0 T r hr.ne' B p q
      (Real.sqrt (1 + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) *
        (d * E / heatGramConstant d)) * Real.sqrt d * (2 * linearCoefficient d Λ p q + 1) *
          (D + τ))
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) *
        (d * E / heatGramConstant d)) Zv := by
  set κ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) *
    (d * E / heatGramConstant d) with hκdef
  have hm := heatGramConstant_pos d
  have hκ0 : 0 ≤ κ := mul_nonneg (by positivity)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hE0) hm.le)
  have hL0 := linearCoefficient_nonneg hΛ p q
  have hρ : 0 < 2 * linearCoefficient d Λ p q + 1 := by linarith
  set W : Fin d → Vec d → Vec d := fun i x => unitVector i + g i x with hWdef
  let uR := fun i => localCorrectedCoordinate a 0 r i 0 (φ i) (g i) (hφg i) (hloc i) (harm i)
  let uT := fun i => localCorrectedCoordinate a 0 T i 0 (φ i) (g i) (hφg i) (hloc i) (harm i)
  have hlow := heatGram_lower_bound hr hrT (fun i => (uR i).potential) W
    (fun i => (uR i).square_integrable) (fun i j => (uT i).memLp_grad j)
    (fun i => (uR i).weak_gradient) c (fun i => by
      refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) (hosc i)
      show ((x - 0) i + φ i x - 0 - (x - 0) i - c i) ^ 2 = (φ i x - c i) ^ 2
      ring) hε
  have hgram : ∀ ξ : Vec d,
      ∫ x in (ball (0 : Vec d) T)ᶜ, heatKernel 0 r x * euclideanSq (∑ i, ξ i • W i x) ≤
        κ * ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (∑ i, ξ i • W i x) :=
    fun ξ => outer_le_of_gaussianGram hr.ne' (hr.le.trans hrT) W hm hE0 hW hE hlow ξ
  have hWr : ∀ i, Integrable (fun x => heatKernel 0 r x * euclideanSq (W i x)) := fun i =>
    Integrable.heatKernel_of_sqrt_two 0 hr.ne' (hW i)
  have hint : ∀ w : HarmonicA1 a,
      Integrable (fun x => heatKernel 0 r x * euclideanSq (w.grad x)) := fun w => by
    obtain ⟨ξ, hξ⟩ := hrep w
    have h := integrableOn_outer_of_span (T := 0) W hWr w ξ hξ hr.ne'
    rwa [compl_ball_zero_radius_bridge, integrableOn_univ] at h
  have hout : ∀ w : HarmonicA1 a,
      ∫ x in (ball (0 : Vec d) T)ᶜ, heatKernel 0 r x * euclideanSq (w.grad x) ≤
        κ * ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (w.grad x) := fun w => by
    obtain ⟨ξ, hξ⟩ := hrep w
    exact outer_le_of_span W hgram w ξ hξ
  obtain ⟨hAV, hVA⟩ := approximation_of_distance491 hd hr B hD hτ hκ0 hρ hdist hint hout
  have hη : 0 ≤ Real.sqrt (1 + κ) * Real.sqrt d * (2 * linearCoefficient d Λ p q + 1) *
      (D + τ) := by positivity
  exact LocalizationApproximationAtUniform.of_gaussianGram hΛ hr.ne' (hr.le.trans hrT) hη hsmall
    W hm hE0 hW hE hlow le_rfl hrep hAV hVA hZ

end AtOrigin

/-! ## The numerical bound of the perturbation lemma -/

section Numeric

/-- **The localization error from the bound of the perturbation lemma** (the last display of the
proof of Lemma 4.22, p. 163): with `η = √(1+κ) √d (2L+1)(D+τ)`, `κ ≤ c_κ G`,
`G = 2^{d/2} e^{−T²/(8r²)} ≤ c_G τ`, the smaller of the deterministic bound and the bound of the
perturbation lemma is at most `K (D + τ)`, `K` depending only on `d`, `Λ`, `c_κ`, `c_G`, `s₁`. -/
theorem min_cap_localizationErrorBound_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {p q : Vec d}
    (hp : euclideanNorm p ≤ 1) (hq : euclideanNorm q ≤ 1) {κ D τ s₁ cκ cG T r : ℝ}
    (hκ0 : 0 ≤ κ) (hcκ : 0 ≤ cκ) (hcG : 0 ≤ cG)
    (hκ : κ ≤ cκ * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2))))
    (hGτ : (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) ≤ cG * τ)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hs₁ : Real.sqrt (1 + κ) ≤ s₁) :
    min (localizationCap d Λ) (localizationErrorBound d Λ p q
      (Real.sqrt (1 + κ) * Real.sqrt d * (2 * linearCoefficient d Λ p q + 1) * (D + τ)) κ T r) ≤
      ((((d : ℝ) * Λ / 2 + ((d : ℝ) * d * Λ + d) / 2) * (d * (2 * ((d : ℝ) * d * Λ + d) + 1) ^ 2) *
          cκ * cG + ((d : ℝ) * d * Λ + d) / 2 * cG) +
        (((d : ℝ) ^ 2 * Λ * (2 * (2 * ((d : ℝ) * d * Λ + d) + 1) + 1) / 2 +
          ((d : ℝ) * d * Λ + d)) + localizationCap d Λ) *
          (s₁ * Real.sqrt d * (2 * ((d : ℝ) * d * Λ + d) + 1))) * (D + τ) := by
  set L := linearCoefficient d Λ p q with hLdef
  set L₁ : ℝ := (d : ℝ) * d * Λ + d with hL₁def
  set G := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(T ^ 2) / (8 * r ^ 2)) with hGdef
  set cap := localizationCap d Λ with hcap
  have hL0 : 0 ≤ L := linearCoefficient_nonneg hΛ p q
  have hL1 : L ≤ L₁ := linearCoefficient_le hΛ hp hq
  have hG0 : 0 ≤ G := by positivity
  have hcap0 : 0 < cap := localizationCap_pos hΛ
  have hs₁0 : 0 ≤ s₁ := (Real.sqrt_nonneg _).trans hs₁
  have hDτ : 0 ≤ D + τ := by linarith
  set B := s₁ * Real.sqrt d * (2 * L₁ + 1) with hBdef
  have hB0 : 0 ≤ B := by positivity
  set η := Real.sqrt (1 + κ) * Real.sqrt d * (2 * L + 1) * (D + τ) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hηB : η ≤ B * (D + τ) := by
    rw [hηdef, hBdef]
    gcongr
  set A₁ := ((d : ℝ) * Λ / 2 + L₁ / 2) * (d * (2 * L₁ + 1) ^ 2) with hA₁
  set A₃ := (d : ℝ) ^ 2 * Λ * (2 * (2 * L₁ + 1) + 1) / 2 + L₁ with hA₃
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₃0 : 0 ≤ A₃ := by positivity
  have hτD : τ ≤ D + τ := by linarith
  by_cases hη1 : η ≤ 1
  · refine (min_le_right _ _).trans ?_
    have h1 : localizationErrorBound d Λ p q η κ T r ≤
        (((d : ℝ) * Λ / 2 + L₁ / 2) * (κ * (d * (2 * L₁ + 1) ^ 2)) + L₁ / 2 * G) +
          ((d : ℝ) ^ 2 * Λ * (2 * (2 * L₁ + 1) + 1) / 2 + L₁) * η := by
      unfold localizationErrorBound
      rw [← hLdef, ← hGdef]
      gcongr
    have h2 : κ * (d * (2 * L₁ + 1) ^ 2) ≤ cκ * (cG * τ) * (d * (2 * L₁ + 1) ^ 2) := by
      gcongr
      exact hκ.trans (mul_le_mul_of_nonneg_left hGτ hcκ)
    have h3 : L₁ / 2 * G ≤ L₁ / 2 * (cG * τ) := by gcongr
    have h4 : A₃ * η ≤ A₃ * (B * (D + τ)) := mul_le_mul_of_nonneg_left hηB hA₃0
    have h5 : ((d : ℝ) * Λ / 2 + L₁ / 2) * (κ * (d * (2 * L₁ + 1) ^ 2)) ≤
        ((d : ℝ) * Λ / 2 + L₁ / 2) * (cκ * (cG * τ) * (d * (2 * L₁ + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : A₁ * cκ * cG * τ ≤ A₁ * cκ * cG * (D + τ) :=
      mul_le_mul_of_nonneg_left hτD (by positivity)
    have h7 : L₁ / 2 * cG * τ ≤ L₁ / 2 * cG * (D + τ) :=
      mul_le_mul_of_nonneg_left hτD (by positivity)
    have h8 : 0 ≤ cap * B * (D + τ) := by positivity
    have e1 : ((d : ℝ) * Λ / 2 + L₁ / 2) * (cκ * (cG * τ) * (d * (2 * L₁ + 1) ^ 2)) =
        A₁ * cκ * cG * τ := by rw [hA₁]; ring
    have e2 : ((d : ℝ) ^ 2 * Λ * (2 * (2 * L₁ + 1) + 1) / 2 + L₁) * η = A₃ * η := by rw [hA₃]
    have e3 : ((A₁ * cκ * cG + L₁ / 2 * cG) + (A₃ + cap) * B) * (D + τ) =
        A₁ * cκ * cG * (D + τ) + L₁ / 2 * cG * (D + τ) + A₃ * (B * (D + τ)) +
          cap * B * (D + τ) := by ring
    rw [e3]
    linarith
  · refine (min_le_left _ _).trans ?_
    have hη1' : 1 < η := not_le.mp hη1
    have h1 : cap ≤ cap * (B * (D + τ)) := by
      have := mul_le_mul_of_nonneg_left (hη1'.le.trans hηB) hcap0.le
      linarith
    have h2 : 0 ≤ (A₁ * cκ * cG + L₁ / 2 * cG) * (D + τ) := by positivity
    have h3 : 0 ≤ A₃ * B * (D + τ) := by positivity
    have e3 : ((A₁ * cκ * cG + L₁ / 2 * cG) + (A₃ + cap) * B) * (D + τ) =
        (A₁ * cκ * cG + L₁ / 2 * cG) * (D + τ) + A₃ * B * (D + τ) + cap * (B * (D + τ)) := by
      ring
    rw [e3]
    linarith

end Numeric

/-! ## The Gaussian energies of the corrected coordinates from (3.86) -/

section Energy

theorem integral_heatKernel_le_of_ballAverage {f : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hfi : ∀ R : ℝ, 0 < R → IntegrableOn f (ball (0 : Vec d) R)) {r : ℝ} (hr : 0 < r)
    (hint : Integrable fun x => heatKernel 0 r x * f x) {A : ℝ} (hA : 0 ≤ A)
    (havg : ∀ t : ℝ, r ≤ t →
      ∫ x in ball (0 : Vec d) t, f x ≤ A * volume.real (ball (0 : Vec d) t)) :
    ∫ x, heatKernel 0 r x * f x ≤ heatShellConstant d 0 * A := by
  have hball : ∀ n : ℕ, ∫ x in ball (0 : Vec d) ((n : ℝ) + 1), heatKernel 0 r x * f x ≤
      heatShellConstant d 0 * A := fun n =>
    integral_heatKernel_mul_le_of_ball_growth hf0 (hfi _ (by positivity)) hr hA 0 fun t ht => by
      rw [pow_zero, mul_one]
      refine le_trans ?_ (havg t ht)
      exact setIntegral_mono_set (hfi t (hr.trans_le ht))
        (Eventually.of_forall fun x => hf0 x) Set.inter_subset_right.eventuallyLE
  have hmono : Monotone fun n : ℕ => ball (0 : Vec d) ((n : ℝ) + 1) := fun m n hmn x hx => by
    have h : euclideanNorm (x - 0) < (m : ℝ) + 1 := hx
    show euclideanNorm (x - 0) < (n : ℝ) + 1
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hU : (⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (x - 0))
    exact ⟨n, show euclideanNorm (x - 0) < (n : ℝ) + 1 by linarith⟩
  have ht := tendsto_setIntegral_of_monotone (fun n => measurableSet_ball (0 : Vec d) _) hmono
    (by rw [hU]; exact hint.integrableOn)
  rw [hU, Measure.restrict_univ] at ht
  exact le_of_tendsto' ht hball

private theorem euclideanSq_add_le_two_bridge (v w : Vec d) :
    euclideanSq (v + w) ≤ 2 * euclideanSq v + 2 * euclideanSq w := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (v i - w i)]

private theorem euclideanSq_unitVector_bridge (i : Fin d) :
    euclideanSq (unitVector i : Vec d) = 1 := by
  simp [euclideanSq, dot, unitVector, Pi.single_apply]

/-- **The Gaussian energy of a corrected coordinate** from the bound (3.86) of its gradient on the
balls above the scale: if `⨍_{B_t} |∇φ|² ≤ C²` for `t ≥ r`, then
`∫ Φ_r |e + ∇φ|² ≤ heatShellConstant d 0 · (2 + 2 C²)`. -/
theorem integral_heatKernel_correctedColumn_le {g : Vec d → Vec d} (i : Fin d) {r C : ℝ}
    (hr : 0 < r) (hint : Integrable fun x => heatKernel 0 r x * euclideanSq (unitVector i + g x))
    (hloc : ∀ R : ℝ, 0 < R → MemLp g 2 (volume.restrict (ball (0 : Vec d) R)))
    (h386 : ∀ t : ℝ, r ≤ t → ⨍ x in ball (0 : Vec d) t, euclideanSq (g x) ≤ C ^ 2) :
    ∫ x, heatKernel 0 r x * euclideanSq (unitVector i + g x) ≤
      heatShellConstant d 0 * (2 + 2 * C ^ 2) := by
  have hg : ∀ R : ℝ, 0 < R → IntegrableOn (fun x => euclideanSq (g x)) (ball (0 : Vec d) R) :=
    fun R hR => integrable_euclideanSq_of_memLp (hloc R hR)
  have hW : ∀ R : ℝ, 0 < R →
      IntegrableOn (fun x => euclideanSq (unitVector i + g x)) (ball (0 : Vec d) R) := by
    intro R hR
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    refine ((integrable_const (2 : ℝ)).add ((hg R hR).const_mul 2)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact (continuous_euclideanSq.measurable.comp_aemeasurable
        ((aemeasurable_const.add
          (hloc R hR).aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_euclideanSq _)]
      simp only [Pi.add_apply]
      have := euclideanSq_add_le_two_bridge (unitVector i : Vec d) (g x)
      rw [euclideanSq_unitVector_bridge] at this
      linarith
  refine integral_heatKernel_le_of_ballAverage (fun x => zero_le_euclideanSq _) hW hr hint
    (by positivity) fun t ht => ?_
  have ht0 : 0 < t := hr.trans_le ht
  have hv := volume_real_ball_pos (0 : Vec d) ht0
  have havg := h386 t ht
  rw [setAverage_eq, smul_eq_mul] at havg
  have hint2 : ∫ x in ball (0 : Vec d) t, euclideanSq (g x) ≤
      C ^ 2 * volume.real (ball (0 : Vec d) t) := by
    rw [inv_mul_le_iff₀ hv] at havg
    linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) t)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 t)
  calc ∫ x in ball (0 : Vec d) t, euclideanSq (unitVector i + g x)
      ≤ ∫ x in ball (0 : Vec d) t, (2 + 2 * euclideanSq (g x)) := by
        refine setIntegral_mono (hW t ht0) ((integrable_const _).add ((hg t ht0).const_mul 2))
          fun x => ?_
        have := euclideanSq_add_le_two_bridge (unitVector i : Vec d) (g x)
        rw [euclideanSq_unitVector_bridge] at this
        linarith
    _ = 2 * volume.real (ball (0 : Vec d) t) +
          2 * ∫ x in ball (0 : Vec d) t, euclideanSq (g x) := by
        rw [integral_add (integrable_const _) ((hg t ht0).const_mul 2), integral_const_mul,
          setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (2 + 2 * C ^ 2) * volume.real (ball (0 : Vec d) t) := by nlinarith

end Energy

/-! ## Lemma 4.22 at the origin for the laws of `FlucLaw` -/

section Origin

private theorem osBound_max_zero_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun ω => max (X ω) 0) s θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  have e : ∀ ω, max (max (X ω) 0) 0 = max (X ω) 0 := fun ω => max_eq_left (le_max_right _ _)
  exact ⟨hm.max measurable_const, hs, hθ, by simpa only [e] using hint⟩

/-- The smallness conditions of the perturbation lemma hold above a deterministic radius: the
Gaussian mass outside `B_{r^{1+δ}}` and the oscillation `C r^{−μ}` of the correctors are small. -/
theorem exists_radius_bridge {δ μ L₁ C : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) :
    ∃ R : ℝ, ∀ r : ℝ, R ≤ r →
      L₁ ^ 2 / 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-(localizationOuterRadius δ r ^ 2) / (8 * r ^ 2))) ≤ 1 / 4 ∧
      (d : ℝ) * (C * r ^ (-μ)) ^ 2 ≤ (1 / 4 : ℝ) ^ d / 16 := by
  obtain ⟨R₀, hR₀, hexp⟩ := exists_exp_neg_le_rpow hδ 1
  have h1 : Tendsto (fun r : ℝ => L₁ ^ 2 / 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) * r ^ (-(1 : ℝ))))
      atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop one_pos).const_mul ((2 : ℝ) ^ ((d : ℝ) / 2))).const_mul
      (L₁ ^ 2 / 2)
  have h2 : Tendsto (fun r : ℝ => (d : ℝ) * (C * r ^ (-μ)) ^ 2) atTop (nhds 0) := by
    simpa using (((tendsto_rpow_neg_atTop hμ).const_mul C).pow 2).const_mul (d : ℝ)
  have hq : (0 : ℝ) < (1 / 4 : ℝ) ^ d / 16 := by positivity
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((h1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((h2.eventually (Iic_mem_nhds hq)).and (eventually_ge_atTop (max R₀ 1))))
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hR r hr
  refine ⟨le_trans ?_ hA, hB⟩
  have hr0 : R₀ ≤ r := (le_max_left _ _).trans hC
  gcongr
  exact hexp r hr0

/-- **Lemma 4.22 at the origin** for `α < d/s` (Proposition 4.11 extension) (`lemma_4_21_ext`). -/
theorem lemma_4_22_origin_ext (hd : 2 ≤ d) (hΛ : 1 < Λ) {δ s α γ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hs2 : s < 2) (hα : 0 < α) (hαs : α < (d : ℝ) / s) (hγ : 0 < γ)
    (hγ1 : γ < α * (1 + δ) + δ) (hγ2 : γ < (d : ℝ) / s) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
        ∀ Q : Measure (CoefficientField d Λ), FlucLaw s α CF Q →
        ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∃ Z : CoefficientField d Λ → ℝ, OsBound Q Z s (C * r ^ (-γ)) ∧
            ∀ᵐ a ∂Q, |J1Heat a 0 r p q - localizedJ1 (W a 0 r hr) r p q| ≤ Z a := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  obtain ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, h421⟩ :=
    lemma_4_21_ext d hd Λ hΛ δ s α γ hδ hs hs2 hα hαs hγ hγ1 hγ2
  refine ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, fun CF hCF => ?_⟩
  obtain ⟨C, hC, h421'⟩ := h421 CF hCF
  -- (3.85)-(3.86): Lemma 3.17 at the exponent `γs`
  have hsγ0 : 0 < γ * s := mul_pos hγ hs
  have hsγd : γ * s < d := (lt_div_iff₀ hs).1 hγ2
  obtain ⟨β3, C3, ε3, D3, α3, hβ3, hC3, _, _, _, h317⟩ := lemma_3_17 d hd Λ hΛ
  obtain ⟨δ3, A3, Cα3, Cs3, _, _, _, _, hCs3, h317'⟩ := h317 (γ * s) hsγ0 hsγd
  set μ := β3 * ((d : ℝ) - γ * s) with hμdef
  have hμ : 0 < μ := mul_pos hβ3 (by linarith)
  -- the constants of (4.104) and of the perturbation lemma
  set E := heatShellConstant d 0 * (2 + 2 * C3 ^ 2) with hEdef
  have hsc0 : 0 ≤ heatShellConstant d 0 := by
    unfold heatShellConstant heatShellSum
    exact mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
      (tsum_nonneg fun j => by positivity)
  have hE0 : 0 ≤ E := by positivity
  have hm := heatGramConstant_pos d
  set cκ := (d : ℝ) * E / heatGramConstant d with hcκ
  have hcκ0 : 0 ≤ cκ := by positivity
  obtain ⟨R₀, hR₀, hexp⟩ := exists_exp_neg_le_rpow hδ γ
  set cG := (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + R₀ ^ γ) with hcG
  have hcG0 : 0 ≤ cG := by positivity
  set s₁ := Real.sqrt (1 + cκ * (2 : ℝ) ^ ((d : ℝ) / 2)) with hs₁
  set L₁ : ℝ := (d : ℝ) * d * Λ + d with hL₁
  set cap := localizationCap d Λ with hcap
  have hcap0 : 0 < cap := localizationCap_pos hΛ0
  set K := ((((d : ℝ) * Λ / 2 + L₁ / 2) * (d * (2 * L₁ + 1) ^ 2) * cκ * cG + L₁ / 2 * cG) +
    (((d : ℝ) ^ 2 * Λ * (2 * (2 * L₁ + 1) + 1) / 2 + L₁) + cap) *
      (s₁ * Real.sqrt d * (2 * L₁ + 1))) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨R₁, hR₁⟩ := exists_radius_bridge (d := d) (L₁ := L₁) (C := C3) hδ hμ
  set Rb := max R₁ 2 with hRb
  have hRb0 : 0 < Rb := lt_of_lt_of_le two_pos (le_max_right _ _)
  set K' := K + cap * Rb ^ γ with hK'
  have hK'0 : 0 < K' := by positivity
  have hl2 : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set CZ := (2 : ℝ) ^ s⁻¹ * max (cap * Cs3 ^ γ)
    (K' * (2 * (2 : ℝ) ^ s⁻¹ * (C + 1 / Real.log 2 ^ s⁻¹))) with hCZ
  refine ⟨CZ, by positivity, fun Q hQ W r hr p q hp hq => ?_⟩
  have hL := hQ.1
  have : IsProbabilityMeasure Q := hL.1
  have hr0 : 0 < r := by linarith
  have hrγ : 0 < r ^ (-γ) := Real.rpow_pos_of_pos hr0 _
  obtain ⟨S⟩ := homogenizationDataExists d hd Λ hΛ Q hL
  obtain ⟨X, Y3, hXos, hX1, _, hXae⟩ := h317' Q hL S
  obtain ⟨Y, hYos, hYae⟩ := h421' Q hQ W r hr
  -- the bound
  set Z : CoefficientField d Λ → ℝ := fun a =>
    max (cap * Set.indicator {a | r ≤ X a} (fun _ => (1 : ℝ)) a)
      (K' * (max (Y a) 0 + r ^ (-γ))) with hZdef
  refine ⟨Z, ?_, ?_⟩
  · -- `O_s` bound
    have hX0 : ∀ a, 0 ≤ X a := fun a => zero_le_one.trans (hX1 a)
    have hI := hXos.indicator_le_of hX0 hr0 hγ
    rw [mul_div_cancel_left₀ s hγ.ne'] at hI
    have hI' := hI.const_mul hcap0
    have hY' := osBound_max_zero_bridge hYos
    have hc : OsBound Q (fun _ => r ^ (-γ)) s (r ^ (-γ) / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hrγ (Eventually.of_forall fun _ => le_rfl)
    have hYc := (osBound_add_le_sum hY' hc).const_mul hK'0
    refine (osBound_max hI' hYc).mono_scale (le_of_eq ?_)
    rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ Cs3) hr0.le, div_eq_mul_inv,
      ← Real.rpow_neg hr0.le]
    rw [hCZ, mul_assoc ((2 : ℝ) ^ s⁻¹) (max _ _), max_mul_of_nonneg _ _ hrγ.le]
    congr 2
    · ring
    · field_simp
  · -- the deterministic bounds
    have hA1g := ae_gradients_harmonicA1 firstOrderLiouville_printed hd hΛ hL S
    have hcol := ae_integrable_heatKernel_mul_euclideanSq_correctorColumn hd hΛ hL S
    have hwg := ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).weak_gradient
    have hlc := ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable
    have hhm := ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).harmonic
    filter_upwards [hYae, hXae, hA1g, hcol, hwg, hlc, hhm] with a hYa hXa hA1ga hcola hwga hlca hhma
    have hcapa := abs_J1Heat_sub_localizedJ1_le_cap hΛ0 hr0 (W a 0 r hr) hp.le hq.le
    have hZ1 : cap * Set.indicator {a | r ≤ X a} (fun _ => (1 : ℝ)) a ≤ Z a := le_max_left _ _
    have hZ2 : K' * (max (Y a) 0 + r ^ (-γ)) ≤ Z a := le_max_right _ _
    have hYp : 0 ≤ max (Y a) 0 := le_max_right _ _
    by_cases hXr : r ≤ X a
    · rw [Set.indicator_of_mem (show a ∈ {a | r ≤ X a} from hXr), mul_one] at hZ1
      exact hcapa.trans hZ1
    replace hXr := (not_le.mp hXr).le
    refine le_trans ?_ hZ2
    by_cases hRr : Rb ≤ r
    · have hR1r : R₁ ≤ r := (le_max_left _ _).trans hRr
      obtain ⟨hsm, hεsm⟩ := hR₁ r hR1r
      have hrT : r ≤ localizationOuterRadius δ r := by
        unfold localizationOuterRadius
        calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
          _ ≤ r ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      obtain ⟨-, -, h3, -⟩ := hXa
      set φ : Fin d → Vec d → ℝ := fun i => (S.corrector (unitVector i)).potential a with hφ
      set g : Fin d → Vec d → Vec d := fun i => (S.corrector (unitVector i)).grad a with hg
      have hlinφ : ∀ i, (S.linearize.corrector (unitVector i)).potential a = φ i := fun i => by
        funext x
        show ∑ j, (unitVector i : Vec d) j * (S.corrector (unitVector j)).potential a x = _
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [unitVector, hj])
          (by simp)]
        simp [unitVector, hφ]
      -- the oscillation of the correctors on `B_r` ((3.85))
      have hvr := volume_real_ball_pos (0 : Vec d) hr0
      have hosc : ∀ i, ∫ x in ball 0 r, (φ i x - ⨍ y in ball 0 r, φ i y) ^ 2 ≤
          (C3 * r ^ (-μ)) ^ 2 * r ^ 2 * volume.real (ball (0 : Vec d) r) := fun i => by
        have ho := (h3 r hXr (unitVector i) (euclideanNorm_unitVector_421 i)).1
        have ho' := le_trans (le_add_right (le_add_right (le_add_right le_rfl))) ho
        have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ho'
        have hbo := (Real.sqrt_le_iff.1 hb).2
        rw [hlinφ i, ballOscillation, setAverage_eq, smul_eq_mul] at hbo
        have e : (C3 * r ^ (1 - β3 * ((d : ℝ) - γ * s))) ^ 2 = (C3 * r ^ (-μ)) ^ 2 * r ^ 2 := by
          rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one, ← hμdef]
          ring
        rw [e, inv_mul_le_iff₀ hvr] at hbo
        linarith
      -- the Gaussian energies of the corrected coordinates ((3.86) on the balls `B_t`, `t ≥ r`)
      have hr2 : r ≤ Real.sqrt 2 * r :=
        le_mul_of_one_le_left hr0.le (Real.one_le_sqrt.2 one_le_two)
      have hE : ∀ i, ∫ x, heatKernel 0 (Real.sqrt 2 * r) x * euclideanSq (unitVector i + g i x) ≤
          E := fun i => by
        refine integral_heatKernel_correctedColumn_le i (by positivity)
          (hcola i 0 _ (by positivity))
          (fun R hR => (hlca i R hR).2) fun t ht => ?_
        have h := (h3 t (hXr.trans (hr2.trans ht)) (unitVector i)
          (euclideanNorm_unitVector_421 i)).2
        simp only [HomogenizationData.linearize_grad_unitVector] at h
        exact (Real.sqrt_le_iff.1 h).2
      have hrep : ∀ w : HarmonicA1 a, ∃ ξ : Vec d,
          ∀ᵐ x, w.grad x = ∑ i, ξ i • (unitVector i + g i x) := fun w => by
        obtain ⟨c, hc, -⟩ := hA1ga.1 w
        exact ⟨c, hc.mono fun x hx => by rw [hx, correctedAffineGrad_eq_sum]; rfl⟩
      have hdist : localizationDistance491 (W a 0 r hr) r ≤ ENNReal.ofReal (max (Y a) 0) :=
        hYa.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      have hL0 := linearCoefficient_nonneg hΛ0 p q
      have hL1 : linearCoefficient d Λ p q ≤ L₁ := linearCoefficient_le hΛ0 hp.le hq.le
      have hsmall : linearCoefficient d Λ p q ^ 2 / 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-(localizationOuterRadius δ r ^ 2) / (8 * r ^ 2))) ≤ 1 / 4 := by
        refine le_trans ?_ hsm
        gcongr
      have hAU := localizationApproximationAtUniform_of_distance491 (B := W a 0 r hr) (p := p)
        (q := q) (E := E) (D := max (Y a) 0) (τ := r ^ (-γ)) hΛ0 hd0 hr0 hrT hsmall φ g hwga
        hlca hhma (fun i => ⨍ y in ball 0 r, φ i y) hosc hεsm hE0
        (fun i => hcola i 0 _ (by positivity)) hE hrep hYp hrγ hdist le_rfl
      have herr := hAU.abs_sub_le hΛ0
      have hG := exp_neg_localizationOuterRadius_le hγ.le hR₀ hexp hr0 (δ := δ)
      have hexp1 : Real.exp (-(localizationOuterRadius δ r ^ 2) / (8 * r ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div]
        exact neg_nonpos.mpr (by positivity)
      have hnum := min_cap_localizationErrorBound_le hΛ0 hp.le hq.le
        (κ := (2 : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-(localizationOuterRadius δ r ^ 2) / (8 * r ^ 2)) *
            ((d : ℝ) * E / heatGramConstant d)) (D := max (Y a) 0) (τ := r ^ (-γ)) (s₁ := s₁)
        (cκ := cκ) (cG := cG) (by positivity) hcκ0 hcG0 (le_of_eq (mul_comm _ _))
        (by rw [hcG, mul_assoc]; exact mul_le_mul_of_nonneg_left hG (by positivity)) hYp hrγ.le
        (Real.sqrt_le_sqrt (by
          have : (2 : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-(localizationOuterRadius δ r ^ 2) / (8 * r ^ 2)) ≤
                (2 : ℝ) ^ ((d : ℝ) / 2) := mul_le_of_le_one_right (by positivity) hexp1
          have := mul_le_mul_of_nonneg_right this hcκ0
          linarith))
      have hKK : K * (max (Y a) 0 + r ^ (-γ)) ≤ K' * (max (Y a) 0 + r ^ (-γ)) :=
        mul_le_mul_of_nonneg_right (by
          have := mul_nonneg hcap0.le (Real.rpow_nonneg hRb0.le γ)
          rw [hK']; linarith) (by positivity)
      exact (le_min hcapa herr).trans (hnum.trans hKK)
    · -- below the deterministic radius
      replace hRr := (not_le.mp hRr).le
      have h1 : 1 ≤ Rb ^ γ * r ^ (-γ) := by
        rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, ← Real.div_rpow hRb0.le hr0.le]
        exact Real.one_le_rpow ((one_le_div hr0).mpr hRr) hγ.le
      have h2 : cap ≤ cap * Rb ^ γ * r ^ (-γ) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hcap0.le h1
      have h3 : 0 ≤ K * (max (Y a) 0 + r ^ (-γ)) := by positivity
      have h4 : cap * Rb ^ γ * r ^ (-γ) ≤ cap * Rb ^ γ * (max (Y a) 0 + r ^ (-γ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : K' * (max (Y a) 0 + r ^ (-γ)) =
          K * (max (Y a) 0 + r ^ (-γ)) + cap * Rb ^ γ * (max (Y a) 0 + r ^ (-γ)) := by
        rw [hK']; ring
      rw [e]
      linarith

/-- **Lemma 4.22 at the origin** (pp. 162–163) for the laws of `FlucLaw s α C_F`: with the
constants `σ, θ, C₀` of `lemma_4_21_printed`, for every constant `C_F` there is `C` such that for
every law of the class, every localized family, every `r ≥ 2` and `|p|, |q| < 1`,
`|J₁(Φ_r, p, q) − J₁^{(δ)}(0, r, p, q)| ≤ O_s(C r^{−γ})`.

The proof is the printed one: (4.91) from `lemma_4_21_printed`, (4.104) from (3.86) (Lemma 3.17
at the exponent `γs`) and (4.25) (`A₁` spanned by the corrected coordinates for `r ≥ X`) through
the Gaussian energies of the corrected coordinates, and the perturbation lemma
`LocalizationApproximationAtUniform.abs_sub_le`.
Filled gap: the minimal scale `X` of Lemma 3.17 and a deterministic radius `R` (the smallness of
the Gaussian mass outside `B_{r^{1+δ}}` and of the corrector oscillation (3.85)) give the event
`{X ≤ r} ∩ {R ≤ r}`; off it the error is at most `localizationCap d Λ`, and
`1_{r ≤ X} ≤ O_s((C/r)^γ)` ((4.24), `OsBound.indicator_le_of` at the exponent `γs`). -/
theorem lemma_4_22_origin (hd : 2 ≤ d) (hΛ : 1 < Λ) {δ s α γ : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hs2 : s < 2) (hα : 0 < α) (hαd : α ≤ (d : ℝ) / 2) (hγ : 0 < γ)
    (hγ1 : γ < α * (1 + δ) + δ) (hγ2 : γ < (d : ℝ) / s) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
        ∀ Q : Measure (CoefficientField d Λ), FlucLaw s α CF Q →
        ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∃ Z : CoefficientField d Λ → ℝ, OsBound Q Z s (C * r ^ (-γ)) ∧
            ∀ᵐ a ∂Q, |J1Heat a 0 r p q - localizedJ1 (W a 0 r hr) r p q| ≤ Z a :=
  lemma_4_22_origin_ext hd hΛ hδ hs hs2 hα (lt_div_of_le_half_l411 (by omega) hs hs2 hαd) hγ hγ1 hγ2

end Origin

/-! ## Every centre: `FlucApproximationEstimates` -/

/-- **Lemmas 4.21-4.22 on the classes `FlucLaw`, at every centre**, for `α < d/s` (Proposition 4.11
extension). -/
theorem flucApproximationEstimatesExt_holds (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    FlucApproximationEstimatesExt d Λ := by
  intro δ s α γ hδ hs hs2 hα hαs hγ hγ1 hγ2
  obtain ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, h0⟩ :=
    lemma_4_22_origin_ext hd hΛ hδ hs hs2 hα hαs hγ hγ1 hγ2
  refine ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, fun CF hCF => ?_⟩
  obtain ⟨C, hC, h0'⟩ := h0 CF hCF
  refine ⟨C, hC, fun P hP W z r hr p q hp hq => ?_⟩
  have hT := measurable_translateCoefficient (d := d) (K := Λ) z
  obtain ⟨Z₀, hZ₀, hae⟩ :=
    h0' (P.map (translate z)) (flucLaw_map_translate hP z) W r hr p q hp hq
  refine ⟨Z₀ ∘ translate z, (hZ₀.comp_of_map hT).aeOsBound_of_ae_eq EventuallyEq.rfl, ?_⟩
  filter_upwards [ae_of_ae_map hT.aemeasurable hae] with a ha
  right
  have e := J1Heat_translate a z 0 r p q
  rw [add_zero] at e
  rw [localizedJ1_eq_translate hσ hC₀.le W a z r hr p q, ← e]
  exact ha

/-- **Lemmas 4.21-4.22 on the classes `FlucLaw`, at every centre** (`FlucApproximationEstimates`):
the conclusion of Lemma 4.22 (`|J₁(Φ_{z,r}, p, q) − J₁^{(δ)}(z, r, p, q)| ≤ O_s(C r^{−γ})`, the
second alternative of `LocalizationApproximationUniformOn`), from Lemma 4.22 at the origin
(`lemma_4_22_origin`) for the translated law.
Filled gap: the passage from the origin to the centre `z` by the translation `T_z` of the law
(`flucLaw_map_translate`, `J1Heat_translate`, `localizedJ1_eq_translate`). -/
theorem flucApproximationEstimates_holds (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    FlucApproximationEstimates d Λ :=
  fun δ s α γ hδ hs hs2 hα hαd hγ hγ1 hγ2 => flucApproximationEstimatesExt_holds hd hΛ δ s α γ hδ hs
    hs2 hα (lt_div_of_le_half_l411 (by omega) hs hs2 hαd) hγ hγ1 hγ2

end QSH
