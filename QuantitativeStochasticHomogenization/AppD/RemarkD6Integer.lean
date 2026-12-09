import QuantitativeStochasticHomogenization.Ch04.Sec06.GaussianMoments
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import QuantitativeStochasticHomogenization.AppD.HeatGradientL2
import QuantitativeStochasticHomogenization.AppD.HeatFlowLp
import QuantitativeStochasticHomogenization.AppD.HeatKernelMajorant

/-!
# Appendix D, Remark D.6: the local square-function bound of `H^{-m}(B_1)`, `p = 2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark D.6, (D.26) and (D.28) for `p = 2` and an integer order `m = n + 1 ≥ 1`: for a field `F` with
`∫ exp(-|x|) F(x)² dx < ∞`,
`‖F‖_{H^{-m}(B_1)} ≤ C (∫ exp(-|x|) ∫₀¹ t^{m-1} (Φ(t) ∗ F)(x)² dt dx)^{1/2}`
(`negativeIntegerSobolevNorm_le_heatSquareFunction`), where `Φ(t, x) = (4πt)^{-d/2} exp(-|x|²/4t)`
is the heat kernel of `heatSmooth`.

The proof is the one of (D.1)/(D.22), localized because the test function `ψ` is supported in `B_1`:
the Taylor formula of the heat semigroup (`integral_mul_heatTaylor`) writes `∫ F ψ` as boundary
terms `∫ F Φ(1) ∗ Δ^k ψ`, `k ≤ n`, and the remainder `∫₀¹ s^n/n! ∫ F Φ(s) ∗ Δ^m ψ ds`. The semigroup
property splits `∫ F Φ(a + b) ∗ χ = ∫ (Φ(a) ∗ F) (Φ(b) ∗ χ)` (`integral_mul_heatSmooth_add_eq`); the
Cauchy–Schwarz inequality in `(t, x)` with the weights `exp(∓|x|)` leaves on the side of `ψ`
* `∫₀¹ s^n ‖Φ(s/2) ∗ Δ^m ψ‖²_{L²(exp|x|)} ds`, bounded near `B_2` by Lemma D.3
  (`lintegral_heatGradSq_le`) and away from `B_2` by the Gaussian decay of the kernel, because
  `ψ` is supported in `B_1` (`lintegral_remainder_test_le`);
* for the boundary terms, averaged over the splitting time `t ∈ (1/2, 3/4]`, the norms
  `‖Φ(1 - t) ∗ Δ^k ψ‖²_{L²(exp|x|)}`, bounded by Young's inequality (`lintegral_boundary_test_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Convolution Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The heat kernel against `exp(|u|)` -/

/-- `Φ(c)(u)² exp(|u|) ≤ (4πc)^{-d/2} exp(c) Φ(c)(u)`. -/
theorem euclideanHeatKernel_sq_mul_exp_le {c : ℝ} (hc : 0 < c) (u : Vec d) :
    euclideanHeatKernel c u ^ 2 * Real.exp (euclideanNorm u) ≤
      (4 * Real.pi * c) ^ (-(d : ℝ) / 2) * Real.exp c * euclideanHeatKernel c u := by
  set A := (4 * Real.pi * c) ^ (-(d : ℝ) / 2) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hK : euclideanHeatKernel c u = A * Real.exp (-(euclideanSq u) / (4 * c)) := rfl
  have hK0 : 0 ≤ euclideanHeatKernel c u := euclideanHeatKernel_nonneg hc.le u
  have hexp : Real.exp (-(euclideanSq u) / (4 * c)) * Real.exp (euclideanNorm u) ≤
      Real.exp c := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := sq_euclideanNorm u
    set r := euclideanNorm u
    have h4c : 0 < 4 * c := by positivity
    have h := div_nonneg (sq_nonneg (r - 2 * c)) h4c.le
    have e : (r - 2 * c) ^ 2 / (4 * c) = r ^ 2 / (4 * c) - r + c := by
      field_simp
      ring
    rw [← h1, neg_div]
    linarith
  calc euclideanHeatKernel c u ^ 2 * Real.exp (euclideanNorm u)
      = A * euclideanHeatKernel c u *
          (Real.exp (-(euclideanSq u) / (4 * c)) * Real.exp (euclideanNorm u)) := by
        rw [sq]
        nth_rewrite 2 [hK]
        ring
    _ ≤ A * euclideanHeatKernel c u * Real.exp c := by gcongr
    _ = _ := by ring

/-! ## Fields with `∫ exp(-|x|) F² < ∞` -/

theorem integrable_exp_mul_euclideanHeatKernel_sq {c : ℝ} (hc : 0 < c) (x : Vec d) :
    Integrable (fun z => Real.exp (euclideanNorm z) * euclideanHeatKernel c (x - z) ^ 2) := by
  set A := (4 * Real.pi * c) ^ (-(d : ℝ) / 2) with hA
  have hcont : Continuous
      (fun z : Vec d => Real.exp (euclideanNorm z) * euclideanHeatKernel c (x - z) ^ 2) :=
    (Real.continuous_exp.comp continuous_euclideanNorm).mul
      (((continuous_euclideanHeatKernel c).comp (continuous_const.sub continuous_id)).pow 2)
  refine ((((integrable_euclideanHeatKernel hc).comp_sub_left x).const_mul
    (Real.exp (euclideanNorm x) * (A * Real.exp c)))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := euclideanNorm_le_add_sub x z
  have h2 := euclideanHeatKernel_sq_mul_exp_le hc (x - z)
  calc Real.exp (euclideanNorm z) * euclideanHeatKernel c (x - z) ^ 2
      ≤ Real.exp (euclideanNorm x) * Real.exp (euclideanNorm (x - z)) *
          euclideanHeatKernel c (x - z) ^ 2 := by
        gcongr
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr h1
    _ = Real.exp (euclideanNorm x) *
          (euclideanHeatKernel c (x - z) ^ 2 * Real.exp (euclideanNorm (x - z))) := by ring
    _ ≤ Real.exp (euclideanNorm x) * (A * Real.exp c * euclideanHeatKernel c (x - z)) := by
        gcongr
    _ = _ := by ring

/-- **A field with `∫ exp(-|x|) F² < ∞` has Gaussian moments**: `z ↦ Φ(c)(x - z) F(z)` is
integrable. -/
theorem integrable_euclideanHeatKernel_mul_of_weighted {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) {c : ℝ} (hc : 0 < c)
    (x : Vec d) : Integrable (fun z => euclideanHeatKernel c (x - z) * F z) := by
  have hK := integrable_exp_mul_euclideanHeatKernel_sq (d := d) hc x
  refine ((hK.add hF).div_const 2).mono' (((continuous_euclideanHeatKernel c).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hFm)
    (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  set r := euclideanNorm z
  set a := Real.exp (r / 2) * |euclideanHeatKernel c (x - z)| with ha
  set b := Real.exp (-r / 2) * |F z| with hb
  have he : Real.exp (r / 2) * Real.exp (-r / 2) = 1 := by
    rw [← Real.exp_add, show r / 2 + -r / 2 = 0 by ring, Real.exp_zero]
  have hab : |euclideanHeatKernel c (x - z)| * |F z| = a * b := by
    rw [ha, hb]
    calc |euclideanHeatKernel c (x - z)| * |F z|
        = (Real.exp (r / 2) * Real.exp (-r / 2)) * (|euclideanHeatKernel c (x - z)| * |F z|) := by
          rw [he, one_mul]
      _ = _ := by ring
  have hsq : ∀ s : ℝ, Real.exp (s / 2) ^ 2 = Real.exp s := fun s => by
    rw [sq, ← Real.exp_add, add_halves]
  have ha2 : a ^ 2 = Real.exp r * euclideanHeatKernel c (x - z) ^ 2 := by
    rw [ha, mul_pow, hsq, sq_abs]
  have hb2 : b ^ 2 = Real.exp (-r) * F z ^ 2 := by
    rw [hb, mul_pow, hsq, sq_abs]
  rw [hab, ← ha2, ← hb2]
  nlinarith [sq_nonneg (a - b)]

theorem integrable_mul_euclideanHeatKernel_of_weighted {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => F x * euclideanHeatKernel c x) := by
  refine (integrable_euclideanHeatKernel_mul_of_weighted hFm hF hc 0).congr
    (Eventually.of_forall fun z => ?_)
  simp only [zero_sub, euclideanHeatKernel_neg, mul_comm]

/-- The Gaussian moment `∫ |F| exp(-‖x‖²/16) < ∞` of `integral_mul_heatTaylor`. -/
theorem integrable_mul_exp_norm_sq_of_weighted (hd : 1 ≤ d) {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) :
    Integrable (fun x => F x * Real.exp (-(‖x‖ ^ 2) / 16)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set A := (4 * Real.pi * (4 * (d : ℝ))) ^ (-(d : ℝ) / 2) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hc : Continuous fun x : Vec d => Real.exp (-(‖x‖ ^ 2) / 16) := by fun_prop
  refine ((integrable_mul_euclideanHeatKernel_of_weighted hFm hF
    (c := 4 * (d : ℝ)) (by positivity)).norm.const_mul A⁻¹).mono'
    (hFm.mul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (euclideanHeatKernel_nonneg (by positivity) x)]
  have hk : Real.exp (-(‖x‖ ^ 2) / 16) ≤ A⁻¹ * euclideanHeatKernel (4 * (d : ℝ)) x := by
    unfold euclideanHeatKernel
    rw [← hA, ← mul_assoc, inv_mul_cancel₀ hA0.ne', one_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 := euclideanSq_le_card_mul_norm_sq x
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc |F x| * Real.exp (-(‖x‖ ^ 2) / 16)
        ≤ |F x| * (A⁻¹ * euclideanHeatKernel (4 * (d : ℝ)) x) := by gcongr
    _ = A⁻¹ * (|F x| * euclideanHeatKernel (4 * (d : ℝ)) x) := by ring

/-! ## The semigroup property paired with a field -/

/-- **The semigroup property** `Φ(a + b) ∗ u = Φ(a) ∗ (Φ(b) ∗ u)` at a point where
`Φ(a + b)(x - ·) u` is integrable. -/
theorem heatSmooth_add_of_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : Vec d → ℝ}
    (hum : AEStronglyMeasurable u volume) (x : Vec d)
    (hint : Integrable (fun z => euclideanHeatKernel (a + b) (x - z) * u z)) :
    heatSmooth (a + b) u x = heatSmooth a (heatSmooth b u) x := by
  have hsg : ∀ z, euclideanHeatKernel (d := d) (a + b) (x - z) =
      ∫ y, euclideanHeatKernel a (x - y) * euclideanHeatKernel b (y - z) := fun z => by
    have h := foldr_euclideanHeatKernel_semigroup (d := d) ha hb [] x z
    simpa using h
  set F : Vec d × Vec d → ℝ := fun q =>
    euclideanHeatKernel a (x - q.1) * (euclideanHeatKernel b (q.1 - q.2) * u q.2) with hF
  have hFi : Integrable F (volume.prod volume) := by
    have hm : AEStronglyMeasurable F (volume.prod volume) := by
      refine (((continuous_euclideanHeatKernel a).comp
        (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
        ((((continuous_euclideanHeatKernel b).comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul ?_)
      exact hum.comp_snd
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm]
    have hz : ∀ z, ∫⁻ y, ‖F (y, z)‖ₑ = ENNReal.ofReal (euclideanHeatKernel (a + b) (x - z)) *
        ‖u z‖ₑ := fun z => by
      simp only [hF, enorm_mul]
      have hnn : ∀ w, ‖euclideanHeatKernel (d := d) a w‖ₑ =
          ENNReal.ofReal (euclideanHeatKernel a w) :=
        fun w => Real.enorm_of_nonneg (euclideanHeatKernel_nonneg ha.le w)
      have hnn' : ∀ w, ‖euclideanHeatKernel (d := d) b w‖ₑ =
          ENNReal.ofReal (euclideanHeatKernel b w) :=
        fun w => Real.enorm_of_nonneg (euclideanHeatKernel_nonneg hb.le w)
      simp_rw [hnn, hnn', ← mul_assoc]
      rw [lintegral_mul_const' _ _ enorm_ne_top, hsg z]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ha.le _)]
      · exact ((integrable_euclideanHeatKernel ha).comp_sub_left x).mul_of_top_left
          (memLp_top_of_bound ((continuous_euclideanHeatKernel b).comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable
            ((4 * Real.pi * b) ^ (-(d : ℝ) / 2)) (Eventually.of_forall fun y => by
              rw [Real.norm_of_nonneg (euclideanHeatKernel_nonneg hb.le _)]
              exact euclideanHeatKernel_le_const hb _))
      · exact Eventually.of_forall fun y => mul_nonneg (euclideanHeatKernel_nonneg ha.le _)
          (euclideanHeatKernel_nonneg hb.le _)
    simp_rw [hz]
    have h2 := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at h2
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h2
    rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg (add_pos ha hb).le _)]
  rw [show heatSmooth (a + b) u x = kconv (euclideanHeatKernel (a + b)) u x from rfl,
    show heatSmooth a (heatSmooth b u) x =
      kconv (euclideanHeatKernel a) (heatSmooth b u) x from rfl,
    kconv_apply, kconv_apply]
  calc ∫ z, euclideanHeatKernel (a + b) (x - z) * u z
      = ∫ z, ∫ y, F (y, z) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hF]
        rw [hsg z, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        ring
    _ = ∫ y, ∫ z, F (y, z) := (integral_integral_swap hFi).symm
    _ = ∫ y, euclideanHeatKernel a (x - y) * heatSmooth b u y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]
        rw [integral_const_mul, show heatSmooth b u y = kconv (euclideanHeatKernel b) u y from rfl,
          kconv_apply]

theorem stronglyMeasurable_heatSmooth {f : Vec d → ℝ} (hf : Measurable f) (t : ℝ) :
    StronglyMeasurable (heatSmooth t f) :=
  (stronglyMeasurable_heatSmooth_uncurry hf).comp_measurable
    (measurable_id.prodMk measurable_const)

theorem integrable_heatSmooth_mul_euclideanHeatKernel_of_weighted {F : Vec d → ℝ}
    (hFm : Measurable F) (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2))
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Integrable (fun x => heatSmooth a F x * euclideanHeatKernel c x) := by
  refine ⟨(stronglyMeasurable_heatSmooth hFm a).aestronglyMeasurable.mul
    (continuous_euclideanHeatKernel c).aestronglyMeasurable, ?_⟩
  have hI := integrable_mul_euclideanHeatKernel_of_weighted hFm.aestronglyMeasurable hF
    (add_pos hc ha)
  rw [HasFiniteIntegral]
  have hmeas : AEMeasurable (Function.uncurry fun x z : Vec d =>
      ENNReal.ofReal (euclideanHeatKernel c x * euclideanHeatKernel a (x - z)) * ‖F z‖ₑ)
      (volume.prod volume) :=
    ((((continuous_euclideanHeatKernel c).comp continuous_fst).mul
      ((continuous_euclideanHeatKernel a).comp
        (continuous_fst.sub continuous_snd))).measurable.ennreal_ofReal.mul
      (hFm.comp measurable_snd).enorm).aemeasurable
  calc ∫⁻ x, ‖heatSmooth a F x * euclideanHeatKernel c x‖ₑ
      ≤ ∫⁻ x, ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel c x * euclideanHeatKernel a (x - z)) *
          ‖F z‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg hc.le x)]
        calc ‖heatSmooth a F x‖ₑ * ENNReal.ofReal (euclideanHeatKernel c x)
            ≤ (∫⁻ z, ‖euclideanHeatKernel a (x - z)‖ₑ * ‖F z‖ₑ) *
                ENNReal.ofReal (euclideanHeatKernel c x) := by
              gcongr
              exact enorm_kconv_le _ _ x
          _ = _ := by
              rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun z => ?_
              rw [Real.enorm_of_nonneg (euclideanHeatKernel_nonneg ha.le _),
                ENNReal.ofReal_mul (euclideanHeatKernel_nonneg hc.le _)]
              ring
    _ = ∫⁻ z, (∫⁻ x, ENNReal.ofReal (euclideanHeatKernel c x * euclideanHeatKernel a (x - z))) *
          ‖F z‖ₑ := by
        rw [lintegral_lintegral_swap hmeas]
        exact lintegral_congr fun z => lintegral_mul_const' _ _ enorm_ne_top
    _ = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (c + a) z) * ‖F z‖ₑ := by
        refine lintegral_congr fun z => ?_
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · congr 1
          have h := integral_euclideanHeatKernel_mul hc ha 0 z
          simp only [zero_sub, euclideanHeatKernel_neg] at h
          exact h
        · exact (integrable_euclideanHeatKernel hc).mul_of_top_left
            (memLp_top_of_bound ((continuous_euclideanHeatKernel a).comp
              (continuous_id.sub continuous_const)).aestronglyMeasurable
              ((4 * Real.pi * a) ^ (-(d : ℝ) / 2)) (Eventually.of_forall fun y => by
                rw [Real.norm_of_nonneg (euclideanHeatKernel_nonneg ha.le _)]
                exact euclideanHeatKernel_le_const ha _))
        · exact Eventually.of_forall fun y => mul_nonneg (euclideanHeatKernel_nonneg hc.le _)
            (euclideanHeatKernel_nonneg ha.le _)
    _ < ⊤ := by
        have h2 := hI.hasFiniteIntegral
        rw [HasFiniteIntegral] at h2
        refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) h2
        rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg (add_pos hc ha).le _),
          mul_comm]

/-- **Splitting the heat flow between a field and a test function**:
`∫ F (Φ(a + b) ∗ χ) = ∫ (Φ(a) ∗ F) (Φ(b) ∗ χ)` for `∫ exp(-|x|) F² < ∞`. -/
theorem integral_mul_heatSmooth_add_eq {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {χ : Vec d → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ∫ x, F x * heatSmooth (a + b) χ x = ∫ x, heatSmooth a F x * heatSmooth b χ x := by
  have hab : 0 < a + b := add_pos ha hb
  rw [integral_mul_heatSmooth_comm hab hFm.aestronglyMeasurable
    (integrable_mul_euclideanHeatKernel_of_weighted hFm.aestronglyMeasurable hF (by positivity))
    hχ hcχ]
  have hsg : ∀ y, heatSmooth (a + b) F y = heatSmooth b (heatSmooth a F) y := fun y => by
    rw [add_comm a b]
    exact heatSmooth_add_of_integrable hb ha hFm.aestronglyMeasurable y
      (integrable_euclideanHeatKernel_mul_of_weighted hFm.aestronglyMeasurable hF (add_pos hb ha) y)
  simp_rw [hsg]
  rw [← integral_mul_heatSmooth_comm hb (stronglyMeasurable_heatSmooth hFm a).aestronglyMeasurable
    (integrable_heatSmooth_mul_euclideanHeatKernel_of_weighted hFm hF ha (by positivity)) hχ hcχ]

/-! ## The test side -/

theorem support_multiIndexDerivative_subset_originBall {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ) {k : ℕ} (β : Fin d → Fin (k + 1)) :
    Function.support (multiIndexDerivative β ψ) ⊆ originBall d 1 :=
  (subset_tsupport _).trans ((tsupport_multiIndexDerivative_subset β ψ).trans hψ.2.2)

/-- `‖∂^β ψ‖_{L²(ℝ^d)} ≤ C` for a test in the unit ball of `H^m(B_1)` and `|β| ≤ m`. -/
theorem eLpNorm_multiIndexDerivative_le_global (hd : 1 ≤ d) {m : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ)
    (hψn : integerSobolevTestNorm m (originBall d 1) ψ ≤ 1) {k : ℕ} (β : Fin d → Fin (k + 1))
    (hβ : ∑ j, (β j).val ≤ m) :
    eLpNorm (multiIndexDerivative β ψ) 2 volume ≤ ENNReal.ofReal (unitBallTestConstant d m) := by
  have hsm := multiIndexDerivative_smooth hψ.1 hψ.2.1 β
  have hm := hsm.1.continuous.aestronglyMeasurable (μ := volume)
  rw [← eLpNorm_restrict_eq_of_support_subset hm
    (support_multiIndexDerivative_subset_originBall hψ β)]
  exact eLpNorm_multiIndexDerivative_le hd hψ hψn β hβ

theorem lintegral_sq_multiIndexDerivative_le (hd : 1 ≤ d) {m : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ)
    (hψn : integerSobolevTestNorm m (originBall d 1) ψ ≤ 1) {k : ℕ} (β : Fin d → Fin (k + 1))
    (hβ : ∑ j, (β j).val ≤ m) :
    ∫⁻ x, ENNReal.ofReal (multiIndexDerivative β ψ x ^ 2) ≤
      ENNReal.ofReal (unitBallTestConstant d m ^ 2) := by
  have hsm := multiIndexDerivative_smooth hψ.1 hψ.2.1 β
  rw [lintegral_ofReal_sq_eq_eLpNorm_sq hsm.1.continuous.aestronglyMeasurable,
    ENNReal.ofReal_pow (unitBallTestConstant_pos d m).le]
  gcongr
  exact eLpNorm_multiIndexDerivative_le_global hd hψ hψn β hβ

/-- `‖∂^β ψ‖_{L¹} ≤ |B_1|^{1/2} C` for a test in the unit ball of `H^m(B_1)` and `|β| ≤ m`. -/
theorem lintegral_enorm_multiIndexDerivative_le (hd : 1 ≤ d) {m : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ)
    (hψn : integerSobolevTestNorm m (originBall d 1) ψ ≤ 1) {k : ℕ} (β : Fin d → Fin (k + 1))
    (hβ : ∑ j, (β j).val ≤ m) :
    ∫⁻ x, ‖multiIndexDerivative β ψ x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (volume (originBall d 1)).toReal * unitBallTestConstant d m) := by
  have hsm := multiIndexDerivative_smooth hψ.1 hψ.2.1 β
  have hm := hsm.1.continuous.aestronglyMeasurable (μ := volume)
  have hsupp := support_multiIndexDerivative_subset_originBall hψ β
  have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  have hv : volume (originBall d 1) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (volume (originBall d 1)).toReal) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal volume_originBall_lt_top.ne]
  rw [← eLpNorm_one_eq_lintegral_enorm, ← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  calc eLpNorm (multiIndexDerivative β ψ) 1 (volume.restrict (originBall d 1))
      ≤ eLpNorm (multiIndexDerivative β ψ) 2 (volume.restrict (originBall d 1)) *
          (volume.restrict (originBall d 1)) univ ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hm.restrict
    _ ≤ ENNReal.ofReal (unitBallTestConstant d m) *
          ENNReal.ofReal (Real.sqrt (volume (originBall d 1)).toReal) := by
        rw [Measure.restrict_apply_univ, e, hv]
        gcongr
        exact eLpNorm_multiIndexDerivative_le hd hψ hψn β hβ
    _ = _ := by rw [← ENNReal.ofReal_mul (unitBallTestConstant_pos d m).le, mul_comm]
  exact hm

/-- `Φ(s) ∗ Δ^k χ = ∑_w ∂^{β_w} Φ(s) ∗ ∂^{β_w} χ`, with the kernels of `heatGradSq`. -/
theorem heatSmooth_iterLaplacian_eq_sum_kconv (s : ℝ) {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (k : ℕ) (x : Vec d) :
    heatSmooth s (iterLaplacian k χ) x = ∑ w : Fin k → Fin d,
      kconv (heatKernelDeriv s (List.ofFn w)) (multiIndexDerivative (countIndex w) χ) x := by
  rw [heatSmooth_iterLaplacian s hχ hcχ k x]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [heatKernelDeriv_ofFn_eq]
  rfl

/-- `u^N exp(-u/16) ≤ 16^N N!`. -/
theorem pow_mul_exp_neg_div_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ N * Real.exp (-(u / 16)) ≤ 16 ^ N * N ! := by
  have h := Real.pow_div_factorial_le_exp (u / 16) (by positivity) N
  have hf : (0 : ℝ) < N ! := by positivity
  have h16 : (0 : ℝ) < 16 ^ N := by positivity
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ h16] at h
  have he : Real.exp (u / 16) * Real.exp (-(u / 16)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc u ^ N * Real.exp (-(u / 16)) ≤
        Real.exp (u / 16) * N ! * 16 ^ N * Real.exp (-(u / 16)) := by gcongr
    _ = 16 ^ N * N ! * (Real.exp (u / 16) * Real.exp (-(u / 16))) := by ring
    _ = _ := by rw [he, mul_one]

/-- **Gaussian decay of the derivatives of the heat kernel away from the origin, uniformly in small
times**: `|∂^β Φ(τ)(z)| ≤ C exp(-|z|²/16)` for `τ ≤ 1` and `|z| ≥ 1`. -/
theorem abs_multiIndexDerivative_euclideanHeatKernel_le_far {k : ℕ} (β : Fin d → Fin (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ z : Vec d, 1 ≤ euclideanSq z →
      |multiIndexDerivative β (euclideanHeatKernel (d := d) τ) z| ≤
        C * Real.exp (-(euclideanSq z) / 16) := by
  obtain ⟨C0, hC0, hb⟩ := abs_multiIndexDerivative_euclideanHeatKernel_le β
  set K := ∑ i, (β i).val with hK
  set N := K + d with hN
  set B := (8 * Real.pi) ^ (-(d : ℝ) / 2) with hB
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  refine ⟨C0 * B * (16 ^ N * N !), by positivity, fun τ hτ hτ1 z hz => ?_⟩
  set u := τ⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hτ
  have hu1 : 1 ≤ u := (one_le_inv₀ hτ).mpr hτ1
  have hs : (Real.sqrt (2 * τ))⁻¹ ≤ u := by
    rw [hu]
    refine inv_anti₀ hτ ?_
    exact (le_abs_self τ).trans (Real.abs_le_sqrt (by nlinarith))
  have hr : (4 * Real.pi * (2 * τ)) ^ (-(d : ℝ) / 2) ≤ B * u ^ d := by
    rw [show 4 * Real.pi * (2 * τ) = (8 * Real.pi) * τ by ring,
      Real.mul_rpow (by positivity) hτ.le]
    gcongr
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc τ ^ (-(d : ℝ) / 2) ≤ τ ^ (-(d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by linarith)
      _ = u ^ d := by rw [Real.rpow_neg hτ.le, Real.rpow_natCast, hu, inv_pow]
  have he : Real.exp (-(euclideanSq z) / (4 * (2 * τ))) ≤
      Real.exp (-(u / 16)) * Real.exp (-(euclideanSq z) / 16) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e : -(euclideanSq z) / (4 * (2 * τ)) = -(euclideanSq z * u / 8) := by
      rw [hu]
      field_simp
      norm_num
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) hu0.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ euclideanSq z) (sub_nonneg.mpr hu1)]
  have hphi : euclideanHeatKernel (2 * τ) z = (4 * Real.pi * (2 * τ)) ^ (-(d : ℝ) / 2) *
      Real.exp (-(euclideanSq z) / (4 * (2 * τ))) := rfl
  have hs0 : 0 ≤ (Real.sqrt (2 * τ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc |multiIndexDerivative β (euclideanHeatKernel τ) z|
      ≤ C0 * (Real.sqrt (2 * τ))⁻¹ ^ K * euclideanHeatKernel (2 * τ) z := hb τ hτ z
    _ ≤ C0 * u ^ K * ((B * u ^ d) * (Real.exp (-(u / 16)) * Real.exp (-(euclideanSq z) / 16))) := by
        rw [hphi]
        gcongr
    _ = C0 * B * (u ^ N * Real.exp (-(u / 16))) * Real.exp (-(euclideanSq z) / 16) := by
        rw [hN, pow_add]
        ring
    _ ≤ C0 * B * (16 ^ N * N !) * Real.exp (-(euclideanSq z) / 16) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_div_le N hu0.le)
          (by positivity)) (Real.exp_pos _).le

/-- **Away from `B_2`**: `|Φ(τ) ∗ Δ^k ψ (x)| ≤ D exp(-|x|²/32)` for `|x| ≥ 2` and `τ ≤ 1`, uniformly
over the tests in the unit ball of `H^m(B_1)`, `k ≤ m`. -/
theorem abs_heatSmooth_iterLaplacian_le_far (hd : 1 ≤ d) (m k : ℕ) (hk : k ≤ m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ x : Vec d, 4 ≤ euclideanSq x →
        |heatSmooth τ (iterLaplacian k ψ) x| ≤ D * Real.exp (-(euclideanSq x) / 32) := by
  have hC := fun w : Fin k → Fin d =>
    abs_multiIndexDerivative_euclideanHeatKernel_le_far (d := d) (countIndex w)
  choose C hC0 hCb using hC
  set V := Real.sqrt (volume (originBall d 1)).toReal * unitBallTestConstant d m with hV
  have hV0 : 0 ≤ V := mul_nonneg (Real.sqrt_nonneg _) (unitBallTestConstant_pos d m).le
  refine ⟨∑ w, C w * Real.exp (1 / 16) * V,
    Finset.sum_nonneg fun w _ => by have := hC0 w; positivity,
    fun ψ hψ hψn τ hτ hτ1 x hx => ?_⟩
  rw [heatSmooth_iterLaplacian_eq_sum_kconv τ hψ.1 hψ.2.1 k x, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hsm := multiIndexDerivative_smooth hψ.1 hψ.2.1 (countIndex w)
  set g := multiIndexDerivative (countIndex w) ψ with hg
  have hgI : Integrable g := hsm.1.continuous.integrable_of_hasCompactSupport hsm.2
  have hCw := hC0 w
  have hbound : ∀ y, ‖heatKernelDeriv τ (List.ofFn w) (x - y) * g y‖ ≤
      C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * |g y| := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : g y = 0
    · rw [hy]
      simp
    · have hyB : euclideanNorm y < 1 :=
        support_multiIndexDerivative_subset_originBall hψ _ (Function.mem_support.mpr hy)
      have hy1 : euclideanSq y < 1 := by
        rw [← sq_euclideanNorm]
        nlinarith [euclideanNorm_nonneg y]
      have hxy := euclideanSq_sub_ge x y
      have h1 : 1 ≤ euclideanSq (x - y) := by linarith
      have h2 := hCb w τ hτ hτ1 (x - y) h1
      rw [← heatKernelDeriv_ofFn_eq] at h2
      have h3 : Real.exp (-(euclideanSq (x - y)) / 16) ≤
          Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith
      calc |heatKernelDeriv τ (List.ofFn w) (x - y)| * |g y|
          ≤ C w * Real.exp (-(euclideanSq (x - y)) / 16) * |g y| := by gcongr
        _ ≤ C w * (Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32)) * |g y| := by gcongr
        _ = _ := by ring
  have hL1 := lintegral_enorm_multiIndexDerivative_le hd hψ hψn (countIndex w)
    ((sum_countIndex w).trans_le hk)
  rw [← hg, ← ofReal_integral_norm_eq_lintegral_enorm hgI,
    ENNReal.ofReal_le_ofReal_iff hV0] at hL1
  rw [kconv_apply]
  calc |∫ y, heatKernelDeriv τ (List.ofFn w) (x - y) * g y|
      ≤ ∫ y, C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * |g y| := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hgI.abs.const_mul _) (Eventually.of_forall hbound)
    _ = C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * ∫ y, ‖g y‖ := by
        rw [integral_const_mul]
        simp only [Real.norm_eq_abs]
    _ ≤ C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * V := by gcongr
    _ = C w * Real.exp (1 / 16) * V * Real.exp (-(euclideanSq x) / 32) := by ring

theorem integrable_exp_neg_euclideanSq_div {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec d => Real.exp (-(euclideanSq x) / (4 * c))) := by
  set A := (4 * Real.pi * c) ^ (-(d : ℝ) / 2) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ((integrable_euclideanHeatKernel hc).const_mul A⁻¹).congr
    (Eventually.of_forall fun x => ?_)
  show A⁻¹ * (A * Real.exp (-(euclideanSq x) / (4 * c))) = _
  rw [← mul_assoc, inv_mul_cancel₀ hA0.ne', one_mul]

/-- **The weight `exp(|x|)` near and away from `B_2`**: for a value `h` with
`|h| ≤ D exp(-|x|²/32)` when `|x| ≥ 2`,
`exp(|x|) h² ≤ e² h² + D² e⁸ exp(-|x|²/32)`. -/
theorem ofReal_exp_mul_enorm_sq_le {D : ℝ} {h : ℝ} {x : Vec d}
    (hfar : 4 ≤ euclideanSq x → |h| ≤ D * Real.exp (-(euclideanSq x) / 32)) :
    ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖h‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp 2) * ‖h‖ₑ ^ 2 +
        ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32)) := by
  have hr := sq_euclideanNorm x
  have hr0 := euclideanNorm_nonneg x
  by_cases hx : 4 ≤ euclideanSq x
  · refine le_add_left ?_
    have hh := hfar hx
    rw [← ofReal_sq_eq_enorm_sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : h ^ 2 ≤ (D * Real.exp (-(euclideanSq x) / 32)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hexp : Real.exp (euclideanNorm x) * Real.exp (-(euclideanSq x) / 32) ^ 2 ≤
        Real.exp 8 * Real.exp (-(euclideanSq x) / 32) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← hr]
      nlinarith [sq_nonneg (euclideanNorm x - 16)]
    calc Real.exp (euclideanNorm x) * h ^ 2 ≤
          Real.exp (euclideanNorm x) * (D * Real.exp (-(euclideanSq x) / 32)) ^ 2 := by gcongr
      _ = D ^ 2 * (Real.exp (euclideanNorm x) * Real.exp (-(euclideanSq x) / 32) ^ 2) := by ring
      _ ≤ D ^ 2 * (Real.exp 8 * Real.exp (-(euclideanSq x) / 32)) := by gcongr
      _ = _ := by ring
  · refine le_add_right ?_
    have hr2 : euclideanNorm x ≤ 2 := by nlinarith
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hr2)) le_rfl

/-! ## Lemma D.3 near `B_2` and Young's inequality for the boundary terms -/

theorem measurable_heatGradSq_uncurry (k : ℕ) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) : Measurable (fun p : ℝ × Vec d => heatGradSq k p.1 g p.2) := by
  unfold heatGradSq
  refine Finset.measurable_sum _ fun w _ => ?_
  refine Measurable.pow_const ?_ 2
  set χ := (List.ofFn w).reverse.foldr coordinateDerivative g with hχdef
  have hχ : ContDiff ℝ ∞ χ := (foldr_coordinateDerivative_smooth hg hcg _).1
  have heq : (fun p : ℝ × Vec d => kconv (heatKernelDeriv p.1 (List.ofFn w)) g p.2) =
      (fun p : Vec d × ℝ => heatSmooth p.2 χ p.1) ∘ Prod.swap := by
    funext p
    rw [kconv_heatKernelDeriv_eq_heatSmooth hg hcg]
    rfl
  rw [heq]
  exact (stronglyMeasurable_heatSmooth_uncurry hχ.continuous.measurable).measurable.comp
    measurable_swap

/-- **Lemma D.3 for the remainder**: `∫_0^∞ s^n ‖Φ(s/2) ∗ Δ^{n+1} ψ‖²_{L²} ds ≤ C` over the tests in
the unit ball of `H^{n+1}(B_1)`. -/
theorem lintegral_remainder_near_le (hd : 1 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm (n + 1) (originBall d 1) ψ ≤ 1 →
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ n) *
        ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  obtain ⟨C3, hC3, hD3⟩ := lintegral_heatGradSq_le (d := d) n
  set T := unitBallTestConstant d (n + 1) with hT
  set Q : ℝ := 2 ^ n * 2 * (C3 * T ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨Fintype.card (Fin (n + 1) → Fin d) * (Fintype.card (Fin (n + 1) → Fin d) * Q),
    by positivity, fun ψ hψ hψn => ?_⟩
  have hgs : ∀ w : Fin (n + 1) → Fin d, ContDiff ℝ ∞ (multiIndexDerivative (countIndex w) ψ) ∧
      HasCompactSupport (multiIndexDerivative (countIndex w) ψ) := fun w =>
    multiIndexDerivative_smooth hψ.1 hψ.2.1 _
  have hmeasw : ∀ w : Fin (n + 1) → Fin d, Measurable (fun p : ℝ × Vec d =>
      ENNReal.ofReal (heatGradSq (n + 1) p.1 (multiIndexDerivative (countIndex w) ψ) p.2)) :=
    fun w => (measurable_heatGradSq_uncurry (n + 1) (hgs w).1 (hgs w).2).ennreal_ofReal
  have hImeas : ∀ w : Fin (n + 1) → Fin d, Measurable (fun t : ℝ =>
      ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1) t (multiIndexDerivative (countIndex w) ψ) x)) :=
    fun w => (hmeasw w).lintegral_prod_right'
  have hpt : ∀ t : ℝ, ∫⁻ x, ‖heatSmooth t (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2 ≤
      (Fintype.card (Fin (n + 1) → Fin d) : ℝ≥0∞) * ∑ w : Fin (n + 1) → Fin d,
        ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1) t (multiIndexDerivative (countIndex w) ψ) x) :=
      fun t => by
    have hx : ∀ x, ‖heatSmooth t (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2 ≤
        (Fintype.card (Fin (n + 1) → Fin d) : ℝ≥0∞) * ∑ w : Fin (n + 1) → Fin d,
          ENNReal.ofReal (heatGradSq (n + 1) t (multiIndexDerivative (countIndex w) ψ) x) :=
        fun x => by
      rw [heatSmooth_iterLaplacian_eq_sum_kconv t hψ.1 hψ.2.1 (n + 1) x, ← ofReal_sq_eq_enorm_sq,
        ← ENNReal.ofReal_sum_of_nonneg (fun w _ => heatGradSq_nonneg _ _ _ _),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w : Fin (n + 1) → Fin d =>
        kconv (heatKernelDeriv t (List.ofFn w)) (multiIndexDerivative (countIndex w) ψ) x)
      rw [Finset.card_univ] at h
      refine h.trans ?_
      gcongr with w
      unfold heatGradSq
      exact Finset.single_le_sum (f := fun w' : Fin (n + 1) → Fin d =>
        kconv (heatKernelDeriv t (List.ofFn w')) (multiIndexDerivative (countIndex w) ψ) x ^ 2)
        (fun w' _ => sq_nonneg _) (Finset.mem_univ w)
    refine (lintegral_mono hx).trans_eq ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_finsetSum' _ fun w _ => ?_]
    exact ((hmeasw w).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h2n : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ n) *
        ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2
      ≤ ∫⁻ s in Ioi 0, ∑ w : Fin (n + 1) → Fin d,
          (Fintype.card (Fin (n + 1) → Fin d) : ℝ≥0∞) * (2 ^ n * (ENNReal.ofReal ((s / 2) ^ n) *
            ∫⁻ x, ENNReal.ofReal
              (heatGradSq (n + 1) (s / 2) (multiIndexDerivative (countIndex w) ψ) x))) := by
        refine lintegral_mono fun s => ?_
        refine (mul_le_mul' le_rfl (hpt (s / 2))).trans_eq ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [show s ^ n = 2 ^ n * (s / 2) ^ n by rw [← mul_pow]; congr 1; ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]
        ring
    _ = ∑ w : Fin (n + 1) → Fin d, (Fintype.card (Fin (n + 1) → Fin d) : ℝ≥0∞) * (2 ^ n * (2 *
          ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ n) * ∫⁻ x, ENNReal.ofReal
            (heatGradSq (n + 1) t (multiIndexDerivative (countIndex w) ψ) x))) := by
        rw [lintegral_finsetSum' _ fun w _ => ?_]
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_const_mul' _ _ h2n]
          have h := lintegral_Ioi_comp_half (fun t => ENNReal.ofReal (t ^ n) * ∫⁻ x, ENNReal.ofReal
            (heatGradSq (n + 1) t (multiIndexDerivative (countIndex w) ψ) x))
          rw [h]
        · exact ((((measurable_id.div_const 2).pow_const n).ennreal_ofReal.mul
            ((hImeas w).comp (measurable_id.div_const 2))).const_mul _ |>.const_mul _).aemeasurable
    _ ≤ ∑ w : Fin (n + 1) → Fin d, (Fintype.card (Fin (n + 1) → Fin d) : ℝ≥0∞) *
          (2 ^ n * (2 * (ENNReal.ofReal C3 * ENNReal.ofReal (T ^ 2)))) := by
        gcongr with w
        refine (hD3 _ ((hgs w).1.continuous.memLp_of_hasCompactSupport (hgs w).2)).trans ?_
        gcongr
        exact lintegral_sq_multiIndexDerivative_le hd hψ hψn (countIndex w) (sum_countIndex w).le
    _ = ENNReal.ofReal (Fintype.card (Fin (n + 1) → Fin d) *
          (Fintype.card (Fin (n + 1) → Fin d) * Q)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hQ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hC3, ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ring

/-- `τ^{-k/2} ≤ 2^k` for `τ ≥ 1/4`. -/
theorem rpow_neg_half_le_two_pow {τ : ℝ} (hτ : 1 / 4 ≤ τ) (k : ℕ) :
    τ ^ (-(k : ℝ) / 2) ≤ 2 ^ k := by
  have hτ0 : 0 < τ := by linarith
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt τ := by
    have h : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h]
    exact Real.sqrt_le_sqrt hτ
  have he : τ ^ (-(k : ℝ) / 2) = ((Real.sqrt τ) ^ k)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le, ← Real.rpow_neg hτ0.le]
    congr 1
    ring
  rw [he]
  calc ((Real.sqrt τ) ^ k)⁻¹ ≤ ((1 / 2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hsq k)
    _ = 2 ^ k := by rw [one_div, inv_pow, inv_inv]

/-- **Young's inequality for the boundary terms**: `‖Φ(τ) ∗ Δ^k ψ‖²_{L²} ≤ C` for `τ ≥ 1/4`. -/
theorem lintegral_boundary_near_le (hd : 1 ≤ d) (m k : ℕ) (hk : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 → ∀ τ : ℝ, 1 / 4 ≤ τ →
      ∫⁻ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  set T := unitBallTestConstant d m with hT
  have hT0 : 0 ≤ T := (unitBallTestConstant_pos d m).le
  set c : (Fin k → Fin d) → ℝ := fun w => (∏ i, heatDerivConst (countIndex w i).val) * 2 ^ k
    with hc
  have hc0 : ∀ w, 0 ≤ c w := fun w =>
    mul_nonneg (Finset.prod_nonneg fun i _ => heatDerivConst_nonneg _) (by positivity)
  refine ⟨Fintype.card (Fin k → Fin d) * ∑ w, (c w * T) ^ 2, by positivity,
    fun ψ hψ hψn τ hτ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hgs : ∀ w : Fin k → Fin d, ContDiff ℝ ∞ (multiIndexDerivative (countIndex w) ψ) ∧
      HasCompactSupport (multiIndexDerivative (countIndex w) ψ) := fun w =>
    multiIndexDerivative_smooth hψ.1 hψ.2.1 _
  have hx : ∀ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤
      (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
        ‖kconv (heatKernelDeriv τ (List.ofFn w)) (multiIndexDerivative (countIndex w) ψ) x‖ₑ ^ 2 :=
      fun x => by
    rw [heatSmooth_iterLaplacian_eq_sum_kconv τ hψ.1 hψ.2.1 k x]
    simp_rw [← ofReal_sq_eq_enorm_sq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => sq_nonneg _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w : Fin k → Fin d =>
      kconv (heatKernelDeriv τ (List.ofFn w)) (multiIndexDerivative (countIndex w) ψ) x)
    rwa [Finset.card_univ] at h
  have hw : ∀ w : Fin k → Fin d, ∫⁻ x, ‖kconv (heatKernelDeriv τ (List.ofFn w))
      (multiIndexDerivative (countIndex w) ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal ((c w * T) ^ 2) :=
      fun w => by
    have hg2 : MemLp (multiIndexDerivative (countIndex w) ψ) (ENNReal.ofReal 2) volume := by
      rw [ENNReal.ofReal_ofNat]
      exact (hgs w).1.continuous.memLp_of_hasCompactSupport (hgs w).2
    obtain ⟨hmem, hY⟩ := memLp_kconv_of_memLp (K := heatKernelDeriv τ (List.ofFn w)) (q := 2)
      (by norm_num) (integrable_heatKernelDeriv hτ0 _) (continuous_heatKernelDeriv _ _).measurable
      hg2
    rw [ENNReal.ofReal_ofNat] at hmem hY
    rw [lintegral_enorm_heatKernelDeriv hτ0] at hY
    have hK : (∏ i, heatDerivConst (countIndex w i).val) * τ ^ (-(k : ℝ) / 2) ≤ c w :=
      mul_le_mul_of_nonneg_left (rpow_neg_half_le_two_pow hτ k)
        (Finset.prod_nonneg fun i _ => heatDerivConst_nonneg _)
    have hgT := eLpNorm_multiIndexDerivative_le_global hd hψ hψn (countIndex w)
      ((sum_countIndex w).trans_le hk)
    calc ∫⁻ x, ‖kconv (heatKernelDeriv τ (List.ofFn w))
          (multiIndexDerivative (countIndex w) ψ) x‖ₑ ^ 2
        = eLpNorm (kconv (heatKernelDeriv τ (List.ofFn w))
            (multiIndexDerivative (countIndex w) ψ)) 2 volume ^ 2 := by
          rw [← lintegral_ofReal_sq_eq_eLpNorm_sq hmem.aestronglyMeasurable]
          simp_rw [ofReal_sq_eq_enorm_sq]
      _ ≤ (ENNReal.ofReal (c w) * ENNReal.ofReal T) ^ 2 := by
          gcongr
          refine hY.trans ?_
          gcongr
      _ = ENNReal.ofReal ((c w * T) ^ 2) := by
          rw [← ENNReal.ofReal_mul (hc0 w), ENNReal.ofReal_pow (mul_nonneg (hc0 w) hT0)]
  calc ∫⁻ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2
      ≤ ∫⁻ x, (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
          ‖kconv (heatKernelDeriv τ (List.ofFn w))
            (multiIndexDerivative (countIndex w) ψ) x‖ₑ ^ 2 :=
        lintegral_mono hx
    _ = (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
          ∫⁻ x, ‖kconv (heatKernelDeriv τ (List.ofFn w))
            (multiIndexDerivative (countIndex w) ψ) x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
          lintegral_finsetSum' _ fun w _ => ((continuous_kconv_of_hasCompactSupport
            (continuous_heatKernelDeriv _ _) (hgs w).1.continuous
            (hgs w).2).measurable.enorm.pow_const 2).aemeasurable]
    _ ≤ (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
          ENNReal.ofReal ((c w * T) ^ 2) := by
        gcongr with w
        exact hw w
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => sq_nonneg _), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-! ## The test side with the weight `exp(|x|)` -/

theorem lintegral_exp_neg_euclideanSq_32 :
    ∫⁻ x : Vec d, ENNReal.ofReal (Real.exp (-(euclideanSq x) / 32)) =
      ENNReal.ofReal (∫ x : Vec d, Real.exp (-(euclideanSq x) / 32)) := by
  have h := integrable_exp_neg_euclideanSq_div (d := d) (c := 8) (by norm_num)
  rw [show (4 : ℝ) * 8 = 32 by norm_num] at h
  rw [ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun x => (Real.exp_pos _).le)]

theorem measurable_far_weight (D : ℝ) :
    Measurable fun x : Vec d =>
      ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32)) :=
  (continuous_const.mul (Real.continuous_exp.comp
    ((continuous_euclideanSq.neg).div_const 32))).measurable.ennreal_ofReal

theorem lintegral_far_weight (D : ℝ) :
    ∫⁻ x : Vec d, ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32)) =
      ENNReal.ofReal (D ^ 2 * Real.exp 8 * ∫ x : Vec d, Real.exp (-(euclideanSq x) / 32)) := by
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ D ^ 2 * Real.exp 8)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_euclideanSq_32]

/-- **The test side of the remainder**: `∫₀¹ s^n ‖Φ(s/2) ∗ Δ^{n+1} ψ‖²_{L²(exp|x|)} ds ≤ C` over the
tests in the unit ball of `H^{n+1}(B_1)`. -/
theorem lintegral_remainder_test_le (hd : 1 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm (n + 1) (originBall d 1) ψ ≤ 1 →
      ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
        (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
          ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨Cn, hCn, hnear⟩ := lintegral_remainder_near_le hd n
  obtain ⟨D, hD, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far hd (n + 1) (n + 1) le_rfl
  set E := ∫ x : Vec d, Real.exp (-(euclideanSq x) / 32) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x => (Real.exp_pos _).le
  refine ⟨Real.exp 2 * Cn + D ^ 2 * Real.exp 8 * E, by positivity, fun ψ hψ hψn => ?_⟩
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
        (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
          ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (s ^ n) *
          ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2) +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * E)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        have hs1 : ENNReal.ofReal (s ^ n) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (pow_le_one₀ hs.1.le hs.2)
        calc ∫⁻ x, ENNReal.ofReal (s ^ n) * (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
              ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2)
            ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (s ^ n) *
                ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2) +
                ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))) := by
              refine lintegral_mono fun x => ?_
              have h := ofReal_exp_mul_enorm_sq_le
                (hfar ψ hψ hψn (s / 2) (by linarith [hs.1]) (by linarith [hs.2]) x)
              calc ENNReal.ofReal (s ^ n) * (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
                    ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2)
                  ≤ ENNReal.ofReal (s ^ n) * (ENNReal.ofReal (Real.exp 2) *
                      ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2 +
                      ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))) := by
                    gcongr
                _ ≤ _ := by
                    rw [mul_add]
                    gcongr ?_ + ?_
                    · exact le_of_eq (mul_left_comm _ _ _)
                    · calc ENNReal.ofReal (s ^ n) *
                            ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))
                          ≤ 1 * ENNReal.ofReal
                            (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32)) := by gcongr
                        _ = _ := one_mul _
          _ = ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (s ^ n) *
                ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2) +
                ENNReal.ofReal (D ^ 2 * Real.exp 8 * E) := by
              rw [lintegral_add_right _ (measurable_far_weight D),
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_far_weight]
    _ = ENNReal.ofReal (Real.exp 2) * (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
          ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian (n + 1) ψ) x‖ₑ ^ 2) +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * E) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal Cn +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * E) := by
        gcongr
        exact (lintegral_mono_set Ioc_subset_Ioi_self).trans (hnear ψ hψ hψn)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **The test side of the boundary terms**: `‖Φ(τ) ∗ Δ^k ψ‖²_{L²(exp|x|)} ≤ C` for
`1/4 ≤ τ ≤ 1` over the tests in the unit ball of `H^m(B_1)`, `k ≤ m`. -/
theorem lintegral_boundary_test_le (hd : 1 ≤ d) (m k : ℕ) (hk : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 → ∀ τ : ℝ, 1 / 4 ≤ τ → τ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) *
        ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  obtain ⟨Cy, hCy, hnear⟩ := lintegral_boundary_near_le hd m k hk
  obtain ⟨D, hD, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far hd m k hk
  set E := ∫ x : Vec d, Real.exp (-(euclideanSq x) / 32) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x => (Real.exp_pos _).le
  refine ⟨Real.exp 2 * Cy + D ^ 2 * Real.exp 8 * E, by positivity,
    fun ψ hψ hψn τ hτ hτ1 => ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) *
        ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2
      ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp 2) * ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))) :=
        lintegral_mono fun x => ofReal_exp_mul_enorm_sq_le
          (hfar ψ hψ hψn τ (by linarith) hτ1 x)
    _ = ENNReal.ofReal (Real.exp 2) * (∫⁻ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2) +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * E) := by
        rw [lintegral_add_right _ (measurable_far_weight D),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_far_weight]
    _ ≤ ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal Cy +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * E) := by
        gcongr
        exact hnear ψ hψ hψn τ hτ
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ## The Cauchy–Schwarz inequality in `(t, x)` with the weights `exp(∓|x|)` -/

theorem measurable_heatSmooth_comp {f : Vec d → ℝ} (hf : Measurable f) {tf : ℝ → ℝ}
    (htf : Measurable tf) :
    Measurable (Function.uncurry fun (t : ℝ) (x : Vec d) => heatSmooth (tf t) f x) := by
  have e : (Function.uncurry fun (t : ℝ) (x : Vec d) => heatSmooth (tf t) f x) =
      (fun q : Vec d × ℝ => heatSmooth q.2 f q.1) ∘ (fun p : ℝ × Vec d => (p.2, tf p.1)) := by
    funext p
    obtain ⟨t, x⟩ := p
    rfl
  rw [e]
  exact (stronglyMeasurable_heatSmooth_uncurry hf).measurable.comp
    (measurable_snd.prodMk (htf.comp measurable_fst))

/-- **The Cauchy–Schwarz inequality in `(t, x)`**:
`∫∫ ρ |G| |H| ≤ (∫∫ ρ exp(-|x|) G²)^{1/2} (∫∫ ρ exp(|x|) H²)^{1/2}`. -/
theorem lintegral_mul_le_weighted {μ : Measure ℝ} [SFinite μ] {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    {G H : ℝ → Vec d → ℝ} (hG : Measurable (Function.uncurry G))
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ t, (∫⁻ x, ρ t * (‖G t x‖ₑ * ‖H t x‖ₑ)) ∂μ ≤
      (∫⁻ t, (∫⁻ x, ρ t * (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G t x‖ₑ ^ 2)) ∂μ) ^
          (1 / 2 : ℝ) *
        (∫⁻ t, (∫⁻ x, ρ t * (ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖H t x‖ₑ ^ 2)) ∂μ) ^
          (1 / 2 : ℝ) := by
  have hw : Measurable fun x : Vec d => ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) :=
    (Real.continuous_exp.comp
      (continuous_euclideanNorm.neg.div_const 2)).measurable.ennreal_ofReal
  have hw' : Measurable fun x : Vec d => ENNReal.ofReal (Real.exp (euclideanNorm x / 2)) :=
    (Real.continuous_exp.comp
      (continuous_euclideanNorm.div_const 2)).measurable.ennreal_ofReal
  set f : ℝ × Vec d → ℝ≥0∞ := fun p => ρ p.1 ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (Real.exp (-euclideanNorm p.2 / 2)) * ‖G p.1 p.2‖ₑ) with hfdef
  set g : ℝ × Vec d → ℝ≥0∞ := fun p => ρ p.1 ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (Real.exp (euclideanNorm p.2 / 2)) * ‖H p.1 p.2‖ₑ) with hgdef
  have hf : Measurable f :=
    ((hρ.comp measurable_fst).pow_const _).mul ((hw.comp measurable_snd).mul hG.enorm)
  have hg : Measurable g :=
    ((hρ.comp measurable_fst).pow_const _).mul ((hw'.comp measurable_snd).mul hH.enorm)
  have hρ2 : ∀ t, ρ t ^ (1 / 2 : ℝ) * ρ t ^ (1 / 2 : ℝ) = ρ t := fun t => by
    rw [← sq, rpow_half_sq]
  have he2 : ∀ r : ℝ, ENNReal.ofReal (Real.exp (r / 2)) ^ 2 = ENNReal.ofReal (Real.exp r) :=
    fun r => by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves]
  have hfg : ∀ t x, (f * g) (t, x) = ρ t * (‖G t x‖ₑ * ‖H t x‖ₑ) := fun t x => by
    simp only [Pi.mul_apply, hfdef, hgdef]
    have h1 : ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) *
        ENNReal.ofReal (Real.exp (euclideanNorm x / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -euclideanNorm x / 2 + euclideanNorm x / 2 = 0 by ring, Real.exp_zero,
        ENNReal.ofReal_one]
    calc ρ t ^ (1 / 2 : ℝ) * (ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) * ‖G t x‖ₑ) *
          (ρ t ^ (1 / 2 : ℝ) * (ENNReal.ofReal (Real.exp (euclideanNorm x / 2)) * ‖H t x‖ₑ))
        = (ρ t ^ (1 / 2 : ℝ) * ρ t ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) *
              ENNReal.ofReal (Real.exp (euclideanNorm x / 2))) * (‖G t x‖ₑ * ‖H t x‖ₑ) := by ring
      _ = _ := by rw [hρ2, h1, mul_one]
  have hf2 : ∀ t x, f (t, x) ^ (2 : ℝ) =
      ρ t * (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G t x‖ₑ ^ 2) := fun t x => by
    simp only [hfdef]
    rw [ENNReal.rpow_two, mul_pow, mul_pow, rpow_half_sq, he2]
  have hg2 : ∀ t x, g (t, x) ^ (2 : ℝ) =
      ρ t * (ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖H t x‖ₑ ^ 2) := fun t x => by
    simp only [hgdef]
    rw [ENNReal.rpow_two, mul_pow, mul_pow, rpow_half_sq, he2]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod volume) Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  rw [lintegral_prod _ (hf.mul hg).aemeasurable, lintegral_prod _ (hf.pow_const _).aemeasurable,
    lintegral_prod _ (hg.pow_const _).aemeasurable] at hcs
  simp only [hfg, hf2, hg2] at hcs
  exact hcs

/-! ## The side of the field -/

/-- The square function `∫ exp(-|x|) ∫₀¹ t^n (Φ(t) ∗ F)(x)² dt dx` of (D.26) and (D.28) for `p = 2`
and the order `m = n + 1`, with `Φ(t) ∗ F = heatSmooth t F` (`Φ(t, x) = (4πt)^{-d/2} exp(-|x|²/4t)`
as in the book). -/
def heatSquareFunction (n : ℕ) (F : Vec d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n * heatSmooth t F x ^ 2)

theorem heatSquareFunction_eq_swap {F : Vec d → ℝ} (hFm : Measurable F) (n : ℕ) :
    heatSquareFunction n F = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (t ^ n) *
      (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2) := by
  unfold heatSquareFunction
  have hmeas : Measurable (fun p : Vec d × ℝ => heatSmooth p.2 F p.1) :=
    (stronglyMeasurable_heatSmooth_uncurry hFm).measurable
  have hw : Measurable fun x : Vec d => ENNReal.ofReal (Real.exp (-euclideanNorm x)) :=
    (Real.continuous_exp.comp continuous_euclideanNorm.neg).measurable.ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n * heatSmooth t F x ^ 2)
      = ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n) *
          (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2) := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [ENNReal.ofReal_mul (pow_nonneg ht.1.le n), ofReal_sq_eq_enorm_sq]
        ring
    _ = _ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (measurable_snd.pow_const n).ennreal_ofReal.mul
          ((hw.comp measurable_fst).mul (hmeas.enorm.pow_const 2))

theorem lintegral_boundary_field_le {F : Vec d → ℝ} (hFm : Measurable F) (n : ℕ) :
    ∫⁻ t in Ioc (1 / 2 : ℝ) (3 / 4), ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖heatSmooth t F x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 ^ n) * heatSquareFunction n F := by
  rw [heatSquareFunction_eq_swap hFm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ t in Ioc (1 / 2 : ℝ) (3 / 4), ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ‖heatSmooth t F x‖ₑ ^ 2
      ≤ ∫⁻ t in Ioc (1 / 2 : ℝ) (3 / 4), ENNReal.ofReal (2 ^ n) * ∫⁻ x, ENNReal.ofReal (t ^ n) *
          (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        have h1 : 1 ≤ ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (t ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by linarith [ht.1]))
        calc ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2
            = 1 * (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2) :=
              (one_mul _).symm
          _ ≤ (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (t ^ n)) *
                (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2) := by
              gcongr
          _ = _ := by ring
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc (by norm_num) (by norm_num))

theorem lintegral_remainder_field_le {F : Vec d → ℝ} (hFm : Measurable F) (n : ℕ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
      (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth (s / 2) F x‖ₑ ^ 2) ≤
      ENNReal.ofReal (2 ^ n * 2) * heatSquareFunction n F := by
  rw [heatSquareFunction_eq_swap hFm]
  set f : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator (fun t => ∫⁻ x, ENNReal.ofReal (t ^ n) *
    (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2)) with hf
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
      (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth (s / 2) F x‖ₑ ^ 2) =
      ENNReal.ofReal (2 ^ n) * f (s / 2) := fun s hs => by
    have hs2 : s / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hf, indicator_of_mem hs2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [show s ^ n = 2 ^ n * (s / 2) ^ n by rw [← mul_pow]; congr 1; ring,
      ENNReal.ofReal_mul (by positivity)]
    ring
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
        (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth (s / 2) F x‖ₑ ^ 2)
      = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 ^ n) * f (s / 2) :=
        setLIntegral_congr_fun measurableSet_Ioc hpt
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (2 ^ n) * f (s / 2) := lintegral_mono_set Ioc_subset_Ioi_self
    _ = ENNReal.ofReal (2 ^ n) * (2 * ∫⁻ t in Ioi 0, f t) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_comp_half]
    _ ≤ ENNReal.ofReal (2 ^ n) * (2 * ∫⁻ t, f t) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [hf, lintegral_indicator measurableSet_Ioc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat, mul_assoc]

theorem rpow_half_mul_ofReal {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (X : ℝ≥0∞) :
    (ENNReal.ofReal a * X) ^ (1 / 2 : ℝ) * ENNReal.ofReal c ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (a * c)) * X ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hc (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul ha, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  ring

/-! ## The boundary terms and the remainder -/

/-- **The boundary terms**: `|∫ F Φ(1) ∗ χ| ≤ 4 (2^n C)^{1/2} (square function)^{1/2}` when
`‖Φ(τ) ∗ χ‖²_{L²(exp|x|)} ≤ C` for `1/4 ≤ τ ≤ 1`; the splitting time `t` of
`Φ(1) = Φ(t) ∗ Φ(1 - t)` is averaged over `(1/2, 3/4]`. -/
theorem enorm_integral_mul_heatSmooth_one_le_weighted {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) (n : ℕ) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ τ : ℝ, 1 / 4 ≤ τ → τ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖heatSmooth τ χ x‖ₑ ^ 2 ≤
        ENNReal.ofReal C) :
    ‖∫ x, F x * heatSmooth 1 χ x‖ₑ ≤
      ENNReal.ofReal (4 * Real.sqrt (2 ^ n * C)) * heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  set A := ∫ x, F x * heatSmooth 1 χ x with hA
  set J := Ioc (1 / 2 : ℝ) (3 / 4) with hJ
  have hsplit : ∀ t ∈ J, A = ∫ x, heatSmooth t F x * heatSmooth (1 - t) χ x := fun t ht => by
    have h := integral_mul_heatSmooth_add_eq hFm hF (a := t) (b := 1 - t) (by linarith [ht.1])
      (by linarith [ht.2]) hχ hcχ
    rwa [show t + (1 - t) = 1 by ring] at h
  have hvol : volume J = ENNReal.ofReal (1 / 4) := by
    rw [hJ, Real.volume_Ioc]
    norm_num
  have hρ : Measurable fun _ : ℝ => (1 : ℝ≥0∞) := measurable_const
  have hG := measurable_heatSmooth_comp hFm (tf := fun t : ℝ => t) measurable_id
  have hH := measurable_heatSmooth_comp hχ.measurable (tf := fun t : ℝ => 1 - t)
    (measurable_const.sub measurable_id)
  have hcs := lintegral_mul_le_weighted (μ := volume.restrict J) hρ hG hH
  simp only [one_mul] at hcs
  have hψside : ∫⁻ t in J, ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) *
      ‖heatSmooth (1 - t) χ x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
    calc ∫⁻ t in J, ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) *
          ‖heatSmooth (1 - t) χ x‖ₑ ^ 2
        ≤ ∫⁻ t in J, ENNReal.ofReal C :=
          setLIntegral_mono' measurableSet_Ioc fun t ht =>
            hC (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
      _ = ENNReal.ofReal C * ENNReal.ofReal (1 / 4) := by rw [setLIntegral_const, hvol]
      _ ≤ ENNReal.ofReal C * 1 := by gcongr; exact ENNReal.ofReal_le_one.mpr (by norm_num)
      _ = ENNReal.ofReal C := mul_one _
  calc ‖A‖ₑ = 4 * ∫⁻ t in J, ‖A‖ₑ := by
        rw [setLIntegral_const, hvol, mul_comm, mul_assoc, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num), show (1 / 4 : ℝ) * 4 = 1 by norm_num,
          ENNReal.ofReal_one, mul_one]
    _ = 4 * ∫⁻ t in J, ‖∫ x, heatSmooth t F x * heatSmooth (1 - t) χ x‖ₑ := by
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [← hsplit t ht]
    _ ≤ 4 * ∫⁻ t in J, ∫⁻ x, ‖heatSmooth t F x‖ₑ * ‖heatSmooth (1 - t) χ x‖ₑ := by
        gcongr with t
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
    _ ≤ 4 * ((ENNReal.ofReal (2 ^ n) * heatSquareFunction n F) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal C ^ (1 / 2 : ℝ)) := by
        gcongr
        refine hcs.trans ?_
        gcongr
        exact lintegral_boundary_field_le hFm n
    _ = _ := by
        rw [rpow_half_mul_ofReal (by positivity) hC0, ← mul_assoc, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num)]

/-- **The remainder**: `∫₀¹ s^n |∫ F Φ(s) ∗ χ| ds ≤ (2^{n+1} C)^{1/2} (square function)^{1/2}` when
`∫₀¹ s^n ‖Φ(s/2) ∗ χ‖²_{L²(exp|x|)} ds ≤ C`, by `Φ(s) = Φ(s/2) ∗ Φ(s/2)`. -/
theorem lintegral_remainder_le {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) (n : ℕ) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
      (ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖heatSmooth (s / 2) χ x‖ₑ ^ 2) ≤
        ENNReal.ofReal C) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ‖∫ x, F x * heatSmooth s χ x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (2 ^ n * 2 * C)) * heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  have hρ : Measurable fun s : ℝ => ENNReal.ofReal (s ^ n) :=
    (measurable_id.pow_const n).ennreal_ofReal
  have hG := measurable_heatSmooth_comp hFm (tf := fun s : ℝ => s / 2) (measurable_id.div_const 2)
  have hH := measurable_heatSmooth_comp hχ.measurable (tf := fun s : ℝ => s / 2)
    (measurable_id.div_const 2)
  have hcs := lintegral_mul_le_weighted (μ := volume.restrict (Ioc (0 : ℝ) 1)) hρ hG hH
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ‖∫ x, F x * heatSmooth s χ x‖ₑ
      = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
          ‖∫ x, heatSmooth (s / 2) F x * heatSmooth (s / 2) χ x‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← integral_mul_heatSmooth_add_eq hFm hF (half_pos hs.1) (half_pos hs.1) hχ hcχ,
          add_halves]
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) *
          (‖heatSmooth (s / 2) F x‖ₑ * ‖heatSmooth (s / 2) χ x‖ₑ) := by
        gcongr with s
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
    _ ≤ (ENNReal.ofReal (2 ^ n * 2) * heatSquareFunction n F) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal C ^ (1 / 2 : ℝ) := by
        refine hcs.trans ?_
        gcongr
        exact lintegral_remainder_field_le hFm n
    _ = _ := by rw [rpow_half_mul_ofReal (by positivity) hC0]

/-! ## Remark D.6, (D.26)/(D.28) for `p = 2` and integer orders -/

/-- **The pathwise bound of the pairing**: for a test `ψ` in the unit ball of `H^{n+1}(B_1)`,
`|∫ F ψ| ≤ C (∫ exp(-|x|) ∫₀¹ t^n (Φ(t) ∗ F)(x)² dt dx)^{1/2}`. -/
theorem ofReal_abs_integral_mul_le_heatSquareFunction (hd : 1 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → ℝ, Measurable F →
      Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2) →
      ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm (n + 1) (originBall d 1) ψ ≤ 1 →
      ENNReal.ofReal |∫ x, F x * ψ x| ≤
        ENNReal.ofReal C * heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  obtain ⟨CR, hCR, hR⟩ := lintegral_remainder_test_le hd n
  have hB : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (k ≤ n + 1 → ∀ ψ : Vec d → ℝ,
      IsSpatialTest (originBall d 1) ψ → integerSobolevTestNorm (n + 1) (originBall d 1) ψ ≤ 1 →
      ∀ τ : ℝ, 1 / 4 ≤ τ → τ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) *
        ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C) := fun k => by
    by_cases hk : k ≤ n + 1
    · obtain ⟨C, hC0, hC⟩ := lintegral_boundary_test_le hd (n + 1) k hk
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose CB hCB0 hCB using hB
  refine ⟨(∑ k ∈ Finset.range (n + 1), 4 * Real.sqrt (2 ^ n * CB k)) +
    Real.sqrt (2 ^ n * 2 * CR), by positivity, fun F hFm hF ψ hψ hψn => ?_⟩
  have hsupp : ∀ z ∈ tsupport ψ, ‖z‖ ≤ 1 := fun z hz =>
    (norm_lt_one_of_mem_originBall (hψ.2.2 hz)).le
  have hsm := iterLaplacian_smooth hψ.1 hψ.2.1
  rw [integral_mul_heatTaylor hFm.aestronglyMeasurable
    (integrable_mul_exp_norm_sq_of_weighted hd hFm.aestronglyMeasurable hF) hψ.1 hψ.2.1 hsupp n,
    ← Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · refine (enorm_sum_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ n + 1 := by
      rw [Finset.mem_range] at hk
      omega
    rw [enorm_mul]
    have hcoef : ‖(-1 : ℝ) ^ k / (k ! : ℝ)‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < k !), ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)) (by positivity)
    calc ‖(-1 : ℝ) ^ k / (k ! : ℝ)‖ₑ * ‖∫ x, F x * heatSmooth 1 (iterLaplacian k ψ) x‖ₑ
        ≤ 1 * (ENNReal.ofReal (4 * Real.sqrt (2 ^ n * CB k)) *
            heatSquareFunction n F ^ (1 / 2 : ℝ)) :=
          mul_le_mul' hcoef (enorm_integral_mul_heatSmooth_one_le_weighted hFm hF n
            (hsm k).1.continuous (hsm k).2 (hCB0 k) (hCB k hk' ψ hψ hψn))
      _ = _ := one_mul _
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ n / (n ! : ℝ) *
          ∫ x, F x * heatSmooth s (iterLaplacian (n + 1) ψ) x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
            ‖∫ x, F x * heatSmooth s (iterLaplacian (n + 1) ψ) x‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [enorm_mul]
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1,
            abs_of_pos (by positivity : (0 : ℝ) < n !)]
          exact div_le_self (by have := hs.1; positivity)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
      _ ≤ _ := lintegral_remainder_le hFm hF n (hsm (n + 1)).1.continuous (hsm (n + 1)).2 hCR
          (hR ψ hψ hψn)

/-- ROUTE DEVIATION (rework pending, sweep-rework): AKM.txt 29800-29915 (Step 2 of the proof of
Proposition D.1, which Remark D.6, 30074-30117, follows). The printed proof expands `ρ(t) = ∫ u Φ(t)
∗ g` by Taylor's formula to the order `k` with `k - 1 ≤ 2α < k` (29806, (D.21)), and bounds the
boundary terms `ρ^{(j)}(1)` by choosing `τ ∈ [1/4, 1/2]` with `‖u ∗ Φ(τ)‖` at most `C` times the
square function, the contraction `‖u ∗ Φ(1)‖ ≤ ‖u ∗ Φ(τ)‖` and Young's inequality on the test side
(D.24). Main instead expands to the order `n + 1` of the norm (`integral_mul_heatTaylor`) and
averages the split time over `(1/2, 3/4]`, keeping `Φ(1 - t)` on the test side, with no choice of
`τ` and no contraction. The printed step is correct; rework card rw04.

**Remark D.6, (D.26)/(D.28) for `p = 2` and the integer order `m = n + 1`**: for a field `F`
with `∫ exp(-|x|) F(x)² dx < ∞`,
`‖F‖_{H^{-(n+1)}(B_1)} ≤ C(d, n) (∫ exp(-|x|) ∫₀¹ t^n (Φ(t) ∗ F)(x)² dt dx)^{1/2}`, the norm being
the normalized one of (0.29). -/
theorem negativeIntegerSobolevNorm_le_heatSquareFunction (hd : 1 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → ℝ, AEStronglyMeasurable F volume →
      Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2) →
      negativeIntegerSobolevNorm (n + 1) (originBall d 1) F ≤
        ENNReal.ofReal C * heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := ofReal_abs_integral_mul_le_heatSquareFunction hd n
  have hv : 0 ≤ (volume (originBall d 1)).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  refine ⟨(volume (originBall d 1)).toReal⁻¹ * C, mul_nonneg hv hC0, fun F hFm hF => ?_⟩
  set F' := hFm.mk F with hF'def
  have hF'm : Measurable F' := hFm.stronglyMeasurable_mk.measurable
  have hFF' : F =ᵐ[volume] F' := hFm.ae_eq_mk
  have hF' : Integrable (fun x => Real.exp (-euclideanNorm x) * F' x ^ 2) :=
    hF.congr (by filter_upwards [hFF'] with x hx; rw [hx])
  have hheat : ∀ t x, heatSmooth t F x = heatSmooth t F' x := fun t x => by
    show kconv _ F x = kconv _ F' x
    rw [kconv_apply, kconv_apply]
    exact integral_congr_ae (by filter_upwards [hFF'] with y hy; rw [hy])
  have hS : heatSquareFunction n F = heatSquareFunction n F' := by
    unfold heatSquareFunction
    simp_rw [hheat]
  rw [hS]
  unfold negativeIntegerSobolevNorm
  refine iSup_le fun ψ => ?_
  have hzero : ∀ x ∉ originBall d 1, F x * ψ.1 x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (ψ.2.1.2.2 h), mul_zero]
  have hint : ∫ x, F x * ψ.1 x = ∫ x, F' x * ψ.1 x :=
    integral_congr_ae (by filter_upwards [hFF'] with x hx; rw [hx])
  rw [setAverage_eq, smul_eq_mul, measureReal_def,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hint, abs_mul, abs_of_nonneg hv,
    ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hv, mul_assoc]
  gcongr
  exact hC F' hF'm hF' ψ.1 ψ.2.1 ψ.2.2

/-- ROUTE DEVIATION (rework pending, sweep-rework): AKM.txt 29800-29915 (Step 2 of the proof of
Proposition D.1, which Remark D.6, 30074-30117, follows). The printed proof expands `ρ(t) = ∫ u Φ(t)
∗ g` by Taylor's formula to the order `k` with `k - 1 ≤ 2α < k` (29806, (D.21)), and bounds the
boundary terms `ρ^{(j)}(1)` by choosing `τ ∈ [1/4, 1/2]` with `‖u ∗ Φ(τ)‖` at most `C` times the
square function, the contraction `‖u ∗ Φ(1)‖ ≤ ‖u ∗ Φ(τ)‖` and Young's inequality on the test side
(D.24). Main instead expands to the order `n + 1` of the norm (`integral_mul_heatTaylor`) and
averages the split time over `(1/2, 3/4]`, keeping `Φ(1 - t)` on the test side, with no choice of
`τ` and no contraction. The printed step is correct; rework card rw04.

**The vector version**: the sum over the components of the `H^{-(n+1)}(B_1)` norms is bounded by
`C ∑_j (∫ exp(-|x|) ∫₀¹ t^n (Φ(t) ∗ G_j)(x)² dt dx)^{1/2}`. -/
theorem vectorNegativeIntegerSobolevNorm_le_heatSquareFunction (hd : 1 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Vec d → Vec d,
      (∀ j, AEStronglyMeasurable (fun x => G x j) volume) →
      (∀ j, Integrable (fun x => Real.exp (-euclideanNorm x) * G x j ^ 2)) →
      vectorNegativeIntegerSobolevNorm (n + 1) (originBall d 1) G ≤
        ENNReal.ofReal C * ∑ j, heatSquareFunction n (fun x => G x j) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := negativeIntegerSobolevNorm_le_heatSquareFunction hd n
  refine ⟨C, hC0, fun G hGm hG => ?_⟩
  unfold vectorNegativeIntegerSobolevNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hC _ (hGm j) (hG j)

end QSH
