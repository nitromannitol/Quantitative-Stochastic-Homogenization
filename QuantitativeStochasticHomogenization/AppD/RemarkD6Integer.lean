import QuantitativeStochasticHomogenization.Ch04.Sec06.GaussianMoments
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import QuantitativeStochasticHomogenization.AppD.HeatGradientL2
import QuantitativeStochasticHomogenization.AppD.HeatFlowLp
import QuantitativeStochasticHomogenization.AppD.HeatKernelMajorant
import QuantitativeStochasticHomogenization.AppD.LemmaD3
import QuantitativeStochasticHomogenization.AppD.PropositionD1Fractional
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs

/-!
# Appendix D, Remark D.6: the local square-function bound of `H^{-m}(B_1)`, `p = 2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark D.6, (D.26) and (D.28) for `p = 2` and an integer order `m = n + 1 ≥ 1`: for a field `F` with
`∫ exp(-|x|) F(x)² dx < ∞`,
`‖F‖_{H^{-m}(B_1)} ≤ C (∫ exp(-|x|) ∫₀¹ t^{m-1} (Φ(t) ∗ F)(x)² dt dx)^{1/2}`
(`negativeIntegerSobolevNorm_le_heatSquareFunction`), where `Φ(t, x) = (4πt)^{-d/2} exp(-|x|²/4t)`
is the heat kernel of `heatSmooth`.

The proof is the book's proof of (D.1) for `α ∈ ℕ`, Step 2 (AKM.txt 29794-29915), localized as
Remark D.6 says (AKM.txt 30094-30117), with `u = F`, `g = ψ` a test of `B_1` and
`ρ(t) = ∫ F (Φ(t) ∗ ψ)`:
* (D.21): Taylor's formula of the printed order `k` with `k - 1 ≤ α/2 < k` (AKM.txt 29806 prints
  the fraction `α/2` as `2α`, as it prints `t/2` as `2t` in (D.22)), here `k = ⌊m/2⌋ + 1`
  (`integral_mul_heatTaylor` with `⌊m/2⌋`);
* (D.22): `ρ^{(j)}(t) = ∫ (Φ(t/2) ∗ F) (Φ(t/2) ∗ Δ^j ψ)` (`integral_mul_heatSmooth_add_eq`);
* (D.23): Hölder's inequality in `(t, x)` with the weights `t^{α}` and `t^{2k-α}` against `dt/t`
  (`lintegral_mul_le_weighted`, `lintegral_remainder_le`); the side of `ψ` by (D.3) for `q = 2`,
  which is Lemma D.3 with `2k` derivatives (`lintegral_remainder_near_le`);
* the boundary terms `ρ^{(j)}(1)`, `j < k` ((D.24)): the same computation at `t = 1`, with all the
  derivatives on the kernel, `‖Φ(1/2) ∗ Δ^j ψ‖ ≤ ‖Δ^j Φ(1/2)‖_{L¹} ‖ψ‖`
  (`lintegral_boundary_near_le`, `enorm_integral_mul_heatSmooth_one_le_weighted`); a time
  `τ ∈ (1/4, 1/2)` at which `‖Φ(τ) ∗ F‖` is bounded by the square function
  (`exists_mem_Ioo_le_heatSquareFunction`); and the contraction of the heat kernel from `τ` to `1/2` (`lintegral_heatSmooth_half_le`).
The localization of Remark D.6: the norms `L²(ℝ^d)` of the book are the norms `L²(Ψ^{∓1})`,
`Ψ = exp(-|x|)`, the side of `ψ` being bounded away from `B_2` by the Gaussian decay of the kernel,
because `ψ` is supported in `B_1` (`abs_heatSmooth_iterLaplacian_le_far`, AKM.txt 30098-30110).
FILL: the contraction in the weighted norm, `∫ Ψ |Φ(s) ∗ G|² ≤ 2^{d/2} e² ∫ Ψ |G|²` for `s ≤ 1`
(Jensen's inequality and `Φ(s) ∗ Ψ ≤ 2^{d/2} e² Ψ`, `lintegral_expWeight_heatSmooth_sq_le`), is the
form the book's "the heat kernel contracts `L^p`-norms" takes with the weight of Remark D.6, whose
details the book leaves to the reader.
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

/-- **All the derivatives on the kernel**: `Φ(s) ∗ Δ^k χ = ∑_w (∂^{L_w} Φ(s)) ∗ χ`, where `L_w` is
the reversed doubled list of `w`, of length `2k`. -/
theorem heatSmooth_iterLaplacian_eq_sum_kernel (s : ℝ) {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (k : ℕ) (x : Vec d) :
    heatSmooth s (iterLaplacian k χ) x =
      ∑ w : Fin k → Fin d, kconv (heatKernelDeriv s (doubledList w).reverse) χ x := by
  rw [iterLaplacian_eq_sum hχ k]
  have hsm : ∀ w : Fin k → Fin d, ContDiff ℝ ∞ ((doubledList w).foldr coordinateDerivative χ) ∧
      HasCompactSupport ((doubledList w).foldr coordinateDerivative χ) := fun w =>
    foldr_coordinateDerivative_smooth hχ hcχ _
  rw [heatSmooth_finsetSum Finset.univ (fun w _ => ⟨(hsm w).1.continuous, (hsm w).2⟩) x]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [kconv_heatKernelDeriv_eq_heatSmooth hχ hcχ s, List.reverse_reverse]

/-- The multi-index of the empty word is `0`: `∂^0 ψ = ψ`. -/
theorem multiIndexDerivative_countIndex_elim0 {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    multiIndexDerivative (countIndex (Fin.elim0 : Fin 0 → Fin d)) ψ = ψ :=
  (foldr_coordinateDerivative_eq_multiIndexDerivative hψ _ (l := [])
    (fun i => by simp [countIndex])).symm

/-- `‖ψ‖_{L²(ℝ^d)} ≤ C` for a test in the unit ball of `H^m(B_1)`. -/
theorem eLpNorm_test_le (hd : 1 ≤ d) {m : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ)
    (hψn : integerSobolevTestNorm m (originBall d 1) ψ ≤ 1) :
    eLpNorm ψ 2 volume ≤ ENNReal.ofReal (unitBallTestConstant d m) := by
  have h := eLpNorm_multiIndexDerivative_le_global hd hψ hψn
    (countIndex (Fin.elim0 : Fin 0 → Fin d)) ((sum_countIndex _).trans_le (Nat.zero_le m))
  rwa [multiIndexDerivative_countIndex_elim0 hψ.1] at h

/-- `‖ψ‖_{L¹(ℝ^d)} ≤ |B_1|^{1/2} C` for a test in the unit ball of `H^m(B_1)`. -/
theorem lintegral_enorm_test_le (hd : 1 ≤ d) {m : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ)
    (hψn : integerSobolevTestNorm m (originBall d 1) ψ ≤ 1) :
    ∫⁻ x, ‖ψ x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (volume (originBall d 1)).toReal * unitBallTestConstant d m) := by
  have h := lintegral_enorm_multiIndexDerivative_le hd hψ hψn
    (countIndex (Fin.elim0 : Fin 0 → Fin d)) ((sum_countIndex _).trans_le (Nat.zero_le m))
  rwa [multiIndexDerivative_countIndex_elim0 hψ.1] at h

/-- A smooth compactly supported function with its classical derivatives is in `H^m(ℝ^d)`. -/
theorem isSobolevFamily_of_smooth (m : ℕ) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) :
    IsSobolevFamily m g (fun l => l.foldr coordinateDerivative g) where
  nil := rfl
  memLp := fun l _ =>
    (foldr_coordinateDerivative_smooth hg hcg l).1.continuous.memLp_of_hasCompactSupport
      (foldr_coordinateDerivative_smooth hg hcg l).2
  weak := fun l i _ => by
    have hv : IsSpatialTest univ (l.foldr coordinateDerivative g) :=
      ⟨(foldr_coordinateDerivative_smooth hg hcg l).1,
        (foldr_coordinateDerivative_smooth hg hcg l).2, subset_univ _⟩
    refine ⟨hv.1.continuous.locallyIntegrable.locallyIntegrableOn _,
      (contDiff_coordinateDerivative hv.1 i).continuous.locallyIntegrable.locallyIntegrableOn _,
      fun ψ hψ => ?_⟩
    exact IsSpatialTest.integral_mul_coordinateDerivative hv hψ i

/-- `∂^l Φ(τ) = ∂^{β_l} Φ(τ)` with `β_l` the counts of the coordinates of `l`. -/
theorem heatKernelDeriv_eq_multiIndexDerivative (τ : ℝ) (l : List (Fin d)) :
    heatKernelDeriv τ l =
      multiIndexDerivative (countIndex l.get) (euclideanHeatKernel (d := d) τ) := by
  conv_lhs => rw [← List.ofFn_get l]
  exact heatKernelDeriv_ofFn_eq τ _

/-- **Away from `B_2`** (AKM.txt 30098-30110): `|Φ(τ) ∗ Δ^k ψ (x)| ≤ D exp(-|x|²/32)` for `|x| ≥ 2`
and `τ ≤ 1`, uniformly over the tests in the unit ball of `H^m(B_1)`; all the derivatives are on the
kernel. -/
theorem abs_heatSmooth_iterLaplacian_le_far (hd : 1 ≤ d) (m k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ x : Vec d, 4 ≤ euclideanSq x →
        |heatSmooth τ (iterLaplacian k ψ) x| ≤ D * Real.exp (-(euclideanSq x) / 32) := by
  set L : (Fin k → Fin d) → List (Fin d) := fun w => (doubledList w).reverse with hL
  have hC := fun w : Fin k → Fin d =>
    abs_multiIndexDerivative_euclideanHeatKernel_le_far (d := d) (countIndex (L w).get)
  choose C hC0 hCb using hC
  set V := Real.sqrt (volume (originBall d 1)).toReal * unitBallTestConstant d m with hV
  have hV0 : 0 ≤ V := mul_nonneg (Real.sqrt_nonneg _) (unitBallTestConstant_pos d m).le
  refine ⟨∑ w, C w * Real.exp (1 / 16) * V,
    Finset.sum_nonneg fun w _ => by have := hC0 w; positivity,
    fun ψ hψ hψn τ hτ hτ1 x hx => ?_⟩
  rw [heatSmooth_iterLaplacian_eq_sum_kernel τ hψ.1 hψ.2.1 k x, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hψI : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  have hCw := hC0 w
  have hbound : ∀ y, ‖heatKernelDeriv τ (L w) (x - y) * ψ y‖ ≤
      C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * |ψ y| := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : ψ y = 0
    · rw [hy]
      simp
    · have hyB : euclideanNorm y < 1 :=
        hψ.2.2 (subset_tsupport _ (Function.mem_support.mpr hy))
      have hy1 : euclideanSq y < 1 := by
        rw [← sq_euclideanNorm]
        nlinarith [euclideanNorm_nonneg y]
      have hxy := euclideanSq_sub_ge x y
      have h1 : 1 ≤ euclideanSq (x - y) := by linarith
      have h2 := hCb w τ hτ hτ1 (x - y) h1
      rw [← heatKernelDeriv_eq_multiIndexDerivative] at h2
      have h3 : Real.exp (-(euclideanSq (x - y)) / 16) ≤
          Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith
      calc |heatKernelDeriv τ (L w) (x - y)| * |ψ y|
          ≤ C w * Real.exp (-(euclideanSq (x - y)) / 16) * |ψ y| := by gcongr
        _ ≤ C w * (Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32)) * |ψ y| := by gcongr
        _ = _ := by ring
  have hL1 := lintegral_enorm_test_le hd hψ hψn
  rw [← ofReal_integral_norm_eq_lintegral_enorm hψI, ENNReal.ofReal_le_ofReal_iff hV0] at hL1
  rw [kconv_apply]
  calc |∫ y, heatKernelDeriv τ (L w) (x - y) * ψ y|
      ≤ ∫ y, C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * |ψ y| := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hψI.abs.const_mul _) (Eventually.of_forall hbound)
    _ = C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * ∫ y, ‖ψ y‖ := by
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

/-- `‖∂^l Φ(τ)‖_{L¹} ≤ c_l 2^{|l|}` for `τ ≥ 1/4`. -/
theorem lintegral_enorm_heatKernelDeriv_le {τ : ℝ} (hτ : 1 / 4 ≤ τ) (l : List (Fin d)) :
    ∫⁻ z, ‖heatKernelDeriv τ l z‖ₑ ≤
      ENNReal.ofReal ((∏ i, heatDerivConst (countIndex l.get i).val) * 2 ^ l.length) := by
  have hτ0 : 0 < τ := by linarith
  conv_lhs => rw [← List.ofFn_get l]
  rw [lintegral_enorm_heatKernelDeriv hτ0]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rpow_neg_half_le_two_pow hτ _)
    (Finset.prod_nonneg fun i _ => heatDerivConst_nonneg _))

/-- **Young's inequality for the boundary terms** (AKM.txt 29866-29870, "a similar computation for
`j < k`"): all the derivatives on the kernel,
`‖Φ(τ) ∗ Δ^k ψ‖_{L²} ≤ ∑_w ‖∂^{L_w} Φ(τ)‖_{L¹} ‖ψ‖_{L²}`, so `‖Φ(τ) ∗ Δ^k ψ‖²_{L²} ≤ C` for
`τ ≥ 1/4`. -/
theorem lintegral_boundary_near_le (hd : 1 ≤ d) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 → ∀ τ : ℝ, 1 / 4 ≤ τ →
      ∫⁻ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  set T := unitBallTestConstant d m with hT
  have hT0 : 0 ≤ T := (unitBallTestConstant_pos d m).le
  set L : (Fin k → Fin d) → List (Fin d) := fun w => (doubledList w).reverse with hL
  set c : (Fin k → Fin d) → ℝ := fun w =>
    (∏ i, heatDerivConst (countIndex (L w).get i).val) * 2 ^ (L w).length with hc
  have hc0 : ∀ w, 0 ≤ c w := fun w =>
    mul_nonneg (Finset.prod_nonneg fun i _ => heatDerivConst_nonneg _) (by positivity)
  refine ⟨Fintype.card (Fin k → Fin d) * ∑ w, (c w * T) ^ 2, by positivity,
    fun ψ hψ hψn τ hτ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hx : ∀ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤
      (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
        ‖kconv (heatKernelDeriv τ (L w)) ψ x‖ₑ ^ 2 := fun x => by
    rw [heatSmooth_iterLaplacian_eq_sum_kernel τ hψ.1 hψ.2.1 k x]
    simp_rw [← ofReal_sq_eq_enorm_sq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => sq_nonneg _), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w : Fin k → Fin d =>
      kconv (heatKernelDeriv τ (L w)) ψ x)
    rwa [Finset.card_univ] at h
  have hψ2 : MemLp ψ (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have hψT := eLpNorm_test_le hd hψ hψn
  have hw : ∀ w : Fin k → Fin d, ∫⁻ x, ‖kconv (heatKernelDeriv τ (L w)) ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c w * T) ^ 2) := fun w => by
    obtain ⟨hmem, hY⟩ := memLp_kconv_of_memLp (K := heatKernelDeriv τ (L w)) (q := 2)
      (by norm_num) (integrable_heatKernelDeriv hτ0 _) (continuous_heatKernelDeriv _ _).measurable
      hψ2
    rw [ENNReal.ofReal_ofNat] at hmem hY
    calc ∫⁻ x, ‖kconv (heatKernelDeriv τ (L w)) ψ x‖ₑ ^ 2
        = eLpNorm (kconv (heatKernelDeriv τ (L w)) ψ) 2 volume ^ 2 := by
          rw [← lintegral_ofReal_sq_eq_eLpNorm_sq hmem.aestronglyMeasurable]
          simp_rw [ofReal_sq_eq_enorm_sq]
      _ ≤ (ENNReal.ofReal (c w) * ENNReal.ofReal T) ^ 2 := by
          gcongr
          exact hY.trans (mul_le_mul' (lintegral_enorm_heatKernelDeriv_le hτ (L w)) hψT)
      _ = ENNReal.ofReal ((c w * T) ^ 2) := by
          rw [← ENNReal.ofReal_mul (hc0 w), ENNReal.ofReal_pow (mul_nonneg (hc0 w) hT0)]
  calc ∫⁻ x, ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2
      ≤ ∫⁻ x, (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
          ‖kconv (heatKernelDeriv τ (L w)) ψ x‖ₑ ^ 2 :=
        lintegral_mono hx
    _ = (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
          ∫⁻ x, ‖kconv (heatKernelDeriv τ (L w)) ψ x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
          lintegral_finsetSum' _ fun w _ => ((continuous_kconv_of_hasCompactSupport
            (continuous_heatKernelDeriv _ _) hψ.1.continuous
            hψ.2.1).measurable.enorm.pow_const 2).aemeasurable]
    _ ≤ (Fintype.card (Fin k → Fin d) : ℝ≥0∞) * ∑ w : Fin k → Fin d,
          ENNReal.ofReal ((c w * T) ^ 2) := by
        gcongr with w
        exact hw w
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => sq_nonneg _), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **(D.3) for the test function** (AKM.txt 29903-29913, `q = 2`: Lemma D.3 with `α = m` and the
order `2K`): `∫_0^∞ s^e ‖Φ(s/2) ∗ Δ^K ψ‖²_{L²} ds ≤ C`, `e = 2K - m - 1`, over the tests in the
unit ball of `H^m(B_1)`. -/
theorem lintegral_remainder_near_le (hd : 1 ≤ d) (m K e : ℕ) (he : e + m + 1 = 2 * K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 →
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ e) *
        ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  obtain ⟨C3, hC3, hD3⟩ := lemmaD3 (d := d) m (2 * K) (by omega)
  set N : ℕ := Fintype.card (Fin K → Fin d) with hN
  set Nm : ℕ := Fintype.card (Fin m → Fin d) with hNm
  set T := unitBallTestConstant d m with hT
  have he1 : 2 * K - m = e + 1 := by omega
  refine ⟨(N : ℝ) * N * (2 ^ e * 2) * (C3 ^ 2 * (Nm * T ^ 2)), by positivity,
    fun ψ hψ hψn => ?_⟩
  set g : List (Fin d) → Vec d → ℝ := fun l => l.foldr coordinateDerivative ψ with hg
  have hS : IsSobolevFamily m ψ g := isSobolevFamily_of_smooth m hψ.1 hψ.2.1
  set H : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ENNReal.ofReal (heatGradSq (2 * K) t ψ x) with hH
  -- `|Φ(t) ∗ Δ^K ψ|² ≤ N² |∇^{2K} Φ(t) ∗ ψ|²`
  have hpt : ∀ t : ℝ, ∫⁻ x, ‖heatSmooth t (iterLaplacian K ψ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((N : ℝ) * N) * H t := fun t => by
    rw [hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [heatSmooth_iterLaplacian_eq_sum_kernel t hψ.1 hψ.2.1 K x, ← ofReal_sq_eq_enorm_sq,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w : Fin K → Fin d =>
      kconv (heatKernelDeriv t (doubledList w).reverse) ψ x)
    rw [Finset.card_univ] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∑ w : Fin K → Fin d, kconv (heatKernelDeriv t (doubledList w).reverse) ψ x ^ 2
        ≤ ∑ _w : Fin K → Fin d, heatGradSq (2 * K) t ψ x := Finset.sum_le_sum fun w _ => by
          have h1 := sq_kconv_heatKernelDeriv_le_heatGradSq t ψ (doubledList w).reverse x
          rwa [List.length_reverse, length_doubledList] at h1
      _ = N * heatGradSq (2 * K) t ψ x := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Lemma D.3, squared
  have hsq : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (2 * K - m) / t) * H t ≤
      ENNReal.ofReal C3 ^ 2 *
        ∫⁻ x, ENNReal.ofReal (∑ v : Fin m → Fin d, g (List.ofFn v) x ^ 2) := by
    have h2 := ENNReal.rpow_le_rpow (hD3 ψ g hS) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_one, ENNReal.rpow_two] at h2
    exact h2
  -- the derivatives of order `m` of `ψ`
  have hg2 : ∫⁻ x, ENNReal.ofReal (∑ v : Fin m → Fin d, g (List.ofFn v) x ^ 2) ≤
      ENNReal.ofReal (Nm * T ^ 2) := by
    have hgv : ∀ v : Fin m → Fin d, g (List.ofFn v) = multiIndexDerivative (countIndex v) ψ :=
      fun v => foldr_coordinateDerivative_eq_multiIndexDerivative hψ.1 (countIndex v)
        (fun i => rfl)
    have hgm : ∀ v : Fin m → Fin d, Measurable fun x => ENNReal.ofReal (g (List.ofFn v) x ^ 2) :=
      fun v => by
        rw [hgv v]
        exact ((multiIndexDerivative_smooth hψ.1 hψ.2.1
          (countIndex v)).1.continuous.measurable.pow_const 2).ennreal_ofReal
    calc ∫⁻ x, ENNReal.ofReal (∑ v : Fin m → Fin d, g (List.ofFn v) x ^ 2)
        = ∑ v : Fin m → Fin d, ∫⁻ x, ENNReal.ofReal (g (List.ofFn v) x ^ 2) := by
          simp_rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => sq_nonneg _)]
          exact lintegral_finsetSum' _ fun v _ => (hgm v).aemeasurable
      _ ≤ ∑ _v : Fin m → Fin d, ENNReal.ofReal (T ^ 2) := Finset.sum_le_sum fun v _ => by
          rw [hgv v]
          exact lintegral_sq_multiIndexDerivative_le hd hψ hψn (countIndex v)
            (sum_countIndex v).le
      _ = ENNReal.ofReal (Nm * T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hweight : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ e) * H t =
      ENNReal.ofReal (t ^ (2 * K - m) / t) * H t := fun t ht => by
    have ht0 : (t : ℝ) ≠ 0 := (ne_of_gt ht)
    rw [he1, pow_succ, mul_div_cancel_right₀ _ ht0]
  have hHm : Measurable H := by
    rw [hH]
    have h := measurable_heatGradSq_uncurry (2 * K) hψ.1 hψ.2.1
    exact h.ennreal_ofReal.lintegral_prod_right'
  calc ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ e) *
        ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2
      ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal ((N : ℝ) * N) * (2 ^ e * (ENNReal.ofReal ((s / 2) ^ e) *
          H (s / 2))) := by
        refine lintegral_mono fun s => ?_
        refine (mul_le_mul' le_rfl (hpt (s / 2))).trans_eq ?_
        rw [show s ^ e = 2 ^ e * (s / 2) ^ e by rw [← mul_pow]; congr 1; ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]
        ring
    _ = ENNReal.ofReal ((N : ℝ) * N) *
          (2 ^ e * (2 * ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ e) * H t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
          lintegral_Ioi_comp_half (fun t => ENNReal.ofReal (t ^ e) * H t)]
    _ = ENNReal.ofReal ((N : ℝ) * N) * (2 ^ e * (2 * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (t ^ (2 * K - m) / t) * H t)) := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hweight]
    _ ≤ ENNReal.ofReal ((N : ℝ) * N) * (2 ^ e * (2 * (ENNReal.ofReal C3 ^ 2 *
          ENNReal.ofReal (Nm * T ^ 2)))) := by
        gcongr
        exact hsq.trans (mul_le_mul' le_rfl hg2)
    _ = _ := by
        rw [← ENNReal.ofReal_pow hC3, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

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

/-- **The test side of the remainder** (AKM.txt 29903-29913 and 30098-30110):
`∫₀¹ s^e ‖Φ(s/2) ∗ Δ^K ψ‖²_{L²(exp|x|)} ds ≤ C`, `e = 2K - m - 1`, over the tests in the unit ball
of `H^m(B_1)`: (D.3) near `B_2`, the Gaussian decay of the kernel away from `B_2`. -/
theorem lintegral_remainder_test_le (hd : 1 ≤ d) (m K e : ℕ) (he : e + m + 1 = 2 * K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 →
      ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ e) *
        (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
          ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨Cn, hCn, hnear⟩ := lintegral_remainder_near_le hd m K e he
  obtain ⟨D, hD, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far hd m K
  set E := ∫ x : Vec d, Real.exp (-(euclideanSq x) / 32) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x => (Real.exp_pos _).le
  refine ⟨Real.exp 2 * Cn + D ^ 2 * Real.exp 8 * E, by positivity, fun ψ hψ hψn => ?_⟩
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ e) *
        (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
          ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (s ^ e) *
          ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2) +
          ENNReal.ofReal (D ^ 2 * Real.exp 8 * E)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        have hs1 : ENNReal.ofReal (s ^ e) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (pow_le_one₀ hs.1.le hs.2)
        calc ∫⁻ x, ENNReal.ofReal (s ^ e) * (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
              ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2)
            ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (s ^ e) *
                ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2) +
                ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))) := by
              refine lintegral_mono fun x => ?_
              have h := ofReal_exp_mul_enorm_sq_le
                (hfar ψ hψ hψn (s / 2) (by linarith [hs.1]) (by linarith [hs.2]) x)
              calc ENNReal.ofReal (s ^ e) * (ENNReal.ofReal (Real.exp (euclideanNorm x)) *
                    ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2)
                  ≤ ENNReal.ofReal (s ^ e) * (ENNReal.ofReal (Real.exp 2) *
                      ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2 +
                      ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))) := by
                    gcongr
                _ ≤ _ := by
                    rw [mul_add]
                    gcongr ?_ + ?_
                    · exact le_of_eq (mul_left_comm _ _ _)
                    · calc ENNReal.ofReal (s ^ e) *
                            ENNReal.ofReal (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32))
                          ≤ 1 * ENNReal.ofReal
                            (D ^ 2 * Real.exp 8 * Real.exp (-(euclideanSq x) / 32)) := by gcongr
                        _ = _ := one_mul _
          _ = ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (s ^ e) *
                ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2) +
                ENNReal.ofReal (D ^ 2 * Real.exp 8 * E) := by
              rw [lintegral_add_right _ (measurable_far_weight D),
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_far_weight]
    _ = ENNReal.ofReal (Real.exp 2) * (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
          ∫⁻ x, ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ 2) +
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
`1/4 ≤ τ ≤ 1` over the tests in the unit ball of `H^m(B_1)`. -/
theorem lintegral_boundary_test_le (hd : 1 ≤ d) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm m (originBall d 1) ψ ≤ 1 → ∀ τ : ℝ, 1 / 4 ≤ τ → τ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) *
        ‖heatSmooth τ (iterLaplacian k ψ) x‖ₑ ^ 2 ≤ ENNReal.ofReal C := by
  obtain ⟨Cy, hCy, hnear⟩ := lintegral_boundary_near_le hd m k
  obtain ⟨D, hD, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far hd m k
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

/-- **The Cauchy–Schwarz inequality in `(t, x)`** with the weights `ρ₁ exp(-|x|)` and
`ρ₂ exp(|x|)`: `∫∫ ρ₁^{1/2} ρ₂^{1/2} |G| |H| ≤ (∫∫ ρ₁ exp(-|x|) G²)^{1/2} (∫∫ ρ₂ exp(|x|) H²)^{1/2}`
(the Hölder inequality of (D.23)). -/
theorem lintegral_mul_le_weighted {μ : Measure ℝ} [SFinite μ] {ρ₁ ρ₂ : ℝ → ℝ≥0∞}
    (hρ₁ : Measurable ρ₁) (hρ₂ : Measurable ρ₂)
    {G H : ℝ → Vec d → ℝ} (hG : Measurable (Function.uncurry G))
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ t, (∫⁻ x, ρ₁ t ^ (1 / 2 : ℝ) * ρ₂ t ^ (1 / 2 : ℝ) * (‖G t x‖ₑ * ‖H t x‖ₑ)) ∂μ ≤
      (∫⁻ t, (∫⁻ x, ρ₁ t * (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G t x‖ₑ ^ 2)) ∂μ) ^
          (1 / 2 : ℝ) *
        (∫⁻ t, (∫⁻ x, ρ₂ t * (ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖H t x‖ₑ ^ 2)) ∂μ) ^
          (1 / 2 : ℝ) := by
  have hw : Measurable fun x : Vec d => ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) :=
    (Real.continuous_exp.comp
      (continuous_euclideanNorm.neg.div_const 2)).measurable.ennreal_ofReal
  have hw' : Measurable fun x : Vec d => ENNReal.ofReal (Real.exp (euclideanNorm x / 2)) :=
    (Real.continuous_exp.comp
      (continuous_euclideanNorm.div_const 2)).measurable.ennreal_ofReal
  set f : ℝ × Vec d → ℝ≥0∞ := fun p => ρ₁ p.1 ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (Real.exp (-euclideanNorm p.2 / 2)) * ‖G p.1 p.2‖ₑ) with hfdef
  set g : ℝ × Vec d → ℝ≥0∞ := fun p => ρ₂ p.1 ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (Real.exp (euclideanNorm p.2 / 2)) * ‖H p.1 p.2‖ₑ) with hgdef
  have hf : Measurable f :=
    ((hρ₁.comp measurable_fst).pow_const _).mul ((hw.comp measurable_snd).mul hG.enorm)
  have hg : Measurable g :=
    ((hρ₂.comp measurable_fst).pow_const _).mul ((hw'.comp measurable_snd).mul hH.enorm)
  have he2 : ∀ r : ℝ, ENNReal.ofReal (Real.exp (r / 2)) ^ 2 = ENNReal.ofReal (Real.exp r) :=
    fun r => by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves]
  have hfg : ∀ t x, (f * g) (t, x) =
      ρ₁ t ^ (1 / 2 : ℝ) * ρ₂ t ^ (1 / 2 : ℝ) * (‖G t x‖ₑ * ‖H t x‖ₑ) := fun t x => by
    simp only [Pi.mul_apply, hfdef, hgdef]
    have h1 : ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) *
        ENNReal.ofReal (Real.exp (euclideanNorm x / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -euclideanNorm x / 2 + euclideanNorm x / 2 = 0 by ring, Real.exp_zero,
        ENNReal.ofReal_one]
    calc ρ₁ t ^ (1 / 2 : ℝ) * (ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) * ‖G t x‖ₑ) *
          (ρ₂ t ^ (1 / 2 : ℝ) * (ENNReal.ofReal (Real.exp (euclideanNorm x / 2)) * ‖H t x‖ₑ))
        = ρ₁ t ^ (1 / 2 : ℝ) * ρ₂ t ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (Real.exp (-euclideanNorm x / 2)) *
              ENNReal.ofReal (Real.exp (euclideanNorm x / 2))) * (‖G t x‖ₑ * ‖H t x‖ₑ) := by ring
      _ = _ := by rw [h1, mul_one]
  have hf2 : ∀ t x, f (t, x) ^ (2 : ℝ) =
      ρ₁ t * (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G t x‖ₑ ^ 2) := fun t x => by
    simp only [hfdef]
    rw [ENNReal.rpow_two, mul_pow, mul_pow, rpow_half_sq, he2]
  have hg2 : ∀ t x, g (t, x) ^ (2 : ℝ) =
      ρ₂ t * (ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖H t x‖ₑ ^ 2) := fun t x => by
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

/-- **A time `τ ∈ (1/4, 1/2)` at which `‖Φ(τ) ∗ F‖` is bounded by the square function** (AKM.txt
29872-29880): `‖Φ(τ) ∗ F‖²_{L²(exp(-|x|))} ≤ 4 ∫_{1/4}^{1/2} ‖Φ(t) ∗ F‖² dt ≤ 4^{n+1}` times the
square function. -/
theorem exists_mem_Ioo_le_heatSquareFunction {F : Vec d → ℝ} (hFm : Measurable F) (n : ℕ) :
    ∃ τ ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖heatSmooth τ F x‖ₑ ^ 2 ≤ ENNReal.ofReal (4 ^ (n + 1)) * heatSquareFunction n F := by
  set J := Ioo (1 / 4 : ℝ) (1 / 2) with hJ
  set A : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
    ‖heatSmooth t F x‖ₑ ^ 2 with hA
  have hw : Measurable fun x : Vec d => ENNReal.ofReal (Real.exp (-euclideanNorm x)) :=
    (Real.continuous_exp.comp continuous_euclideanNorm.neg).measurable.ennreal_ofReal
  have hG := measurable_heatSmooth_comp hFm (tf := fun t : ℝ => t) measurable_id
  have hAm : Measurable A :=
    ((hw.comp measurable_snd).mul (hG.enorm.pow_const 2)).lintegral_prod_right'
  have hvol : (volume.restrict J) univ = ENNReal.ofReal (1 / 4) := by
    rw [Measure.restrict_apply_univ, hJ, Real.volume_Ioo]
    norm_num
  have hμ : volume.restrict J ≠ 0 := fun h => by
    have h1 := Measure.measure_univ_eq_zero.mpr h
    rw [hvol] at h1
    norm_num at h1
  have hN : (volume.restrict J) Jᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  obtain ⟨τ, hτJ, hτ⟩ := exists_notMem_null_le_laverage hμ hAm.aemeasurable hN
  have hτJ' : τ ∈ J := by simpa using hτJ
  refine ⟨τ, hτJ', hτ.trans ?_⟩
  rw [laverage_eq, hvol, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, heatSquareFunction_eq_swap hFm, pow_succ',
    ENNReal.ofReal_mul (by norm_num), mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ t in J, A t
      ≤ ∫⁻ t in J, ENNReal.ofReal (4 ^ n) * ∫⁻ x, ENNReal.ofReal (t ^ n) *
          (ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
          (one_le_pow₀ (by linarith [ht.1])))
    _ ≤ _ := lintegral_mono_set (show J ⊆ Ioc (0 : ℝ) 1 from
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **The heat kernel contracts the norms** (AKM.txt 29882-29890), from `τ` to `1/2`:
`‖Φ(1/2) ∗ F‖²_{L²(exp(-|x|))} = ‖Φ(1/2 - τ) ∗ (Φ(τ) ∗ F)‖² ≤ 2^{d/2} e² ‖Φ(τ) ∗ F‖²`.
FILL: the contraction in the weighted norm of Remark D.6 is Jensen's inequality with
`Φ(s) ∗ exp(-|·|) ≤ 2^{d/2} e² exp(-|·|)` (`lintegral_expWeight_heatSmooth_sq_le`). -/
theorem lintegral_heatSmooth_half_le {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) {τ : ℝ}
    (hτ : τ ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth (1 / 2) F x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth τ F x‖ₑ ^ 2 := by
  have hτ0 : 0 < τ := by linarith [hτ.1]
  have hs0 : 0 < 1 / 2 - τ := by linarith [hτ.2]
  have hsplit : ∀ x, heatSmooth (1 / 2) F x = heatSmooth (1 / 2 - τ) (heatSmooth τ F) x :=
    fun x => by
      have h := heatSmooth_add_of_integrable hs0 hτ0 hFm.aestronglyMeasurable x
        (by rw [show 1 / 2 - τ + τ = 1 / 2 by ring]
            exact integrable_euclideanHeatKernel_mul_of_weighted hFm.aestronglyMeasurable hF
              (by norm_num) x)
      rwa [show 1 / 2 - τ + τ = 1 / 2 by ring] at h
  have h := lintegral_expWeight_heatSmooth_sq_le hs0 (by linarith [hτ.1])
    (stronglyMeasurable_heatSmooth hFm τ).aestronglyMeasurable
  simp only [expWeight, ofReal_sq_eq_enorm_sq] at h
  simp_rw [hsplit]
  exact h

/-- **The boundary terms** (AKM.txt 29866-29899, (D.24)): `ρ^{(j)}(1) = ∫ (Φ(1/2) ∗ F) (Φ(1/2) ∗ χ)`
(`integral_mul_heatSmooth_add_eq`), Hölder's inequality at `t = 1`, and
`‖Φ(1/2) ∗ F‖ ≤ ‖Φ(τ) ∗ F‖ ≤ C (square function)^{1/2}`: with
`‖Φ(1/2) ∗ χ‖²_{L²(exp|x|)} ≤ C`,
`|∫ F Φ(1) ∗ χ| ≤ (2^{d/2} e² 4^{n+1} C)^{1/2} (square function)^{1/2}`. -/
theorem enorm_integral_mul_heatSmooth_one_le_weighted {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) (n : ℕ) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∫⁻ x, ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖heatSmooth (1 / 2) χ x‖ₑ ^ 2 ≤
      ENNReal.ofReal C) :
    ‖∫ x, F x * heatSmooth 1 χ x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (2 ^ ((d : ℝ) / 2) * Real.exp 2 * 4 ^ (n + 1) * C)) *
        heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  have hsplit : ∫ x, F x * heatSmooth 1 χ x =
      ∫ x, heatSmooth (1 / 2) F x * heatSmooth (1 / 2) χ x := by
    have h := integral_mul_heatSmooth_add_eq hFm hF (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) hχ hcχ
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  obtain ⟨τ, hτ, hτA⟩ := exists_mem_Ioo_le_heatSquareFunction hFm n
  have hfield := (lintegral_heatSmooth_half_le hFm hF hτ).trans (mul_le_mul' le_rfl hτA)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hfield
  have hρ : Measurable fun _ : ℝ => (1 : ℝ≥0∞) := measurable_const
  have hG := measurable_heatSmooth_comp hFm (tf := fun t : ℝ => t) measurable_id
  have hH := measurable_heatSmooth_comp hχ.measurable (tf := fun t : ℝ => t) measurable_id
  have hcs := lintegral_mul_le_weighted (μ := Measure.dirac (1 / 2 : ℝ)) hρ hρ hG hH
  simp only [ENNReal.one_rpow, one_mul, lintegral_dirac] at hcs
  calc ‖∫ x, F x * heatSmooth 1 χ x‖ₑ
      ≤ ∫⁻ x, ‖heatSmooth (1 / 2) F x‖ₑ * ‖heatSmooth (1 / 2) χ x‖ₑ := by
        rw [hsplit]
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
    _ ≤ (ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2 * 4 ^ (n + 1)) *
          heatSquareFunction n F) ^ (1 / 2 : ℝ) * ENNReal.ofReal C ^ (1 / 2 : ℝ) := by
        refine hcs.trans ?_
        gcongr
    _ = _ := by rw [rpow_half_mul_ofReal (by positivity) hC0]

/-- `s^p = (s^n)^{1/2} (s^e)^{1/2}` for `n + e = 2p`: the weights of (D.23). -/
theorem ofReal_pow_eq_rpow_half_mul {s : ℝ} (hs : 0 ≤ s) {n e p : ℕ} (hp : n + e = 2 * p) :
    ENNReal.ofReal (s ^ p) =
      ENNReal.ofReal (s ^ n) ^ (1 / 2 : ℝ) * ENNReal.ofReal (s ^ e) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity),
    ← pow_add, hp, pow_mul', Real.sqrt_sq (by positivity)]

/-- **The remainder** (AKM.txt 29820-29864, (D.23)): `ρ^{(k)}(s) = ∫ (Φ(s/2) ∗ F) (Φ(s/2) ∗ χ)` and
Hölder's inequality in `(s, x)` with the weights `s^n` and `s^e`, `n + e = 2p`:
`∫₀¹ s^p |∫ F Φ(s) ∗ χ| ds ≤ (2^{n+1} C)^{1/2} (square function)^{1/2}` when
`∫₀¹ s^e ‖Φ(s/2) ∗ χ‖²_{L²(exp|x|)} ds ≤ C`. -/
theorem lintegral_remainder_le {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) {n e p : ℕ}
    (hp : n + e = 2 * p) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ e) *
      (ENNReal.ofReal (Real.exp (euclideanNorm x)) * ‖heatSmooth (s / 2) χ x‖ₑ ^ 2) ≤
        ENNReal.ofReal C) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ p) * ‖∫ x, F x * heatSmooth s χ x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (2 ^ n * 2 * C)) * heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  have hρ₁ : Measurable fun s : ℝ => ENNReal.ofReal (s ^ n) :=
    (measurable_id.pow_const n).ennreal_ofReal
  have hρ₂ : Measurable fun s : ℝ => ENNReal.ofReal (s ^ e) :=
    (measurable_id.pow_const e).ennreal_ofReal
  have hG := measurable_heatSmooth_comp hFm (tf := fun s : ℝ => s / 2) (measurable_id.div_const 2)
  have hH := measurable_heatSmooth_comp hχ.measurable (tf := fun s : ℝ => s / 2)
    (measurable_id.div_const 2)
  have hcs := lintegral_mul_le_weighted (μ := volume.restrict (Ioc (0 : ℝ) 1)) hρ₁ hρ₂ hG hH
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ p) * ‖∫ x, F x * heatSmooth s χ x‖ₑ
      = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (s ^ e) ^ (1 / 2 : ℝ) *
          ‖∫ x, heatSmooth (s / 2) F x * heatSmooth (s / 2) χ x‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← integral_mul_heatSmooth_add_eq hFm hF (half_pos hs.1) (half_pos hs.1) hχ hcχ,
          add_halves, ofReal_pow_eq_rpow_half_mul hs.1.le hp]
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (s ^ n) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (s ^ e) ^ (1 / 2 : ℝ) *
          (‖heatSmooth (s / 2) F x‖ₑ * ‖heatSmooth (s / 2) χ x‖ₑ) := by
        gcongr with s
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))]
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

/-- **The pathwise bound of the pairing** (the proof of (D.1), Step 2, localized as in Remark D.6):
for a test `ψ` in the unit ball of `H^{n+1}(B_1)`,
`|∫ F ψ| ≤ C (∫ exp(-|x|) ∫₀¹ t^n (Φ(t) ∗ F)(x)² dt dx)^{1/2}`. The Taylor formula (D.21) is of the
printed order `k` with `k - 1 ≤ α/2 < k`, `α = n + 1` (AKM.txt 29806 prints the fraction `α/2` as
`2α`, as it prints `t/2` as `2t` in (D.22)), so `k = ⌊(n + 1)/2⌋ + 1`. -/
theorem ofReal_abs_integral_mul_le_heatSquareFunction (hd : 1 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → ℝ, Measurable F →
      Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2) →
      ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      integerSobolevTestNorm (n + 1) (originBall d 1) ψ ≤ 1 →
      ENNReal.ofReal |∫ x, F x * ψ x| ≤
        ENNReal.ofReal C * heatSquareFunction n F ^ (1 / 2 : ℝ) := by
  set p := (n + 1) / 2 with hpdef
  set e := 2 * p - n with hedef
  have hp : n + e = 2 * p := by omega
  have he : e + (n + 1) + 1 = 2 * (p + 1) := by omega
  obtain ⟨CR, hCR, hR⟩ := lintegral_remainder_test_le hd (n + 1) (p + 1) e he
  have hB := fun k : ℕ => lintegral_boundary_test_le hd (n + 1) k
  choose CB hCB0 hCB using hB
  set K := 2 ^ ((d : ℝ) / 2) * Real.exp 2 * 4 ^ (n + 1) with hK
  refine ⟨(∑ k ∈ Finset.range (p + 1), Real.sqrt (K * CB k)) +
    Real.sqrt (2 ^ n * 2 * CR), by positivity, fun F hFm hF ψ hψ hψn => ?_⟩
  have hsupp : ∀ z ∈ tsupport ψ, ‖z‖ ≤ 1 := fun z hz =>
    (norm_lt_one_of_mem_originBall (hψ.2.2 hz)).le
  have hsm := iterLaplacian_smooth hψ.1 hψ.2.1
  rw [integral_mul_heatTaylor hFm.aestronglyMeasurable
    (integrable_mul_exp_norm_sq_of_weighted hd hFm.aestronglyMeasurable hF) hψ.1 hψ.2.1 hsupp p,
    ← Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · refine (enorm_sum_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [enorm_mul]
    have hcoef : ‖(-1 : ℝ) ^ k / (k ! : ℝ)‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < k !), ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)) (by positivity)
    calc ‖(-1 : ℝ) ^ k / (k ! : ℝ)‖ₑ * ‖∫ x, F x * heatSmooth 1 (iterLaplacian k ψ) x‖ₑ
        ≤ 1 * (ENNReal.ofReal (Real.sqrt (K * CB k)) *
            heatSquareFunction n F ^ (1 / 2 : ℝ)) :=
          mul_le_mul' hcoef (enorm_integral_mul_heatSmooth_one_le_weighted hFm hF n
            (hsm k).1.continuous (hsm k).2 (hCB0 k)
            (hCB k ψ hψ hψn (1 / 2) (by norm_num) (by norm_num)))
      _ = _ := one_mul _
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ p / (p ! : ℝ) *
          ∫ x, F x * heatSmooth s (iterLaplacian (p + 1) ψ) x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ p) *
            ‖∫ x, F x * heatSmooth s (iterLaplacian (p + 1) ψ) x‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [enorm_mul]
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1,
            abs_of_pos (by positivity : (0 : ℝ) < p !)]
          exact div_le_self (by have := hs.1; positivity)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero p))
      _ ≤ _ := lintegral_remainder_le hFm hF hp (hsm (p + 1)).1.continuous (hsm (p + 1)).2 hCR
          (hR ψ hψ hψn)

/-- **Remark D.6, (D.26)/(D.28) for `p = 2` and the integer order `m = n + 1`**: for a field `F`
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

/-- **The vector version**: the sum over the components of the `H^{-(n+1)}(B_1)` norms is bounded by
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

