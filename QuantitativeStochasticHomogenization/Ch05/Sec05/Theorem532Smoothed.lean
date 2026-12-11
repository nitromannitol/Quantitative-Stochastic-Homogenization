import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Cutoff
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Joint
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus

/-!
# Theorem 5.32, step 2: the form of `∇(φ_e ∗ Φ_{r^η})` and the reduction (5.137) ⇐ (5.138)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32 (AKM 15041-15055).

**The form of `∇(φ_e ∗ Φ_ρ)`** (`correctorHeatGradient`): the gradient of `x ↦ ∫ Φ_{x,ρ} φ_e`, the
object inside the pairing of Lemma 5.36 (`lemma536Pairing_eq_correctorHeatGradient`, by `rfl`), so
that (5.141)-(5.143) use Lemma 5.36 as it is. Almost surely it is `∫ Φ_{x,ρ} ∇φ_e`
(`correctorHeatGradient_eq_integral`, from `HeatCalculusData.gradient_heatAverage`).
The left side of (5.138) is `smoothedCorrectorFluctuation`.

**The printed identity** (AKM 15051), almost surely, for `F` continuous with compact support:

`r^{d/2}∫ F(x)·∇(φ_e ∗ Φ_{r^η})(rx) dx = r^{d/2}∫ (F ∗ Φ_{r^{η-1}})(x)·(∇φ_e)(rx) dx`

(`ae_smoothedCorrectorFluctuation_eq`), hence the printed form with `- φ_e` on the left and `- F`
on the right (`ae_smoothedCorrectorFluctuation_sub_eq`). Proof: the scaling
`Φ_{rx,ρ}(rw) = r^{-d} Φ_{x,ρ/r}(w)`, Fubini, and the evenness `Φ_{x,τ}(w) = Φ_{w,τ}(x)`; the
integrability for Fubini (fill) is the Gaussian comparison
`Φ_{x,τ} ≤ 2^{d/2} e^{|x|²/(4τ²)} Φ_{0,√2τ}` (`heatKernel_le_shift`) with the heat calculus of
`∇φ_e`.

With `tendsto_measure_correctorFluctuation_heatSmooth_sub` (`Theorem532Cutoff`) this gives the
reduction: the difference of the two sides of (5.137) and (5.138) tends to `0` in probability
(`tendsto_measure_smoothedCorrectorFluctuation_sub`).
-/

open MeasureTheory Filter Function
open scoped Topology ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ### The form of `∇(φ_e ∗ Φ_ρ)` -/

/-- **`∇(φ_e ∗ Φ_ρ)(x)`** in the proof of Theorem 5.32: the gradient of `x' ↦ ∫ Φ_{x',ρ} φ_e`, as
in the pairing of Lemma 5.36 (`lemma536Pairing`). -/
def correctorHeatGradient {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (ρ : ℝ) (a : CoefficientField d Λ) (x : Vec d) : Vec d :=
  gradient (fun x' => ∫ y, heatKernel x' ρ y * (S.corrector e).potential a y) x

/-- The pairing of Lemma 5.36 written with `correctorHeatGradient`. -/
theorem lemma536Pairing_eq_correctorHeatGradient {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (ρ : ℝ) (ψ : Vec d → ℝ) (a : CoefficientField d Λ) :
    lemma536Pairing S e ρ ψ a = ∫ x, dot (gradient ψ x)
      ((S.homogenized + coarsenedCoefficient a S.homogenized x ρ).mulVec
        (e + correctorHeatGradient S e ρ a x)) := rfl

/-- The left side of (5.138): `r^{d/2} ∫ F(x)·∇(φ_e ∗ Φ_{r^η})(rx) dx`. -/
def smoothedCorrectorFluctuation {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (η r : ℝ) (F : Vec d → Vec d) (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ∫ x, dot (F x) (correctorHeatGradient S e (r ^ η) a (r • x))

/-- Under the heat calculus, `∇(φ_e ∗ Φ_ρ)(x) = ∫ Φ_{x,ρ} ∇φ_e`. -/
theorem correctorHeatGradient_eq_integral {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {ρ : ℝ} (hρ : 0 < ρ) (a : CoefficientField d Λ)
    (H : HeatCalculusData ((S.corrector e).potential a) ((S.corrector e).grad a)) (x : Vec d) :
    correctorHeatGradient S e ρ a x = ∫ z, heatKernel x ρ z • (S.corrector e).grad a z := by
  have hsm : (fun x' => ∫ y, heatKernel x' ρ y * (S.corrector e).potential a y) =
      heatSmooth (ρ ^ 2) ((S.corrector e).potential a) :=
    funext fun x' => integral_heatKernel_mul_eq_heatSmooth x' ρ _
  rw [correctorHeatGradient, hsm, H.gradient_heatAverage hρ x]

/-- The scaling `∫ Φ_{rx,ρ}(z) g(z) dz = ∫ Φ_{x,ρ/r}(w) g(rw) dw`. -/
theorem integral_heatKernel_smul_eq_comp_smul (g : Vec d → Vec d) {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (x : Vec d) :
    ∫ z, heatKernel (r • x) ρ z • g z = ∫ w, heatKernel x (ρ / r) w • g (r • w) := by
  have hk : ∀ w : Vec d, heatKernel (r • x) ρ (r • w) = (r ^ d)⁻¹ * heatKernel x (ρ / r) w := by
    intro w
    have h := heatKernel_smul x w hr (div_pos hρ hr)
    rw [mul_div_cancel₀ ρ hr.ne'] at h
    rw [h, Real.rpow_neg hr.le, Real.rpow_natCast]
  have h := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun z => heatKernel (r • x) ρ z • g z) r
  simp only [hk, mul_smul, integral_smul, Module.finrank_fin_fun] at h
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr d))] at h
  exact (smul_right_injective _ (inv_ne_zero (pow_ne_zero d hr.ne')) h).symm

/-! ### The Gaussian comparison and Fubini -/

/-- `w ↦ Φ_{0,σ}(w) |g_j(rw)|` is integrable when `z ↦ Φ(s)(0 - z)|g_j(z)|` is, for every
`s > 0`. -/
theorem integrable_heatKernel_mul_abs_comp_smul {g : Vec d → Vec d}
    (hg : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x - y) * |g y j|))
    {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) (j : Fin d) :
    Integrable (fun w => heatKernel 0 σ w * |g (r • w) j|) := by
  have h0 := hg ((r * σ) ^ 2) (by positivity) 0 j
  have h1 : Integrable (fun z => heatKernel 0 (r * σ) z * |g z j|) := by
    refine h0.congr (Eventually.of_forall fun z => ?_)
    simp only [heatKernel, zero_sub, sub_zero, euclideanHeatKernel_neg]
  refine ((h1.comp_smul hr.ne').const_mul (r ^ d)).congr (Eventually.of_forall fun w => ?_)
  have hk := heatKernel_smul (0 : Vec d) w hr hσ
  rw [smul_zero] at hk
  simp only
  rw [hk, Real.rpow_neg hr.le, Real.rpow_natCast, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]

/-- (fill) **The printed identity, deterministic form**: for `F` continuous with compact support
and `g` measurable with the heat-calculus integrability,
`∫ F(x)·(∫ Φ_{x,τ}(w) g(rw) dw) dx = ∫ (F ∗ Φ(τ²))(w)·g(rw) dw`, by Fubini and the evenness of
`Φ`; the right integrand is integrable. -/
theorem integral_dot_heatAverage_eq {F g : Vec d → Vec d} (hFc : Continuous F)
    (hFs : HasCompactSupport F) (hgm : Measurable g)
    (hg : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x - y) * |g y j|))
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) :
    Integrable (fun w => dot (heatSmoothVec (τ ^ 2) F w) (g (r • w))) ∧
    ∫ x, dot (F x) (∫ w, heatKernel x τ w • g (r • w)) =
      ∫ w, dot (heatSmoothVec (τ ^ 2) F w) (g (r • w)) := by
  obtain ⟨R, hR, hFR⟩ := exists_one_le_radius_of_hasCompactSupport hFs
  set K : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (4 * τ ^ 2)) with hKdef
  have hK : 0 ≤ K := by positivity
  have hkc : Continuous (fun p : Vec d × Vec d => heatKernel p.1 τ p.2) := by
    unfold heatKernel euclideanHeatKernel euclideanSq dot
    fun_prop
  -- the Fubini integrand for the `j`-th component
  set f : Fin d → Vec d → Vec d → ℝ := fun j x w => F x j * (heatKernel x τ w * g (r • w) j)
    with hfdef
  have hFj : ∀ j, Integrable (fun x => |F x j| * K) := fun j =>
    ((((continuous_apply j).comp hFc).integrable_of_hasCompactSupport
      (hFs.comp_left (g := fun v : Vec d => v j) rfl)).abs).mul_const K
  have hf : ∀ j, Integrable (uncurry (f j)) (volume.prod volume) := by
    intro j
    have hmaj := (hFj j).mul_prod (integrable_heatKernel_mul_abs_comp_smul hg hr
      (by positivity : (0 : ℝ) < Real.sqrt 2 * τ) j)
    refine hmaj.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hm : Measurable (uncurry (f j)) := by
        simp only [hfdef]
        exact (((measurable_pi_apply j).comp hFc.measurable).comp measurable_fst).mul
          (hkc.measurable.mul (((measurable_pi_apply j).comp hgm).comp
            ((measurable_const_smul r).comp measurable_snd)))
      exact hm.aestronglyMeasurable
    · simp only [hfdef, uncurry, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (heatKernel_nonneg _ _ _)]
      by_cases h0 : F p.1 j = 0
      · rw [h0, abs_zero, zero_mul, zero_mul, zero_mul]
      have hp : euclideanSq p.1 ≤ R ^ 2 := by
        have := hFR p.1 fun h => h0 (by rw [h]; rfl)
        rw [euclideanSq_eq_euclideanNorm_sq]
        nlinarith [euclideanNorm_nonneg p.1]
      have hcmp := heatKernel_le_shift p.1 0 p.2 hτ
      have hKx : 2 ^ ((d : ℝ) / 2) * Real.exp (euclideanSq (p.1 - 0) / (4 * τ ^ 2)) ≤ K := by
        rw [hKdef, sub_zero]
        gcongr
      calc |F p.1 j| * (heatKernel p.1 τ p.2 * |g (r • p.2) j|)
          ≤ |F p.1 j| * ((K * heatKernel 0 (Real.sqrt 2 * τ) p.2) * |g (r • p.2) j|) := by
            gcongr
            exact hcmp.trans (mul_le_mul_of_nonneg_right hKx (heatKernel_nonneg _ _ _))
        _ = |F p.1 j| * K * (heatKernel 0 (Real.sqrt 2 * τ) p.2 * |g (r • p.2) j|) := by ring
  -- the two iterated integrals of `f j`
  have hleft : ∀ j, ∫ x, ∫ w, f j x w = ∫ x, F x j * (∫ w, heatKernel x τ w • g (r • w)) j := by
    intro j
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hfdef]
    have hint : ∀ i, Integrable (fun w => (heatKernel x τ w • g (r • w)) i) := by
      intro i
      refine ((integrable_heatKernel_mul_abs_comp_smul hg hr
        (by positivity : (0 : ℝ) < Real.sqrt 2 * τ)
        i).const_mul (2 ^ ((d : ℝ) / 2) * Real.exp (euclideanSq (x - 0) / (4 * τ ^ 2)))).mono'
        ((hkc.comp (Continuous.prodMk_right x)).measurable.mul (((measurable_pi_apply i).comp
          hgm).comp (measurable_const_smul r))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (heatKernel_nonneg x τ w)]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heatKernel_le_shift x 0 w hτ) (abs_nonneg _)
    rw [integral_const_mul, eval_integral hint j]
    rfl
  have hright : ∀ j w, ∫ x, f j x w = heatSmoothVec (τ ^ 2) F w j * g (r • w) j := by
    intro j w
    simp only [hfdef]
    have e1 : (fun x => F x j * (heatKernel x τ w * g (r • w) j)) =
        fun x => (heatKernel w τ x * F x j) * g (r • w) j := by
      funext x
      rw [heatKernel_comm x τ w]
      ring
    rw [e1, integral_mul_const, integral_heatKernel_mul_eq_heatSmooth]
    rfl
  have hRint : ∀ j, Integrable (fun w => heatSmoothVec (τ ^ 2) F w j * g (r • w) j) := by
    intro j
    exact ((hf j).integral_prod_right).congr (Eventually.of_forall fun w => hright j w)
  have hLint : ∀ j, Integrable
      (fun x => F x j * (∫ w, heatKernel x τ w • g (r • w)) j) := by
    intro j
    refine ((hf j).integral_prod_left).congr (Eventually.of_forall fun x => ?_)
    have := hleft j
    simp only [hfdef] at this ⊢
    have hint : ∀ i, Integrable (fun w => (heatKernel x τ w • g (r • w)) i) := by
      intro i
      refine ((integrable_heatKernel_mul_abs_comp_smul hg hr
        (by positivity : (0 : ℝ) < Real.sqrt 2 * τ)
        i).const_mul (2 ^ ((d : ℝ) / 2) * Real.exp (euclideanSq (x - 0) / (4 * τ ^ 2)))).mono'
        ((hkc.comp (Continuous.prodMk_right x)).measurable.mul (((measurable_pi_apply i).comp
          hgm).comp (measurable_const_smul r))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (heatKernel_nonneg x τ w)]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heatKernel_le_shift x 0 w hτ) (abs_nonneg _)
    show ∫ w, F x j * (heatKernel x τ w * g (r • w) j) = _
    rw [integral_const_mul, eval_integral hint j]
    rfl
  refine ⟨?_, ?_⟩
  · unfold dot
    exact integrable_finsetSum _ fun j _ => hRint j
  · unfold dot
    rw [integral_finsetSum _ fun j _ => hLint j, integral_finsetSum _ fun j _ => hRint j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hleft j, integral_integral_swap (hf j)]
    exact integral_congr_ae (Eventually.of_forall fun w => hright j w)

/-! ### The printed identity and the reduction -/

/-- **The printed identity** (AKM 15051, without the `- φ_e`, `- F` terms), almost surely: for `F`
continuous with compact support, `r > 0`,
`r^{d/2}∫ F(x)·∇(φ_e ∗ Φ_{r^η})(rx) dx = r^{d/2}∫ (F ∗ Φ_{r^{η-1}})(x)·(∇φ_e)(rx) dx`, and the
right integrand is integrable. -/
theorem ae_smoothedCorrectorFluctuation_eq (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {F : Vec d → Vec d} (hFc : Continuous F)
    (hFs : HasCompactSupport F) (η : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ a ∂P,
      Integrable (fun x => dot (heatSmoothVec ((r ^ (η - 1)) ^ 2) F x)
        ((S.corrector e).grad a (r • x))) ∧
      smoothedCorrectorFluctuation S e η r F a =
        correctorFluctuation S e r (heatSmoothVec ((r ^ (η - 1)) ^ 2) F) a := by
  filter_upwards [(S.corrector e).ae_heatCalculusData hΛ] with a H
  have hρ : 0 < r ^ η := Real.rpow_pos_of_pos hr η
  have hτ : r ^ η / r = r ^ (η - 1) := (Real.rpow_sub_one hr.ne' η).symm
  have hgm : Measurable ((S.corrector e).grad a) :=
    (S.corrector e).measurable_grad.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI, hE⟩ := integral_dot_heatAverage_eq hFc hFs hgm H.integrable_grad hr
    (Real.rpow_pos_of_pos hr (η - 1))
  refine ⟨hI, ?_⟩
  unfold smoothedCorrectorFluctuation correctorFluctuation
  congr 1
  rw [← hE]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [correctorHeatGradient_eq_integral S e hρ a H, integral_heatKernel_smul_eq_comp_smul _ hr hρ,
    hτ]

/-- **The printed identity** (AKM 15051), almost surely:
`r^{d/2}∫ F·∇(φ_e ∗ Φ_{r^η})(r·) - r^{d/2}∫ F·(∇φ_e)(r·) =
r^{d/2}∫ (F ∗ Φ_{r^{η-1}} - F)·(∇φ_e)(r·)`. -/
theorem ae_smoothedCorrectorFluctuation_sub_eq (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {F : Vec d → Vec d} (hFc : Continuous F)
    (hFs : HasCompactSupport F) (η : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ a ∂P, smoothedCorrectorFluctuation S e η r F a - correctorFluctuation S e r F a =
      correctorFluctuation S e r (fun x => heatSmoothVec ((r ^ (η - 1)) ^ 2) F x - F x) a := by
  filter_upwards [ae_smoothedCorrectorFluctuation_eq hΛ S e hFc hFs η hr,
    (S.corrector e).ae_locallyIntegrable_grad] with a ha hloc
  rw [ha.2]
  unfold correctorFluctuation
  rw [← mul_sub, ← integral_sub ha.1 (integrable_dot_comp_smul hFc hFs hloc hr.ne')]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The reduction (5.137) ⇐ (5.138)** (AKM 15041-15055): for `F ∈ C_c^∞(ℝ^d; ℝ^d)` and `η < 1`,
the difference of the left sides of (5.138) and (5.137) tends to `0` in probability; by the printed
identity and `tendsto_measure_correctorFluctuation_heatSmooth_sub`. -/
theorem tendsto_measure_smoothedCorrectorFluctuation_sub (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) {F : Vec d → Vec d} (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F)
    {η : ℝ} (hη : η < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ => P {a | ε < |smoothedCorrectorFluctuation S e η r F a -
      correctorFluctuation S e r F a|}) atTop (𝓝 0) := by
  refine (tendsto_measure_correctorFluctuation_heatSmooth_sub hd hΛ hP S e hF hFs hη hε).congr'
    ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  refine measure_congr ?_
  filter_upwards [ae_smoothedCorrectorFluctuation_sub_eq hΛ.le S e hF.continuous hFs η hr]
    with a ha
  simp only [ha]

end QSH
