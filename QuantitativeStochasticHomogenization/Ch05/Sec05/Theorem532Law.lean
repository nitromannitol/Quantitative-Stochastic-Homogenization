import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Solenoidal
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBoundsFromMeasurability
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Reduction
import QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFF
import QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise
import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreen

/-!
# Theorem 5.32: the reduction of (5.137) to Lemma 5.35, in probability

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, AKM 15041-15124. For `F ∈ C_c^∞(ℝᵈ; ℝᵈ)` of mean zero, `h = u^ā_F` its
Helmholtz potential and `g = F - ā∇h` (5.139), the printed chain is

`r^{d/2} ∫ F·∇φ_e(r·) ≈ r^{d/2} ∫ F·∇(φ_e ∗ Φ_{r^η})(r·)` ((5.137) ⇐ (5.138))
`= r^{d/2} ∫ ā∇h·∇(φ_e ∗ Φ_{r^η})(r·)` (step 6: `∫ g·∇(φ_e ∗ Φ_{r^η}) = 0`)
`≈ -r^{d/2} ∫ ∇h(x)·b_{r^η}(rx) e dx` ((5.143) with (5.142) and Lemma 5.36),

where `≈` means that the difference tends to `0` in probability as `r → ∞`. The last line is the
left side of (5.128) of Lemma 5.35 with `F = ∇h` (its `coarsenedFluctuation`). Here:

* `tendstoInMeasure_of_ae_abs_le_add`: `|X_r| ≤ Y_r + Z_r` with `Y_r = O_{s₁}(θ_r)`,
  `Z_r = O_{s₂}(θ'_r)`, `θ_r, θ'_r → 0` gives `X_r → 0` in probability (Lemma A.1);
* `ae_integrable_weight_mul_correctorHeatGradient`: `(1 + |x|)^{-(d+1)} |∇(φ_e ∗ Φ_ρ)(rx)|` is
  integrable almost surely (Theorem 4.1 in expectation and Tonelli);
* `ae_smoothedCorrectorFluctuation_eq_homogenizedPairing`: almost surely, the left side of (5.138)
  is
  `r^{1-d/2} ∫ ā∇ψ·∇(φ_e ∗ Φ_{r^η})` for `ψ = h(·/r)` (the Helmholtz split and step 6);
* `scaled_coarsenedCoefficientPairing_eq`: the change of variables
  `r^{d/2} ∫ ∇h(x)·b_ρ(rx) e dx = r^{1-d/2} ∫ ∇ψ·b_ρ e`;
* `tendstoInMeasure_correctorFluctuation_add_coarsened`: for `η` with
  `d/2 < η (d/2 + κ)` (`κ` of Lemma 5.36 at `s = 1`), the sum
  `r^{d/2} ∫ F·∇φ_e(r·) + r^{d/2} ∫ ∇h(x)·b_{r^η}(rx) e dx` tends to `0` in probability.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Convergence in probability from two `O_s` bounds -/

section InMeasure

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {l : Filter ι}

/-- `2 exp(-(c/θ)^s) → 0` when `θ → 0⁺`. -/
private theorem tendsto_two_mul_exp_neg_div {θ : ι → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hθ : Tendsto θ l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < θ i) :
    Tendsto (fun i => 2 * Real.exp (-((c / θ i) ^ s))) l (𝓝 0) := by
  have hθ' : Tendsto θ l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hθ, hpos⟩
  have h1 : Tendsto (fun i => c / θ i) l atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp hθ').const_mul_atTop hc).congr fun i => ?_
    exact (div_eq_mul_inv c (θ i)).symm
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop hs).comp h1)).const_mul 2
  rw [mul_zero] at h2
  exact h2

/-- `P[Y ≥ c] ≤ 2 exp(-(c/θ)^s)` for `Y = O_s(θ)` almost surely (Lemma A.1). -/
private theorem measure_ge_le_of_aeOsBound {Y : Ω → ℝ} {s θ c : ℝ} (h : AEOsBound P Y s θ)
    (hc : 0 ≤ c) :
    P {ω | c ≤ Y ω} ≤ ENNReal.ofReal (2 * Real.exp (-((c / θ) ^ s))) := by
  obtain ⟨Y', hYY', hY'⟩ := h.exists_osBound
  have hθ : 0 < θ := hY'.2.2.1
  have h1 := hY'.measureReal_ge_le (x := c / θ) (div_nonneg hc hθ.le)
  rw [mul_div_cancel₀ c hθ.ne'] at h1
  calc P {ω | c ≤ Y ω} = P {ω | c ≤ Y' ω} :=
        measure_congr (hYY'.mono fun ω hω => by simp only [Set.mem_ofPred_eq, hω])
    _ = ENNReal.ofReal (P.real {ω | c ≤ Y' ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h1

/-- **Convergence in probability from two `O_s` bounds** (Lemma A.1): if almost surely
`|X_i| ≤ Y_i + Z_i` with `Y_i = O_{s₁}(θ_i)`, `Z_i = O_{s₂}(θ'_i)` and `θ_i, θ'_i → 0`, then
`X_i → 0` in probability. -/
theorem tendstoInMeasure_of_ae_abs_le_add [l.NeBot] {X Y Z : ι → Ω → ℝ} {θ θ' : ι → ℝ} {s₁ s₂ : ℝ}
    (hdom : ∀ᶠ i in l, ∀ᵐ ω ∂P, |X i ω| ≤ Y i ω + Z i ω)
    (hY : ∀ᶠ i in l, AEOsBound P (Y i) s₁ (θ i)) (hZ : ∀ᶠ i in l, AEOsBound P (Z i) s₂ (θ' i))
    (hθ : Tendsto θ l (𝓝 0)) (hθ' : Tendsto θ' l (𝓝 0)) :
    TendstoInMeasure P X l 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s₁pos, s₂pos⟩ : 0 < s₁ ∧ 0 < s₂ := by
    rcases (hY.and hZ).exists with ⟨i, hi1, hi2⟩
    exact ⟨hi1.2.1, hi2.2.1⟩
  have hu := (tendsto_two_mul_exp_neg_div s₁pos hε2 hθ (hY.mono fun i h => h.2.2.1)).add
    (tendsto_two_mul_exp_neg_div s₂pos hε2 hθ' (hZ.mono fun i h => h.2.2.1))
  rw [add_zero] at hu
  have hu' := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hdom, hY, hZ] with i hdi hYi hZi
  have hsub : {ω | ε ≤ ‖X i ω - (0 : ι → Ω → ℝ) i ω‖} ≤ᵐ[P]
      ({ω | ε / 2 ≤ Y i ω} ∪ {ω | ε / 2 ≤ Z i ω} : Set Ω) := by
    filter_upwards [hdi] with ω hω hmem
    have h1 : ε ≤ |X i ω| := by
      have : ε ≤ ‖X i ω - 0‖ := hmem
      rwa [sub_zero, Real.norm_eq_abs] at this
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
    linarith [hn.1, hn.2]
  calc P {ω | ε ≤ ‖X i ω - (0 : ι → Ω → ℝ) i ω‖}
      ≤ P ({ω | ε / 2 ≤ Y i ω} ∪ {ω | ε / 2 ≤ Z i ω}) := measure_mono_ae hsub
    _ ≤ P {ω | ε / 2 ≤ Y i ω} + P {ω | ε / 2 ≤ Z i ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-((ε / 2 / θ i) ^ s₁))) +
          ENNReal.ofReal (2 * Real.exp (-((ε / 2 / θ' i) ^ s₂))) :=
        add_le_add (measure_ge_le_of_aeOsBound hYi hε2.le) (measure_ge_le_of_aeOsBound hZi hε2.le)
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end InMeasure

/-! ## Integrability of `∇(φ_e ∗ Φ_ρ)` against the weight of (5.140) -/

/-- **Almost surely `(1 + |x|)^{-(d+1)} |∇(φ_e ∗ Φ_ρ)(rx)|` is integrable**: by Theorem 4.1 in
expectation (`exists_lintegral_heatGradientNormVersion_le`) and Tonelli. -/
theorem ae_integrable_weight_mul_correctorHeatGradient (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) (r : ℝ) :
    ∀ᵐ a ∂P, Integrable fun x =>
      lemma536Weight x * euclideanNorm (correctorHeatGradient S e ρ a (r • x)) := by
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Cg, -, hE0⟩ := exists_lintegral_heatGradientNormVersion_le hd hΛ
  set M : ℝ := 2 * (Cg * ρ ^ (-(d : ℝ) / 2))
  have hE := hE0 P hP S e he ρ hρ
  set V := heatGradientNormVersion S e ρ with hVdef
  have hVm : Measurable V := measurable_heatGradientNormVersion S e ρ
  have hV0 : ∀ w, 0 ≤ V w := fun _ => Real.sqrt_nonneg _
  have hm : Measurable fun p : CoefficientField d Λ × Vec d =>
      ENNReal.ofReal (lemma536Weight p.2 * V (p.1, r • p.2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_lemma536Weight.comp measurable_snd).mul
      (hVm.comp (measurable_fst.prodMk (measurable_snd.const_smul r))))
  have hlt : ∫⁻ a, (∫⁻ x, ENNReal.ofReal (lemma536Weight x * V (a, r • x))) ∂P ≠ ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine (lt_of_le_of_lt (b := ∫⁻ x : Vec d,
      ENNReal.ofReal (lemma536Weight x) * ENNReal.ofReal M) ?_ ?_).ne
    · refine lintegral_mono fun x => ?_
      have hw := (lemma536Weight_pos x).le
      simp only [ENNReal.ofReal_mul hw]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hE (r • x)
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top integrable_lemma536Weight.lintegral_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hm.lintegral_prod_right' hlt, ae_lemma536Event S e hd hΛ hP]
    with a ha hev
  have hi : Integrable fun x => lemma536Weight x * V (a, r • x) :=
    ⟨(measurable_lemma536Weight.mul
      (hVm.comp (measurable_const.prodMk (measurable_const_smul r)))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
        mul_nonneg (lemma536Weight_pos x).le (hV0 _))).mpr ha⟩
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [hev.correctorHeatGradient_eq hρ0 (r • x)]
  rfl

/-- On the event of Lemma 5.36, `x ↦ ∇(φ_e ∗ Φ_ρ)(x)` is continuous. -/
theorem Lemma536Event.continuous_correctorHeatGradient {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {e : Vec d} {a : CoefficientField d Λ} (ha : Lemma536Event S e a)
    {ρ : ℝ} (hρ : 0 < ρ) : Continuous (correctorHeatGradient S e ρ a) := by
  have hWs : (fun x' => ∫ y, heatKernel x' ρ y * (S.corrector e).potential a y) =
      heatSmooth (ρ ^ 2) ((S.corrector e).potential a) :=
    funext fun x' => integral_heatKernel_mul_eq_heatSmooth x' ρ _
  unfold correctorHeatGradient
  rw [hWs]
  exact ha.heat.continuous_gradient_heatSmooth (by positivity)

/-- **Almost surely `G(x)·∇(φ_e ∗ Φ_ρ)(rx)` is integrable** for a continuous `G` with
`|G| ≤ K (1 + |x|)^{-(d+1)}`. -/
theorem ae_integrable_dot_correctorHeatGradient (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {ρ : ℝ} (hρ : 1 ≤ ρ) (r : ℝ) {G : Vec d → Vec d}
    (hG : Continuous G) {K : ℝ} (hK : ∀ x, euclideanNorm (G x) ≤ K * lemma536Weight x) :
    ∀ᵐ a ∂P, Integrable fun x => dot (G x) (correctorHeatGradient S e ρ a (r • x)) := by
  have hρ0 : 0 < ρ := by linarith
  filter_upwards [ae_integrable_weight_mul_correctorHeatGradient hd hΛ hP S he hρ r,
    ae_lemma536Event S e hd hΛ hP] with a hi ha
  have hc : Continuous fun x => correctorHeatGradient S e ρ a (r • x) :=
    (ha.continuous_correctorHeatGradient hρ0).comp (continuous_const_smul r)
  refine (hi.const_mul K).mono' ?_ (Eventually.of_forall fun x => ?_)
  · unfold dot
    exact (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hG).mul
      ((continuous_apply k).comp hc)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (BaseExponent.abs_dot_le _ _).trans ?_
    calc euclideanNorm (G x) * euclideanNorm (correctorHeatGradient S e ρ a (r • x))
        ≤ K * lemma536Weight x * euclideanNorm (correctorHeatGradient S e ρ a (r • x)) :=
          mul_le_mul_of_nonneg_right (hK x) (Real.sqrt_nonneg _)
      _ = _ := by ring

/-! ## The almost sure identities -/

/-- **The change of variables of (5.143) for the coarsened coefficients**:
`r^{d/2} ∫ ∇h(x)·b_ρ(rx) e dx = r^{1-d/2} ∫ ∇ψ·b_ρ e` for `ψ = h(·/r)`. -/
theorem scaled_coarsenedCoefficientPairing_eq {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (ρ : ℝ) (a : CoefficientField d Λ) {h : Vec d → ℝ}
    (hh : ContDiff ℝ 1 h) {r : ℝ} (hr : 0 < r) :
    r ^ ((d : ℝ) / 2) * ∫ x, dot (gradient h x)
        ((coarsenedCoefficient a S.homogenized (r • x) ρ).mulVec e) =
      r ^ (1 - (d : ℝ) / 2) * coarsenedCoefficientPairing S e ρ (fun y => h (r⁻¹ • y)) a := by
  set f : Vec d → ℝ := fun y => dot (gradient h (r⁻¹ • y))
    ((coarsenedCoefficient a S.homogenized y ρ).mulVec e) with hf
  have h1 : ∫ x, dot (gradient h x) ((coarsenedCoefficient a S.homogenized (r • x) ρ).mulVec e) =
      (r ^ d)⁻¹ * ∫ y, f y := by
    have := Measure.integral_comp_smul (volume : Measure (Vec d)) f r
    rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hr d)), smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h2 : coarsenedCoefficientPairing S e ρ (fun y => h (r⁻¹ • y)) a = r⁻¹ * ∫ y, f y := by
    unfold coarsenedCoefficientPairing
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hf, gradient_comp_inv_smul hh, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  rw [h1, h2, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_neg_one, ← Real.rpow_add hr,
    ← Real.rpow_add hr]
  congr 1
  ring

section Helmholtz

variable (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
  (S : HomogenizationData P) {F : Vec d → Vec d} (hF : HasGaussianTail F)
  (hmean : ∀ i, ∫ y, F y i = 0)
include hd hΛ hP hF hmean

/-- **Almost surely, the left side of (5.138) is `r^{1-d/2} ∫ ā∇ψ·∇(φ_e ∗ Φ_{r^η})`**, `ψ = h(·/r)`:
by the Helmholtz split `F = ā∇h + g` (5.139) and step 6 (`theorem_5_32_solenoidal_helmholtz`). -/
theorem ae_smoothedCorrectorFluctuation_eq_homogenizedPairing {e : Vec d}
    (he : euclideanNorm e < 1) {η : ℝ}
    (hη : 0 < η) {r : ℝ} (hr : 1 ≤ r) :
    ∀ᵐ a ∂P, smoothedCorrectorFluctuation S e η r F a =
      r ^ (1 - (d : ℝ) / 2) * homogenizedCorrectorPairing S e (r ^ η)
        (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a := by
  have := hP.1
  have hd0 : 0 < d := by omega
  have hr0 : 0 < r := by linarith
  have hρ : 1 ≤ r ^ η := Real.one_le_rpow hr hη.le
  have ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ) := fun ξ =>
    (S.homogenizedMatrixBounds (by linarith) ξ).1
  set h := WhiteNoise.constantCoefficientPotential S.homogenized F with hhdef
  have hh := contDiff_constantCoefficientPotential_of_hasGaussianTail hd0 S.symmetric ha hF
  obtain ⟨K₁, hK₁⟩ := exists_euclideanNorm_gradient_helmholtzPotential_le hd0 S.symmetric ha hF
    hmean
  obtain ⟨K₂, hK₂⟩ := exists_euclideanNorm_helmholtzSolenoidalPart_le hd0 S.symmetric ha hF
    hmean
  have hgc : Continuous (gradient h) := continuous_gradient_of_contDiff (hh.of_le (by norm_num))
  have hAc : Continuous fun x => S.homogenized.mulVec (gradient h x) :=
    (Continuous.matrix_mulVec continuous_const hgc)
  have hAK : ∀ x, euclideanNorm (S.homogenized.mulVec (gradient h x)) ≤
      (matrixSize S.homogenized * K₁) * lemma536Weight x := fun x => by
    refine (euclideanNorm_mulVec_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK₁ x) (Real.sqrt_nonneg _)
  have hgsc : Continuous (helmholtzSolenoidalPart S.homogenized F) :=
    continuous_pi fun k => (contDiff_helmholtzSolenoidalPart_apply hd0 S.symmetric ha hF
      k).continuous
  filter_upwards [ae_integrable_dot_correctorHeatGradient hd hΛ hP S he hρ r hAc hAK,
    ae_integrable_dot_correctorHeatGradient hd hΛ hP S he hρ r hgsc hK₂,
    theorem_5_32_solenoidal_helmholtz hd hΛ hP S ha he hη hr hF hmean] with a i1 i2 h6
  have hsplit : ∫ x, dot (F x) (correctorHeatGradient S e (r ^ η) a (r • x)) =
      (∫ x, dot (S.homogenized.mulVec (gradient h x))
        (correctorHeatGradient S e (r ^ η) a (r • x))) +
        ∫ x, dot (helmholtzSolenoidalPart S.homogenized F x)
          (correctorHeatGradient S e (r ^ η) a (r • x)) := by
    refine Eq.trans ?_ (integral_add i1 i2)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [helmholtz_decomposition S.homogenized F x]
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rfl
  have h60 : ∫ x, dot (helmholtzSolenoidalPart S.homogenized F x)
      (correctorHeatGradient S e (r ^ η) a (r • x)) = 0 := by
    rcases mul_eq_zero.mp h6 with h | h
    · exact absurd h (Real.rpow_pos_of_pos hr0 _).ne'
    · exact h
  unfold smoothedCorrectorFluctuation
  rw [hsplit, h60]
  simp only [add_zero]
  exact scaled_homogenizedCorrectorPairing_eq S e (r ^ η) a (hh.of_le (by norm_num)) hr0

end Helmholtz


/-! ## Sums and multiples in probability -/

section InMeasureAlgebra

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}

/-- The zero sequence tends to `0` in probability. -/
theorem tendstoInMeasure_const_zero_real :
    TendstoInMeasure P (fun (_ : ι) (_ : Ω) => (0 : ℝ)) l 0 := by
  intro ε hε
  refine (tendsto_congr fun i => ?_).2 tendsto_const_nhds
  simp [hε.not_ge]

/-- The sum of two sequences tending to `0` in probability. -/
theorem tendstoInMeasure_add_zero_real {X Y : ι → Ω → ℝ} (hX : TendstoInMeasure P X l 0)
    (hY : TendstoInMeasure P Y l 0) : TendstoInMeasure P (fun i ω => X i ω + Y i ω) l 0 := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have h := (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i => zero_le)
    fun i => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hn
  push Not at hn
  linarith [abs_add_le (X i ω) (Y i ω), hn.1, hn.2]

/-- A constant multiple of a sequence tending to `0` in probability. -/
theorem tendstoInMeasure_const_mul_zero_real {X : ι → Ω → ℝ} (hX : TendstoInMeasure P X l 0)
    (c : ℝ) : TendstoInMeasure P (fun i ω => c * X i ω) l 0 := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (ε / (|c| + 1)) (div_pos hε hc)) (fun i => zero_le) fun i => measure_mono fun ω hω => ?_
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
  rw [abs_mul] at hω
  rw [div_le_iff₀ hc]
  nlinarith [abs_nonneg (X i ω), abs_nonneg c]

end InMeasureAlgebra

/-! ## The difference of (5.137) and (5.128) tends to `0` in probability -/

/-- `r^{d/2} ∫ ∇h(x)·b_{r^η}(rx) e dx` for the Helmholtz potential `h = u^ā_F`: the left side of
(5.128) of Lemma 5.35 with `F = ∇h` (`coarsenedFluctuation` of `drafts/ch5-521-535-statements`). -/
def helmholtzCoarsenedFluctuation {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (η r : ℝ) (F : Vec d → Vec d) (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) *
    ∫ x, dot (gradient (WhiteNoise.constantCoefficientPotential S.homogenized F) x)
      ((coarsenedCoefficient a S.homogenized (r • x) (r ^ η)).mulVec e)

/-- A continuous `G ≥ 0` with `∫ G = 0` vanishes. -/
private theorem eq_zero_of_integral_eq_zero {G : Vec d → ℝ} (hGc : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G) (hI : ∫ x, G x = 0) (x : Vec d) : G x = 0 := by
  have hae : G =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hG0 hGi).mp hI
  exact congrFun ((hGc.ae_eq_iff_eq volume continuous_const).mp hae) x

/-- `(5.137) ⇐ (5.138)` in probability: `r^{d/2} ∫ F·∇φ_e(r·) - r^{d/2} ∫ F·∇(φ_e ∗ Φ_{r^η})(r·)`
tends to `0` (`tendsto_measure_smoothedCorrectorFluctuation_sub`). -/
theorem tendstoInMeasure_correctorFluctuation_sub_smoothed (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) {F : Vec d → Vec d} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    {η : ℝ} (hη : η < 1) :
    TendstoInMeasure P (fun r a => correctorFluctuation S e r F a -
      smoothedCorrectorFluctuation S e η r F a) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_smoothedCorrectorFluctuation_sub hd hΛ hP S e hF hFc hη (half_pos hε))
    (fun r => zero_le) fun r => measure_mono fun a ha => ?_
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq] at ha ⊢
  rw [abs_sub_comm]
  linarith

/-- **For `|e| < 1`: `r^{d/2} ∫ F·∇φ_e(r·) + r^{d/2} ∫ ∇h(x)·b_{r^η}(rx) e dx → 0` in probability**,
for `F` of mean zero with Gaussian tails and `η` with `1/2 < η` and `d/2 < η (d/2 + κ)`, given the
reduction (5.137) ⇐ (5.138) for `F` (`hsub`; for `F ∈ C_c^∞` it is
`tendstoInMeasure_correctorFluctuation_sub_smoothed`, and it is linear in `F`); then, almost surely,
`r^{d/2} ∫ F·∇(φ_e ∗ Φ_{r^η})(r·) + r^{d/2} ∫ ∇h·b_{r^η}(r·) e = r^{1-d/2}(∫ ā∇ψ·∇w + ∫ ∇ψ·b e)`
(`ae_smoothedCorrectorFluctuation_eq_homogenizedPairing`,
`scaled_coarsenedCoefficientPairing_eq`), which is bounded
by the two `O_s` terms of (5.143) (`theorem_5_32_eq_5_143_helmholtz`), of sizes
`r^{d/2 - η(d/2 + κ)}` and `r^{d/2 - ηd}`. -/
theorem tendstoInMeasure_correctorFluctuation_add_coarsened_of_lt_one (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {F : Vec d → Vec d} (hF : HasGaussianTail F)
    (hmean : ∀ i, ∫ y, F y i = 0) {e : Vec d} (he : euclideanNorm e < 1) {η : ℝ}
    (hη2 : 1 / 2 < η)
    (hηκ : (d : ℝ) / 2 < η * ((d : ℝ) / 2 + lemma536Kappa d 1))
    (hsub : TendstoInMeasure P (fun r a => correctorFluctuation S e r F a -
      smoothedCorrectorFluctuation S e η r F a) atTop 0) :
    TendstoInMeasure P (fun r a => correctorFluctuation S e r F a +
      helmholtzCoarsenedFluctuation S e η r F a) atTop 0 := by
  have := hP.1
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hη0 : 0 < η := by linarith
  have ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ) := fun ξ =>
    (S.homogenizedMatrixBounds (by linarith) ξ).1
  set h := WhiteNoise.constantCoefficientPotential S.homogenized F with hhdef
  have hh := contDiff_constantCoefficientPotential_of_hasGaussianTail hd0 S.symmetric ha hF
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  -- the smoothed part
  have hB : TendstoInMeasure P (fun r a => smoothedCorrectorFluctuation S e η r F a +
      helmholtzCoarsenedFluctuation S e η r F a) atTop 0 := by
    by_cases hI : 0 < ∫ x, euclideanNorm (gradient h x)
    · obtain ⟨C₁, C₂, hC₁, hC₂, H⟩ := theorem_5_32_eq_5_143_helmholtz hd hΛ one_pos one_lt_two
      set I := ∫ x, euclideanNorm (gradient h x)
      refine tendstoInMeasure_of_ae_abs_le_add (s₁ := 1) (s₂ := 1 / 2)
        (θ := fun r => C₁ * I * r ^ ((d : ℝ) / 2 - η * ((d : ℝ) / 2 + lemma536Kappa d 1)))
        (θ' := fun r => C₂ * I * r ^ ((d : ℝ) / 2 - η * (d : ℝ)))
        (Y := fun r a => r ^ (1 - (d : ℝ) / 2) *
          |lemma536Pairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|)
        (Z := fun r a => r ^ (1 - (d : ℝ) / 2) *
          |coarsenedCorrectorPairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) ?_ ?_ ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have hr0 : 0 < r := by linarith
        filter_upwards [(H P hP S ha e he η hη0 r hr F hF hmean hI).1,
          ae_smoothedCorrectorFluctuation_eq_homogenizedPairing hd hΛ hP S hF hmean he hη0 hr]
          with a h1 h2
        show |smoothedCorrectorFluctuation S e η r F a + helmholtzCoarsenedFluctuation S e η r F a|
          ≤ _
        rw [h2]
        unfold helmholtzCoarsenedFluctuation
        rw [scaled_coarsenedCoefficientPairing_eq S e (r ^ η) a hh1 hr0, ← mul_add]
        exact h1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        exact (H P hP S ha e he η hη0 r hr F hF hmean hI).2.1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        exact (H P hP S ha e he η hη0 r hr F hF hmean hI).2.2
      · have h1 := (tendsto_rpow_neg_atTop (by linarith :
          0 < η * ((d : ℝ) / 2 + lemma536Kappa d 1) - (d : ℝ) / 2)).const_mul (C₁ * I)
        rw [mul_zero] at h1
        refine h1.congr' (Eventually.of_forall fun r => ?_)
        simp only
        congr 2
        ring
      · have h1 := (tendsto_rpow_neg_atTop (by nlinarith :
          0 < η * (d : ℝ) - (d : ℝ) / 2)).const_mul (C₂ * I)
        rw [mul_zero] at h1
        refine h1.congr' (Eventually.of_forall fun r => ?_)
        simp only
        congr 2
        ring
    · -- `∇h = 0`
      have hI0 : ∫ x, euclideanNorm (gradient h x) = 0 :=
        le_antisymm (not_lt.mp hI) (integral_nonneg fun _ => Real.sqrt_nonneg _)
      have hgc : Continuous (gradient h) := continuous_gradient_of_contDiff hh1
      have hg0 : ∀ x, gradient h x = 0 := fun x => eq_zero_of_euclideanNorm_eq_zero
        (eq_zero_of_integral_eq_zero (continuous_euclideanNorm'.comp hgc)
          (fun _ => Real.sqrt_nonneg _)
          (integrable_euclideanNorm_gradient_helmholtzPotential hd0 S.symmetric ha hF hmean)
          hI0 x)
      have hz : ∀ r : ℝ, 1 ≤ r → (fun a => smoothedCorrectorFluctuation S e η r F a +
          helmholtzCoarsenedFluctuation S e η r F a) =ᵐ[P] fun _ => 0 := fun r hr => by
        have hr0 : 0 < r := by linarith
        filter_upwards [ae_smoothedCorrectorFluctuation_eq_homogenizedPairing hd hΛ hP S hF
          hmean he hη0 hr]
          with a h2
        rw [h2]
        unfold helmholtzCoarsenedFluctuation homogenizedCorrectorPairing
        simp only [← hhdef]
        simp only [gradient_comp_inv_smul hh1, hg0, smul_zero, Matrix.mulVec_zero, dot,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, mul_zero, add_zero]
      refine TendstoInMeasure.congr' (f := fun _ _ => 0) ?_ (EventuallyEq.rfl) ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        exact (hz r hr).symm
      · exact tendstoInMeasure_const_zero_real
  refine (tendstoInMeasure_add_zero_real hsub hB).congr'
    (Eventually.of_forall fun r => Eventually.of_forall fun a => ?_) EventuallyEq.rfl
  simp only
  ring

/-- **For every `e`: `r^{d/2} ∫ F·∇φ_e(r·) + r^{d/2} ∫ ∇h(x)·b_{r^η}(rx) e dx → 0` in probability**,
for `F` of mean zero with Gaussian tails, given the reduction (5.137) ⇐ (5.138) for `F` (`hsub`) for
every datum and every `|e'| < 1`.
With `c = 2(|e| + 1)` and `e' = e/c`, `|e'| < 1`; the corrector gradients of `e` are almost surely
those of the linearized data (`Corrector.ae_grad_eq`), which are linear in `e`, and the second term
is linear in `e`; so the sum is `c` times the sum at `e'`. -/
theorem tendstoInMeasure_correctorFluctuation_add_coarsened_of_sub_smoothed (hd : 2 ≤ d)
    (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (S : HomogenizationData P) {F : Vec d → Vec d} (hF : HasGaussianTail F)
    (hmean : ∀ i, ∫ y, F y i = 0) (e : Vec d) {η : ℝ} (hη2 : 1 / 2 < η)
    (hηκ : (d : ℝ) / 2 < η * ((d : ℝ) / 2 + lemma536Kappa d 1))
    (hsub : ∀ (T : HomogenizationData P) (e' : Vec d), euclideanNorm e' < 1 →
      TendstoInMeasure P (fun r a => correctorFluctuation T e' r F a -
        smoothedCorrectorFluctuation T e' η r F a) atTop 0) :
    TendstoInMeasure P (fun r a => correctorFluctuation S e r F a +
      helmholtzCoarsenedFluctuation S e η r F a) atTop 0 := by
  set T := S.linearize with hT
  set c : ℝ := 2 * (euclideanNorm e + 1) with hcdef
  have he0 := euclideanNorm_nonneg e
  have hc : 0 < c := by positivity
  set e' : Vec d := c⁻¹ • e with he'def
  have he' : euclideanNorm e' < 1 := by
    rw [he'def, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_lt_iff₀ hc]
    linarith
  have h1 := tendstoInMeasure_correctorFluctuation_add_coarsened_of_lt_one hd hΛ hP T hF hmean
    he' hη2 hηκ (hsub T e' he')
  refine (tendstoInMeasure_const_mul_zero_real h1 c).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) (T.corrector e)] with a ha
  have hq : (fun x => (S.corrector e).grad a (r • x)) =ᵐ[volume]
      fun x => (T.corrector e).grad a (r • x) :=
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp ha
  have hlin : ∀ y, (T.corrector e').grad a y = c⁻¹ • (T.corrector e).grad a y := fun y => by
    rw [HomogenizationData.linearize_grad, HomogenizationData.linearize_grad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he'def, Pi.smul_apply, smul_eq_mul, smul_smul]
  have hS : ∫ x, dot (F x) ((S.corrector e).grad a (r • x)) =
      ∫ x, dot (F x) ((T.corrector e).grad a (r • x)) :=
    integral_congr_ae (hq.mono fun x hx => by simp only [hx])
  have hdsm : ∀ x, dot (F x) ((T.corrector e').grad a (r • x)) =
      c⁻¹ * dot (F x) ((T.corrector e).grad a (r • x)) := fun x => by
    rw [hlin]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcorr : correctorFluctuation T e' r F a = c⁻¹ * correctorFluctuation S e r F a := by
    unfold correctorFluctuation
    rw [hS]
    simp only [hdsm, integral_const_mul]
    ring
  have hcoar : helmholtzCoarsenedFluctuation T e' η r F a =
      c⁻¹ * helmholtzCoarsenedFluctuation S e η r F a := by
    show helmholtzCoarsenedFluctuation S e' η r F a = _
    unfold helmholtzCoarsenedFluctuation
    rw [mul_left_comm c⁻¹, ← integral_const_mul c⁻¹]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [he'def, Matrix.mulVec_smul, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  show c * (correctorFluctuation T e' r F a + helmholtzCoarsenedFluctuation T e' η r F a) =
    correctorFluctuation S e r F a + helmholtzCoarsenedFluctuation S e η r F a
  rw [hcorr, hcoar, ← mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **For every `e`, for `F ∈ C_c^∞` of mean zero**:
`r^{d/2} ∫ F·∇φ_e(r·) + r^{d/2} ∫ ∇h(x)·b_{r^η}(rx) e dx → 0` in probability; the reduction
(5.137) ⇐ (5.138) is `tendstoInMeasure_correctorFluctuation_sub_smoothed`. -/
theorem tendstoInMeasure_correctorFluctuation_add_coarsened (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {F : Vec d → Vec d} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hmean : ∀ i, ∫ y, F y i = 0) (e : Vec d) {η : ℝ} (hη1 : η < 1) (hη2 : 1 / 2 < η)
    (hηκ : (d : ℝ) / 2 < η * ((d : ℝ) / 2 + lemma536Kappa d 1)) :
    TendstoInMeasure P (fun r a => correctorFluctuation S e r F a +
      helmholtzCoarsenedFluctuation S e η r F a) atTop 0 :=
  tendstoInMeasure_correctorFluctuation_add_coarsened_of_sub_smoothed hd hΛ hP S
    (hasGaussianTail_of_hasCompactSupport hF hFc) hmean e hη2 hηκ fun T e' _ =>
      tendstoInMeasure_correctorFluctuation_sub_smoothed hd hΛ hP T e' hF hFc hη1

/-! ## Lemma 5.35 as a hypothesis, and Theorem 5.32 for test fields of mean zero -/

/-- `r^{d/2} ∫ F·∇φ_e(r·)` is measurable in the coefficient field. -/
theorem measurable_correctorFluctuation {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (r : ℝ) {F : Vec d → Vec d} (hF : Continuous F) :
    Measurable (correctorFluctuation S e r F) := by
  unfold correctorFluctuation
  refine measurable_const.mul ?_
  have hm : Measurable fun p : CoefficientField d Λ × Vec d =>
      dot (F p.2) ((S.corrector e).grad p.1 (r • p.2)) := by
    unfold dot
    exact Finset.measurable_sum _ fun k _ =>
      (((continuous_apply k).comp hF).measurable.comp measurable_snd).mul
        ((measurable_pi_apply k).comp ((S.corrector e).measurable_grad.comp
          (measurable_fst.prodMk (measurable_snd.const_smul r))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- **∇h as a field of `L¹ ∩ L² ∩ L^∞(ℝᵈ; ℝᵈ)`** for the Helmholtz potential of a mean-zero
`F` with Gaussian tails ((5.140)). -/
theorem memLp_toLp_gradient_helmholtzPotential {a : Mat d} (hd0 : 0 < d) (hsym : a.IsSymm)
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ)) {F : Vec d → Vec d}
    (hF : HasGaussianTail F) (hmean : ∀ i, ∫ y, F y i = 0) :
    Integrable (fun x => (WithLp.toLp 2 (gradient (WhiteNoise.constantCoefficientPotential a F) x) :
        EuclideanSpace ℝ (Fin d))) ∧
      MemLp (fun x => (WithLp.toLp 2 (gradient (WhiteNoise.constantCoefficientPotential a F) x) :
        EuclideanSpace ℝ (Fin d))) ⊤ volume ∧
      MemLp (fun x => (WithLp.toLp 2 (gradient (WhiteNoise.constantCoefficientPotential a F) x) :
        EuclideanSpace ℝ (Fin d))) 2 volume := by
  set h := WhiteNoise.constantCoefficientPotential a F
  have hh := contDiff_constantCoefficientPotential_of_hasGaussianTail hd0 hsym ha hF
  have hgc : Continuous (gradient h) := continuous_gradient_of_contDiff (hh.of_le (by norm_num))
  set G : Vec d → EuclideanSpace ℝ (Fin d) := fun x => WithLp.toLp 2 (gradient h x)
  have hGc : Continuous G := (PiLp.continuous_toLp 2 _).comp hgc
  have hGn : ∀ x, ‖G x‖ = euclideanNorm (gradient h x) := fun x =>
    (euclideanNorm_eq_norm_toLp _).symm
  obtain ⟨K, hK⟩ := exists_euclideanNorm_gradient_helmholtzPotential_le hd0 hsym ha hF hmean
  have hK0 : 0 ≤ K := by
    have h0 := hK 0
    have hw := lemma536Weight_pos (0 : Vec d)
    by_contra hneg
    have : K * lemma536Weight 0 < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hw
    linarith [Real.sqrt_nonneg (euclideanSq (gradient h 0)),
      show euclideanNorm (gradient h 0) = Real.sqrt (euclideanSq (gradient h 0)) from rfl]
  have hw1 : ∀ x : Vec d, lemma536Weight x ≤ 1 := fun x => by
    rw [lemma536Weight_eq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]))
  have hGb : ∀ x, ‖G x‖ ≤ K := fun x => by
    rw [hGn]
    exact (hK x).trans (mul_le_of_le_one_right hK0 (hw1 x))
  have hGi : Integrable G :=
    (integrable_euclideanNorm_gradient_helmholtzPotential hd0 hsym ha hF hmean).mono'
      hGc.aestronglyMeasurable (Eventually.of_forall fun x => (hGn x).le)
  refine ⟨hGi, memLp_top_of_bound hGc.aestronglyMeasurable K (Eventually.of_forall hGb), ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hGc.aestronglyMeasurable]
  refine (hGi.norm.const_mul K).mono' (hGc.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hGb x) (norm_nonneg _)

universe u

/-- **The statement of Lemma 5.35** (the approved draft `lemma_5_35`,
`drafts/ch5-521-535-statements.qa104.lean:144`), taken as a hypothesis: there is `η'(d) ∈ (1/2, 1)`
such that, for `η ∈ (η', 1)`, finitely many observations of (5.77)-(5.78) and finitely many
`(F_j, e_j)` with `F_j ∈ L¹ ∩ L^∞(ℝᵈ; ℝᵈ)`, the vector of the left sides of (5.77), (5.78) and
(5.128) converges in law to `(W(f ⊗ c(p, q)), W(Φ ⊗ c(p, q)), W(L_{e_j} F_j))`. The fluctuations
`j1WeightedFluctuation`, `j1PointFluctuation` and `coarsenedFluctuation` are written out here;
`lemma535Statement_holds` (Ch05/Sec05/Lemma535.lean)
proves this statement from `lemma_5_35`. -/
def Lemma535Statement (d : ℕ) : Prop :=
  ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
    ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
      (S : HomogenizationData P), haveI := hP.1;
      ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
        IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
        (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
          Ω → ℝ),
        WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
      ∀ η : ℝ, η' < η → η < 1 →
      ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
        (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
      ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
        (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
        (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
      ∀ (F : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
        (e : Fin k → Vec d),
        (∀ j, Integrable (F j : Vec d → EuclideanSpace ℝ (Fin d)) ∧
          MemLp (F j : Vec d → EuclideanSpace ℝ (Fin d)) ⊤ volume) →
      TendstoInDistribution
        (fun (r : ℝ) (a : CoefficientField d Λ) =>
          Sum.elim
            (Sum.elim
              (fun i => r ^ ((d : ℝ) / 2) * ∫ x, (f i : Vec d → ℝ) x *
                (J1Heat a (r • x) (r ^ η) (pf i) (qf i) -
                  ∫ a', J1Heat a' (r • x) (r ^ η) (pf i) (qf i) ∂P))
              (fun l => r ^ ((d : ℝ) / 2) * (J1Heat a (r • z l) r (pz l) (qz l) -
                ∫ a', J1Heat a' (r • z l) r (pz l) (qz l) ∂P)))
            (fun j => r ^ ((d : ℝ) / 2) * ∫ x, dot (F j x).ofLp
              ((coarsenedCoefficient a S.homogenized (r • x) (r ^ η)).mulVec (e j))))
        atTop
        (fun o => Sum.elim
          (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
            (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
          (fun j => W ((correctorNoiseMap S.homogenized (e j)).compLp (F j)) o))
        (fun _ => P) Pw

/-- `0 < κ` for the exponent of Lemma 5.36 at `s = 1`. -/
theorem lemma536Kappa_one_pos (hd : 0 < d) : 0 < lemma536Kappa d 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold lemma536Kappa
  exact lt_min (by positivity) (by norm_num; positivity)

/-- **Theorem 5.32, (5.137) jointly with (5.77)-(5.78), for test fields of mean zero with Gaussian
tails, from Lemma 5.35, given the reduction (5.137) ⇐ (5.138)** (`hsub`; used for `F_m`,
AKM 15134-15137). (Filled gap (AKM 15134-15137, 'elementary to verify'): the arguments for
`F_m = F − Φ_m∫F`, verified by linearity: the compactly supported part by the `C_c^∞` chain, the
heat-kernel part by Theorem 4.1-type bounds.)
Statement: for `F_j` with Gaussian tails (`HasGaussianTail`) and of mean zero (`∫ F_j = 0`), for
which `corr(F_j) − sm(F_j) → 0` in probability for every `|e'| < 1` (`hsub`, the reduction
(5.137) ⇐ (5.138)), and `G_j = P_ā F_j`, the vector of the left sides of (5.77), (5.78) and
(5.137) converges in law to `(W(f ⊗ c(p, q)), W(Φ ⊗ c(p, q)), -W(L_{e_j} G_j))`.

Proof (AKM 15041-15124): `η' = max(η'_{5.35}, d/(d + 2κ))`. With `h_j = u^ā_{F_j}`, `∇h_j = G_j`
almost everywhere (`isHelmholtzProjection_gradient_constantCoefficientPotential`,
`ae_eq_of_isHelmholtzProjection`), and `∇h_j ∈ L¹ ∩ L^∞` (5.140). Lemma 5.35 with `F = ∇h_j` gives
the limit of the vector with the coordinates `r^{d/2} ∫ ∇h_j·b_{r^η}(r·) e_j`; their negatives
differ from `r^{d/2} ∫ F_j·∇φ_{e_j}(r·)` by a quantity tending to `0` in probability
(`tendstoInMeasure_correctorFluctuation_add_coarsened`), and Slutsky's lemma
(`tendstoInDistribution_of_tendstoInMeasure_sub`) concludes. -/
theorem theorem_5_32_testFunctions_gaussianTail_of_lemma_5_35 (hd : 2 ≤ d)
    (h535 : Lemma535Statement.{u} d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        ∀ (F : Fin k → Vec d → Vec d) (e : Fin k → Vec d)
          (G : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
          (∀ j, HasGaussianTail (F j)) →
          (∀ j i, ∫ y, F j y i = 0) →
          (∀ j (T : HomogenizationData P) (e' : Vec d), euclideanNorm e' < 1 →
            TendstoInMeasure P (fun r a => correctorFluctuation T e' r (F j) a -
              smoothedCorrectorFluctuation T e' η r (F j) a) atTop 0) →
          (∀ j, WhiteNoise.IsHelmholtzProjection S.homogenized (F j) (fun x => (G j x).ofLp)) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim
                (fun i => r ^ ((d : ℝ) / 2) * ∫ x, (f i : Vec d → ℝ) x *
                  (J1Heat a (r • x) (r ^ η) (pf i) (qf i) -
                    ∫ a', J1Heat a' (r • x) (r ^ η) (pf i) (qf i) ∂P))
                (fun l => r ^ ((d : ℝ) / 2) * (J1Heat a (r • z l) r (pz l) (qz l) -
                  ∫ a', J1Heat a' (r • z l) r (pz l) (qz l) ∂P)))
              (fun j => correctorFluctuation S (e j) r (F j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o))
          (fun _ => P) Pw := by
  obtain ⟨η₀, hη₀a, hη₀b, H⟩ := h535
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set κ := lemma536Kappa d 1 with hκdef
  have hκ : 0 < κ := lemma536Kappa_one_pos hd0
  have hq1 : (d : ℝ) / (d + 2 * κ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨max η₀ ((d : ℝ) / (d + 2 * κ)), lt_of_lt_of_le hη₀a (le_max_left _ _),
    max_lt hη₀b hq1, ?_⟩
  intro Λ hΛ P hP S
  have := hP.1
  intro η₁ hη₁ μ hμ hQ Ω _ Pw _ W hW η hη hη1 m n k f hf pf qf z pz qz φ hφ F e G hF hmean hsub hG
  have hη0 : η₀ < η := lt_of_le_of_lt (le_max_left _ _) hη
  have hηq : (d : ℝ) / (d + 2 * κ) < η := lt_of_le_of_lt (le_max_right _ _) hη
  have hη2 : 1 / 2 < η := by linarith
  have hηκ : (d : ℝ) / 2 < η * ((d : ℝ) / 2 + κ) := by
    rw [div_lt_iff₀ (by positivity)] at hηq
    linarith
  have ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ) := fun ξ =>
    (S.homogenizedMatrixBounds (by linarith) ξ).1
  -- `∇h_j` in `L²`
  have hL := fun j => memLp_toLp_gradient_helmholtzPotential hd0 S.symmetric ha (hF j) (hmean j)
  set Gt : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) :=
    fun j => (hL j).2.2.toLp _ with hGtdef
  have hGt : ∀ j, (Gt j : Vec d → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] fun x =>
      WithLp.toLp 2 (gradient (WhiteNoise.constantCoefficientPotential S.homogenized (F j)) x) :=
    fun j => (hL j).2.2.coeFn_toLp
  have hGtG : ∀ j, Gt j = G j := fun j => by
    have h1 := WhiteNoise.ae_eq_of_isHelmholtzProjection hd0 S.symmetric ha (hG j)
      (isHelmholtzProjection_gradient_constantCoefficientPotential_of_hasGaussianTail hd0
        S.symmetric ha (hF j))
    refine Lp.ext ((hGt j).trans ?_)
    filter_upwards [h1] with x hx
    rw [← hx, WithLp.toLp_ofLp]
  have hcv := H Λ hΛ P hP S η₁ hη₁ μ hμ hQ Ω Pw W hW η hη0 hη1 m n k f hf pf qf z pz qz φ hφ Gt e
    fun j => ⟨(hL j).1.congr (hGt j).symm, (hL j).2.1.ae_eq (hGt j).symm⟩
  -- negate the last block
  set g : ((Fin m ⊕ Fin n) ⊕ Fin k → ℝ) → ((Fin m ⊕ Fin n) ⊕ Fin k → ℝ) :=
    fun v => Sum.elim (fun i => v (Sum.inl i)) (fun j => -v (Sum.inr j)) with hgdef
  have hgc : Continuous g := by
    refine continuous_pi fun i => ?_
    rcases i with i | j
    · exact continuous_apply _
    · exact (continuous_apply _).neg
  have hcv' := hcv.continuous_comp hgc
  have hlim : (g ∘ fun o => Sum.elim
      (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
        (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
      (fun j => W ((correctorNoiseMap S.homogenized (e j)).compLp (Gt j)) o)) =
      fun o => Sum.elim
        (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
          (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
        (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o) := by
    funext o i
    rcases i with i | j
    · rfl
    · simp only [Function.comp, hgdef, Sum.elim_inr, hGtG]
  rw [hlim] at hcv'
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hcv' ?_ fun r => ?_
  · refine tendstoInMeasure_pi_526 fun i => ?_
    rcases i with i | j
    · intro ε hε
      refine (tendsto_congr fun r => ?_).2 tendsto_const_nhds
      simp [Pi.sub_apply, Function.comp, hgdef, hε.not_ge]
    · refine (tendstoInMeasure_correctorFluctuation_add_coarsened_of_sub_smoothed hd hΛ hP S (hF j)
        (hmean j) (e j) hη2 hηκ (hsub j)).congr' (Eventually.of_forall fun r =>
          Eventually.of_forall fun a => ?_) EventuallyEq.rfl
      simp only [Pi.sub_apply, Function.comp, hgdef, Sum.elim_inr, sub_neg_eq_add]
      congr 1
      unfold helmholtzCoarsenedFluctuation
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hGt j] with x hx
      rw [hx]
  · rw [aemeasurable_pi_iff]
    intro i
    rcases i with i | j
    · exact (measurable_pi_apply (Sum.inl i)).comp_aemeasurable (hcv.forall_aemeasurable r)
    · exact (measurable_correctorFluctuation S (e j) r (hF j).continuous).aemeasurable

/-- **Theorem 5.32, (5.137) jointly with (5.77)-(5.78), for test fields of mean zero, from
Lemma 5.35** (`theorem_5_32_testFunctions` of `drafts/ch5-516-525-526-532-statements.lean:247` with
the extra hypothesis `∫ F_j = 0`): for `F_j ∈ C_c^∞(ℝᵈ; ℝᵈ)` of mean zero and `G_j = P_ā F_j`,
the vector of the left sides of (5.77), (5.78) and (5.137) converges in law to
`(W(f ⊗ c(p, q)), W(Φ ⊗ c(p, q)), -W(L_{e_j} G_j))`.

Proof (AKM 15041-15124): `η' = max(η'_{5.35}, d/(d + 2κ))`. With `h_j = u^ā_{F_j}`, `∇h_j = G_j`
almost everywhere (`isHelmholtzProjection_gradient_constantCoefficientPotential`,
`ae_eq_of_isHelmholtzProjection`), and `∇h_j ∈ L¹ ∩ L^∞` (5.140). Lemma 5.35 with `F = ∇h_j` gives
the limit of the vector with the coordinates `r^{d/2} ∫ ∇h_j·b_{r^η}(r·) e_j`; their negatives
differ from `r^{d/2} ∫ F_j·∇φ_{e_j}(r·)` by a quantity tending to `0` in probability
(`tendstoInMeasure_correctorFluctuation_add_coarsened`), and Slutsky's lemma
(`tendstoInDistribution_of_tendstoInMeasure_sub`) concludes. -/
theorem theorem_5_32_testFunctions_zeroMean_of_lemma_5_35 (hd : 2 ≤ d)
    (h535 : Lemma535Statement.{u} d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 < Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        ∀ (F : Fin k → Vec d → Vec d) (e : Fin k → Vec d)
          (G : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
          (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) ∧ HasCompactSupport (F j)) →
          (∀ j i, ∫ y, F j y i = 0) →
          (∀ j, WhiteNoise.IsHelmholtzProjection S.homogenized (F j) (fun x => (G j x).ofLp)) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim
                (fun i => r ^ ((d : ℝ) / 2) * ∫ x, (f i : Vec d → ℝ) x *
                  (J1Heat a (r • x) (r ^ η) (pf i) (qf i) -
                    ∫ a', J1Heat a' (r • x) (r ^ η) (pf i) (qf i) ∂P))
                (fun l => r ^ ((d : ℝ) / 2) * (J1Heat a (r • z l) r (pz l) (qz l) -
                  ∫ a', J1Heat a' (r • z l) r (pz l) (qz l) ∂P)))
              (fun j => correctorFluctuation S (e j) r (F j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o))
          (fun _ => P) Pw := by
  obtain ⟨η', h1, h2, H⟩ := theorem_5_32_testFunctions_gaussianTail_of_lemma_5_35 hd h535
  refine ⟨η', h1, h2, fun Λ hΛ P hP S => ?_⟩
  have := hP.1
  intro η₁ hη₁ μ hμ hQ Ω _ Pw _ W hW η hη hη1 m n k f hf pf qf z pz qz φ hφ F e G hF hmean hG
  exact H Λ hΛ P hP S η₁ hη₁ μ hμ hQ Ω Pw W hW η hη hη1 m n k f hf pf qf z pz qz φ hφ F e G
    (fun j => hasGaussianTail_of_hasCompactSupport (hF j).1 (hF j).2) hmean
    (fun j T e' _ => tendstoInMeasure_correctorFluctuation_sub_smoothed hd hΛ hP T e' (hF j).1
      (hF j).2 hη1) hG

end QSH
