import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step1
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Steps
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Of

/-!
# Lemma 9.10, Step 2 on the `z`-side: the representation

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22704-22815.

ROUTE DEVIATION (erratum L910-S2). Step 2 runs on the `z`-side (check coord-check-L910-S1S2,
ruling lc-coord2 10 Dec 02:24Z): with `W(z) = ∫ (ā − a(y))∇ₓP(t/2, y, z)·∇P̄(s, x − y) dy`,
`∫ (ā − a(y))∇u(t, y)·∇P̄(s, x − y) dy = ∫ u(t/2, z) W(z) dz`, and the printed localization,
centring and summation (Lemma A.12) are applied to `h(z) = u(t/2, z) W(z)`.

This file proves the representation (S2a):
* `lintegral_lintegral_gradY_gauss_lt_top`: `∫∫ |∇_yP(τ, z, y)| e^{-β|x-y|²/(4T)} dy dz < ∞`, from
  the local `L²` bound (9.9) of `∇_yP(τ, z, ·)` with its Gaussian factor in `z − y`
  (`exists_greenGradient_ball_bound`, Proposition E.1 and Lemma 8.2);
* `hasWeakGradient_superposition_weighted`: the weak gradient of a superposition, when the
  superposition converges only against a positive continuous weight (here `u(t/2, ·)` is bounded,
  not integrable);
* `integral_flux_eq_integral_semigroup`: the representation, from the semigroup identity
  `u(t, y) = ∫ P(t/2, y, z) u(t/2, z) dz` (the first equality of (9.29)), the symmetry (E.3), the
  uniqueness of weak gradients and Fubini.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The Green gradient against a Gaussian weight, integrated over the pole -/

/-- **`∫∫ |∇_yP(τ, z, y)| e^{-β|x - y|²/(4T)} dy dz < ∞`**: Cauchy–Schwarz on the balls
`B_{√τ/4}(y)` (`lintegral_le_of_ball_L2`) with the local `L²` bound (9.9) of `∇_yP(τ, z, ·)`, which
carries the factor `e^{-|z-y|²/(8Λτ)}` (`exists_greenGradient_ball_bound`), then Tonelli and two
Gaussian integrals. -/
theorem lintegral_lintegral_gradY_gauss_lt_top (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG DyG)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hsg : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    {τ β T : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hT : 0 < T) (x : Vec d) :
    ∫⁻ z, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG τ z y)) *
      ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y) / (4 * T))) < ⊤ := by
  obtain ⟨K, hK, hb⟩ := exists_greenGradient_ball_bound hE1 hΛ
  set ρ := Real.sqrt τ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  set V := volume (ball (0 : Vec d) ρ) with hVdef
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hρ
  have hVt : V ≠ ⊤ := volume_ball_ne_top' 0 ρ
  set β' : ℝ := (2 * Λ)⁻¹ with hβ'
  have hβ'0 : 0 < β' := by positivity
  set Vr : ℝ := volume.real (ball (0 : Vec d) ρ) with hVr
  have hVr0 : 0 ≤ Vr := measureReal_nonneg
  set k : ℝ := K * τ ^ (-(d : ℝ) / 2) / Real.sqrt τ with hk
  have hk0 : 0 ≤ k := by positivity
  set c0 : ℝ := Real.exp (β * ρ ^ 2 / (4 * T)) with hc0
  set c : ℝ := c0 * Real.sqrt Vr * k with hc
  have hc0' : 0 ≤ c := by positivity
  set A : Vec d → Vec d → ℝ := fun z y =>
    c * Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * T)) *
      Real.exp (-β' * euclideanSq (z - y) / (4 * τ)) with hAdef
  have hW : Continuous fun y : Vec d => Real.exp (-β * euclideanSq (x - y) / (4 * T)) := by
    unfold euclideanSq dot
    fun_prop
  have hf : ∀ z, Measurable (fun y => ENNReal.ofReal (euclideanNorm (DyG τ z y)) *
      ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y) / (4 * T)))) := fun z =>
    (ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp
      (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).mul
      (ENNReal.measurable_ofReal.comp hW.measurable)
  -- the bound on each ball
  have hA : ∀ z y, (∫⁻ y' in ball y ρ, (ENNReal.ofReal (euclideanNorm (DyG τ z y')) *
      ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y') / (4 * T)))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (A z y) := by
    intro z y
    set B : ℝ := c0 * Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * T)) with hBdef
    have hB0 : 0 ≤ B := by positivity
    have hpt : ∀ y' ∈ ball y ρ, (ENNReal.ofReal (euclideanNorm (DyG τ z y')) *
        ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y') / (4 * T)))) ^ (2 : ℝ) ≤
        ENNReal.ofReal (euclideanSq (DyG τ z y')) * ENNReal.ofReal (B ^ 2) := by
      intro y' hy'
      have hWle := exp_gaussian_le_of_mem_ball x hy' hβ hT
      rw [← ENNReal.ofReal_mul (euclideanNorm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (euclideanNorm_nonneg _) (Real.exp_pos _).le)
          (by norm_num),
        ← ENNReal.ofReal_mul (euclideanSq_nonneg_l910 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, mul_pow, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg_l910 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hWle 2)
        (euclideanSq_nonneg_l910 _)
    have hball := hb a G DxG DyG hG hm hsg τ hτ z y
    have hint : ∫⁻ y' in ball y ρ, (ENNReal.ofReal (euclideanNorm (DyG τ z y')) *
        ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y') / (4 * T)))) ^ (2 : ℝ) ≤
        ENNReal.ofReal (Vr * (K * τ ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq (z - y) / (4 * τ)) / Real.sqrt τ) ^ 2 * B ^ 2) := by
      refine (setLIntegral_mono' (isOpen_ball y ρ).measurableSet hpt).trans ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' hball le_rfl
    refine (ENNReal.rpow_le_rpow hint (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hVr0, Real.sqrt_sq (by positivity),
      Real.sqrt_sq hB0, hAdef, hc, hBdef, hk]
    simp only []
    ring
  have hstep : ∀ z, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG τ z y)) *
      ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y) / (4 * T))) ≤
      (V ^ (1 / 2 : ℝ) * ∫⁻ y, ENNReal.ofReal (A z y)) * V⁻¹ := by
    intro z
    have h := lintegral_le_of_ball_L2 _ (hf z) hρ (hA z)
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt)).2 (by rw [mul_comm]; exact h)
  have hAc : Continuous fun p : Vec d × Vec d => A p.1 p.2 := by
    simp only [hAdef]
    unfold euclideanSq dot
    fun_prop
  have hEz : ∀ y : Vec d, ∫⁻ z, ENNReal.ofReal (Real.exp (-β' * euclideanSq (z - y) / (4 * τ))) =
      ENNReal.ofReal ((4 * Real.pi * τ / β') ^ ((d : ℝ) / 2)) := fun y =>
    SemigroupRegularity.lintegral_exp_neg_euclideanSq_sub hβ'0 hτ y
  have hWy : ∫⁻ y, ENNReal.ofReal (c * Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * T))) < ⊤ := by
    have e : ∀ y : Vec d, ENNReal.ofReal (c * Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * T))) =
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(β / 2) * euclideanSq (y - x) / (4 * T))) := by
      intro y
      rw [ENNReal.ofReal_mul hc0', euclideanSq_sub_comm_l910]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      SemigroupRegularity.lintegral_exp_neg_euclideanSq_sub (by positivity) hT x]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hAA : ∫⁻ z, ∫⁻ y, ENNReal.ofReal (A z y) < ⊤ := by
    have hAm : Measurable (Function.uncurry fun z y => ENNReal.ofReal (A z y)) :=
      ENNReal.measurable_ofReal.comp hAc.measurable
    rw [lintegral_lintegral_swap hAm.aemeasurable]
    have e : ∀ y z : Vec d, ENNReal.ofReal (A z y) =
        ENNReal.ofReal (c * Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * T))) *
          ENNReal.ofReal (Real.exp (-β' * euclideanSq (z - y) / (4 * τ))) := by
      intro y z
      rw [← ENNReal.ofReal_mul (by positivity)]
    simp_rw [e]
    have hEm : ∀ y : Vec d, Measurable fun z : Vec d =>
        ENNReal.ofReal (Real.exp (-β' * euclideanSq (z - y) / (4 * τ))) := by
      intro y
      refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
      unfold euclideanSq dot
      fun_prop
    simp_rw [lintegral_const_mul _ (hEm _), hEz, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top hWy ENNReal.ofReal_lt_top
  calc ∫⁻ z, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG τ z y)) *
        ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y) / (4 * T)))
      ≤ ∫⁻ z, (V ^ (1 / 2 : ℝ) * ∫⁻ y, ENNReal.ofReal (A z y)) * V⁻¹ := lintegral_mono hstep
    _ = (V ^ (1 / 2 : ℝ) * ∫⁻ z, ∫⁻ y, ENNReal.ofReal (A z y)) * V⁻¹ := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hV0),
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVt)]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hVt) hAA) (ENNReal.inv_lt_top.2
          (pos_iff_ne_zero.2 hV0))

/-! ## The weak gradient of a weighted superposition -/

/-- **Weak gradient of a superposition, against a weight**: if `DF(ω, ·)` is the weak gradient of
`F(ω, ·)` in `ℝ^d` for `ρ`-a.e. `ω`, and `∫ |K| ∫ |F| w`, `∫ |K| ∫ |DF| w` are finite for a
positive continuous weight `w`, then `∫ K(ω) DF(ω, ·) dρ(ω)` is the weak gradient of
`∫ K(ω) F(ω, ·) dρ(ω)` (Fubini against each test function, which is bounded by a multiple of `w`).
The weight allows `K` bounded but not integrable (`hasWeakGradient_superposition` is the case
`w = 1`). -/
theorem hasWeakGradient_superposition_weighted {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [SFinite ρ] {K : Ω → ℝ} {F : Ω → Vec d → ℝ} {DF : Ω → Vec d → Vec d} {w : Vec d → ℝ}
    (hw : Continuous w) (hw0 : ∀ y, 0 < w y)
    (hK : Measurable K) (hF : Measurable (fun q : Ω × Vec d => F q.1 q.2))
    (hDF : Measurable (fun q : Ω × Vec d => DF q.1 q.2))
    (hKF : ∫⁻ ω, ‖K ω‖ₑ * (∫⁻ y, ‖F ω y‖ₑ * ENNReal.ofReal (w y)) ∂ρ < ⊤)
    (hKDF : ∫⁻ ω, ‖K ω‖ₑ *
      (∫⁻ y, ENNReal.ofReal (euclideanNorm (DF ω y)) * ENNReal.ofReal (w y)) ∂ρ < ⊤)
    (hgrad : ∀ᵐ ω ∂ρ, HasWeakGradient univ (F ω) (DF ω)) :
    HasWeakGradient univ (fun y => ∫ ω, K ω * F ω y ∂ρ)
      (fun y i => ∫ ω, K ω * DF ω y i ∂ρ) := by
  intro i
  have hwm : Measurable w := hw.measurable
  have hwinv : Continuous fun y => (w y)⁻¹ := hw.inv₀ fun y => (hw0 y).ne'
  have hDi : Measurable (fun q : Ω × Vec d => DF q.1 q.2 i) := (measurable_pi_apply i).comp hDF
  have hI : Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2 * w q.2) (ρ.prod volume) := by
    have hm : Measurable (fun q : Ω × Vec d => K q.1 * F q.1 q.2 * w q.2) :=
      ((hK.comp measurable_fst).mul hF).mul (hwm.comp measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    show ∫⁻ q, ‖K q.1 * F q.1 q.2 * w q.2‖ₑ ∂(ρ.prod volume) < ⊤
    rw [lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq ?_) hKF
    refine lintegral_congr fun ω => ?_
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_congr fun y => ?_
    dsimp only
    rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal (hw0 y).le, mul_assoc]
  have hJ : Integrable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i * w q.2) (ρ.prod volume) := by
    have hm : Measurable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i * w q.2) :=
      ((hK.comp measurable_fst).mul hDi).mul (hwm.comp measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    show ∫⁻ q, ‖K q.1 * DF q.1 q.2 i * w q.2‖ₑ ∂(ρ.prod volume) < ⊤
    rw [lintegral_prod _ hm.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hKDF
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_mono fun y => ?_
    dsimp only
    rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal (hw0 y).le, mul_assoc]
    gcongr
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_apply_le_euclideanNorm'' _ _)
  -- local integrability, through the weight
  have hloc : ∀ {H : Ω → Vec d → ℝ},
      Integrable (fun q : Ω × Vec d => K q.1 * H q.1 q.2 * w q.2) (ρ.prod volume) →
      LocallyIntegrableOn (fun y => ∫ ω, K ω * H ω y ∂ρ) univ volume := by
    intro H hH
    have h1 := (hH.integral_prod_right.locallyIntegrable).continuous_mul hwinv
    have e : (fun y => (w y)⁻¹ * ∫ ω, K ω * H ω y * w y ∂ρ) =
        fun y => ∫ ω, K ω * H ω y ∂ρ := by
      funext y
      rw [integral_mul_const, ← mul_assoc, mul_comm _ (∫ ω, K ω * H ω y ∂ρ), mul_assoc,
        inv_mul_cancel₀ (hw0 y).ne', mul_one]
    rw [e] at h1
    exact h1.locallyIntegrableOn _
  refine ⟨hloc hI, hloc (H := fun ω y => DF ω y i) hJ, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, -⟩ := hφ
  have hψc : Continuous (fun x => coordinateDerivative i φ x) :=
    continuous_coordinateDerivative (hφs.of_le (by simp)) i
  have hψ'c : Continuous (fun y => coordinateDerivative i φ y * (w y)⁻¹) := hψc.mul hwinv
  have hψ'cs : HasCompactSupport (fun y => coordinateDerivative i φ y * (w y)⁻¹) :=
    (hasCompactSupport_coordinateDerivative hφc i).mul_right
  obtain ⟨Cψ, hCψ⟩ := hψ'c.bounded_above_of_compact_support hψ'cs
  have hφ'c : Continuous (fun y => φ y * (w y)⁻¹) := hφs.continuous.mul hwinv
  have hφ'cs : HasCompactSupport (fun y => φ y * (w y)⁻¹) := hφc.mul_right
  obtain ⟨Cφ, hCφ⟩ := hφ'c.bounded_above_of_compact_support hφ'cs
  have hww : ∀ y, w y * (w y)⁻¹ = 1 := fun y => mul_inv_cancel₀ (hw0 y).ne'
  rw [Measure.restrict_univ]
  have h1 : Integrable (fun q : Ω × Vec d => K q.1 * F q.1 q.2 * coordinateDerivative i φ q.2)
      (ρ.prod volume) := by
    refine (hI.mul_bdd (hψ'c.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => hCψ q.2)).congr (Eventually.of_forall fun q => ?_)
    simp only []
    calc K q.1 * F q.1 q.2 * w q.2 * (coordinateDerivative i φ q.2 * (w q.2)⁻¹)
        = K q.1 * F q.1 q.2 * coordinateDerivative i φ q.2 * (w q.2 * (w q.2)⁻¹) := by ring
      _ = _ := by rw [hww, mul_one]
  have h2 : Integrable (fun q : Ω × Vec d => K q.1 * DF q.1 q.2 i * φ q.2) (ρ.prod volume) := by
    refine (hJ.mul_bdd (hφ'c.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => hCφ q.2)).congr (Eventually.of_forall fun q => ?_)
    simp only []
    calc K q.1 * DF q.1 q.2 i * w q.2 * (φ q.2 * (w q.2)⁻¹)
        = K q.1 * DF q.1 q.2 i * φ q.2 * (w q.2 * (w q.2)⁻¹) := by ring
      _ = _ := by rw [hww, mul_one]
  calc ∫ y, (∫ ω, K ω * F ω y ∂ρ) * coordinateDerivative i φ y
      = ∫ y, ∫ ω, K ω * F ω y * coordinateDerivative i φ y ∂ρ ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ ω, ∫ y, K ω * F ω y * coordinateDerivative i φ y ∂volume ∂ρ :=
        (integral_integral_swap (f := fun ω y => K ω * F ω y * coordinateDerivative i φ y)
          h1).symm
    _ = ∫ ω, -(∫ y, K ω * DF ω y i * φ y) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad] with ω hω
        have e := (hω i).2.2 φ ⟨hφs, hφc, subset_univ _⟩
        rw [Measure.restrict_univ] at e
        calc ∫ y, K ω * F ω y * coordinateDerivative i φ y
            = K ω * ∫ y, F ω y * coordinateDerivative i φ y := by
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only []
              ring
          _ = -∫ y, K ω * DF ω y i * φ y := by
              rw [e, mul_neg, ← integral_const_mul]
              congr 1
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              simp only []
              ring
    _ = -∫ ω, ∫ y, K ω * DF ω y i * φ y ∂volume ∂ρ := integral_neg _
    _ = -∫ y, (∫ ω, K ω * DF ω y i ∂ρ) * φ y := by
        rw [integral_integral_swap (f := fun ω y => K ω * DF ω y i * φ y) h2]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact integral_mul_const _ _


/-! ## The representation `∫ f·∇P̄ = ∫ u(t/2, z) W(z) dz` -/

/-- `M v · w = Σ_j v_j Σ_i M_ij w_i`. -/
theorem dot_mulVec_eq_sum_l910 (M : Mat d) (v w : Vec d) :
    dot (M.mulVec v) w = ∑ j, v j * ∑ i, M i j * w i := by
  simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- ROUTE DEVIATION (erratum L910-S2): Step 2 on the `z`-side, through this representation.

**The representation of Step 2**: for every coefficient field `a`, `t, s > 0`
and `x`, with `A` a matrix whose heat kernel gradient has a Gaussian bound,
`∫ (A − a(y))∇u(t, y)·∇P̄_A(s, x − y) dy = ∫ u(t/2, z) (∫ (A − a(y))∇ₓP(t/2, y, z)·∇P̄_A(s, x − y) dy) dz`.
From the semigroup identity `u(t, y) = ∫ P(t/2, y, z) u(t/2, z) dz` (the first equality of (9.29),
`semigroupSolution_semigroup`) and the symmetry (E.3), `∇u(t, ·) = ∫ u(t/2, z)∇_yP(t/2, z, ·) dz`
(`hasWeakGradient_superposition_weighted` and the uniqueness of weak gradients); then Fubini
(`|u(t/2, ·)| ≤ C t^{-1/2}`, `lintegral_lintegral_gradY_gauss_lt_top`), and `∇_yP(t/2, z, ·) =
∇ₓP(t/2, ·, z)` a.e. (`ae_gradX_eq_gradY`). -/
theorem integral_flux_eq_integral_semigroup (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Du : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG)
    (hDu : IsSolutionGradient (semigroupSolution g DyG) Du)
    (A : Mat d) {t s Cw β : ℝ} (ht : 0 < t) (hs : 0 < s) (hβ : 0 < β)
    (hw : ∀ w : Vec d, euclideanNorm (gradient (homogenizedHeatKernel A s) w) ≤
      Cw * Real.exp (-β * euclideanSq w / (4 * s)))
    (a : CoefficientField d Λ) (x : Vec d) :
    ∫ y, dot ((A - a y).mulVec (Du a t y)) (gradient (homogenizedHeatKernel A s) (x - y)) =
      ∫ z, semigroupSolution g DyG a (t / 2) z *
        ∫ y, dot ((A - a y).mulVec (DxG a (t / 2) y z))
          (gradient (homogenizedHeatKernel A s) (x - y)) := by
  set τ : ℝ := t / 2 with hτdef
  have hτ : 0 < τ := by positivity
  set u : Vec d → ℝ := fun z => semigroupSolution g DyG a τ z with hudef
  obtain ⟨Mu, hMu0, hMu⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  set M : ℝ := Mu / Real.sqrt τ with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hub : ∀ z, |u z| ≤ M := fun z => hMu P g G DxG DyG hD a τ hτ z
  have hum : Measurable u :=
    (measurable_semigroupSolution_uncurry hD τ).comp (measurable_id.prodMk measurable_const)
  have hGm : Measurable (fun q : Vec d × Vec d => G a τ q.1 q.2) :=
    hD.measurable_green.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2) :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hDm : Measurable (fun q : Vec d × Vec d => DyG a τ q.1 q.2) :=
    hm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  set W : Vec d → ℝ := fun y => Real.exp (-β * euclideanSq (x - y) / (4 * s)) with hWdef
  have hWc : Continuous W := by
    simp only [hWdef]
    unfold euclideanSq dot
    fun_prop
  have hW0 : ∀ y, 0 < W y := fun y => Real.exp_pos _
  have hWint : ∫⁻ y, ENNReal.ofReal (W y) < ⊤ := by
    simp only [hWdef]
    simp_rw [euclideanSq_sub_comm_l910 x]
    rw [SemigroupRegularity.lintegral_exp_neg_euclideanSq_sub hβ hs x]
    exact ENNReal.ofReal_lt_top
  have hGL := lintegral_lintegral_gradY_gauss_lt_top hE1 hΛ (hD.green a) hm (hD.sliceGradY a)
    hτ hβ hs x
  -- the semigroup identity with the symmetry
  have hR1 : semigroupSolution g DyG a t = fun y => ∫ z, u z * G a τ z y := by
    funext y
    have h := SemigroupRegularity.semigroupSolution_semigroup hE1 hD a hτ
      (by rw [hτdef]; linarith : τ < t) y
    rw [h, show t - τ = τ by rw [hτdef]; ring]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hudef]
    rw [(hD.green a).symm τ hτ y z, mul_comm]
  -- the weak gradient of the superposition
  have hKF : ∫⁻ z, ‖u z‖ₑ * (∫⁻ y, ‖G a τ z y‖ₑ * ENNReal.ofReal (W y)) < ⊤ := by
    have hsw : Measurable (Function.uncurry fun (z y : Vec d) =>
        ‖G a τ z y‖ₑ * ENNReal.ofReal (W y)) := by
      rw [Function.uncurry_def]
      exact hGm.enorm.mul (ENNReal.measurable_ofReal.comp (hWc.measurable.comp measurable_snd))
    calc ∫⁻ z, ‖u z‖ₑ * (∫⁻ y, ‖G a τ z y‖ₑ * ENNReal.ofReal (W y))
        ≤ ∫⁻ z, ENNReal.ofReal M * (∫⁻ y, ‖G a τ z y‖ₑ * ENNReal.ofReal (W y)) := by
          refine lintegral_mono fun z => mul_le_mul_of_nonneg_right ?_ zero_le
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hub z)
      _ = ENNReal.ofReal M * ∫⁻ z, ∫⁻ y, ‖G a τ z y‖ₑ * ENNReal.ofReal (W y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal (W y) := by
          congr 1
          rw [lintegral_lintegral_swap hsw.aemeasurable]
          refine lintegral_congr fun y => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          simp_rw [Real.enorm_eq_ofReal_abs]
          rw [(hD.green a).mass_fst τ hτ y, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWint
  have hKDF : ∫⁻ z, ‖u z‖ₑ * (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a τ z y)) *
      ENNReal.ofReal (W y)) < ⊤ := by
    calc ∫⁻ z, ‖u z‖ₑ * (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a τ z y)) *
          ENNReal.ofReal (W y))
        ≤ ∫⁻ z, ENNReal.ofReal M * (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a τ z y)) *
          ENNReal.ofReal (W y)) := by
          refine lintegral_mono fun z => mul_le_mul_of_nonneg_right ?_ zero_le
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hub z)
      _ = ENNReal.ofReal M * ∫⁻ z, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a τ z y)) *
          ENNReal.ofReal (W y) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGL
  have hWG := hasWeakGradient_superposition_weighted (ρ := volume) (K := u)
    (F := fun z y => G a τ z y) (DF := fun z y => DyG a τ z y) hWc hW0 hum hGm hDm hKF hKDF
    (Eventually.of_forall fun z => hD.sliceGradY a τ hτ z)
  have hrep : ∀ᵐ y ∂(volume : Measure (Vec d)),
      Du a t y = fun i => ∫ z, u z * DyG a τ z y i := by
    have h1 := (hDu.1 a).2 t ht
    rw [hR1] at h1
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ h1 hWG] with y hy
    exact hy (mem_univ y)
  -- the pairing, one component at a time
  set wv : Vec d → Vec d := fun y => gradient (homogenizedHeatKernel A s) (x - y) with hwvdef
  set b : Fin d → Vec d → ℝ := fun j y => ∑ i, (A - a y) i j * wv y i with hbdef
  set cA : ℝ := ∑ i, ∑ j, |A i j| with hcAdef
  have hcA0 : 0 ≤ cA := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hAij : ∀ i j, |A i j| ≤ cA := fun i j =>
    (Finset.single_le_sum (f := fun j => |A i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hCw : 0 ≤ Cw := by
    have h := (Real.sqrt_nonneg _).trans (hw 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set cb : ℝ := d * ((cA + Λ) * Cw) with hcbdef
  have hcb : 0 ≤ cb := by
    have : 0 ≤ cA + Λ := by linarith
    positivity
  have hbb : ∀ j y, |b j y| ≤ cb * W y := by
    intro j y
    calc |b j y| ≤ ∑ i, |(A - a y) i j * wv y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (cA + Λ) * (Cw * W y) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, Matrix.sub_apply]
          refine mul_le_mul ((abs_sub _ _).trans (add_le_add (hAij i j)
            (abs_coefficient_entry_le a y i j))) ((abs_apply_le_euclideanNorm'' _ _).trans
              (hw _)) (abs_nonneg _) (by linarith)
      _ = cb * W y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcbdef]
          ring
  have hwvm : ∀ i, Measurable fun y => wv y i := by
    intro i
    have h0 := measurable_gradient_homogenizedHeatKernel_comp (τ := fun _ => s)
      continuous_const (fun _ => hs) A
    have h1 : Measurable (gradient (homogenizedHeatKernel A s)) :=
      h0.comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
    exact (measurable_pi_apply i).comp (h1.comp (measurable_const.sub measurable_id))
  have hbm : ∀ j, AEStronglyMeasurable (b j) volume := by
    intro j
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (aestronglyMeasurable_const.sub (a.locally_integrable i j).aestronglyMeasurable).mul
        (hwvm i).aestronglyMeasurable
  have hgint : Integrable (fun q : Vec d × Vec d =>
      M * cb * (euclideanNorm (DyG a τ q.1 q.2) * W q.2)) (volume.prod volume) := by
    have hhm : Measurable fun q : Vec d × Vec d => euclideanNorm (DyG a τ q.1 q.2) * W q.2 :=
      (continuous_euclideanNorm_vec.measurable.comp hDm).mul (hWc.measurable.comp measurable_snd)
    refine Integrable.const_mul ⟨hhm.aestronglyMeasurable, ?_⟩ _
    show ∫⁻ q, ‖euclideanNorm (DyG a τ q.1 q.2) * W q.2‖ₑ ∂(volume.prod volume) < ⊤
    rw [lintegral_prod _ hhm.enorm.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => lintegral_congr fun y => ?_)) hGL
    dsimp only
    rw [Real.enorm_eq_ofReal (mul_nonneg (euclideanNorm_nonneg _) (hW0 y).le),
      ENNReal.ofReal_mul (euclideanNorm_nonneg _)]
  have hΦ : ∀ j, Integrable (fun q : Vec d × Vec d => u q.1 * DyG a τ q.1 q.2 j * b j q.2)
      (volume.prod volume) := by
    intro j
    refine hgint.mono' ((((hum.comp measurable_fst).mul
      ((measurable_pi_apply j).comp hDm)).aestronglyMeasurable).mul (hbm j).comp_snd)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |u q.1| * |DyG a τ q.1 q.2 j| * |b j q.2|
        ≤ M * euclideanNorm (DyG a τ q.1 q.2) * (cb * W q.2) :=
          mul_le_mul (mul_le_mul (hub _) (abs_apply_le_euclideanNorm'' _ _) (abs_nonneg _) hM0)
            (hbb _ _) (abs_nonneg _) (mul_nonneg hM0 (Real.sqrt_nonneg _))
      _ = M * cb * (euclideanNorm (DyG a τ q.1 q.2) * W q.2) := by ring
  calc ∫ y, dot ((A - a y).mulVec (Du a t y)) (wv y)
      = ∫ y, ∑ j, ∫ z, u z * DyG a τ z y j * b j y := by
        refine integral_congr_ae ?_
        filter_upwards [hrep] with y hy
        rw [dot_mulVec_eq_sum_l910, hy]
        exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
    _ = ∑ j, ∫ y, ∫ z, u z * DyG a τ z y j * b j y :=
        integral_finsetSum _ fun j _ => (hΦ j).integral_prod_right
    _ = ∑ j, ∫ z, ∫ y, u z * DyG a τ z y j * b j y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (integral_integral_swap (f := fun z y => u z * DyG a τ z y j * b j y)
          (hΦ j)).symm
    _ = ∫ z, ∑ j, ∫ y, u z * DyG a τ z y j * b j y :=
        (integral_finsetSum _ fun j _ => (hΦ j).integral_prod_left).symm
    _ = ∫ z, u z * ∫ y, dot ((A - a y).mulVec (DxG a τ y z)) (wv y) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun j => (hΦ j).prod_right_ae] with z hz
        rw [← integral_finsetSum _ fun j _ => hz j, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_gradX_eq_gradY hD a hτ z] with y hy
        rw [hy, dot_mulVec_eq_sum_l910, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
end QSH
