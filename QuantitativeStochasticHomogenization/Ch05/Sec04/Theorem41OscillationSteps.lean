import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.HomogenizedBoundsFromAverages
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds

/-!
# Theorem 4.1, (4.6): the deterministic steps of the multiscale Poincaré argument

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.1, Step 2, (4.131)-(4.135), for a fixed coefficient field. Let `φ` be a
potential with weak gradient `g` satisfying the hypotheses of the heat calculus, `R ≥ 1`,
`c = (φ ∗ Φ_R)(0)` and `f = φ - c`. Lemma 4.19 at `σ = 1` gives (4.131); the three terms of its
right side are bounded here by integrals that are random variables in the proof of (4.6):

* the first term, by (4.133) and Jensen's inequality on `[0, 1]`, by
  `∫∫ Ψ_R(y) |y|² |∇φ ∗ Φ_R(τy)|² dy dτ` (`lintegral_first_le`);
* the small scales `t ∈ (0, 1]`, by Jensen's inequality and `Ψ_R ∗ Φ(t) ≤ C Ψ_R`
  (`lintegral_expMask_mul_heatSmooth_sq_le`), by `C ∫ Ψ_R |∇φ|²`, and then, since
  `Ψ_R ≤ κ⁻¹ Ψ_R ∗ Φ(1)` for `R ≥ 1`, by `C ∫ Ψ_R(x) ∫ Φ_{x,1} |e + ∇φ|² dx + C`
  (`lintegral_small_le`);
* the large scales `t ∈ [1, R²]`, written as `∫∫ Ψ_R(y) |∇φ ∗ Φ_{√t}(y)|² dy dt`
  (`lintegral_large_eq`).

The weights are compared with `W_R(y) = Ψ_R(y)(1 + |y|²/R²) = R^{-d} h(y/R)`,
`h(z) = e^{-|z|}(1 + |z|²)`, whose integral does not depend on `R` (`integral_oscWeight`).
Finally `Ψ_R ≥ e^{-2} R^{-2}` on the Euclidean ball `B_R` (`d = 2`) turns (4.135) into a bound on
`⨍_{B_R} |φ - (φ ∗ Φ_R)(0)|²` (`ballOscillation_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weight `W_R` -/

/-- The profile `h(z) = e^{-|z|}(1 + |z|²)`. -/
def oscProfile (z : Vec d) : ℝ := Real.exp (-euclideanNorm z) * (1 + euclideanNorm z ^ 2)

/-- The weight `W_R(y) = Ψ_R(y)(1 + |y|²/R²)`, which dominates `Ψ_R` and `R^{-2} Ψ_R |y|²`. -/
def oscWeight (d : ℕ) (R : ℝ) (y : Vec d) : ℝ :=
  expMask d R y * (1 + euclideanNorm y ^ 2 / R ^ 2)

theorem oscProfile_pos (z : Vec d) : 0 < oscProfile z := by
  unfold oscProfile
  positivity

theorem continuous_oscProfile : Continuous (oscProfile (d := d)) := by
  unfold oscProfile
  have h := continuous_euclideanNorm_weight (d := d)
  fun_prop

/-- `h(z) ≤ (d + 3)! e (1 + ‖z‖)^{-(d+1)}`. -/
theorem oscProfile_le (z : Vec d) :
    oscProfile z ≤ ((d + 3).factorial * Real.exp 1) * (1 + ‖z‖) ^ (-((d : ℝ) + 1)) := by
  set u := euclideanNorm z with hu
  have hu0 : 0 ≤ u := euclideanNorm_nonneg z
  set v := 1 + u with hv
  have hv0 : 0 < v := by positivity
  have hn : ‖z‖ ≤ u := norm_le_euclideanNorm z
  have hpow : v ^ (-((d : ℝ) + 1)) ≤ (1 + ‖z‖) ^ (-((d : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hvn : v ^ (-((d : ℝ) + 1)) = (v ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hv0.le, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have h2 : v ^ (d + 3) ≤ (d + 3).factorial * Real.exp v := by
    have := Real.pow_div_factorial_le_exp (x := v) hv0.le (d + 3)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h3 : Real.exp v = Real.exp 1 * Real.exp u := by rw [← Real.exp_add]
  have key : Real.exp (-u) * (1 + u ^ 2) * v ^ (d + 1) ≤ (d + 3).factorial * Real.exp 1 := by
    calc Real.exp (-u) * (1 + u ^ 2) * v ^ (d + 1)
        ≤ Real.exp (-u) * v ^ (d + 3) := by
          rw [mul_assoc]
          gcongr
          calc (1 + u ^ 2) * v ^ (d + 1) ≤ v ^ 2 * v ^ (d + 1) := by
                gcongr
                nlinarith
            _ = v ^ (d + 3) := by ring
      _ ≤ Real.exp (-u) * ((d + 3).factorial * (Real.exp 1 * Real.exp u)) := by
          gcongr
          rw [← h3]
          exact h2
      _ = (d + 3).factorial * Real.exp 1 * (Real.exp (-u) * Real.exp u) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [hvn, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact key

theorem integrable_oscProfile : Integrable (oscProfile (d := d)) := by
  have hr : ((Module.finrank ℝ (Vec d) : ℕ) : ℝ) < (d : ℝ) + 1 := by
    rw [Module.finrank_fin_fun]
    linarith
  refine ((integrable_one_add_norm hr).const_mul ((d + 3).factorial * Real.exp 1)).mono'
    continuous_oscProfile.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (oscProfile_pos z)]
  exact oscProfile_le z

/-- The constant `K_h = ∫ h`. -/
def oscMass (d : ℕ) : ℝ := ∫ z, oscProfile (d := d) z

theorem oscMass_pos : 0 < oscMass d := by
  refine (integral_pos_iff_support_of_nonneg (fun z => (oscProfile_pos z).le)
    integrable_oscProfile).mpr ?_
  rw [eq_univ_of_forall fun z => Function.mem_support.mpr (oscProfile_pos z).ne']
  exact isOpen_univ.measure_pos volume univ_nonempty

theorem oscWeight_eq {R : ℝ} (hR : 0 < R) (y : Vec d) :
    oscWeight d R y = R ^ (-(d : ℝ)) * oscProfile (R⁻¹ • y) := by
  unfold oscWeight oscProfile expMask
  rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 : -euclideanNorm y / R = -(R⁻¹ * euclideanNorm y) := by ring
  have h2 : euclideanNorm y ^ 2 / R ^ 2 = (R⁻¹ * euclideanNorm y) ^ 2 := by
    rw [mul_pow, inv_pow, div_eq_inv_mul]
  rw [h1, h2]
  ring

theorem oscWeight_pos {R : ℝ} (hR : 0 < R) (y : Vec d) : 0 < oscWeight d R y := by
  unfold oscWeight
  have := expMask_pos hR y
  positivity

theorem continuous_oscWeight (R : ℝ) : Continuous (oscWeight d R) := by
  unfold oscWeight
  have h1 := continuous_expMask (d := d) R
  have h2 := continuous_euclideanNorm_weight (d := d)
  fun_prop

theorem integrable_oscWeight {R : ℝ} (hR : 0 < R) : Integrable (oscWeight d R) := by
  have h := (integrable_oscProfile (d := d).comp_smul (inv_ne_zero hR.ne')).const_mul
    (R ^ (-(d : ℝ)))
  exact h.congr (Eventually.of_forall fun y => (oscWeight_eq hR y).symm)

/-- `∫ W_R = ∫ h` for every `R > 0`. -/
theorem integral_oscWeight {R : ℝ} (hR : 0 < R) : ∫ y, oscWeight d R y = oscMass d := by
  simp_rw [oscWeight_eq hR]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hR.le,
    Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_mul, oscMass]

theorem expMask_le_oscWeight {R : ℝ} (hR : 0 < R) (y : Vec d) :
    expMask d R y ≤ oscWeight d R y := by
  unfold oscWeight
  have := expMask_pos hR y
  have : 0 ≤ euclideanNorm y ^ 2 / R ^ 2 := by positivity
  nlinarith

theorem expMask_mul_sq_le_oscWeight {R : ℝ} (hR : 0 < R) (y : Vec d) :
    expMask d R y * euclideanNorm y ^ 2 ≤ R ^ 2 * oscWeight d R y := by
  unfold oscWeight
  have := expMask_pos hR y
  have hR2 : R ^ 2 * (1 + euclideanNorm y ^ 2 / R ^ 2) = R ^ 2 + euclideanNorm y ^ 2 := by
    field_simp
  calc expMask d R y * euclideanNorm y ^ 2 ≤ expMask d R y * (R ^ 2 + euclideanNorm y ^ 2) := by
        gcongr
        nlinarith
    _ = _ := by rw [← hR2]; ring

/-! ## Measurability of Gaussian averages of a measurable family -/

theorem measurable_heatKernel_uncurry {α : Type*} [MeasurableSpace α] {X : α → Vec d}
    (hX : Measurable X) {ρ : α → ℝ} (hρ : Measurable ρ) :
    Measurable (fun q : α × Vec d => heatKernel (X q.1) (ρ q.1) q.2) := by
  unfold heatKernel euclideanHeatKernel euclideanSq dot
  fun_prop

/-- `p ↦ ∫ Φ_{X(p), ρ(p)} G(p)` is measurable for a jointly measurable family `G`. -/
theorem measurable_integral_heatKernel_smul {α : Type*} [MeasurableSpace α]
    {G : α → Vec d → Vec d} (hG : Measurable (Function.uncurry G)) {X : α → Vec d}
    (hX : Measurable X) {ρ : α → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p => ∫ z, heatKernel (X p) (ρ p) z • G p z) := by
  have hk := measurable_heatKernel_uncurry hX hρ
  have hf : StronglyMeasurable (fun q : α × Vec d => heatKernel (X q.1) (ρ q.1) q.2 • G q.1 q.2) :=
    (hk.smul hG).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

/-- `p ↦ ∫ Φ_{X(p), ρ(p)} F(p)` is measurable for a jointly measurable scalar family `F`. -/
theorem measurable_integral_heatKernel_mul {α : Type*} [MeasurableSpace α]
    {F : α → Vec d → ℝ} (hF : Measurable (Function.uncurry F)) {X : α → Vec d}
    (hX : Measurable X) {ρ : α → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p => ∫ z, heatKernel (X p) (ρ p) z * F p z) := by
  have hk := measurable_heatKernel_uncurry hX hρ
  have hf : StronglyMeasurable (fun q : α × Vec d => heatKernel (X q.1) (ρ q.1) q.2 * F q.1 q.2) :=
    (hk.mul hF).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

/-! ## Elementary facts -/


theorem integrable_expMask {R : ℝ} (hR : 0 < R) : Integrable (expMask d R) := by
  refine (integrable_oscWeight hR).mono' (continuous_expMask R).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (expMask_pos hR y)]
  exact expMask_le_oscWeight hR y

/-! ## The potential minus a constant -/

namespace HeatCalculusData

variable {φ : Vec d → ℝ} {g : Vec d → Vec d}

/-- `φ - c` satisfies the hypotheses of the heat calculus with the same gradient. -/
theorem sub_const (H : HeatCalculusData φ g) (c : ℝ) : HeatCalculusData (fun y => φ y - c) g where
  weak_gradient := hasWeakGradient_sub_const _ H.weak_gradient c
  memLp_ball R hR := (H.memLp_ball R hR).sub (memLp_const c)
  lintegral_expMask_lt_top R hR := by
    have h := lintegral_expMask_mul_sq_le_two_mul_add hR (u := fun y => φ y - c) (v := φ)
      (w := fun _ => -c) H.aestronglyMeasurable (fun y => by ring)
    refine h.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp)
      (H.lintegral_expMask_lt_top R hR), ENNReal.mul_lt_top (by simp) ?_⟩)
    exact ((integrable_expMask hR).mul_const ((-c) ^ 2)).lintegral_lt_top
  integrable_grad := H.integrable_grad

/-- `(Φ(R²) ∗ (φ - c))(y) = ∫ Φ_{y,R} φ - c`. -/
theorem heatSmooth_sub_const (H : HeatCalculusData φ g) {R : ℝ} (hR : 0 < R) (c : ℝ)
    (y : Vec d) :
    heatSmooth (R ^ 2) (fun z => φ z - c) y = (∫ z, heatKernel y R z * φ z) - c := by
  rw [← integral_heatKernel_mul_eq_heatSmooth]
  simp_rw [mul_sub]
  rw [integral_sub (H.integrable_heatKernel_mul y hR) ((integrable_heatKernel y hR).mul_const c),
    integral_mul_const, integral_heatKernel y hR, one_mul]

/-- The Gaussian average of the gradient is continuous in the centre. -/
theorem continuous_integral_heatKernel_smul (H : HeatCalculusData φ g) {R : ℝ} (hR : 0 < R) :
    Continuous (fun x => ∫ z, heatKernel x R z • g z) := by
  have e : (fun x => ∫ z, heatKernel x R z • g z) = gradient (heatSmooth (R ^ 2) φ) :=
    funext fun x => (H.gradient_heatAverage hR x).symm
  rw [e]
  exact H.continuous_gradient_heatSmooth (by positivity)

/-! ## The first term of (4.131) -/

/-- **The first term of (4.131)**, by (4.133) and Jensen's inequality on `[0, 1]`:
`∫ Ψ_R |(φ ∗ Φ_R)(y) - (φ ∗ Φ_R)(0)|² ≤ ∫∫ Ψ_R(y) |y|² |∇φ ∗ Φ_R(τy)|² dy dτ`. -/
theorem lintegral_first_le (H : HeatCalculusData φ g) (hgm : Measurable g) {R : ℝ}
    (hR : 0 < R) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y *
        heatSmooth (R ^ 2) (fun z => φ z - ∫ w, heatKernel 0 R w * φ w) y ^ 2) ≤
      ∫⁻ p, ENNReal.ofReal (expMask d R p.1 * euclideanNorm p.1 ^ 2 *
        euclideanNorm (∫ z, heatKernel (p.2 • p.1 + (1 - p.2) • (0 : Vec d)) R z • g z) ^ 2)
        ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hA : Measurable (fun p : Vec d × ℝ =>
      ∫ z, heatKernel (p.2 • p.1 + (1 - p.2) • (0 : Vec d)) R z • g z) :=
    measurable_integral_heatKernel_smul (G := fun _ z => g z) (hgm.comp measurable_snd)
      (by fun_prop) measurable_const
  have hmeas : Measurable (fun p : Vec d × ℝ => ENNReal.ofReal (expMask d R p.1 *
      euclideanNorm p.1 ^ 2 *
      euclideanNorm (∫ z, heatKernel (p.2 • p.1 + (1 - p.2) • (0 : Vec d)) R z • g z) ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((continuous_expMask R).measurable.comp measurable_fst).mul
      ((measurable_euclideanNorm.comp measurable_fst).pow_const 2)).mul
      ((measurable_euclideanNorm.comp hA).pow_const 2)
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_mono fun y => ?_
  set F : ℝ → ℝ := fun τ =>
    euclideanNorm (∫ z, heatKernel (τ • y + (1 - τ) • (0 : Vec d)) R z • g z) with hFdef
  have hFc : Continuous F :=
    continuous_euclideanNorm_weight.comp ((H.continuous_integral_heatKernel_smul hR).comp
      (by fun_prop))
  have hP := (expMask_pos hR y).le
  have h433 := H.abs_heatAverage_sub_le hR 0 y
  rw [sub_zero] at h433
  have hsq : heatSmooth (R ^ 2) (fun z => φ z - ∫ w, heatKernel 0 R w * φ w) y ^ 2 ≤
      euclideanNorm y ^ 2 * ∫ τ in (0 : ℝ)..1, F τ ^ 2 := by
    rw [H.heatSmooth_sub_const hR, ← sq_abs]
    calc |(∫ z, heatKernel y R z * φ z) - ∫ w, heatKernel 0 R w * φ w| ^ 2
        ≤ (euclideanNorm y * ∫ τ in (0 : ℝ)..1, F τ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h433 2
      _ = euclideanNorm y ^ 2 * (∫ τ in (0 : ℝ)..1, F τ) ^ 2 := by ring
      _ ≤ euclideanNorm y ^ 2 * ∫ τ in (0 : ℝ)..1, F τ ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_intervalIntegral_le hFc) (sq_nonneg _)
  calc ENNReal.ofReal (expMask d R y *
        heatSmooth (R ^ 2) (fun z => φ z - ∫ w, heatKernel 0 R w * φ w) y ^ 2)
      ≤ ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * ∫ τ in (0 : ℝ)..1, F τ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq hP
    _ = ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * F τ ^ 2) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
        refine ofReal_integral_eq_lintegral_ofReal
          (((hFc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
          (Eventually.of_forall fun τ => by positivity)

/-! ## The small scales -/

/-- **(4.134), first step**: for `R ≥ 1`,
`∫₀¹ ∫ Ψ_R |∇(Φ(t) ∗ (φ - c))|² ≤ 2^{d/2} e² ∫ Ψ_R |∇φ|²`, by Jensen's inequality and the weight
under the heat flow. -/
theorem lintegral_small_le (H : HeatCalculusData φ g) {R : ℝ} (hR : 1 ≤ R) (c : ℝ) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (expMask d R y *
        ∑ j, coordinateDerivative j (heatSmooth t (fun z => φ z - c)) y ^ 2) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (g y)) := by
  have hR0 : 0 < R := by linarith
  have Hf := H.sub_const c
  set CJ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hCJ
  have hCJ0 : 0 < CJ := by positivity
  have hgj : ∀ j : Fin d, AEMeasurable (fun y => ENNReal.ofReal (expMask d R y * g y j ^ 2)) :=
    fun j => (((continuous_expMask R).aemeasurable.mul
      ((H.aestronglyMeasurable_grad j).aemeasurable.pow_const 2))).ennreal_ofReal
  have hsum : ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (g y)) =
      ∑ j, ∫⁻ y, ENNReal.ofReal (expMask d R y * g y j ^ 2) := by
    rw [← lintegral_finsetSum' _ fun j _ => hgj j]
    refine lintegral_congr fun y => ?_
    have hP := (expMask_pos hR0 y).le
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
    simp only [euclideanSq, dot, pow_two]
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (expMask d R y *
        ∑ j, coordinateDerivative j (heatSmooth t (fun z => φ z - c)) y ^ 2)
      ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal CJ *
          ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (g y)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have htR : t ≤ R ^ 2 := by nlinarith [ht.2]
        have hmj : ∀ j : Fin d, AEMeasurable (fun y => ENNReal.ofReal
            (expMask d R y * heatSmooth t (fun z => g z j) y ^ 2)) := fun j =>
          (((continuous_expMask R).mul ((H.continuous_heatSmooth_grad ht.1 j).pow 2)).measurable
            |> ENNReal.measurable_ofReal.comp).aemeasurable
        calc ∫⁻ y, ENNReal.ofReal (expMask d R y *
              ∑ j, coordinateDerivative j (heatSmooth t (fun z => φ z - c)) y ^ 2)
            = ∑ j, ∫⁻ y, ENNReal.ofReal
                (expMask d R y * heatSmooth t (fun z => g z j) y ^ 2) := by
              rw [← lintegral_finsetSum' _ fun j _ => hmj j]
              refine lintegral_congr fun y => ?_
              have hP := (expMask_pos hR0 y).le
              rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
              simp only [Hf.coordinateDerivative_heatSmooth ht.1]
          _ ≤ ∑ j, ENNReal.ofReal CJ * ∫⁻ y, ENNReal.ofReal (expMask d R y * g y j ^ 2) := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * g y j ^ 2) < ⊤
              · exact lintegral_expMask_mul_heatSmooth_sq_le ht.1 hR0 htR
                  (H.aestronglyMeasurable_grad j) hfin
              · rw [not_lt, top_le_iff] at hfin
                rw [hfin, ENNReal.mul_top (by simpa using hCJ0)]
                exact le_top
          _ = _ := by rw [← Finset.mul_sum, hsum]
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- `∫ Ψ_R |g|² ≤ 2 ∫ Ψ_R |e + g|² + 2 ∫ h` for `|e| ≤ 1`. -/
theorem lintegral_grad_le (hgm : Measurable g) {R : ℝ} (hR : 0 < R) {e : Vec d}
    (he : euclideanSq e ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (g y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (e + g y))) +
        2 * ENNReal.ofReal (oscMass d) := by
  have hGm : Measurable (fun y => euclideanSq (e + g y)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_const.add hgm)).mul
        ((measurable_pi_apply i).comp (measurable_const.add hgm))
  have hm : AEMeasurable (fun y => ENNReal.ofReal (expMask d R y * euclideanSq (e + g y))) :=
    (((continuous_expMask R).measurable.mul hGm).ennreal_ofReal).aemeasurable
  have hW : ∫⁻ y, ENNReal.ofReal (expMask d R y) ≤ ENNReal.ofReal (oscMass d) := by
    rw [← integral_oscWeight hR, ofReal_integral_eq_lintegral_ofReal (integrable_oscWeight hR)
      (Eventually.of_forall fun y => (oscWeight_pos hR y).le)]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (expMask_le_oscWeight hR y)
  calc ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (g y))
      ≤ ∫⁻ y, (2 * ENNReal.ofReal (expMask d R y * euclideanSq (e + g y)) +
          2 * ENNReal.ofReal (expMask d R y)) := by
        refine lintegral_mono fun y => ?_
        have hP := (expMask_pos hR y).le
        have h1 := euclideanSq_sub_le (e + g y) e
        rw [add_sub_cancel_left] at h1
        have hn := euclideanSq_nonneg (e + g y)
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left h1 hP, mul_le_mul_of_nonneg_left he hP]
    _ = 2 * (∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (e + g y))) +
          2 * ∫⁻ y, ENNReal.ofReal (expMask d R y) := by
        rw [lintegral_add_left' (hm.const_mul 2), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ _ := by gcongr

end HeatCalculusData

/-! ## `Ψ_R ≤ κ⁻¹ Ψ_R ∗ Φ(1)` -/

/-- `κ = ∫ Φ(1, z) e^{-|z|} dz`. -/
def expHeatMass (d : ℕ) : ℝ := ∫ z : Vec d, euclideanHeatKernel 1 z * Real.exp (-euclideanNorm z)

theorem integrable_expHeat : Integrable (fun z : Vec d =>
    euclideanHeatKernel 1 z * Real.exp (-euclideanNorm z)) := by
  refine (integrable_euclideanHeatKernel (d := d) one_pos).mono'
    ((continuous_euclideanHeatKernel_weight 1).mul
      (Real.continuous_exp.comp continuous_euclideanNorm_weight.neg)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have h0 := euclideanHeatKernel_nonneg (d := d) zero_le_one z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
  calc euclideanHeatKernel 1 z * Real.exp (-euclideanNorm z) ≤ euclideanHeatKernel 1 z * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (euclideanNorm_nonneg z))) h0
    _ = _ := mul_one _

theorem expHeatMass_pos : 0 < expHeatMass d := by
  refine (integral_pos_iff_support_of_nonneg (fun z => mul_nonneg
    (euclideanHeatKernel_nonneg zero_le_one z) (Real.exp_pos _).le) integrable_expHeat).mpr ?_
  have hpos : ∀ z : Vec d, 0 < euclideanHeatKernel 1 z * Real.exp (-euclideanNorm z) := fun z => by
    unfold euclideanHeatKernel
    positivity
  rw [eq_univ_of_forall fun z => Function.mem_support.mpr (hpos z).ne']
  exact isOpen_univ.measure_pos volume univ_nonempty

/-- `κ Ψ_R(y) ≤ ∫ Ψ_R(x) Φ_{x,1}(y) dx` for `R ≥ 1`. -/
theorem ofReal_expHeatMass_mul_le {R : ℝ} (hR : 1 ≤ R) (y : Vec d) :
    ENNReal.ofReal (expHeatMass d * expMask d R y) ≤
      ∫⁻ x, ENNReal.ofReal (expMask d R x * heatKernel x 1 y) := by
  have hR0 : 0 < R := by linarith
  have hP := (expMask_pos hR0 y).le
  have hκ : ENNReal.ofReal (expHeatMass d) = ∫⁻ x, ENNReal.ofReal
      (euclideanHeatKernel 1 (y - x) * Real.exp (-euclideanNorm (y - x))) := by
    rw [expHeatMass, ofReal_integral_eq_lintegral_ofReal integrable_expHeat
      (Eventually.of_forall fun z => mul_nonneg (euclideanHeatKernel_nonneg zero_le_one z)
        (Real.exp_pos _).le)]
    exact (lintegral_sub_left_eq_self (fun z : Vec d => ENNReal.ofReal
      (euclideanHeatKernel 1 z * Real.exp (-euclideanNorm z))) y).symm
  rw [mul_comm, ENNReal.ofReal_mul hP, hκ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul hP]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 := euclideanHeatKernel_nonneg (d := d) zero_le_one (y - x)
  have hle : expMask d R y * Real.exp (-euclideanNorm (y - x)) ≤ expMask d R x := by
    have h1 := expMask_le_mul_exp hR0 x y
    have h2 : Real.exp (euclideanNorm (x - y) / R) ≤ Real.exp (euclideanNorm (y - x)) := by
      rw [euclideanNorm_sub_comm_weight]
      exact Real.exp_le_exp.mpr (div_le_self (euclideanNorm_nonneg _) hR)
    have h3 := mul_le_mul_of_nonneg_left h2 (expMask_pos hR0 x).le
    calc expMask d R y * Real.exp (-euclideanNorm (y - x))
        ≤ expMask d R x * Real.exp (euclideanNorm (y - x)) * Real.exp (-euclideanNorm (y - x)) :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_pos _).le
      _ = expMask d R x := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hk : heatKernel x 1 y = euclideanHeatKernel 1 (y - x) := by
    simp only [heatKernel, one_pow]
  rw [hk]
  calc expMask d R y * (euclideanHeatKernel 1 (y - x) * Real.exp (-euclideanNorm (y - x)))
      = expMask d R y * Real.exp (-euclideanNorm (y - x)) * euclideanHeatKernel 1 (y - x) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle h0

/-- **(4.134), second step**: for `R ≥ 1` and `G` measurable,
`∫ Ψ_R G ≤ κ⁻¹ ∫ Ψ_R(x) ∫ Φ_{x,1} G dx`. -/
theorem lintegral_expMask_mul_le {R : ℝ} (hR : 1 ≤ R) {G : Vec d → ℝ} (hG : Measurable G) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * G y) ≤ ENNReal.ofReal (expHeatMass d)⁻¹ *
      ∫⁻ x, ENNReal.ofReal (expMask d R x) * ∫⁻ y, ENNReal.ofReal (heatKernel x 1 y * G y) := by
  have hR0 : 0 < R := by linarith
  have hκ := expHeatMass_pos (d := d)
  have hK : Measurable (fun q : Vec d × Vec d => heatKernel q.1 1 q.2) :=
    measurable_heatKernel_uncurry measurable_id measurable_const
  have hmeas : Measurable (Function.uncurry fun (y x : Vec d) =>
      ENNReal.ofReal (expMask d R x) * ENNReal.ofReal (heatKernel x 1 y * G y)) :=
    (ENNReal.measurable_ofReal.comp ((continuous_expMask R).measurable.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp ((hK.comp measurable_swap).mul (hG.comp measurable_fst)))
  calc ∫⁻ y, ENNReal.ofReal (expMask d R y * G y)
      ≤ ∫⁻ y, ENNReal.ofReal (expHeatMass d)⁻¹ *
          ∫⁻ x, ENNReal.ofReal (expMask d R x) * ENNReal.ofReal (heatKernel x 1 y * G y) := by
        refine lintegral_mono fun y => ?_
        have hP := (expMask_pos hR0 y).le
        calc ENNReal.ofReal (expMask d R y * G y)
            = ENNReal.ofReal (expHeatMass d)⁻¹ *
                (ENNReal.ofReal (expHeatMass d * expMask d R y) * ENNReal.ofReal (G y)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp
          _ ≤ ENNReal.ofReal (expHeatMass d)⁻¹ *
                ((∫⁻ x, ENNReal.ofReal (expMask d R x * heatKernel x 1 y)) *
                  ENNReal.ofReal (G y)) := by
              gcongr
              exact ofReal_expHeatMass_mul_le hR y
          _ = _ := by
              rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              congr 1
              refine lintegral_congr fun x => ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (expMask_pos hR0 x).le
                  (heatKernel_nonneg x 1 y)), ← ENNReal.ofReal_mul (expMask_pos hR0 x).le,
                mul_assoc]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hmeas.aemeasurable]
        congr 1
        exact lintegral_congr fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ## The large scales -/

namespace HeatCalculusData

variable {φ : Vec d → ℝ} {g : Vec d → Vec d}

/-- **The large scales of (4.131)** as one integral over `(1, R²] × ℝ^d`:
`∫₁^{R²} ∫ Ψ_R |∇(Φ(t) ∗ (φ - c))|² = ∫₁^{R²} ∫ Ψ_R(y) |∫ Φ_{y,√t} ∇φ|² dy dt`. -/
theorem lintegral_large_eq (H : HeatCalculusData φ g) (hgm : Measurable g) (R c : ℝ) :
    ∫⁻ t in Ioc (1 : ℝ) (R ^ 2), ∫⁻ y, ENNReal.ofReal (expMask d R y *
        ∑ j, coordinateDerivative j (heatSmooth t (fun z => φ z - c)) y ^ 2) =
      ∫⁻ p, ENNReal.ofReal (expMask d R p.2 *
        euclideanNorm (∫ z, heatKernel p.2 (Real.sqrt (max p.1 1)) z • g z) ^ 2)
        ∂((volume.restrict (Ioc (1 : ℝ) (R ^ 2))).prod (volume : Measure (Vec d))) := by
  have Hf := H.sub_const c
  have hA : Measurable (fun p : ℝ × Vec d =>
      ∫ z, heatKernel p.2 (Real.sqrt (max p.1 1)) z • g z) :=
    measurable_integral_heatKernel_smul (G := fun _ z => g z) (hgm.comp measurable_snd)
      measurable_snd (Real.continuous_sqrt.measurable.comp (measurable_fst.max measurable_const))
  have hmeas : Measurable (fun p : ℝ × Vec d => ENNReal.ofReal (expMask d R p.2 *
      euclideanNorm (∫ z, heatKernel p.2 (Real.sqrt (max p.1 1)) z • g z) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_expMask R).measurable.comp measurable_snd).mul
      ((measurable_euclideanNorm.comp hA).pow_const 2))
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => lintegral_congr fun y => ?_
  have ht0 : 0 < t := by linarith [ht.1]
  have hmax : max t 1 = t := max_eq_left ht.1.le
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  simp only [hmax]
  congr 2
  have hint : ∀ j, Integrable (fun z => (heatKernel y (Real.sqrt t) z • g z) j) := fun j =>
    integrable_pi_iff.mp (H.integrable_heatKernel_smul_grad y hs) j
  rw [euclideanNorm_sq_eq]
  simp only [euclideanSq, dot, ← pow_two]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hf.coordinateDerivative_heatSmooth ht0, eval_integral hint j]
  congr 1
  have e := integral_heatKernel_mul_eq_heatSmooth y (Real.sqrt t) (fun z => g z j)
  rw [Real.sq_sqrt ht0.le] at e
  rw [← e]
  rfl

end HeatCalculusData

/-! ## (4.131)-(4.135) for a fixed field, `d = 2` -/

/-- The integrand of the first term: `Ψ_R(y) |y|² |∇φ ∗ Φ_R(τy)|²` at `p = (y, τ)`. -/
def firstIntegrand (R : ℝ) (g : Vec d → Vec d) (p : Vec d × ℝ) : ℝ :=
  expMask d R p.1 * euclideanNorm p.1 ^ 2 *
    euclideanNorm (∫ z, heatKernel (p.2 • p.1 + (1 - p.2) • (0 : Vec d)) R z • g z) ^ 2

/-- The integrand of the small scales: `W_R(x) ∫ Φ_{x,1} |G|²`. -/
def smallIntegrand (R : ℝ) (G : Vec d → Vec d) (x : Vec d) : ℝ :=
  oscWeight d R x * ∫ y, heatKernel x 1 y * euclideanSq (G y)

/-- The integrand of the large scales: `Ψ_R(y) |∇φ ∗ Φ_{√t}(y)|²` at `p = (t, y)`, `t ≥ 1`. -/
def largeIntegrand (R : ℝ) (g : Vec d → Vec d) (p : ℝ × Vec d) : ℝ :=
  expMask d R p.2 * euclideanNorm (∫ z, heatKernel p.2 (Real.sqrt (max p.1 1)) z • g z) ^ 2

/-- The measure `dy dτ` on `ℝ^d × (0, 1]`. -/
abbrev firstMeasure (d : ℕ) : Measure (Vec d × ℝ) :=
  (volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))

/-- The measure `dt dy` on `(1, R²] × ℝ^d`. -/
abbrev largeMeasure (d : ℕ) (R : ℝ) : Measure (ℝ × Vec d) :=
  (volume.restrict (Ioc (1 : ℝ) (R ^ 2))).prod (volume : Measure (Vec d))

/-- `1 ≤ e² R² Ψ_R(x)` on the Euclidean ball `B_R` in `d = 2`. -/
theorem one_le_mul_expMask {R : ℝ} (hR : 0 < R) {x : Vec 2} (hx : x ∈ ball (0 : Vec 2) R) :
    1 ≤ Real.exp 2 * R ^ 2 * expMask 2 R x := by
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  have hn : euclideanNorm x ≤ 2 * R := by linarith
  have he : Real.exp (-2) ≤ Real.exp (-euclideanNorm x / R) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hR]
    exact hn
  unfold expMask
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_neg hR.le, Real.rpow_two]
  calc (1 : ℝ) = Real.exp 2 * R ^ 2 * ((R ^ 2)⁻¹ * Real.exp (-2)) := by
        rw [show Real.exp 2 * R ^ 2 * ((R ^ 2)⁻¹ * Real.exp (-2)) =
            Real.exp 2 * Real.exp (-2) * (R ^ 2 * (R ^ 2)⁻¹) by ring,
          mul_inv_cancel₀ (by positivity), mul_one, ← Real.exp_add]
        norm_num
    _ ≤ _ := by gcongr

/-- **(4.131)-(4.135) for a fixed field**, `d = 2`: there is `K` such that for every `R ≥ 1`,
every potential `φ` with measurable weak gradient `g` satisfying the hypotheses of the heat
calculus and every `|e| ≤ 1`, with `c = (φ ∗ Φ_R)(0)`,
`⨍_{B_R} |φ - c|² ≤ K (Y₁ + Y₂ + 1 + Y₃)`, where `Y₁ = ∫∫ Ψ_R(y)|y|²|∇φ ∗ Φ_R(τy)|²`,
`Y₂ = ∫ W_R(x) ∫ Φ_{x,1} |e + g|²` and `Y₃ = ∫₁^{R²} ∫ Ψ_R(y) |∇φ ∗ Φ_{√t}(y)|²`, provided these
integrands are integrable. -/
theorem exists_ballOscillation_le :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ (φ : Vec 2 → ℝ) (g : Vec 2 → Vec 2),
      HeatCalculusData φ g → Measurable g → ∀ e : Vec 2, euclideanSq e ≤ 1 →
      (∀ x, Integrable (fun y => heatKernel x 1 y * euclideanSq (e + g y))) →
      Integrable (firstIntegrand R g) (firstMeasure 2) →
      Integrable (smallIntegrand R (fun y => e + g y)) →
      Integrable (largeIntegrand R g) (largeMeasure 2 R) →
      ⨍ x in ball (0 : Vec 2) R, (φ x - ∫ y, heatKernel 0 R y * φ y) ^ 2 ≤
        K * ((∫ p, firstIntegrand R g p ∂firstMeasure 2) +
          (∫ x, smallIntegrand R (fun y => e + g y) x) + 1 +
          ∫ p, largeIntegrand R g p ∂largeMeasure 2 R) := by
  obtain ⟨CP, hCP, hL⟩ := lemma_4_19 (d := 2)
  set CJ : ℝ := 2 ^ ((2 : ℝ) / 2) * Real.exp 2 with hCJ
  set κ : ℝ := expHeatMass 2 with hκ
  set m : ℝ := oscMass 2 with hm
  have hCJ0 : 0 < CJ := by positivity
  have hκ0 : 0 < κ := expHeatMass_pos
  have hm0 : 0 < m := oscMass_pos
  set a₀ : ℝ := 2 * CJ * κ⁻¹ with ha₀
  set b₀ : ℝ := 2 * CJ * m with hb₀
  have ha₀0 : 0 ≤ a₀ := by positivity
  have hb₀0 : 0 ≤ b₀ := by positivity
  set V : ℝ := volume.real (ball (0 : Vec 2) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (volume_ball_ne_zero one_pos) (volume_ball_ne_top one_pos)
  refine ⟨Real.exp 2 / V * CP * (1 + a₀ + b₀), by positivity, ?_⟩
  intro R hR φ g H hgm e he hZ h1 h2 h3
  have hR0 : 0 < R := by linarith
  set c : ℝ := ∫ y, heatKernel 0 R y * φ y with hc
  have Hf := H.sub_const c
  set Y₁ : ℝ := ∫ p, firstIntegrand R g p ∂firstMeasure 2 with hY₁
  set Y₂ : ℝ := ∫ x, smallIntegrand R (fun y => e + g y) x with hY₂
  set Y₃ : ℝ := ∫ p, largeIntegrand R g p ∂largeMeasure 2 R with hY₃
  have hF0 : ∀ p, 0 ≤ firstIntegrand R g p := fun p => by
    unfold firstIntegrand
    have := (expMask_pos hR0 p.1).le
    positivity
  have hZ0 : ∀ x, 0 ≤ ∫ y, heatKernel x 1 y * euclideanSq (e + g y) := fun x =>
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)
  have hS0 : ∀ x, 0 ≤ smallIntegrand R (fun y => e + g y) x := fun x =>
    mul_nonneg (oscWeight_pos hR0 x).le (hZ0 x)
  have hL0 : ∀ p, 0 ≤ largeIntegrand R g p := fun p => by
    unfold largeIntegrand
    have := (expMask_pos hR0 p.2).le
    positivity
  have hY₁0 : 0 ≤ Y₁ := integral_nonneg hF0
  have hY₂0 : 0 ≤ Y₂ := integral_nonneg hS0
  have hY₃0 : 0 ≤ Y₃ := integral_nonneg hL0
  -- (4.131): Lemma 4.19 at `σ = 1`
  have hL' := hL R 1 hR0 one_pos le_rfl (fun y => φ y - c) Hf.aestronglyMeasurable
    (Hf.lintegral_expMask_lt_top R hR0)
  rw [one_mul] at hL'
  have hsplit : Ioc (0 : ℝ) (R ^ 2) = Ioc 0 1 ∪ Ioc 1 (R ^ 2) :=
    (Ioc_union_Ioc_eq_Ioc zero_le_one (by nlinarith)).symm
  rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)] at hL'
  -- the first term
  have hT1 := (H.lintegral_first_le hgm hR0).trans_eq
    (ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall hF0)).symm
  -- the small scales
  have hGm : Measurable (fun y => euclideanSq (e + g y)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_const.add hgm)).mul
        ((measurable_pi_apply i).comp (measurable_const.add hgm))
  have hk : ∫⁻ y, ENNReal.ofReal (expMask 2 R y * euclideanSq (e + g y)) ≤
      ENNReal.ofReal κ⁻¹ * ENNReal.ofReal Y₂ := by
    refine (lintegral_expMask_mul_le hR hGm).trans (mul_le_mul' le_rfl ?_)
    rw [hY₂, ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hS0)]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ x) (Eventually.of_forall fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)),
      ← ENNReal.ofReal_mul (expMask_pos hR0 x).le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (expMask_le_oscWeight hR0 x) (hZ0 x))
  have hT2 := (H.lintegral_small_le hR c).trans
    (mul_le_mul' le_rfl ((HeatCalculusData.lintegral_grad_le hgm hR0 he).trans
      (add_le_add (mul_le_mul' le_rfl hk) le_rfl)))
  -- the large scales
  have hT3 := (H.lintegral_large_eq hgm R c).trans
    (ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall hL0)).symm
  -- (4.135)
  set M : ℝ := CP * (Y₁ + a₀ * Y₂ + b₀ + Y₃) with hM
  have hM0 : 0 ≤ M := by positivity
  have hA0 : 0 ≤ κ⁻¹ * Y₂ := by positivity
  have hB0 : 0 ≤ CJ * (2 * (κ⁻¹ * Y₂) + 2 * m) := by positivity
  have e1 : ENNReal.ofReal (CJ * (2 * (κ⁻¹ * Y₂) + 2 * m)) = ENNReal.ofReal CJ *
      (2 * (ENNReal.ofReal κ⁻¹ * ENNReal.ofReal Y₂) + 2 * ENNReal.ofReal m) := by
    rw [ENNReal.ofReal_mul hCJ0.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_mul (inv_pos.mpr hκ0).le, ENNReal.ofReal_ofNat]
  have hMeq : M = CP * Y₁ + CP * (CJ * (2 * (κ⁻¹ * Y₂) + 2 * m) + Y₃) := by
    rw [hM, ha₀, hb₀]
    ring
  have hΨf : ∫⁻ y, ENNReal.ofReal (expMask 2 R y * (φ y - c) ^ 2) ≤ ENNReal.ofReal M := by
    calc ∫⁻ y, ENNReal.ofReal (expMask 2 R y * (φ y - c) ^ 2)
        ≤ ENNReal.ofReal CP * ENNReal.ofReal Y₁ + ENNReal.ofReal CP *
            (ENNReal.ofReal (CJ * (2 * (κ⁻¹ * Y₂) + 2 * m)) + ENNReal.ofReal Y₃) := by
          refine hL'.trans ?_
          rw [e1]
          exact add_le_add (mul_le_mul' le_rfl hT1) (mul_le_mul' le_rfl (add_le_add hT2 hT3.le))
      _ = ENNReal.ofReal M := by
          rw [hMeq, ENNReal.ofReal_add (mul_nonneg hCP.le hY₁0)
              (mul_nonneg hCP.le (add_nonneg hB0 hY₃0)),
            ENNReal.ofReal_mul hCP.le, ENNReal.ofReal_mul hCP.le,
            ENNReal.ofReal_add hB0 hY₃0]
  -- `Ψ_R ≥ e^{-2} R^{-2}` on `B_R`
  have hint : Integrable (fun x => (φ x - c) ^ 2) (volume.restrict (ball (0 : Vec 2) R)) :=
    (Hf.memLp_ball R hR0).integrable_sq
  have hball : ∫ x in ball (0 : Vec 2) R, (φ x - c) ^ 2 ≤ Real.exp 2 * R ^ 2 * M := by
    have hK0 : 0 ≤ Real.exp 2 * R ^ 2 := by positivity
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 hM0)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _)]
    calc ∫⁻ x in ball (0 : Vec 2) R, ENNReal.ofReal ((φ x - c) ^ 2)
        ≤ ∫⁻ x in ball (0 : Vec 2) R, ENNReal.ofReal
            (Real.exp 2 * R ^ 2 * (expMask 2 R x * (φ x - c) ^ 2)) := by
          refine setLIntegral_mono' (measurableSet_ball 0 R) fun x hx => ENNReal.ofReal_le_ofReal ?_
          have := one_le_mul_expMask hR0 hx
          have h2 := sq_nonneg (φ x - c)
          nlinarith
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp 2 * R ^ 2 * (expMask 2 R x * (φ x - c) ^ 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp 2 * R ^ 2) *
            ∫⁻ x, ENNReal.ofReal (expMask 2 R x * (φ x - c) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul hK0]
      _ ≤ ENNReal.ofReal (Real.exp 2 * R ^ 2) * ENNReal.ofReal M := by gcongr
      _ = _ := (ENNReal.ofReal_mul hK0).symm
  have hvol : volume.real (ball (0 : Vec 2) R) = R ^ 2 * V := by
    have h := volume_real_ball (d := 2) hR0
    have h1 := volume_real_ball (d := 2) (one_pos : (0 : ℝ) < 1)
    rw [h, hV, h1, one_pow, one_mul]
  rw [setAverage_eq, hvol, smul_eq_mul]
  calc (R ^ 2 * V)⁻¹ * ∫ x in ball (0 : Vec 2) R, (φ x - c) ^ 2
      ≤ (R ^ 2 * V)⁻¹ * (Real.exp 2 * R ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hball (by positivity)
    _ = Real.exp 2 / V * CP * (Y₁ + a₀ * Y₂ + b₀ + Y₃) := by
        rw [hM]
        field_simp
    _ ≤ _ := by
        rw [mul_assoc (Real.exp 2 / V * CP)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg ha₀0 hY₁0, mul_nonneg ha₀0 hY₃0, mul_nonneg hb₀0 hY₁0,
          mul_nonneg hb₀0 hY₂0, mul_nonneg hb₀0 hY₃0, mul_nonneg ha₀0 hY₂0]

end QSH

end
