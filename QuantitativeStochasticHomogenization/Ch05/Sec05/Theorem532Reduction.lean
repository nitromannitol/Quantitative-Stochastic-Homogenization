import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch04.Sec06.RescaledAverages
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43

/-!
# Theorem 5.32: the approximation (5.144)-(5.145)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, last step (AKM 15125-15175). For `F ∈ C_c(ℝ^d; ℝ^d)` the field
`F_m := F - Φ_m ∫ F` of (5.144) has zero mean, and

`r^{d/2} ∫ (F - F_m)(x)·∇φ_e(rx) dx = r^{d/2} (∫ F)·∫ Φ_{mr} ∇φ_e`

(`correctorFluctuation_sub_meanPart`, with the change of variables
`integral_heatKernel_smul_comp_smul`). By Theorem 4.1, (4.2), at scale `mr`, this is
`O_s(C m^{-d/2})` (`exists_aeOsBound_heatMeanPart`; for a general `e` by linearity of `e ↦ ∇φ_e`,
`linearize_grad_eq_sum_half`, and uniqueness of corrector gradients), and by Chebyshev's inequality
(Lemma A.1) this gives (5.145) in the form used by [26, Thm 3.2]
(`tendsto_limsup_measure_correctorFluctuation_meanPart`, for `tendstoInDistribution_of_approx`).

`correctorFluctuation` is the left side of (5.137), as in the approved statement
`theorem_5_32_testFunctions` (`drafts/ch5-516-525-526-532-statements.lean`).
-/

open MeasureTheory Filter Module
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The left side of (5.137): `r^{d/2} ∫ F(x)·∇φ_e(rx) dx`. -/
def correctorFluctuation {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (r : ℝ) (F : Vec d → Vec d) (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ∫ x, dot (F x) ((S.corrector e).grad a (r • x))

/-! ### Deterministic identities -/

theorem heatKernel_zero_smul (x : Vec d) {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    heatKernel 0 (r * m) (r • x) = (r ^ d)⁻¹ * heatKernel 0 m x := by
  have h := heatKernel_smul (0 : Vec d) x hr hm
  rw [smul_zero] at h
  rw [h, Real.rpow_neg hr.le, Real.rpow_natCast]

/-- `∫ Φ_m(x) g(rx) dx = ∫ Φ_{rm}(y) g(y) dy`. -/
theorem integral_heatKernel_smul_comp_smul (g : Vec d → Vec d) {r m : ℝ} (hr : 0 < r)
    (hm : 0 < m) :
    ∫ x, heatKernel 0 m x • g (r • x) = ∫ y, heatKernel 0 (r * m) y • g y := by
  have h := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun y => heatKernel 0 (r * m) y • g y) r
  simp only [heatKernel_zero_smul _ hr hm, mul_smul, integral_smul, finrank_fin_fun] at h
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr d))] at h
  exact smul_right_injective _ (inv_ne_zero (pow_ne_zero d hr.ne')) h

/-- The linear functional `w ↦ v · w`. -/
def dotCLM (v : Vec d) : Vec d →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj i

theorem dotCLM_apply (v w : Vec d) : dotCLM v w = dot v w := by
  simp [dotCLM, dot]

/-- `r^{d/2}∫(F - F_m)(x)·∇φ_e(rx) dx = r^{d/2}(∫F)·∫Φ_m(x)∇φ_e(rx) dx`, with
`F_m = F - Φ_m ∫ F` as in (5.144). -/
theorem correctorFluctuation_sub_meanPart {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (r m : ℝ) (F : Vec d → Vec d)
    (a : CoefficientField d Λ)
    (hF : Integrable (fun x => dot (F x) ((S.corrector e).grad a (r • x))))
    (hΦ : Integrable (fun x => heatKernel 0 m x • (S.corrector e).grad a (r • x))) :
    correctorFluctuation S e r F a -
        correctorFluctuation S e r (fun x => F x - heatKernel 0 m x • ∫ y, F y) a =
      r ^ ((d : ℝ) / 2) *
        dot (∫ y, F y) (∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x)) := by
  unfold correctorFluctuation
  set v : Vec d := ∫ y, F y
  set g : Vec d → Vec d := fun x => (S.corrector e).grad a (r • x)
  have hL : Integrable (fun x => dotCLM v (heatKernel 0 m x • g x)) :=
    (dotCLM v).integrable_comp hΦ
  have e1 : (fun x => dot (F x - heatKernel 0 m x • v) (g x)) =
      fun x => dot (F x) (g x) - dotCLM v (heatKernel 0 m x • g x) := by
    funext x
    rw [dotCLM_apply]
    simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← mul_sub]
  congr 1
  rw [e1, integral_sub hF hL, sub_sub_cancel, ← dotCLM_apply, ← (dotCLM v).integral_comp_comm hΦ]

/-- `∇φ_e = Σᵢ 2eᵢ ∇φ_{eᵢ/2}` for the linearized data. -/
theorem linearize_grad_eq_sum_half {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (a : CoefficientField d Λ) (y : Vec d) :
    (S.linearize.corrector e).grad a y =
      ∑ i, (2 * e i) • (S.linearize.corrector ((1 / 2 : ℝ) • unitVector i)).grad a y := by
  simp only [HomogenizationData.linearize_grad, Finset.smul_sum, unitVector,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_smul]
  congr 1
  ring

/-! ### The `O_s` bound and (5.145) -/

theorem measurable_integral_heatKernel_grad {P : Measure (CoefficientField d Λ)} {e : Vec d}
    (φ : Corrector P e) (r m : ℝ) :
    Measurable fun a : CoefficientField d Λ =>
      ∫ x, heatKernel 0 m x • φ.grad a (r • x) := by
  have hk : Measurable fun x : Vec d => heatKernel 0 m x := by
    unfold heatKernel euclideanHeatKernel euclideanSq dot
    fun_prop
  have hf : Measurable fun p : CoefficientField d Λ × Vec d =>
      heatKernel 0 m p.2 • φ.grad p.1 (r • p.2) :=
    (hk.comp measurable_snd).smul
      (φ.measurable_grad.comp (measurable_fst.prodMk (measurable_snd.const_smul r)))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- **(4.2) at scale `mr` for the field of (5.144)**: `r^{d/2}|∫ Φ_m(x)∇φ_e(rx) dx| ≤
O_s(C m^{-d/2})` with `C` proportional to `Σᵢ(2|eᵢ| + 1)`, for `s ∈ [1, 2)`. -/
theorem exists_aeOsBound_heatMeanPart (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (e : Vec d) (r m : ℝ), 1 ≤ r → 1 ≤ m →
        (∀ᵐ a ∂P, Integrable (fun x => heatKernel 0 m x • (S.corrector e).grad a (r • x))) ∧
        AEOsBound P (fun a => r ^ ((d : ℝ) / 2) *
            euclideanNorm (∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x)))
          s (C * (∑ i, (2 * |e i| + 1)) * m ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C, hC, h41⟩ := theorem_4_1_gradient hd hΛ (by linarith : (0 : ℝ) < s) hs2
  refine ⟨C, hC, fun P hP S e r m hr hm => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hm0 : 0 < m := by linarith
  have hrm : 1 ≤ r * m := by nlinarith
  set T := S.linearize
  set u : Fin d → Vec d := fun i => (1 / 2 : ℝ) • unitVector i
  have hu : ∀ i, euclideanNorm (u i) < 1 := fun i => by
    have h4 : euclideanSq (u i) = 1 / 4 := by
      simp only [u, euclideanSq, dot, unitVector, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      norm_num
    rw [euclideanNorm, h4, Real.sqrt_lt' one_pos]
    norm_num
  have hY := fun i => h41 P hP T (u i) (hu i) 0 (r * m) hrm
  set Y : Fin d → CoefficientField d Λ → Vec d :=
    fun i a => ∫ y, heatKernel 0 (r * m) y • (T.corrector (u i)).grad a y
  have hint_all : ∀ᵐ a ∂P, ∀ i, Integrable
      (fun y => heatKernel 0 (r * m) y • (T.corrector (u i)).grad a y) :=
    ae_all_iff.mpr fun i => (hY i).1
  have hkey : ∀ᵐ a ∂P,
      Integrable (fun x => heatKernel 0 m x • (S.corrector e).grad a (r • x)) ∧
      ∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x) = ∑ i, (2 * e i) • Y i a := by
    filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) (T.corrector e),
      hint_all] with a ha hi
    have hfun : (fun y => heatKernel 0 (r * m) y • (S.corrector e).grad a y) =ᵐ[volume]
        fun y => ∑ i, (2 * e i) • (heatKernel 0 (r * m) y • (T.corrector (u i)).grad a y) := by
      filter_upwards [ha] with y hy
      rw [hy, linearize_grad_eq_sum_half, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    have hint' : Integrable (fun y => heatKernel 0 (r * m) y • (S.corrector e).grad a y) :=
      (integrable_finsetSum _ fun i _ => (hi i).smul (2 * e i)).congr hfun.symm
    refine ⟨?_, ?_⟩
    · refine ((hint'.comp_smul hr0.ne').smul (r ^ d)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply]
      rw [heatKernel_zero_smul _ hr0 hm0, mul_smul, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero d hr0.ne'), one_smul]
    · rw [integral_heatKernel_smul_comp_smul _ hr0 hm0, integral_congr_ae hfun,
        integral_finsetSum]
      · simp only [integral_smul, Y]
      · exact fun i _ => ((hi i).smul (2 * e i)).congr (Eventually.of_forall fun _ => rfl)
  refine ⟨hkey.mono fun a ha => ha.1, ?_⟩
  have hc : ∀ i, 0 < r ^ ((d : ℝ) / 2) * (2 * |e i| + 1) := fun i =>
    mul_pos (Real.rpow_pos_of_pos hr0 _) (by positivity)
  have hsum := aeOsBound_finset_sum (P := P) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hs1 fun i _ => ((hY i).2.const_mul (hc i))
  have hmeas : Measurable fun a => r ^ ((d : ℝ) / 2) *
      euclideanNorm (∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x)) :=
    measurable_const.mul (continuous_euclideanNorm.measurable.comp
      (measurable_integral_heatKernel_grad _ r m))
  refine (hsum.of_le_ae hmeas.aemeasurable ?_).mono_scale (le_of_eq ?_)
  · filter_upwards [hkey] with a ha
    rw [ha.2]
    calc r ^ ((d : ℝ) / 2) * euclideanNorm (∑ i, (2 * e i) • Y i a)
        ≤ r ^ ((d : ℝ) / 2) * ∑ i, euclideanNorm ((2 * e i) • Y i a) :=
          mul_le_mul_of_nonneg_left (euclideanNorm_sum_le _ _) (by positivity)
      _ ≤ r ^ ((d : ℝ) / 2) * ∑ i, (2 * |e i| + 1) * euclideanNorm (Y i a) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          rw [euclideanNorm_smul, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_right (by linarith) (euclideanNorm_nonneg _)
      _ = ∑ i, r ^ ((d : ℝ) / 2) * (2 * |e i| + 1) * euclideanNorm (Y i a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  · have hr' : r ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hr0, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [Real.mul_rpow hr0.le hm0.le, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc r ^ ((d : ℝ) / 2) * (2 * |e i| + 1) *
          (C * (r ^ (-(d : ℝ) / 2) * m ^ (-(d : ℝ) / 2)))
        = (r ^ ((d : ℝ) / 2) * r ^ (-(d : ℝ) / 2)) * (C * (2 * |e i| + 1) *
            m ^ (-(d : ℝ) / 2)) := by ring
      _ = _ := by rw [hr']; ring

/-- The gradient of a corrector is locally integrable, almost surely. -/
theorem Corrector.ae_locallyIntegrable_grad {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) : ∀ᵐ a ∂P, LocallyIntegrable (φ.grad a) volume := by
  filter_upwards [φ.locally_square_integrable] with a ha x
  have hR : 0 < euclideanNorm x + 1 := by linarith [euclideanNorm_nonneg x]
  refine ⟨ball 0 (euclideanNorm x + 1), (isOpen_ball_zero _).mem_nhds ?_, ?_⟩
  · change euclideanNorm (x - 0) < euclideanNorm x + 1
    rw [sub_zero]
    linarith
  · have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (euclideanNorm x + 1))) :=
      isFiniteMeasure_restrict.mpr (volume_ball_zero_lt_top _).ne
    exact ((ha _ hR).2).integrable (by norm_num)

/-- For `F` continuous with compact support, `x ↦ F(x)·g(rx)` is integrable for `g` locally
integrable. -/
theorem integrable_dot_comp_smul {F g : Vec d → Vec d} (hFc : Continuous F)
    (hFs : HasCompactSupport F) (hg : LocallyIntegrable g volume) {r : ℝ} (hr : r ≠ 0) :
    Integrable (fun x => dot (F x) (g (r • x))) := by
  have hFc' : Continuous fun y : Vec d => F (r⁻¹ • y) := hFc.comp (continuous_const_smul _)
  have hFs' : HasCompactSupport fun y : Vec d => F (r⁻¹ • y) := hFs.comp_smul (inv_ne_zero hr)
  have hi : ∀ i, Integrable (fun y => F (r⁻¹ • y) i • g y) := fun i =>
    hg.integrable_smul_left_of_hasCompactSupport ((continuous_apply i).comp hFc')
      (hFs'.comp_left (g := fun w : Vec d => w i) rfl)
  have h : Integrable (fun y => dot (F (r⁻¹ • y)) (g y)) := by
    refine (integrable_finsetSum Finset.univ fun i _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integrable_comp
        (hi i)).congr (Eventually.of_forall fun y => ?_)
    simp [dot]
  refine (h.comp_smul hr).congr (Eventually.of_forall fun x => ?_)
  simp only [inv_smul_smul₀ hr]

/-- **(5.145)**: for `F` continuous with compact support and `F_m = F - Φ_m ∫ F` (5.144),
`lim_{m→∞} limsup_{r→∞} P[|r^{d/2}∫(F - F_m)(x)·∇φ_e(rx) dx| > ε] = 0`, the hypothesis of
[26, Thm 3.2] (`tendstoInDistribution_of_approx`). -/
theorem tendsto_limsup_measure_correctorFluctuation_meanPart (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) {F : Vec d → Vec d} (hFc : Continuous F) (hFs : HasCompactSupport F) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun m : ℕ => limsup (fun r : ℝ => P {a | ε < dist
        (correctorFluctuation S e r (fun x => F x - heatKernel 0 (m : ℝ) x • ∫ y, F y) a)
        (correctorFluctuation S e r F a)}) atTop) atTop (𝓝 0) := by
  have := hP.1
  obtain ⟨C, hC, hOs⟩ := exists_aeOsBound_heatMeanPart hd hΛ le_rfl one_lt_two
  set v : Vec d := ∫ y, F y
  set K : ℝ := C * (∑ i, (2 * |e i| + 1)) * (euclideanNorm v + 1) with hKdef
  have hS : 0 < ∑ i : Fin d, (2 * |e i| + 1) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hK : 0 < K := by
    have := euclideanNorm_nonneg v
    positivity
  set b : ℕ → ℝ := fun m => 2 * Real.exp (-(ε / (K * (m : ℝ) ^ (-(d : ℝ) / 2))))
  have hbound : ∀ m : ℕ, 1 ≤ m → ∀ r : ℝ, 1 ≤ r →
      P {a | ε < dist
        (correctorFluctuation S e r (fun x => F x - heatKernel 0 (m : ℝ) x • v) a)
        (correctorFluctuation S e r F a)} ≤ ENNReal.ofReal (b m) := by
    intro m hm r hr
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hr0 : 0 < r := by linarith
    obtain ⟨hint, hX⟩ := hOs P hP S e r m hr hm1
    obtain ⟨Y, hXY, hY⟩ := hX.exists_osBound
    set θ : ℝ := C * (∑ i, (2 * |e i| + 1)) * (m : ℝ) ^ (-(d : ℝ) / 2)
    have hθ : 0 < θ := hY.2.2.1
    set x0 : ℝ := ε / (K * (m : ℝ) ^ (-(d : ℝ) / 2))
    have hx0 : 0 ≤ x0 := by positivity
    have hθx : θ * x0 = ε / (euclideanNorm v + 1) := by
      have hv : 0 < euclideanNorm v + 1 := by linarith [euclideanNorm_nonneg v]
      have hmp : 0 < (m : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      simp only [θ, x0, hKdef]
      field_simp
    have hsub : {a | ε < dist
        (correctorFluctuation S e r (fun x => F x - heatKernel 0 (m : ℝ) x • v) a)
        (correctorFluctuation S e r F a)} ≤ᵐ[P] {a | θ * x0 ≤ Y a} := by
      filter_upwards [hint, hXY, (S.corrector e).ae_locallyIntegrable_grad] with a ha hYa hg
      intro hlt
      change ε < dist _ _ at hlt
      rw [dist_comm, Real.dist_eq, correctorFluctuation_sub_meanPart S e r m F a
        (integrable_dot_comp_smul hFc hFs hg hr0.ne') ha] at hlt
      have hv : 0 < euclideanNorm v + 1 := by linarith [euclideanNorm_nonneg v]
      rw [← hYa, hθx, div_le_iff₀ hv]
      apply le_of_lt
      calc ε < |r ^ ((d : ℝ) / 2) * dot v
            (∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x))| := hlt
        _ ≤ r ^ ((d : ℝ) / 2) * (euclideanNorm v *
            euclideanNorm (∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x))) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
          exact mul_le_mul_of_nonneg_left (BaseExponent.abs_dot_le _ _) (by positivity)
        _ ≤ _ := by
          have := euclideanNorm_nonneg
            (∫ x, heatKernel 0 m x • (S.corrector e).grad a (r • x))
          have h2 := Real.rpow_pos_of_pos hr0 ((d : ℝ) / 2)
          nlinarith [mul_nonneg h2.le this]
    calc _ ≤ P {a | θ * x0 ≤ Y a} := measure_mono_ae hsub
      _ = ENNReal.ofReal (P.real {a | θ * x0 ≤ Y a}) := by
          rw [ofReal_measureReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (b m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := hY.measureReal_ge_le hx0
          simpa [Real.rpow_one] using this
  have hb : Tendsto b atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ ((d : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have hx : Tendsto (fun m : ℕ => ε / (K * (m : ℝ) ^ (-(d : ℝ) / 2))) atTop atTop := by
      refine (hpow.const_mul_atTop (div_pos hε hK)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      rw [neg_div, Real.rpow_neg hm0.le]
      field_simp
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx).const_mul 2
  have hb' : Tendsto (fun m => ENNReal.ofReal (b m)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact limsup_le_of_le (by isBoundedDefault)
    ((eventually_ge_atTop 1).mono fun r hr => hbound m hm r hr)

end QSH
