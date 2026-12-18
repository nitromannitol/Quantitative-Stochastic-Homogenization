import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427HeatSemigroup
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorCommutatorTerm
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedDensities
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorGradAeEq
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing

/-!
# Proposition 6.2, (6.16): the expected flux

The expectation estimate used in Step 7 of the proof of Proposition 4.27
(p. 188) uses (3.107) for the centred flux in place of (3.106) for the
corrector gradient. Below time one, Gaussian mass and ellipticity bound the flux
by the first Gaussian moment of the corrector gradient.
-/

open MeasureTheory Filter Set
open scoped ENNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- Filled gap (Step 1, the bounded heat times): the first Gaussian moment of the
centred flux is uniformly bounded for heat times at least `1 / 4`. The same first
moment bound for the corrector gradient suffices, by ellipticity. -/
theorem p616_lintegral_heat_flux_le (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (w : Vec d) (s : ℝ), 1 / 4 ≤ s →
        ∫⁻ a, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) *
          ‖(a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e‖ₑ) ∂P ≤ ENNReal.ofReal M := by
  obtain ⟨M, hM, h⟩ := p427_lintegral_heat_grad_le hd hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨2 * Λ + Λ * d * M, by positivity, fun P hP H e he φ w s hs => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hs0 : 0 < s := by linarith
  have hA := H.homogenizedMatrixBounds hΛ0
  have hHe := euclideanNorm_homogenized_mulVec_le H.symmetric hA hΛ0 e
  let K : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanHeatKernel s (w - y))
  let A : ℝ≥0∞ := ENNReal.ofReal (2 * Λ)
  let B : ℝ≥0∞ := ENNReal.ofReal (Λ * d)
  let G : CoefficientField d Λ → ℝ≥0∞ := fun a => ∫⁻ y, K y * ‖(H.corrector e).grad a y‖ₑ
  have hK : ∫⁻ y, K y = 1 := by
    calc (∫⁻ y, K y) = ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (y - w)) := by
          apply lintegral_congr
          intro y
          dsimp only [K]
          rw [← euclideanHeatKernel_neg s (w - y), neg_sub]
      _ = 1 := lintegral_euclideanHeatKernel_sub hs0 w
  have hKm : Measurable K := ENNReal.measurable_ofReal.comp
    ((continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_id)).measurable
  have hG : ∫⁻ a, G a ∂P ≤ ENNReal.ofReal M := h P hP H e he.le w s hs
  have hb : ∀ᵐ a ∂P, ∫⁻ y, K y *
        ‖(a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e‖ₑ ≤ A + B * G a := by
    filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP φ (H.corrector e)] with a ha
    have hpoint : ∀ᵐ y, ‖(a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e‖ₑ ≤
        A + B * ‖(H.corrector e).grad a y‖ₑ := by
      filter_upwards [ha] with y hy
      have ht : ‖(a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e‖ ≤
          2 * Λ + Λ * d * ‖(H.corrector e).grad a y‖ := calc
        _ ≤ euclideanNorm ((a y).mulVec (e + φ.grad a y)) +
            euclideanNorm (H.homogenized.mulVec e) :=
          (norm_sub_le _ _).trans (add_le_add (norm_le_euclideanNorm _) (norm_le_euclideanNorm _))
        _ ≤ Λ * (euclideanNorm e + euclideanNorm (φ.grad a y)) + Λ * euclideanNorm e :=
          add_le_add ((euclideanNorm_coefficient_mulVec_le a hΛ0 y _).trans
            (mul_le_mul_of_nonneg_left (euclideanNorm_add_le _ _) hΛ0)) hHe
        _ ≤ 2 * Λ + Λ * d * ‖(H.corrector e).grad a y‖ := by
          rw [he, hy]
          linarith [mul_le_mul_of_nonneg_left (euclideanNorm_le_card_mul_norm
            ((H.corrector e).grad a y)) hΛ0]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Λ * d),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Λ) (by positivity)]
      exact ENNReal.ofReal_le_ofReal ht
    refine (lintegral_mono_ae (hpoint.mono fun y hy => mul_le_mul' le_rfl hy)).trans_eq ?_
    calc ∫⁻ y, K y * (A + B * ‖(H.corrector e).grad a y‖ₑ)
        = ∫⁻ y, (K y * A + B * (K y * ‖(H.corrector e).grad a y‖ₑ)) := by
          apply lintegral_congr
          intro y
          rw [mul_add, mul_left_comm (K y) B]
      _ = A + B * G a := by
          rw [lintegral_add_left' (hKm.mul_const A).aemeasurable,
            lintegral_mul_const' _ _ (by exact ENNReal.ofReal_ne_top),
            lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top), hK, one_mul]
  refine (lintegral_mono_ae hb).trans ?_
  rw [lintegral_add_left' measurable_const.aemeasurable, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (by exact ENNReal.ofReal_ne_top)]
  refine (add_le_add le_rfl (mul_le_mul' (le_refl B) hG)).trans_eq ?_
  dsimp [A, B]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Λ * d),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * Λ) (by positivity)]

/-- Filled gap (Step 1): (3.107) for the Euclidean kernel for all correctors of a
unit slope. Small heat times use the uniform moment bound. At heat time at least
one, the gradient and homogenized matrix are independent of the choice of data,
so the flux expectation is the one in Lemma 3.23. -/
theorem p616_expectation_heat_flux (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (w : Vec d) (s : ℝ), 1 / 4 ≤ s →
        ‖∫ a, (∫ y, euclideanHeatKernel s (w - y) •
          ((a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e)) ∂P‖ ≤
          C * Real.exp (-(c * s)) := by
  obtain ⟨c, C, hc, hC, h323⟩ := lemma_3_23 hd hΛ
  obtain ⟨M, hM, hMb⟩ := p616_lintegral_heat_flux_le hd hΛ
  refine ⟨c, C + M * Real.exp c, hc, add_pos hC (mul_pos hM (Real.exp_pos c)),
    fun P hP H e he φ w s hs => ?_⟩
  let g : CoefficientField d Λ → Vec d → Vec d :=
    fun a y => (a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e
  have hexp := (Real.exp_pos (-(c * s))).le
  rcases lt_or_ge s 1 with hs1 | hs1
  · have hp : ∀ a, ‖∫ y, euclideanHeatKernel s (w - y) • g a y‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) * ‖g a y‖ₑ := fun a =>
      (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => by
        rw [enorm_smul, Real.enorm_of_nonneg (p427_euclideanHeatKernel_nonneg (by linarith) _)]))
    have hb := (enorm_integral_le_lintegral_enorm (μ := P)
      (fun a => ∫ y, euclideanHeatKernel s (w - y) • g a y)).trans
        ((lintegral_mono hp).trans (hMb P hP H e he φ w s hs))
    rw [← ofReal_norm] at hb
    have hM' := (ENNReal.ofReal_le_ofReal_iff hM.le).mp hb
    have hMe : M ≤ M * Real.exp c * Real.exp (-(c * s)) := by
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hM.le (Real.one_le_exp (by nlinarith))
    exact hM'.trans (hMe.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hexp))
  · obtain ⟨S, hS⟩ := h323 P hP
    set r := Real.sqrt s with hr
    have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hs1
    have hr2 : r ^ 2 = s := Real.sq_sqrt (by linarith)
    obtain ⟨-, -, -, -, -, hflux, -⟩ := hS w r hr1 e he
    rw [hr2] at hflux
    have hφ : ∀ᵐ a ∂P, ∀ᵐ y, e + φ.grad a y = correctedField S a e y := by
      filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP φ (H.corrector e),
        ae_corrector_ae_eq_correctedField_l417 hd hΛ hP H S e] with a ha hcf
      filter_upwards [ha, hcf] with y hφy hcfy
      exact (congrArg (e + ·) hφy).trans hcfy
    have heq : ∀ᵐ a ∂P, ∫ y, euclideanHeatKernel s (w - y) • g a y =
        ∫ y, heatKernel w r y •
          ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e) := by
      filter_upwards [hφ] with a ha
      refine integral_congr_ae (ha.mono fun y hy => ?_)
      have hk : heatKernel w r y = euclideanHeatKernel s (w - y) := by
        rw [heatKernel, hr2, ← euclideanHeatKernel_neg, neg_sub]
      simp only [g, hk, H.homogenized_eq S, hy]
    change ‖∫ a, (∫ y, euclideanHeatKernel s (w - y) • g a y) ∂P‖ ≤ _
    rw [integral_congr_ae heq]
    exact (norm_le_euclideanNorm _).trans (hflux.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hexp))

/-- Departure from the printed proof (erratum E-4.27-S6): (3.107) in the adapted frame. The measurable
version of the coefficient field supplies joint measurability, and the spatial
integrals agree with those of the given coefficient field. -/
theorem p616_expectation_adaptedFlux (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec d), euclideanNorm e = 1 → ∀ φ : Corrector P e,
      ∀ U : Mat d, U.transpose * U = 1 → ∀ lam : Fin d → ℝ, (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      ∀ (x : Vec d) (t : ℝ), 1 / 2 ≤ t →
        Integrable (fun a => ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) •
          ((a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e)) P ∧
        euclideanNorm (∫ a, (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) t (x - y) •
          ((a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e)) ∂P) ≤
          C * Real.exp (-(c * t)) := by
  obtain ⟨M, -, hM⟩ := p616_lintegral_heat_flux_le hd hΛ
  obtain ⟨c, C, hc, hC, hE⟩ := p616_expectation_heat_flux hd hΛ
  refine ⟨c / 2, ((d : ℝ) + 1) * C, half_pos hc, mul_pos (by positivity) hC,
    fun P hP H e he φ U hU lam hlam x t ht => ?_⟩
  have := hP.1
  let g : CoefficientField d Λ → Vec d → Vec d :=
    fun a y => (coefficientVersion a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e
  let g₀ : CoefficientField d Λ → Vec d → Vec d :=
    fun a y => (a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e
  have hg : Measurable fun p : CoefficientField d Λ × Vec d => g p.1 p.2 :=
    (measurable_mulVec_coefficientVersion (measurable_const.add φ.measurable_grad)).sub
      measurable_const
  have hae (a : CoefficientField d Λ) : g a =ᵐ[volume] g₀ a := by
    filter_upwards [ae_coefficientVersion_eq a] with y hy
    simp only [g, g₀, hy]
  have hcongr (k : Vec d → ℝ) (a : CoefficientField d Λ) :
      (∫ y, k y • g a y) = ∫ y, k y • g₀ a y :=
    integral_congr_ae ((hae a).mono fun y hy => congrArg (k y • ·) hy)
  have hMb (w : Vec d) (s : ℝ) (hs : 1 / 4 ≤ s) :
      ∫⁻ a, (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (w - y)) * ‖g a y‖ₑ) ∂P ≤
        ENNReal.ofReal M := by
    convert hM P hP H e he φ w s hs using 1
    exact lintegral_congr fun a => lintegral_congr_ae ((hae a).mono fun y hy => by
      change ENNReal.ofReal (euclideanHeatKernel s (w - y)) * ‖g a y‖ₑ =
        ENNReal.ofReal (euclideanHeatKernel s (w - y)) * ‖g₀ a y‖ₑ
      rw [hy])
  have hEb (w : Vec d) (s : ℝ) (hs : 1 / 4 ≤ s) :
      ‖∫ a, (∫ y, euclideanHeatKernel s (w - y) • g a y) ∂P‖ ≤ C * Real.exp (-(c * s)) := by
    simp_rw [hcongr]
    exact hE P hP H e he φ w s hs
  have hA := p427_expectation_adaptedHeat_of_field g hg hMb hEb U hU lam
    (fun k => (hlam k).1) x t ht
  simp_rw [hcongr] at hA
  exact hA

/-- The two coordinates of the rotation used to express the flux gradient. -/
private theorem p616_planarJ_transpose_apply (v : Vec 2) :
    (planarJ.transpose *ᵥ v) 0 = -v 1 ∧ (planarJ.transpose *ᵥ v) 1 = v 0 := by
  constructor <;>
    norm_num [planarJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]

private theorem p616_planarJ_mul_transpose : planarJ * planarJ.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planarJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply]

private theorem p616_ae_fluxGradient_eq (hΛ : 1 < Λ)
    {P : Measure (CoefficientField 2 Λ)} (hP : LawHypotheses P)
    (H : HomogenizationData P) {e : Vec 2} (he : euclideanNorm e = 1)
    {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ᵐ y, S.grad a 0 1 y =
      planarJ.transpose *ᵥ ((a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e) := by
  filter_upwards [S.ae_grad_zero_one_eq hΛ hP H he] with a ha
  filter_upwards [ha] with y hy
  let v := (a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e
  obtain ⟨h₀, h₁⟩ := p616_planarJ_transpose_apply v
  funext j
  fin_cases j
  · exact hy.1.trans h₀.symm
  · exact hy.2.trans h₁.symm

/-- Step 7(b) for the flux corrector. Rotating the centred flux preserves the
Euclidean norm. The same decay therefore bounds the expected adapted heat
averages of the flux gradient, and the derivative semigroup gives the expected
pairing with the gradient of its adapted heat potential. -/
theorem p616_expectation_heatGrad_bound (hΛ : 1 < Λ) :
    ∃ B : ℝ, 0 < B ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ (U : Mat 2), U.transpose * U = 1 → ∀ lam : Fin 2 → ℝ,
        (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (H.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
      ∀ r R : ℝ, 1 ≤ r → r ≤ R →
        Integrable (fun a => ∫ y, dot (H.homogenized *ᵥ
          gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y) (S.grad a 0 1 y)) P ∧
        |∫ a, (∫ y, dot (H.homogenized *ᵥ
          gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y)
            (S.grad a 0 1 y)) ∂P| ≤ B := by
  obtain ⟨M, -, hM⟩ := p616_lintegral_heat_flux_le (d := 2) le_rfl hΛ
  obtain ⟨c, C, hc, hC, hF⟩ := p616_expectation_adaptedFlux (d := 2) le_rfl hΛ
  have hΛ0 : 0 < Λ := one_pos.trans hΛ
  refine ⟨2 * Λ * (2 * C) / (c / 2) + 1, by positivity, ?_⟩
  intro P hP H e he φ S U hU lam hlam hA r R hr hrR
  have := hP.1
  let g : CoefficientField 2 Λ → Vec 2 → Vec 2 := fun a => S.grad a 0 1
  let f : CoefficientField 2 Λ → Vec 2 → Vec 2 :=
    fun a y => (a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e
  let J := p427MulVecCLM planarJ
  let T := p427MulVecCLM planarJ.transpose
  have hJT (v : Vec 2) : J (T v) = v := by
    change planarJ *ᵥ (planarJ.transpose *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, p616_planarJ_mul_transpose, Matrix.one_mulVec]
  have hgf : ∀ᵐ a ∂P, ∀ᵐ y, g a y = T (f a y) :=
    p616_ae_fluxGradient_eq hΛ hP H he S
  have hgi : ∀ᵐ a ∂P, ∀ j, GaussianIntegrable (fun y => g a y j) := by
    filter_upwards [S.ae_heatCalculusData le_rfl hΛ.le hP he] with a ha
    exact fun j => ⟨(ha 0 1).aestronglyMeasurable_grad j,
      fun s hs x => (ha 0 1).integrable_grad s hs x j⟩
  have hTnorm (v : Vec 2) : ‖T v‖ ≤ ‖v‖ := by
    obtain ⟨h₀, h₁⟩ := p616_planarJ_transpose_apply v
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun j => ?_
    fin_cases j
    · change ‖(planarJ.transpose *ᵥ v) 0‖ ≤ ‖v‖
      simpa [h₀] using norm_le_pi_norm v 1
    · change ‖(planarJ.transpose *ᵥ v) 1‖ ≤ ‖v‖
      simpa [h₁] using norm_le_pi_norm v 0
  have hMb (y : Vec 2) (s : ℝ) (hs : 1 / 4 ≤ s) :
      ∫⁻ a, (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel s (y - z)) * ‖g a z‖ₑ) ∂P ≤
        ENNReal.ofReal M :=
    (lintegral_mono_ae (hgf.mono fun a ha =>
      lintegral_mono_ae (ha.mono fun z hz => by
        rw [hz, ← ofReal_norm, ← ofReal_norm]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hTnorm (f a z)))))).trans
      (hM P hP H e he φ y s hs)
  have hE (y : Vec 2) (t : ℝ) (ht : 1 / 2 ≤ t) :
      Integrable (fun a => ∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) t (y - z) •
        g a z) P ∧
      euclideanNorm (∫ a, (∫ z, p427AdaptedHeatKernel (p427FrameRoot U lam) t (y - z) •
        g a z) ∂P) ≤ C * Real.exp (-(c * t)) := by
    let K := p427AdaptedHeatKernel (p427FrameRoot U lam) t
    have ht0 : 0 < t := by linarith
    have hs : 0 < 2 * (Λ * t) := by positivity
    have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
    obtain ⟨B, -, hB⟩ := p427_abs_rotKernel_frame_le hU hΛ.le hlam 0 ht0 le_rfl
    have hKb (v : Vec 2) : |K v| ≤ B * euclideanHeatKernel (2 * (Λ * t)) v := by
      have h := hB t ⟨le_rfl, le_rfl⟩ v 0
      rwa [← p427AdaptedHeatKernel_frameRoot hU hlam0 ht0, sub_zero] at h
    have hKc : Continuous K :=
      continuous_const.mul ((continuous_euclideanHeatKernel _).comp (continuous_mulVec _))
    have hRot : (fun a => ∫ z, K (y - z) • g a z) =ᵐ[P]
        fun a => T (∫ z, K (y - z) • f a z) := by
      filter_upwards [hgf, hgi] with a ha hga
      have hgI : Integrable (fun z => K (y - z) • g a z) := by
        apply integrable_pi_iff.mpr
        intro j
        change Integrable (fun z => K (y - z) * g a z j)
        refine (((hga j).2 _ hs y).const_mul B).mono'
          ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul (hga j).1)
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hKb _) (abs_nonneg _)
      have hfI : Integrable (fun z => K (y - z) • f a z) :=
        (J.integrable_comp hgI).congr (ha.mono fun z hz => by
          change J (K (y - z) • g a z) = K (y - z) • f a z
          rw [hz, map_smul, hJT])
      rw [← T.integral_comp_comm hfI]
      exact integral_congr_ae (ha.mono fun z hz => by
        change K (y - z) • g a z = T (K (y - z) • f a z)
        rw [hz, map_smul])
    obtain ⟨hFi, hFe⟩ := hF P hP H e he φ U hU lam hlam y t ht
    refine ⟨(T.integrable_comp hFi).congr hRot.symm, ?_⟩
    change euclideanNorm (∫ a, (∫ z, K (y - z) • g a z) ∂P) ≤ _
    rw [integral_congr_ae hRot, T.integral_comp_comm hFi]
    change euclideanNorm (planarJ.transpose *ᵥ ∫ a, (∫ z, K (y - z) • f a z) ∂P) ≤ _
    have horth : planarJ.transpose.transpose * planarJ.transpose = 1 := by
      simpa only [Matrix.transpose_transpose] using p616_planarJ_mul_transpose
    rw [euclideanNorm_mulVec_of_orthogonal horth]
    exact hFe
  exact p427_expectation_heatGrad_bound_of_field hΛ.le g (S.measurable_grad 0 1) hgi
    hMb U hU lam hlam (half_pos hc) (by positivity)
    (p427_expectation_rotKernel_single_le_of_field hΛ.le g (S.measurable_grad 0 1) hgi
      hMb U hU lam hlam hC hE) H.homogenized hA r R hr hrR

end QSH
