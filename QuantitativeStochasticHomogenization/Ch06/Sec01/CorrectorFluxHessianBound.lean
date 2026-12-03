import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticHeatHessianBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof

/-!
# Heat Hessian decay for the actual corrector flux

At positive times large enough to split into two times of at least one,
the flux average estimate bounds its mixed heat Hessian.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- The large-time part of (6.11) for each scalar component of the given centered flux. -/
theorem exists_corrector_flux_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 2 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            s (C * T ^ (-(1 + (d : ℝ) / 4))) := by
  let q : ℝ := max 1 s
  have hq : 1 ≤ q := le_max_left _ _
  obtain ⟨C₀, hC₀, havg⟩ := exists_corrector_flux_gaussian_average_bound d hd K q hK
    (zero_lt_one.trans_le hq) (max_lt (by norm_num) hs₂)
  let D : ℝ := C₀ * (2 : ℝ) ^ ((d : ℝ) / 2) * 2 * (2 : ℝ) ^ (1 + (d : ℝ) / 4)
  let E : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨E * D, by dsimp [D]; positivity, ?_⟩
  intro P hP e he φ i j k x T hT
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨A, havg⟩ := havg P hP
  let t : ℝ := T / 2
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith
  have ht : 0 < t := by linarith
  have hT₀ : 0 < T := by linarith
  have htT : t + t = T := by dsimp [t]; ring
  let r : ℝ := Real.sqrt t
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr ht₁
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
  let c : ℝ := (A.mulVec e) k - (meanFlux φ) k
  let F : CoefficientField d K → Vec d → ℝ := fun a y => representativeFlux φ a y k - c
  have hFm : Measurable (fun p : CoefficientField d K × Vec d => F p.1 p.2) :=
    (measurable_representativeFlux φ k).sub_const _
  have hgood := ae_heatFormulaHypotheses_representativeFlux hd hK hP he φ
  have hF : ∀ᵐ a ∂P, HasGaussianMoments (F a) :=
    hgood.mono fun a ha => (ha.moments k).sub_const (ha.measurable k) c
  have hEq (a : CoefficientField d K) : ∀ᵐ v ∂(volume : Measure (Vec d)),
      F a v = ((a v).mulVec (e + φ.grad a v) - A.mulVec e) k := by
    filter_upwards [representativeFlux_ae_eq φ a] with v hv
    have h := congrFun hv k
    simp only [centeredFlux, Pi.sub_apply] at h ⊢
    simp only [F, c]
    linarith
  have hscalar (y : Vec d) :
      OsBound P (fun a => |heatConv t (F a) y|) q (C₀ * r ^ (-((d : ℝ) / 2))) := by
    obtain ⟨hi, ho⟩ := havg e he.le φ y r hr
    have hm : Measurable (fun a => |heatConv t (F a) y|) := by
      unfold heatConv
      have hker : Measurable (fun p : CoefficientField d K × Vec d =>
          euclideanHeatKernel t (y - p.2)) :=
        (continuous_euclideanHeatKernel t).measurable.comp
          (measurable_const.sub measurable_snd)
      exact (((hker.mul hFm).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable).abs
    apply ho.of_le_ae hm
    filter_upwards [hi] with a ha
    have hvalue :
        heatConv t (F a) y = (∫ v, heatKernel y r v •
          ((a v).mulVec (e + φ.grad a v) - A.mulVec e)) k := by
      rw [eval_integral (fun l => ha.eval l) k]
      unfold heatConv
      apply integral_congr_ae
      filter_upwards [hEq a] with v hv
      simp only [Pi.smul_apply, smul_eq_mul, heatKernel_eq_euclideanHeatKernel_sub, hr_sq, hv]
    rw [hvalue]
    exact abs_apply_le_euclideanNorm _ _
  have hθ : 0 < C₀ * r ^ (-((d : ℝ) / 2)) := by positivity
  have hh := osBound_abs_heatHessianConv_add hFm hF ht ht hq hθ hscalar i j x
  rw [htT] at hh
  have hm : Measurable (fun a => |heatHessianConv T i j
      (fun y => representativeFlux φ a y k) x|) := by
    unfold heatHessianConv
    have hker : Measurable (fun p : CoefficientField d K × Vec d =>
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - p.2)) :=
      (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top
        (contDiff_euclideanHeatKernel T) i) j).continuous.measurable.comp
        (measurable_const.sub measurable_snd)
    exact (((hker.mul (measurable_representativeFlux φ k)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable).abs
  have hh' := hh.of_le_ae hm (hgood.mono fun a ha => by
    have heq := heatHessianConv_add_const hT₀ i j x
      ((ha.moments k).integrable_heatHessian_mul hT₀ i j (ha.measurable k) x) (-c)
    simpa only [F, sub_eq_add_neg, heq, le_refl])
  have hscale :
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t) * (C₀ * r ^ (-((d : ℝ) / 2))) =
        D * T ^ (-(1 + (d : ℝ) / 4)) := by
    rw [show r = Real.sqrt t from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
      show (1 / 2 : ℝ) * (-((d : ℝ) / 2)) = -((d : ℝ) / 4) by ring]
    calc
      _ = C₀ * (2 : ℝ) ^ ((d : ℝ) / 2) * 2 * t ^ (-(1 + (d : ℝ) / 4)) := by
        rw [show -(1 + (d : ℝ) / 4) = -1 + -((d : ℝ) / 4) by ring,
          Real.rpow_add ht, Real.rpow_neg_one]
        ring
      _ = _ := by
        dsimp [t, D]
        rw [Real.div_rpow hT₀.le (by norm_num : 0 ≤ (2 : ℝ)),
          Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_inv_eq_mul]
        ring
  rw [hscale] at hh'
  simpa only [E, mul_assoc] using hh'.mono_exponent hs (le_max_right 1 s)

end QSH
