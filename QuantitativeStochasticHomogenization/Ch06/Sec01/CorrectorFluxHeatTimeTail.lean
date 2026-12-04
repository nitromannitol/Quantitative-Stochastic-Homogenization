import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHessianBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortHeatHessian
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticHeatTimeTail

/-!
# Stochastic decay of integrated flux Hessians

The derivative bound at positive times gives the sharp spatial scale after a
shift by the square of that scale.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

/-- The sharp scalar flux Hessian decay holds on the whole time interval starting at one. -/
theorem exists_corrector_flux_heatHessian_bound_of_one_le (d : ℕ) (hd : 2 ≤ d)
    (K q : ℝ) (hK : 1 < K) (hq : 1 ≤ q) (hq₂ : q < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
          OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
            q (C * T ^ (-(1 + (d : ℝ) / 4))) := by
  obtain ⟨C₁, hC₁, hshort⟩ := exists_corrector_flux_short_heatHessian_bound d hd K q hK hq hq₂
  obtain ⟨C₂, hC₂, hlong⟩ := exists_corrector_flux_heatHessian_bound d hd K q hK
    (zero_lt_one.trans_le hq) hq₂
  let p : ℝ := (d : ℝ) / 4
  let C := max (C₁ * (2 : ℝ) ^ (1 + p)) C₂
  have hC : 0 < C := hC₂.trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro P hP e he φ i j k x T hT
  by_cases hlarge : 2 ≤ T
  · refine (hlong P hP e he φ i j k x T hlarge).mono_scale ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hsmall : T ≤ 2 := le_of_not_ge hlarge
    have hp : 0 ≤ p := by dsimp [p]; positivity
    refine (hshort P hP e he φ i j k x T hT hsmall).mono_scale ?_
    calc
      C₁ = C₁ * (2 : ℝ) ^ (1 + p) * (2 : ℝ) ^ (-(1 + p)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C * T ^ (-(1 + p)) :=
        mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hT) hsmall (by linarith))
          (by positivity) hC.le

/-- The shifted time integral of a scalar flux Hessian decays as (r^{-d/2}). -/
theorem exists_corrector_flux_integrated_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K q : ℝ) (hK : 1 < K) (hq : 1 ≤ q) (hq₂ : q < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
        (i j k : Fin d) (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, IntegrableOn (fun t => heatHessianConv (t + r ^ 2) i j
            (fun y => representativeFlux φ a y k) x) (Ioi 0)) ∧
          OsBound P (fun a => |∫ t in Ioi 0, heatHessianConv (t + r ^ 2) i j
            (fun y => representativeFlux φ a y k) x|) q (C * r ^ (-((d : ℝ) / 2))) := by
  obtain ⟨D, hD, hdecay⟩ := exists_corrector_flux_heatHessian_bound_of_one_le d hd K q hK hq hq₂
  let p : ℝ := (d : ℝ) / 4
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨D / p, div_pos hD hp, ?_⟩
  intro P hP e he φ i j k x r hr
  let : IsProbabilityMeasure P := hP.1
  let F : ℝ → CoefficientField d K → ℝ := fun t a =>
    ∫ y, heatHessianKernel t i j (x - y) * representativeFlux φ a y k
  have hFm : Measurable (Function.uncurry F) :=
    measurable_representativeFlux_heatHessianKernel φ i j k x
  have hra : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 < r ^ 2 := zero_lt_one.trans_le hra
  have hF (T : ℝ) (hT : 1 ≤ T) :
      OsBound P (fun a => |F T a|) q (D * T ^ (-(1 + p))) := by
    simpa only [F, ← heatHessianConv_eq_kernel (zero_lt_one.trans_le hT)] using
      hdecay P hP e he φ i j k x T hT
  obtain ⟨hInt, hb⟩ := osBound_abs_integral_Ioi_of_rpow hFm hq hp hD ha
    (fun t ht => hF t (hra.trans ht))
  have hpow : (r ^ 2) ^ (-p) = r ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le]
    congr 1
    dsimp [p]
    ring
  rw [hpow] at hb
  have hpre : (fun t : ℝ => t + r ^ 2) ⁻¹' Ioi (r ^ 2) = Ioi 0 := by
    ext t
    simp only [mem_preimage, mem_Ioi, lt_add_iff_pos_left]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (r ^ 2)
  have hEmb := (Homeomorph.addRight (r ^ 2)).isClosedEmbedding.measurableEmbedding
  have htime (a : CoefficientField d K) :
      (∫ t in Ioi 0, heatHessianConv (t + r ^ 2) i j (fun y => representativeFlux φ a y k) x) =
      ∫ t in Ioi (r ^ 2), F t a := by
    rw [← hpre]
    calc
      _ = ∫ t in (fun t : ℝ => t + r ^ 2) ⁻¹' Ioi (r ^ 2), F (t + r ^ 2) a := by
        apply setIntegral_congr_fun (measurableSet_Ioi.preimage (measurable_id.add_const _))
        intro t ht
        have ht' : r ^ 2 < t + r ^ 2 := ht
        exact heatHessianConv_eq_kernel (ha.trans ht') i j _ x
      _ = _ := hmp.setIntegral_preimage_emb hEmb (fun t : ℝ => F t a) (Ioi (r ^ 2))
  refine ⟨?_, by simpa only [htime] using hb⟩
  filter_upwards [hInt] with a hInta
  have hshift := (hmp.integrableOn_comp_preimage hEmb).mpr hInta
  rw [hpre] at hshift
  exact IntegrableOn.congr_fun hshift (fun t ht =>
    (heatHessianConv_eq_kernel (add_pos ht ha) i j _ x).symm) measurableSet_Ioi

end QSH
