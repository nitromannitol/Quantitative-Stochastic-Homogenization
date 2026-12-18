import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHeatTimeTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxSmoothing
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxPairingRadius
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Gaussian decay of the flux-corrector gradient

The smoothed actual gradient is a sum of shifted heat Hessian integrals.
Their stretched-exponential bounds give the scaling of (6.9).
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

/-- The Gaussian convolution of each entry gradient satisfies the bound (6.9). -/
theorem exists_fluxCorrector_gradient_gaussian_decay (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin d) (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • S.grad a i j y)) ∧
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • S.grad a i j y)) s
            (C * r ^ (-((d : ℝ) / 2))) := by
  let q : ℝ := max 1 s
  have hq : 1 ≤ q := le_max_left _ _
  obtain ⟨D, hD, htail⟩ := exists_corrector_flux_integrated_heatHessian_bound d hd K q hK hq
    (max_lt (by norm_num) hs₂)
  obtain ⟨κ, A, B, _, hκ, hA, hB, _, hpair⟩ := exists_corrector_flux_pairing_radius d hd K hK
  obtain ⟨_, _, _, _, _, _, hwindow⟩ := exists_corrector_flux_window_bounds d hd K hK
  let E : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨E * (d * (2 * D)), by positivity, ?_⟩
  intro P hP e he φ S i j x r hr
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨R, _, hR, _, hpair⟩ := hpair P hP
  obtain ⟨c, hc, hpair⟩ := hpair e he φ S
  obtain ⟨Y, _, hwin⟩ := hwindow P hP
  let H : Fin d → Fin d → Fin d → CoefficientField d K → ℝ := fun i j k a =>
    ∫ t in Ioi 0, heatHessianConv (t + r ^ 2) i j (fun y => representativeFlux φ a y k) x
  let V : CoefficientField d K → Vec d := fun a l => heatConv (r ^ 2)
    (fun y => S.grad a i j y l) x
  let θ : ℝ := D * r ^ (-((d : ℝ) / 2))
  have ht : 0 < r ^ 2 := by positivity
  have hm (l : Fin d) : Measurable (fun a => V a l) := by
    unfold V heatConv
    have hk : Measurable (fun p : CoefficientField d K × Vec d =>
        euclideanHeatKernel (r ^ 2) (x - p.2)) :=
      (continuous_euclideanHeatKernel _).measurable.comp (measurable_const.sub measurable_snd)
    have hf : Measurable (fun p : CoefficientField d K × Vec d => S.grad p.1 i j p.2 l) :=
      (measurable_pi_apply l).comp (S.measurable_grad i j)
    exact ((hk.mul hf).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  have hnorm : Measurable (fun a => euclideanNorm (V a)) :=
    continuous_euclideanNorm.measurable.comp (measurable_pi_iff.mpr hm)
  have hvec : Measurable (fun a => euclideanNorm (∫ y, heatKernel x r y • S.grad a i j y)) := by
    have hk : Measurable (fun p : CoefficientField d K × Vec d => heatKernel x r p.2) := by
      simp only [heatKernel_eq_euclideanHeatKernel_sub]
      exact (continuous_euclideanHeatKernel _).measurable.comp (measurable_const.sub measurable_snd)
    exact continuous_euclideanNorm.measurable.comp
      (((hk.smul (S.measurable_grad i j)).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable)
  have hv : ∀ᵐ a ∂P, ∀ l,
      Integrable (fun y => euclideanHeatKernel (r ^ 2) (x - y) * S.grad a i j y l) ∧
        V a l = H i l j a - H j l i a := by
    filter_upwards [hpair, hwin e he φ, ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP he φ]
      with a ha hw hrep
    intro l
    let g : Vec d → Vec d := fun y => (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c
    have hY := hw.1
    have hU : 0 ≤ K * (1 + Y a) + B := by positivity
    have henergy (k : Fin d) (ρ : ℝ) (hρ : 1 ≤ ρ) :
        eLpNorm (fun y => g y k) 2 (volume.restrict (ball 0 ρ)) ≤
          volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (K * (1 + Y a) + B) := (hw.2 B hB c hc k).1 ρ hρ
    have hleft := heatConv_fluxGradient_eq_shifted_integral ha.2.2 ha.2.1 hU (hR a) hA hκ
      henergy ha.1 ht x i j l
    have hshift (k : Fin d) : (fun y => g y k) =
        fun y => representativeFlux φ a y k + ((meanFlux φ) k - c k) := by
      funext y
      simp only [g, representativeFlux, Pi.sub_apply]
      ring
    have hi (b m k : Fin d) :
        (∫ t in Ioi 0, heatHessianConv (t + r ^ 2) b m (fun y => g y k) x) =
          H b m k a := by
      unfold H
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht'
      have ht'' : 0 < t + r ^ 2 := add_pos ht' ht
      rw [hshift k]
      exact heatHessianConv_add_const ht'' b m x
        ((hrep.moments k).integrable_heatHessian_mul ht'' b m (hrep.measurable k) x)
        ((meanFlux φ) k - c k)
    refine ⟨hleft.1, ?_⟩
    have heq := hleft.2
    rw [hi i l j, hi j l i] at heq
    exact heq
  have hcoord (l : Fin d) : OsBound P (fun a => |V a l|) q (θ + θ) := by
    have h₁ := (htail P hP e he φ i l j x r hr).2
    have h₂ := (htail P hP e he φ j l i x r hr).2
    refine (osBound_add h₁ h₂ hq).of_le_ae (hm l).abs ?_
    filter_upwards [hv] with a ha
    rw [(ha l).2]
    exact abs_sub _ _
  have hfin : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum := osBound_finset_sum (P := P) Finset.univ hfin hq (fun l _ => hcoord l)
  have hvector := hsum.of_le hnorm (fun a => euclideanNorm_le_sum_abs_apply (V a))
  have hi : ∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • S.grad a i j y) := by
    filter_upwards [hv] with a ha
    exact integrable_pi_iff.mpr fun l => by
      simpa only [heatKernel_eq_euclideanHeatKernel_sub, Pi.smul_apply, smul_eq_mul] using (ha l).1
  have hvector' := hvector.of_le_ae hvec (hi.mono fun a hia => by
    have heq : (∫ y, heatKernel x r y • S.grad a i j y) = V a := by
      ext l
      rw [eval_integral (fun k => hia.eval k) l]
      simp only [V, heatConv, heatKernel_eq_euclideanHeatKernel_sub, Pi.smul_apply, smul_eq_mul]
    rw [heq])
  have hb := hvector'.mono_exponent hs (le_max_right 1 s)
  refine ⟨hi, ?_⟩
  convert hb using 1
  simp [θ, E, Finset.sum_const]
  ring

end QSH
