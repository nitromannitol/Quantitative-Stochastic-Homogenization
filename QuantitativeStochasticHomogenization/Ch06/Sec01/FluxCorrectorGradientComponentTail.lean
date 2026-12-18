import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxPairingRadius
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxWindowInputs
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedGradientUnitBallBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxLogarithmicTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHeatHessianVectorBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortHeatHessian
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Scalar gradient bounds for flux correctors

The local heat estimate combines a common flux energy bound with the common
pairing radius for all unit-slope correctors.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- A common random flux amplitude and pairing radius bound every scalar component
of the gradient of each given unit-slope flux corrector on the unit ball. -/
theorem exists_fluxCorrector_gradient_component_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C Kg κ A Cab T C₀ C₁ : ℝ,
      0 < ε ∧ 0 < C ∧ 0 ≤ Kg ∧ 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Cab ∧ 0 < T ∧
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ (Y R : CoefficientField d K → ℝ),
          OsBound P Y (2 + ε) C ∧ (∀ a, 1 ≤ R a) ∧ OsBound P R 1 T ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P,
              0 ≤ Y a ∧ ∀ i j k : Fin d,
                eLpNorm (fun x => S.grad a i j x k) 2 (volume.restrict (ball 0 1)) ≤
                  2 * (2 * (volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) *
                      ENNReal.ofReal (K * (1 + Y a) + Cab)) +
                    ENNReal.ofReal (C₀ * (Kg * (K * (1 + Y a) + Cab))) *
                      volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
                    ENNReal.ofReal (C₁ * (Kg * (K * (1 + Y a) + Cab)) *
                      Real.log (R a ^ 2)) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
                    ENNReal.ofReal (C₁ / κ * A) *
                      volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ)) := by
  obtain ⟨ε, C, Kg, hε, hC, hKg, hwindow⟩ :=
    exists_corrector_flux_window_bounds d hd K hK
  obtain ⟨κ, A, Cab, T, hκ, hA, hCab, hT, hpair⟩ :=
    exists_corrector_flux_pairing_radius d hd K hK
  obtain ⟨C₀, C₁, hC₀, hC₁, hheat⟩ :=
    exists_eLpNorm_heatSelectedGradient_unitBall_le d
  refine ⟨ε, C, Kg, κ, A, Cab, T, C₀, C₁, hε, hC, hKg, hκ, hA, hCab, hT,
    hC₀, hC₁, ?_⟩
  intro P hP
  obtain ⟨Y, hY, hwindow⟩ := hwindow P hP
  obtain ⟨R, _hRm, hR, hRo, hpair⟩ := hpair P hP
  refine ⟨Y, R, hY, hR, hRo, ?_⟩
  intro e he φ S
  obtain ⟨c, hc, hpair⟩ := hpair e he φ S
  filter_upwards [hwindow e he φ, hpair] with a hw hp
  let g : Vec d → Vec d := fun y =>
    (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c
  let U : ℝ := K * (1 + Y a) + Cab
  have hU : 0 ≤ U := by
    dsimp [U]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hK.le) (add_nonneg zero_le_one hw.1)) hCab
  have hM : 0 ≤ Kg * U := mul_nonneg hKg hU
  have hgauss : ∀ k x, euclideanNorm x ≤ 1 →
      Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ Kg * U := by
    intro k x hx
    exact (hw.2 Cab hCab c hc k).2 4 (by norm_num) x hx
  have hmid : ∀ k, ∀ t ∈ Icc (1 : ℝ) (R a ^ 2), ∀ x ∈ ball (0 : Vec d) 1,
      Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel (2 * t) (x - y) * |g y k| ≤ Kg * U := by
    intro k t ht x hx
    have hx' : euclideanNorm x ≤ 1 := by
      have hx₀ : euclideanNorm (x - 0) < 1 := hx
      simpa only [sub_zero] using hx₀.le
    exact (hw.2 Cab hCab c hc k).2 (2 * t) (by linarith [ht.1]) x hx'
  have hb (k : Fin d) : eLpNorm (fun y => g y k) 2 (volume.restrict (ball 0 2)) ≤
      volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal U :=
    (hw.2 Cab hCab c hc k).1 2 (by norm_num)
  refine ⟨hw.1, ?_⟩
  intro i j k
  have h := hheat hp.2.1 hp.2.2 hM hM (hR a) hA hκ hgauss hmid hp.1 i j k
  refine h.trans ?_
  calc
    _ ≤ (2 * (volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) +
          ENNReal.ofReal (C₀ * (Kg * U)) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ * (Kg * U) * Real.log (R a ^ 2)) *
            volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ / κ * A) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ)) +
        (2 * (volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) +
          ENNReal.ofReal (C₀ * (Kg * U)) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ * (Kg * U) * Real.log (R a ^ 2)) *
            volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ / κ * A) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ)) := by
              gcongr <;> exact hb _
    _ = _ := by dsimp [U]; ring

/-! ### Step 1 of Lemma 6.1: the times `t ≥ 1` by (6.11) and Lemma A.4

AKM Lemma 6.1, Step 1 (pp. 246–247). By (6.11) in the `O_{2+δ}` form,
`|∂ᵢ∂ⱼΦ_t * g_k|(x) ≤ O_{2+δ}(C t^{-5/4})` for `t ≥ 1`; Lemma A.4 integrates this in `t > 1`, and
again, after squaring, over `x ∈ B₁`. This replaces the high-contrast pairing radius and the
`log R²` window. The common random variable for all unit slopes and all correctors comes from the
correctors of the basis slopes, by linearity in the slope and the uniqueness of the corrector
gradient (filled gap: the statement asks for one random variable for all slopes). -/

section LargeTime

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

private theorem measurable_heatHessianKernel_integral_joint {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω × Vec d → ℝ} (hF : Measurable F) (i j : Fin d) :
    Measurable (fun q : (ℝ × Vec d) × Ω =>
      ∫ y, heatHessianKernel q.1.1 i j (q.1.2 - y) * F (q.2, y)) := by
  have ht : Measurable (fun p : ((ℝ × Vec d) × Ω) × Vec d => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hy : Measurable (fun p : ((ℝ × Vec d) × Ω) × Vec d => p.1.1.2 - p.2) :=
    (measurable_snd.comp (measurable_fst.comp measurable_fst)).sub measurable_snd
  have ha : Measurable (fun p : ((ℝ × Vec d) × Ω) × Vec d => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hk : Measurable (fun p : ((ℝ × Vec d) × Ω) × Vec d =>
      heatHessianKernel p.1.1.1 i j (p.1.1.2 - p.2)) :=
    (measurable_heatHessianKernel i j).comp (ht.prodMk hy)
  have hF' : Measurable (fun p : ((ℝ × Vec d) × Ω) × Vec d => F (p.1.2, p.2)) :=
    hF.comp (ha.prodMk measurable_snd)
  exact ((hk.mul hF').stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- The norm `|(∂ᵢ∂ⱼΦ_T * g_k)(x)|_i` of (6.11) for the flux of a corrector, at the time
`T = max t 1`. -/
private noncomputable def largeTimeNorm (ψ : Corrector P e) (j k : Fin d) (t : ℝ) (x : Vec d)
    (a : CoefficientField d K) : ℝ :=
  euclideanNorm (fun i => heatHessianConv (max t 1) i j (fun y => representativeFlux ψ a y k) x)

private theorem largeTimeNorm_nonneg (ψ : Corrector P e) (j k : Fin d) (t : ℝ) (x : Vec d)
    (a : CoefficientField d K) : 0 ≤ largeTimeNorm ψ j k t x a :=
  Real.sqrt_nonneg _

private theorem measurable_largeTimeNorm_comp {α : Type*} [MeasurableSpace α]
    (ψ : Corrector P e) (j k : Fin d) {τ : α → ℝ} {ξ : α → Vec d}
    {ω : α → CoefficientField d K} (hτ : Measurable τ) (hξ : Measurable ξ) (hω : Measurable ω) :
    Measurable (fun z => largeTimeNorm ψ j k (τ z) (ξ z) (ω z)) := by
  have hpos : ∀ t : ℝ, 0 < max t 1 := fun t => lt_of_lt_of_le one_pos (le_max_right _ _)
  have h : (fun z => largeTimeNorm ψ j k (τ z) (ξ z) (ω z)) =
      fun z => euclideanNorm (fun i => ∫ y, heatHessianKernel (max (τ z) 1) i j (ξ z - y) *
        representativeFlux ψ (ω z) y k) := by
    funext z
    simp only [largeTimeNorm, heatHessianConv_eq_kernel (hpos (τ z))]
  rw [h]
  refine continuous_euclideanNorm_vec.measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  exact (measurable_heatHessianKernel_integral_joint (measurable_representativeFlux ψ k) i j).comp
    (((hτ.max measurable_const).prodMk hξ).prodMk hω)

/-- **Step 1 of Lemma 6.1, random part** (pp. 246–247), for one corrector. By (6.11) and
Lemma A.4 in time, `∫_{t>1} |∂ᵢ∂ⱼΦ_t * g_k|(x) dt ≤ O_{2+δ}(C)` for each `x`; summing over
`j, k`, squaring and applying Lemma A.4 over `B₁` gives a function `Z` of `x` whose `L²(B₁)` norm is
at most `W ≤ O_{2+δ}(C)`, and which bounds every time integral almost everywhere in `B₁`. -/
theorem exists_osBound_eLpNorm_heatHessian_largeTime (d : ℕ) (hd : 2 ≤ d) (K : ℝ)
    (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ ψ : Corrector P e,
          ∃ (Z : CoefficientField d K → Vec d → ℝ) (W : CoefficientField d K → ℝ),
            (∀ a x, 0 ≤ Z a x) ∧ (∀ a, 0 ≤ W a) ∧
            OsBound P W (2 + δ) C ∧
            ∀ᵐ a ∂P, eLpNorm (Z a) 2 (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (W a) ∧
              ∀ i j k : Fin d, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) 1)),
                ∫⁻ t in Ioi 1,
                  ‖heatHessianConv t i j (fun y => representativeFlux ψ a y k) x‖ₑ ≤
                  ENNReal.ofReal (Z a x) := by
  obtain ⟨δ, hδ, h611⟩ := exists_corrector_flux_heatHessian_vector_bounds d hd K hK
  obtain ⟨C₁, C₂, -, hC₂, h611⟩ := h611 1 one_pos (by norm_num)
  set Θ : ℝ := C₂ * 4 with hΘdef
  have hΘ : 0 < Θ := by positivity
  set Θ₂ : ℝ := ∑ _p : Fin d × Fin d, Θ with hΘ₂def
  have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  have hΘ₂ : 0 < Θ₂ := Finset.sum_pos (fun _ _ => hΘ) hne
  have hV : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  refine ⟨δ, (volume.real (ball (0 : Vec d) 1) * Θ₂ ^ (2 : ℝ)) ^ (1 / 2 : ℝ), hδ,
    Real.rpow_pos_of_pos (mul_pos hV (Real.rpow_pos_of_pos hΘ₂ _)) _, ?_⟩
  intro P hP e he ψ
  have : IsProbabilityMeasure P := hP.1
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) 1)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 1)
  -- the time weight `θ(t) = C₂ t^{-5/4}` on `t > 1`
  set θ : ℝ → ℝ := fun t => C₂ * (max t 1) ^ (-(5 / 4) : ℝ) with hθdef
  have hθm : Measurable θ :=
    ((measurable_id.max measurable_const).pow_const _).const_mul _
  have hθeq : EqOn θ (fun t => C₂ * t ^ (-(5 / 4) : ℝ)) (Ioi 1) := fun t ht => by
    simp only [hθdef, max_eq_left (le_of_lt (mem_Ioi.mp ht))]
  have hθi : Integrable θ (volume.restrict (Ioi 1)) :=
    IntegrableOn.congr_fun (f := fun t => C₂ * t ^ (-(5 / 4) : ℝ))
      (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5 / 4) : ℝ) < -1)
        one_pos) C₂) hθeq.symm measurableSet_Ioi
  have hθint : ∫ t in Ioi 1, θ t = Θ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hθeq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-(5 / 4) : ℝ) < -1) one_pos]
    norm_num [hΘdef]
  -- Lemma A.4 in time, at a fixed point `x`
  have hstep1 : ∀ (j k : Fin d) (x : Vec d),
      (∀ᵐ a ∂P, Integrable (fun t => largeTimeNorm ψ j k t x a) (volume.restrict (Ioi 1))) ∧
        OsBound P (fun a => ∫ t in Ioi 1, largeTimeNorm ψ j k t x a) (2 + δ) Θ := by
    intro j k x
    have hXm : Measurable (fun p : ℝ × CoefficientField d K => largeTimeNorm ψ j k p.1 x p.2) :=
      measurable_largeTimeNorm_comp ψ j k measurable_fst measurable_const measurable_snd
    have h := osBound_integral (P := P) (μ := volume.restrict (Ioi 1))
      (X := fun t a => largeTimeNorm ψ j k t x a)
      (by linarith : (1 : ℝ) ≤ 2 + δ) hXm (fun t a => largeTimeNorm_nonneg ψ j k t x a)
      hθm hθi (by rw [hθint]; exact hΘ)
      (fun t => (h611 P hP e he ψ j k x (max t 1) (le_max_right _ _)).2.2)
    rw [hθint] at h
    exact h
  -- the sum over `j, k`
  have hZm : Measurable (fun q : Vec d × CoefficientField d K =>
      ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t q.1 q.2) := by
    refine Finset.measurable_sum _ fun p _ => ?_
    have hL : Measurable (fun q : (Vec d × CoefficientField d K) × ℝ =>
        largeTimeNorm ψ p.1 p.2 q.2 q.1.1 q.1.2) :=
      measurable_largeTimeNorm_comp ψ p.1 p.2 measurable_snd (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)
    exact (hL.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 1))).measurable
  have hZ0 : ∀ a x, 0 ≤ ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a :=
    fun a x => Finset.sum_nonneg fun p _ =>
      integral_nonneg fun t => largeTimeNorm_nonneg ψ p.1 p.2 t x a
  have hstep2 : ∀ x : Vec d, OsBound P
      (fun a => ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a) (2 + δ) Θ₂ :=
    fun x => osBound_finset_sum Finset.univ hne (by linarith) (fun p _ => (hstep1 p.1 p.2 x).2)
  -- the square, and Lemma A.4 over `B₁`
  have hsq : ∀ x : Vec d, OsBound P
      (fun a => (∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a) ^ (2 : ℝ))
      ((2 + δ) / 2) (Θ₂ ^ (2 : ℝ)) :=
    fun x => (hstep2 x).rpow (fun a => hZ0 a x) two_pos
  have hXm₂ : Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d K) =>
      (∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a) ^ (2 : ℝ)) :=
    hZm.pow_const _
  have hconst : ∫ _x in ball (0 : Vec d) 1, Θ₂ ^ (2 : ℝ) =
      volume.real (ball (0 : Vec d) 1) * Θ₂ ^ (2 : ℝ) := by
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  have hspace := osBound_integral (P := P) (μ := volume.restrict (ball (0 : Vec d) 1))
    (s := (2 + δ) / 2) (by linarith) hXm₂ (fun x a => Real.rpow_nonneg (hZ0 a x) _)
    measurable_const (integrable_const _)
    (by simp only [hconst]; exact mul_pos hV (Real.rpow_pos_of_pos hΘ₂ _)) hsq
  simp only [hconst] at hspace
  -- the random variable `W`
  set W : CoefficientField d K → ℝ := fun a => (∫ x in ball (0 : Vec d) 1,
    (∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    with hWdef
  have hW0 : ∀ a, 0 ≤ W a := fun a => Real.rpow_nonneg (integral_nonneg fun x =>
    Real.rpow_nonneg (hZ0 a x) _) _
  have hWo : OsBound P W (2 + δ)
      ((volume.real (ball (0 : Vec d) 1) * Θ₂ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
    have h := hspace.2.rpow (fun a => integral_nonneg fun x => Real.rpow_nonneg (hZ0 a x) _)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [show (2 + δ) / 2 / (1 / 2) = 2 + δ by ring] at h
  refine ⟨fun a x => ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a, W,
    hZ0, hW0, hWo, ?_⟩
  -- the time integrals are finite for a.e. `x`, almost surely
  have hfin_meas : MeasurableSet {q : Vec d × CoefficientField d K |
      ∀ p : Fin d × Fin d,
        ∫⁻ t in Ioi 1, ENNReal.ofReal (largeTimeNorm ψ p.1 p.2 t q.1 q.2) < ⊤} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun p => measurableSet_lt ?_ measurable_const
    have hL : Measurable (fun q : (Vec d × CoefficientField d K) × ℝ =>
        ENNReal.ofReal (largeTimeNorm ψ p.1 p.2 q.2 q.1.1 q.1.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_largeTimeNorm_comp ψ p.1 p.2 measurable_snd
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
    exact hL.lintegral_prod_right' (ν := volume.restrict (Ioi 1))
  have hfin : ∀ᵐ a ∂P, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) 1)),
      ∀ p : Fin d × Fin d, ∫⁻ t in Ioi 1, ENNReal.ofReal (largeTimeNorm ψ p.1 p.2 t x a) < ⊤ := by
    refine (Measure.ae_ae_comm (μ := volume.restrict (ball (0 : Vec d) 1)) (ν := P)
      (p := fun x a => ∀ p : Fin d × Fin d,
        ∫⁻ t in Ioi 1, ENNReal.ofReal (largeTimeNorm ψ p.1 p.2 t x a) < ⊤) hfin_meas).1 ?_
    refine Eventually.of_forall fun x => ae_all_iff.mpr fun p => ?_
    filter_upwards [(hstep1 p.1 p.2 x).1] with a ha
    exact ha.lintegral_lt_top
  filter_upwards [hspace.1, hfin] with a hint hfa
  refine ⟨?_, fun i j k => ?_⟩
  · -- the `L²(B₁)` norm of `Z`
    have hZa : AEStronglyMeasurable
        (fun x => ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a)
        (volume.restrict (ball (0 : Vec d) 1)) :=
      (hZm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hmem : MemLp (fun x => ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a)
        2 (volume.restrict (ball (0 : Vec d) 1)) := by
      refine (memLp_two_iff_integrable_sq hZa).mpr ?_
      simpa only [Real.rpow_two] using hint
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hnorm : ∀ x, ‖∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a‖ =
        ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a :=
      fun x => Real.norm_of_nonneg (hZ0 a x)
    simp only [hWdef, ENNReal.toReal_ofNat, hnorm, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  · -- every time integral is bounded by `Z`
    filter_upwards [hfa] with x hx
    have hpt : ∫⁻ t in Ioi 1,
          ‖heatHessianConv t i j (fun y => representativeFlux ψ a y k) x‖ₑ ≤
        ∫⁻ t in Ioi 1, ENNReal.ofReal (largeTimeNorm ψ j k t x a) := by
      refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := abs_apply_le_euclideanNorm
        (fun i => heatHessianConv (max t 1) i j (fun y => representativeFlux ψ a y k) x) i
      simpa only [largeTimeNorm, max_eq_left (le_of_lt (mem_Ioi.mp ht))] using h
    have hint_t : ∫ t in Ioi 1, largeTimeNorm ψ j k t x a =
        (∫⁻ t in Ioi 1, ENNReal.ofReal (largeTimeNorm ψ j k t x a)).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun t => largeTimeNorm_nonneg ψ j k t x a)
        (measurable_largeTimeNorm_comp ψ j k measurable_id measurable_const
          measurable_const).aestronglyMeasurable
    have hle : ∫ t in Ioi 1, largeTimeNorm ψ j k t x a ≤
        ∑ p : Fin d × Fin d, ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a :=
      Finset.single_le_sum
        (f := fun p : Fin d × Fin d => ∫ t in Ioi 1, largeTimeNorm ψ p.1 p.2 t x a)
        (fun p _ => integral_nonneg fun t => largeTimeNorm_nonneg ψ p.1 p.2 t x a)
        (Finset.mem_univ (j, k))
    have hxjk : ∫⁻ t in Ioi 1, ENNReal.ofReal (largeTimeNorm ψ j k t x a) < ⊤ := hx (j, k)
    refine hpt.trans ?_
    rw [← ENNReal.ofReal_toReal hxjk.ne, ← hint_t]
    exact ENNReal.ofReal_le_ofReal hle

end LargeTime

/-! ### The component bound with the times `t ≥ 1` in one piece -/

section ComponentLargeTime

variable {d : ℕ}

/-- The heat Hessian convolution is linear in the flux, up to a null set. -/
private theorem heatHessianConv_eq_sum_of_ae_eq {ι : Type*} (s : Finset ι) {f : Vec d → ℝ}
    {g : ι → Vec d → ℝ} (c : ι → ℝ) (hg : ∀ m ∈ s, HasGaussianMoments (g m))
    (hgm : ∀ m ∈ s, Measurable (g m)) (hfg : f =ᵐ[volume] fun y => ∑ m ∈ s, c m * g m y)
    {t : ℝ} (ht : 0 < t) (i j : Fin d) (x : Vec d) :
    heatHessianConv t i j f x = ∑ m ∈ s, c m * heatHessianConv t i j (g m) x := by
  unfold heatHessianConv
  set Ψ := coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel (d := d) t))
    with hΨ
  have hae : (fun y => Ψ (x - y) * f y) =ᵐ[volume]
      fun y => Ψ (x - y) * ∑ m ∈ s, c m * g m y :=
    hfg.mono fun y hy => by
      show Ψ (x - y) * f y = Ψ (x - y) * ∑ m ∈ s, c m * g m y
      rw [hy]
  have hfun : (fun y => Ψ (x - y) * ∑ m ∈ s, c m * g m y) =
      fun y => ∑ m ∈ s, c m * (Ψ (x - y) * g m y) := by
    funext y
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [integral_congr_ae hae, hfun, integral_finsetSum s (fun m hm =>
    ((hg m hm).integrable_heatHessian_mul ht i j (hgm m hm) x).const_mul (c m))]
  exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _

/-- **The scalar gradient bound of the flux correctors, Step 1 of Lemma 6.1 as printed**
(pp. 246–247). For every unit slope and every flux corrector, each component of the gradient
is bounded on `B₁` by `A₀ (1 + Y) + 2 W`, where `Y ≤ O_{2+ε}(C)` is the common flux amplitude of the
small times and `W ≤ O_{2+δ}(C_W)` bounds the times `t ≥ 1` through (6.11) and Lemma A.4. `W` is
built from the correctors of the basis slopes; for a general slope, the flux is the linear
combination of the basis fluxes, by the uniqueness of the corrector gradient. -/
theorem exists_fluxCorrector_gradient_component_bound_largeTime (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C δ Cw A₀ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < δ ∧ 0 < Cw ∧ 0 < A₀ ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ Y W : CoefficientField d K → ℝ,
          OsBound P Y (2 + ε) C ∧ (∀ a, 0 ≤ W a) ∧ OsBound P W (2 + δ) Cw ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
            ∀ᵐ a ∂P, 0 ≤ Y a ∧ ∀ i j k : Fin d,
              eLpNorm (fun x => S.grad a i j x k) 2 (volume.restrict (ball 0 1)) ≤
                ENNReal.ofReal (A₀ * (1 + Y a) + 2 * W a) := by
  obtain ⟨ε, C, Kg, hε, hC, hKg, hwindow⟩ := exists_corrector_flux_window_bounds d hd K hK
  obtain ⟨δ, Cm, hδ, hCm, hlarge⟩ := exists_osBound_eLpNorm_heatHessian_largeTime d hd K hK
  obtain ⟨C₀, hC₀, hheat⟩ := exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime d
  have hK0 : 0 < K := by linarith
  set v₁ : ℝ := (volume (ball (0 : Vec d) 1)).toReal ^ (1 / 2 : ℝ) with hv₁def
  set v₂ : ℝ := (volume (ball (0 : Vec d) 2)).toReal ^ (1 / 2 : ℝ) with hv₂def
  have hv₁ : 0 ≤ v₁ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hv₂ : 0 ≤ v₂ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨ε, C, δ, ∑ _m : Fin d, Cm, 2 * (2 * v₂ * K + C₀ * (Kg * K) * v₁) + 1, hε, hC, hδ,
    Finset.sum_pos (fun _ _ => hCm) hne, by positivity, ?_⟩
  intro P hP
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨Y, hY, hwindow⟩ := hwindow P hP
  let H : HomogenizationData P := Classical.choice (homogenizationDataExists d hd K hK P hP)
  have hunit : ∀ m : Fin d, euclideanNorm (unitVector m : Vec d) = 1 := fun m => by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  choose Z W hZ0 hW0 hWo hZW using fun m : Fin d =>
    hlarge P hP (unitVector m) (hunit m) (H.corrector (unitVector m))
  refine ⟨Y, fun a => ∑ m, W m a, hY, fun a => Finset.sum_nonneg fun m _ => hW0 m a,
    osBound_finset_sum Finset.univ hne (by linarith) (fun m _ => hWo m), ?_⟩
  intro e he φ S
  filter_upwards [hwindow e he φ, Corrector.ae_grad_eq hd hK.le hP φ (H.linearize.corrector e),
    ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP he φ,
    ae_all_iff.mpr fun m => ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP (hunit m)
      (H.corrector (unitVector m)),
    ae_all_iff.mpr hZW, S.heat_selected] with a hw hga hgφ hgψ hzw hS
  -- the flux `g = a(e + ∇φ)` satisfies the hypotheses of the heat formula
  set g : Vec d → Vec d := fun y => (coefficientRepresentative a y).mulVec (e + φ.grad a y)
    with hgdef
  have hgk : ∀ k, (fun y => g y k) = fun y => representativeFlux φ a y k + meanFlux φ k := by
    intro k
    funext y
    simp only [hgdef, representativeFlux, Pi.sub_apply, sub_add_cancel]
  have hgH : HeatFormulaHypotheses g := by
    refine ⟨fun k => ?_, fun k R => ?_, fun k => ?_, fun k i j => ?_⟩
    · rw [hgk k]
      exact (hgφ.measurable k).add_const _
    · rw [hgk k]
      exact (hgφ.memLp_ball k R).add (memLp_const _)
    · rw [hgk k]
      simpa only [sub_neg_eq_add] using
        (hgφ.moments k).sub_const (hgφ.measurable k) (-(meanFlux φ k))
    · rw [hgk k]
      exact (hgφ.decay k i j).add_const (hgφ.moments k) (hgφ.measurable k) (meanFlux φ k)
  have hgS : IsHeatSelectedFluxGradient g (S.grad a) := by
    refine hS.of_ae_eq_add_const (meanFlux φ) ?_
    filter_upwards [representativeFlux_ae_eq φ a] with y hy
    show centeredFlux φ a y + meanFlux φ = g y
    rw [← hy]
    simp only [hgdef, representativeFlux, sub_add_cancel]
  -- the small-time inputs
  have hw0 := hw.2 0 le_rfl 0 (fun k => by simp)
  have hX : 0 ≤ K * (1 + Y a) := mul_nonneg hK0.le (by linarith [hw.1])
  have hM : 0 ≤ Kg * (K * (1 + Y a)) := mul_nonneg hKg hX
  have hgauss : ∀ k x, euclideanNorm x ≤ 1 →
      Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ Kg * (K * (1 + Y a)) := by
    intro k x hx
    simpa only [Pi.zero_apply, sub_zero, add_zero] using (hw0 k).2 4 (by norm_num) x hx
  have hb : ∀ k, eLpNorm (fun y => g y k) 2 (volume.restrict (ball 0 2)) ≤
      ENNReal.ofReal (v₂ * (K * (1 + Y a))) := by
    intro k
    have h := (hw0 k).1 2 (by norm_num)
    simp only [Pi.zero_apply, sub_zero, add_zero] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hv₂, hv₂def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by norm_num), ENNReal.ofReal_toReal (volume_ball_ne_top' 0 2)]
  -- the fluxes of the basis correctors, and the linearity in the slope
  set F : Fin d → Vec d → Vec d := fun m y => (coefficientRepresentative a y).mulVec
    (unitVector m + (H.corrector (unitVector m)).grad a y) with hFdef
  have hFk : ∀ m k, (fun y => F m y k) = fun y =>
      representativeFlux (H.corrector (unitVector m)) a y k +
        meanFlux (H.corrector (unitVector m)) k := by
    intro m k
    funext y
    simp only [hFdef, representativeFlux, Pi.sub_apply, sub_add_cancel]
  have hFmom : ∀ m k, HasGaussianMoments (fun y => F m y k) := by
    intro m k
    rw [hFk m k]
    simpa only [sub_neg_eq_add] using ((hgψ m).moments k).sub_const ((hgψ m).measurable k)
      (-(meanFlux (H.corrector (unitVector m)) k))
  have hFmeas : ∀ m k, Measurable (fun y => F m y k) := by
    intro m k
    rw [hFk m k]
    exact ((hgψ m).measurable k).add_const _
  have hlin : ∀ k, (fun y => g y k) =ᵐ[volume] fun y => ∑ m, e m * F m y k := by
    intro k
    filter_upwards [hga] with y hy
    have hsum : e + φ.grad a y =
        ∑ m, e m • (unitVector m + (H.corrector (unitVector m)).grad a y) := by
      rw [hy, HomogenizationData.linearize_grad]
      simp only [smul_add, Finset.sum_add_distrib, sum_smul_unitVector_eq]
    simp only [hgdef, hFdef, hsum, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hHess : ∀ (i k j : Fin d) (t : ℝ), 0 < t → ∀ x : Vec d,
      heatHessianConv t i k (fun y => g y j) x = ∑ m, e m *
        heatHessianConv t i k
          (fun y => representativeFlux (H.corrector (unitVector m)) a y j) x := by
    intro i k j t ht x
    rw [heatHessianConv_eq_sum_of_ae_eq Finset.univ e (fun m _ => hFmom m j)
      (fun m _ => hFmeas m j) (hlin j) ht i k x]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hFk m j, heatHessianConv_add_const ht i k x
      (((hgψ m).moments j).integrable_heatHessian_mul ht i k ((hgψ m).measurable j) x)]
  -- the times `t ≥ 1`
  have he1 : ∀ m, ‖e m‖ₑ ≤ 1 := fun m => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((abs_apply_le_euclideanNorm e m).trans he.le)
  have hL : ∀ i k j : Fin d, eLpNorm (fun x => ∫⁻ t in Ioi 1,
      ‖heatHessianConv t i k (fun y => g y j) x‖ₑ) 2 (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal (∑ m, W m a) := by
    intro i k j
    have hpt : ∀ x, ∫⁻ t in Ioi 1, ‖heatHessianConv t i k (fun y => g y j) x‖ₑ ≤
        ∑ m, ∫⁻ t in Ioi 1, ‖heatHessianConv t i k
          (fun y => representativeFlux (H.corrector (unitVector m)) a y j) x‖ₑ := by
      intro x
      rw [← lintegral_finsetSum' _ (fun m _ =>
        aemeasurable_enorm_heatHessianConv_Ioi ((hgψ m).measurable j) i k x)]
      refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
      rw [hHess i k j t (lt_trans one_pos ht) x]
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [enorm_mul]
      exact (mul_le_mul' (he1 m) le_rfl).trans_eq (one_mul _)
    have hae : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) 1)),
        ∫⁻ t in Ioi 1, ‖heatHessianConv t i k (fun y => g y j) x‖ₑ ≤
          ENNReal.ofReal (∑ m, Z m a x) := by
      filter_upwards [ae_all_iff.mpr fun m => (hzw m).2 i k j] with x hx
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => hZ0 m a x]
      exact (hpt x).trans (Finset.sum_le_sum fun m _ => hx m)
    have hfun : (fun x => ∑ m, Z m a x) = ∑ m, Z m a := by
      funext x
      rw [Finset.sum_apply]
    calc eLpNorm (fun x => ∫⁻ t in Ioi 1, ‖heatHessianConv t i k (fun y => g y j) x‖ₑ) 2
          (volume.restrict (ball 0 1))
        ≤ eLpNorm (fun x => ∑ m, Z m a x) 2 (volume.restrict (ball 0 1)) := by
          refine eLpNorm_mono_enorm_ae (measurable_lintegral_enorm_heatHessianConv_Ioi
            (hgH.measurable j) i k).aestronglyMeasurable ?_
          filter_upwards [hae] with x hx
          rw [enorm_eq_self, Real.enorm_of_nonneg (Finset.sum_nonneg fun m _ => hZ0 m a x)]
          exact hx
      _ ≤ ∑ m, eLpNorm (Z m a) 2 (volume.restrict (ball 0 1)) := by
          rw [hfun]
          exact eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ m, ENNReal.ofReal (W m a) := Finset.sum_le_sum fun m _ => (hzw m).1
      _ = ENNReal.ofReal (∑ m, W m a) := (ENNReal.ofReal_sum_of_nonneg fun m _ => hW0 m a).symm
  -- assembly
  have hA : 0 ≤ 2 * (v₂ * (K * (1 + Y a))) := mul_nonneg (by norm_num) (mul_nonneg hv₂ hX)
  have hB : 0 ≤ C₀ * (Kg * (K * (1 + Y a))) * v₁ := mul_nonneg (mul_nonneg hC₀ hM) hv₁
  have hWs : 0 ≤ ∑ m, W m a := Finset.sum_nonneg fun m _ => hW0 m a
  have hv₁eq : volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) = ENNReal.ofReal v₁ := by
    rw [hv₁def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (volume_ball_ne_top' 0 1)]
  have hbr : ∀ (m : Fin d) (ℓ : ℝ≥0∞), ℓ ≤ ENNReal.ofReal (∑ m, W m a) →
      2 * eLpNorm (fun y => g y m) 2 (volume.restrict (ball 0 2)) +
          ENNReal.ofReal (C₀ * (Kg * (K * (1 + Y a)))) *
            volume (ball (0 : Vec d) 1) ^ ((1 : ℝ) / 2) + ℓ ≤
        ENNReal.ofReal (2 * (v₂ * (K * (1 + Y a))) + C₀ * (Kg * (K * (1 + Y a))) * v₁ +
          ∑ m, W m a) := by
    intro m ℓ hℓ
    rw [hv₁eq, ← ENNReal.ofReal_mul (mul_nonneg hC₀ hM), ENNReal.ofReal_add (add_nonneg hA hB) hWs,
      ENNReal.ofReal_add hA hB, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat]
    exact add_le_add (add_le_add (mul_le_mul' le_rfl (hb m)) le_rfl) hℓ
  refine ⟨hw.1, fun i j k => ?_⟩
  refine (hheat hgH hgS hM hgauss i j k).trans ?_
  calc _ ≤ ENNReal.ofReal (2 * (v₂ * (K * (1 + Y a))) + C₀ * (Kg * (K * (1 + Y a))) * v₁ +
          ∑ m, W m a) +
        ENNReal.ofReal (2 * (v₂ * (K * (1 + Y a))) + C₀ * (Kg * (K * (1 + Y a))) * v₁ +
          ∑ m, W m a) :=
        add_le_add (hbr j _ (hL i k j)) (hbr i _ (hL j k i))
    _ ≤ ENNReal.ofReal ((2 * (2 * v₂ * K + C₀ * (Kg * K) * v₁) + 1) * (1 + Y a) +
          2 * ∑ m, W m a) := by
        rw [← ENNReal.ofReal_add (add_nonneg (add_nonneg hA hB) hWs)
          (add_nonneg (add_nonneg hA hB) hWs)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hw.1]

end ComponentLargeTime

end QSH
