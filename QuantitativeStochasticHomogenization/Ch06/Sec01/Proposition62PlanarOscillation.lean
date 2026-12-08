import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorFullTimeEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatWeightedSquareIntegrability
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Oscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGaussianDecay
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianSquareEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradientEstimates

/-!
# The planar oscillation of the flux corrector at the Gaussian center

Erratum to (6.15) of Proposition 6.2.  In two dimensions the normalized `L²(B_r)` norm of the flux
corrector minus its Gaussian average at scale `r` is `O_s(C sqrt(log(1+r)))`.  The variance of the
Gaussian weight is the space-time Gaussian energy of the gradient (the heat variance identity for a
function with locally square integrable weak gradient), the ball average is compared with the
Gaussian average, and the energies of the four entries are bounded by the full-time estimate.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The Lebesgue measure of the planar unit ball. -/
def planarBallVolume : ℝ := volume.real (ball (0 : Vec 2) 1)

theorem planarBallVolume_pos : 0 < planarBallVolume := by
  unfold planarBallVolume
  exact ENNReal.toReal_pos (volume_ball_ne_zero one_pos) (volume_ball_ne_top one_pos)

theorem volume_real_ball_planar {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : Vec 2) r) = r ^ 2 * planarBallVolume := by
  have h := volume_real_ball (d := 2) hr
  have h1 := volume_real_ball (d := 2) (one_pos : (0 : ℝ) < 1)
  rw [h, planarBallVolume, h1]
  simp

theorem heatKernel_zero_ge_on_ball {r : ℝ} (hr : 0 < r) {x : Vec 2}
    (hx : x ∈ ball (0 : Vec 2) r) :
    (4 * Real.pi * r ^ 2)⁻¹ * Real.exp (-(1 / 4)) ≤ heatKernel 0 r x := by
  have hx2 : euclideanSq x ≤ r ^ 2 := by
    have h : euclideanNorm (x - 0) < r := hx
    rw [sub_zero] at h
    exact ((Real.sqrt_lt' hr).1 h).le
  unfold heatKernel euclideanHeatKernel
  rw [sub_zero]
  have hexp : (4 * Real.pi * r ^ 2) ^ (-((2 : ℕ) : ℝ) / 2) = (4 * Real.pi * r ^ 2)⁻¹ := by
    rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  rw [hexp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  rw [neg_div]
  have : euclideanSq x / (4 * r ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith


/-- The constant in the comparison between the planar ball average and the Gaussian average. -/
def planarBallConstant : ℝ := 4 * Real.pi * Real.exp (1 / 4) / planarBallVolume

theorem planarBallConstant_pos : 0 < planarBallConstant :=
  div_pos (by positivity) planarBallVolume_pos

theorem planar_ball_average_le_gaussian {r : ℝ} (hr : 0 < r) {h : Vec 2 → ℝ}
    (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (hint : Integrable fun x => heatKernel 0 r x * h x) :
    IntegrableOn h (ball 0 r) ∧
      ⨍ x in ball 0 r, h x ≤ planarBallConstant * ∫ x, heatKernel 0 r x * h x := by
  set c : ℝ := (4 * Real.pi * r ^ 2)⁻¹ * Real.exp (-(1 / 4)) with hc
  have hcpos : 0 < c := by positivity
  have hmeas : MeasurableSet (ball (0 : Vec 2) r) := measurableSet_ball_zero r
  have hb : ∀ x ∈ ball (0 : Vec 2) r, h x ≤ c⁻¹ * (heatKernel 0 r x * h x) := by
    intro x hx
    have hk := heatKernel_zero_ge_on_ball hr hx
    rw [← div_eq_inv_mul, le_div_iff₀ hcpos]
    nlinarith [h0 x]
  have hi : IntegrableOn h (ball 0 r) := by
    refine Integrable.mono' ((hint.restrict (s := ball (0 : Vec 2) r)).const_mul c⁻¹)
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact hb x hx
  refine ⟨hi, ?_⟩
  have hint0 : 0 ≤ᵐ[volume.restrict (ball (0 : Vec 2) r)] fun x => heatKernel 0 r x * h x :=
    Eventually.of_forall fun x => mul_nonneg (heatKernel_nonneg _ _ _) (h0 x)
  have h1 : ∫ x in ball (0 : Vec 2) r, h x ≤
      c⁻¹ * ∫ x, heatKernel 0 r x * h x := by
    calc ∫ x in ball (0 : Vec 2) r, h x
        ≤ ∫ x in ball (0 : Vec 2) r, c⁻¹ * (heatKernel 0 r x * h x) :=
          setIntegral_mono_on hi (hint.restrict.const_mul _) hmeas hb
      _ = c⁻¹ * ∫ x in ball (0 : Vec 2) r, heatKernel 0 r x * h x := integral_const_mul _ _
      _ ≤ c⁻¹ * ∫ x, heatKernel 0 r x * h x :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint (Eventually.of_forall fun x =>
              mul_nonneg (heatKernel_nonneg _ _ _) (h0 x))) (by positivity)
  rw [setAverage_eq, smul_eq_mul, volume_real_ball_planar hr]
  have hω := planarBallVolume_pos
  have hconst : (r ^ 2 * planarBallVolume)⁻¹ * c⁻¹ = planarBallConstant := by
    rw [hc, planarBallConstant]
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have := Real.exp_ne_zero (-(1 / 4))
    have h4 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
      rw [← Real.exp_add]; simp
    field_simp
    nlinarith [h4]
  calc (r ^ 2 * planarBallVolume)⁻¹ * ∫ x in ball (0 : Vec 2) r, h x
      ≤ (r ^ 2 * planarBallVolume)⁻¹ * (c⁻¹ * ∫ x, heatKernel 0 r x * h x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = planarBallConstant * ∫ x, heatKernel 0 r x * h x := by rw [← mul_assoc, hconst]

theorem integrable_gaussWeight_mul_of_integrable (z : Vec 2) (r : ℝ) {u : Vec 2 → ℝ}
    (hu : Integrable u (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x))) :
    Integrable fun x => heatKernel z r x * u x := by
  have h := (integrable_withDensity_iff (measurable_heatKernel z r).ennreal_ofReal
    (by simp)).1 hu
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (heatKernel_nonneg _ _ _)]
  ring

/-- **Planar ball oscillation against the Gaussian energy.** -/
theorem planar_ball_variance_le_energy {r : ℝ} (hr : 0 < r) {f : Vec 2 → ℝ}
    {g : Vec 2 → Vec 2} (hfm : Measurable f)
    (hweak : HasWeakGradient Set.univ f g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hg : Measurable g)
    (h1 : Integrable fun x => heatKernel 0 r x * euclideanSq (g x))
    (h2 : Integrable fun x => heatKernel 0 (2 * r) x * euclideanSq (g x)) :
    Integrable (fun x => heatKernel 0 r x * f x) ∧
    IntegrableOn (fun x => (f x - ∫ y, heatKernel 0 r y * f y) ^ 2) (ball 0 r) ∧
    ⨍ x in ball 0 r, (f x - ∫ y, heatKernel 0 r y * f y) ^ 2 ≤
      2 * planarBallConstant * ∫ t in Ioo (0 : ℝ) (r ^ 2), ∫ x, heatKernel 0 (Real.sqrt (r ^ 2 - t)) x *
        euclideanSq (heatVectorConvolution g (t, x)) := by
  have hsq : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
  have hT : 0 < r ^ 2 := by positivity
  have hf : MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal
      (heatKernel 0 (Real.sqrt (r ^ 2)) x)) := by
    refine memLp_heatMeasure_of_weakGradient (d := 2) le_rfl hT 0 hweak hloc ?_
    rw [hsq]; exact h2
  have hvarfull := heatVariance_eq_of_weakGradient hT 0 hweak hloc hf hg (by rw [hsq]; exact h1)
  dsimp only at hvarfull
  obtain ⟨hi, hi2, -, hvar⟩ := hvarfull
  rw [hsq] at hi hi2 hvar
  set μ : Measure (Vec 2) := volume.withDensity fun x => ENNReal.ofReal (heatKernel 0 r x)
    with hμ
  have : IsProbabilityMeasure μ := ⟨heatMeasure_univ 0 hr⟩
  set m : ℝ := ∫ x, f x ∂μ with hm
  have hmk : ∫ y, heatKernel 0 r y * f y = m := (integral_gaussWeight 0 r f).symm
  rw [hmk]
  have hexp : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
    funext x; ring
  have hint2 : Integrable (fun x => (f x - m) ^ 2) μ := by
    rw [hexp]
    exact (hi2.sub (hi.const_mul _)).add (integrable_const _)
  have hvar2 : ∫ x, (f x - m) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - m ^ 2 := by
    have e1 : Integrable (fun x => f x ^ 2 - 2 * m * f x) μ := hi2.sub (hi.const_mul _)
    rw [hexp, integral_add e1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
      integral_const_mul, integral_const]
    simp [hm]
    ring
  have hG := integral_gaussWeight 0 r (fun x => (f x - m) ^ 2)
  have hconv := (integrable_heatVectorConvolution_energy hT 0 hg (by rw [hsq]; exact h1)).2
  have hB := planar_ball_average_le_gaussian (h := fun x => (f x - m) ^ 2) hr
    ((hfm.sub measurable_const).pow_const 2)
    (fun x => sq_nonneg _) (integrable_gaussWeight_mul_of_integrable 0 r hint2)
  refine ⟨integrable_gaussWeight_mul_of_integrable 0 r hi, hB.1, ?_⟩
  refine hB.2.trans ?_
  rw [← hG, hvar2, hvar, hconv]
  have := planarBallConstant_pos
  linarith

/-! ### Stochastic part -/

section PlanarStochastic

variable {K : ℝ} {P : Measure (CoefficientField 2 K)} {e : Vec 2} {φ : Corrector P e}

/-- The normalized `L²(B_r)` oscillation of the flux corrector around its Gaussian average. -/
def planarOscillation (S : FluxCorrector φ) (r : ℝ) (a : CoefficientField 2 K) : ℝ :=
  Real.sqrt (⨍ x in ball 0 r, frobeniusNorm (S.potential a x -
    Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2)

/-- The time-integrated Gaussian energy of one entry of the flux corrector gradient. -/
def planarEnergy (S : FluxCorrector φ) (j k : Fin 2) (r : ℝ) (a : CoefficientField 2 K) : ℝ :=
  ∫ t in Ioo (0 : ℝ) (r ^ 2), fluxCorrectorGaussianTimeEnergy S j k 0 r t a

theorem planar_sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {h : ι → ℝ}
    (hh : ∀ i, 0 ≤ h i) : Real.sqrt (∑ i ∈ s, h i) ≤ ∑ i ∈ s, Real.sqrt (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_add_le_add_sqrt (hh a) (Finset.sum_nonneg fun i _ => hh i)).trans
      (by linarith)

theorem frobeniusNorm_sub_of_sq (A : Mat 2) (f : Fin 2 → Fin 2 → ℝ) :
    frobeniusNorm (A - Matrix.of f) ^ 2 = ∑ p : Fin 2 × Fin 2, (A p.1 p.2 - f p.1 p.2) ^ 2 := by
  unfold frobeniusNorm
  rw [Real.sq_sqrt (frobeniusSq_nonneg _), Fintype.sum_prod_type]
  simp [frobeniusSq, sq]

theorem measurable_planarOscillation (S : FluxCorrector φ) (r : ℝ) :
    Measurable (planarOscillation S r) := by
  have hent (j k : Fin 2) : Continuous (fun M : Mat 2 => M j k) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℝ => M j k)
    exact (continuous_apply k).comp (continuous_apply j)
  have hpot (j k : Fin 2) : Measurable
      (fun q : CoefficientField 2 K × Vec 2 => S.potential q.1 q.2 j k) :=
    (hent j k).measurable.comp S.measurable_potential
  have hmean (j k : Fin 2) : Measurable
      (fun a : CoefficientField 2 K => ∫ y, heatKernel 0 r y * S.potential a y j k) := by
    have hF : Measurable (fun q : CoefficientField 2 K × Vec 2 =>
        heatKernel 0 r q.2 * S.potential q.1 q.2 j k) :=
      ((measurable_heatKernel 0 r).comp measurable_snd).mul (hpot j k)
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec 2)))).measurable
  have hG : Measurable (fun q : CoefficientField 2 K × Vec 2 =>
      ∑ p : Fin 2 × Fin 2, (S.potential q.1 q.2 p.1 p.2 -
        ∫ y, heatKernel 0 r y * S.potential q.1 y p.1 p.2) ^ 2) :=
    Finset.measurable_sum _ fun p _ =>
      ((hpot p.1 p.2).sub ((hmean p.1 p.2).comp measurable_fst)).pow_const 2
  have hI := (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (ball (0 : Vec 2) r))).measurable
  have heq : planarOscillation S r = fun a => Real.sqrt ((volume.real (ball (0 : Vec 2) r))⁻¹ •
      ∫ x in ball (0 : Vec 2) r, ∑ p : Fin 2 × Fin 2, (S.potential a x p.1 p.2 -
        ∫ y, heatKernel 0 r y * S.potential a y p.1 p.2) ^ 2) := by
    funext a
    simp only [planarOscillation, setAverage_eq, frobeniusNorm_sub_of_sq]
  rw [heq]
  exact (hI.const_smul (volume.real (ball (0 : Vec 2) r))⁻¹).sqrt

/-- The Gaussian energy of each entry of the flux corrector gradient is almost surely
integrable at every center and every radius at least one. -/
theorem planar_gradient_energy_integrable (hK : 1 ≤ K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (S : FluxCorrector φ) (j k : Fin 2) (y : Vec 2) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    ∀ᵐ a ∂P, Integrable fun x => heatKernel y ρ x * euclideanSq (S.grad a j k x) := by
  rcases hK.eq_or_lt with rfl | hK1
  · let : IsProbabilityMeasure P := hP.1
    filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity (le_refl 2)] with a ha
    refine (integrable_zero (Vec 2) ℝ volume).congr ?_
    filter_upwards [ha] with x hx
    simp [hx j k, euclideanSq, dot]
  · obtain ⟨δ, C, hδ, hC, h⟩ :=
      exists_fluxCorrector_gradient_gaussian_square_energy_tail 2 le_rfl K hK1
    exact (h P hP e he φ S j k y ρ hρ).1.mono fun a ha => ha.2

theorem planar_energy_eq_zero_of_unit {P : Measure (CoefficientField 2 1)}
    [IsProbabilityMeasure P] {e : Vec 2} {φ : Corrector P e} (S : FluxCorrector φ) (r : ℝ) :
    ∀ᵐ a ∂P, ∀ j k, planarEnergy S j k r a = 0 := by
  filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity (le_refl 2)] with a ha j k
  have hconv : ∀ (t : ℝ) (x : Vec 2),
      (∫ y, heatKernel x (Real.sqrt t) y • S.grad a j k y) = 0 := by
    intro t x
    have h : (fun y => heatKernel x (Real.sqrt t) y • S.grad a j k y) =ᵐ[volume]
        fun _ => (0 : Vec 2) := by
      filter_upwards [ha] with y hy
      simp [hy j k]
    rw [integral_congr_ae h, integral_zero]
  unfold planarEnergy fluxCorrectorGaussianTimeEnergy
  simp [hconv, euclideanSq, dot]

/-- The almost sure comparison of the oscillation with the energies, with integrability. -/
theorem planar_oscillation_ae_bound (hK : 1 ≤ K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (S : FluxCorrector φ) {r : ℝ} (hr : 1 ≤ r) :
    ∀ᵐ a ∂P, (∀ j k : Fin 2, Integrable (fun y => heatKernel 0 r y * S.potential a y j k)) ∧
      IntegrableOn (fun x => frobeniusNorm (S.potential a x -
        Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2) (ball 0 r) ∧
      planarOscillation S r a ≤
        ∑ p : Fin 2 × Fin 2, Real.sqrt (2 * planarBallConstant * planarEnergy S p.1 p.2 r a) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr2 : 1 ≤ 2 * r := by linarith
  have hE : ∀ᵐ a ∂P, ∀ j k : Fin 2,
      (Integrable fun x => heatKernel 0 r x * euclideanSq (S.grad a j k x)) ∧
      Integrable fun x => heatKernel 0 (2 * r) x * euclideanSq (S.grad a j k x) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      (planar_gradient_energy_integrable hK hP he S j k 0 hr).and
        (planar_gradient_energy_integrable hK hP he S j k 0 hr2)
  have hent (j k : Fin 2) : Continuous (fun M : Mat 2 => M j k) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℝ => M j k)
    exact (continuous_apply k).comp (continuous_apply j)
  filter_upwards [S.weak_gradient, S.locally_square_integrable, hE] with a hw hl hEa
  have hfm (j k : Fin 2) : Measurable (fun x => S.potential a x j k) :=
    ((hent j k).measurable.comp S.measurable_potential).comp
      (measurable_const.prodMk measurable_id)
  have hgm (j k : Fin 2) : Measurable (S.grad a j k) :=
    (S.measurable_grad j k).comp (measurable_const.prodMk measurable_id)
  have hA (j k : Fin 2) := planar_ball_variance_le_energy hr0 (hfm j k) (hw j k)
    (fun R hR => ⟨(hl R hR j k).1, (hl R hR j k).2⟩) (hgm j k) (hEa j k).1 (hEa j k).2
  refine ⟨fun j k => (hA j k).1, ?_, ?_⟩
  · simp only [frobeniusNorm_sub_of_sq]
    exact integrable_finsetSum _ fun p _ => (hA p.1 p.2).2.1
  · unfold planarOscillation
    simp only [frobeniusNorm_sub_of_sq]
    have havg : ⨍ x in ball (0 : Vec 2) r, ∑ p : Fin 2 × Fin 2, (S.potential a x p.1 p.2 -
        ∫ y, heatKernel 0 r y * S.potential a y p.1 p.2) ^ 2 =
        ∑ p : Fin 2 × Fin 2, ⨍ x in ball (0 : Vec 2) r, (S.potential a x p.1 p.2 -
          ∫ y, heatKernel 0 r y * S.potential a y p.1 p.2) ^ 2 := by
      simp only [setAverage_eq, smul_eq_mul]
      rw [integral_finsetSum _ (fun (p : Fin 2 × Fin 2) _ => (hA p.1 p.2).2.1), Finset.mul_sum]
    rw [havg]
    refine (planar_sqrt_sum_le_sum_sqrt _ (fun p => ?_)).trans
      (Finset.sum_le_sum fun p _ => Real.sqrt_le_sqrt (hA p.1 p.2).2.2)
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun x => sq_nonneg _)

end PlanarStochastic

/-- Erratum (6.15) of Proposition 6.2: in two dimensions the unsquared normalized `L²(B_r)` norm of the flux
corrector minus its Gaussian average at scale `r` is `O_s(C sqrt(log(1+r)))` for every `r ≥ 1`. -/
theorem proposition_6_2_planar_oscillation (K s : ℝ) (hK : 1 ≤ K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, (∀ j k : Fin 2, Integrable (fun y => heatKernel 0 r y * S.potential a y j k)) ∧
          IntegrableOn (fun x => frobeniusNorm (S.potential a x -
            Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2) (ball 0 r)) ∧
        OsBound P (fun a => Real.sqrt (⨍ x in ball 0 r, frobeniusNorm (S.potential a x -
            Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2))
          s (C * Real.sqrt (Real.log (1 + r))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogr : ∀ r : ℝ, 1 ≤ r → Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (1 + r)) :=
    fun r hr => Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith))
  rcases hK.eq_or_lt with rfl | hK1
  · refine ⟨1 / (Real.log 2 ^ s⁻¹ * Real.sqrt (Real.log 2)),
      by have := Real.rpow_pos_of_pos hlog2 s⁻¹; have := Real.sqrt_pos.2 hlog2; positivity, ?_⟩
    intro P hP e he φ S r hr
    let : IsProbabilityMeasure P := hP.1
    have hE := planar_oscillation_ae_bound hK hP he S hr
    have hZ := planar_energy_eq_zero_of_unit S r
    refine ⟨hE.mono fun a ha => ⟨ha.1, ha.2.1⟩, ?_⟩
    have hle : ∀ᵐ a ∂P, planarOscillation S r a ≤ 1 := by
      filter_upwards [hE, hZ] with a ha hz
      refine ha.2.2.trans ?_
      simp [hz]
    have hb := osBound_of_le_const (measurable_planarOscillation S r) hs one_pos hle
    refine hb.mono_scale ?_
    have h1 := Real.rpow_pos_of_pos hlog2 s⁻¹
    have h2 := Real.sqrt_pos.2 hlog2
    calc 1 / Real.log 2 ^ s⁻¹ = 1 / (Real.log 2 ^ s⁻¹ * Real.sqrt (Real.log 2)) *
          Real.sqrt (Real.log 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlogr r hr) (by positivity)
  · set q : ℝ := max s 1 with hq
    have hq1 : 1 ≤ q := le_max_right _ _
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hsq : s ≤ q := le_max_left _ _
    have hq2 : q < 2 := max_lt hs₂ one_lt_two
    obtain ⟨CT, hCT, hT⟩ := exists_fluxCorrector_gradient_gaussian_full_time_bound K q hK1 hq0 hq2
    set c : ℝ := Real.sqrt (2 * planarBallConstant) with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 (by have := planarBallConstant_pos; positivity)
    set κ : ℝ := 2 * Real.exp 1 - 1 with hκ
    have hκ0 : 0 < κ := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine ⟨κ ^ s⁻¹ * (4 * c * CT), by have := Real.rpow_pos_of_pos hκ0 s⁻¹; positivity, ?_⟩
    intro P hP e he φ S r hr
    let : IsProbabilityMeasure P := hP.1
    have hE := planar_oscillation_ae_bound hK hP he S hr
    refine ⟨hE.mono fun a ha => ⟨ha.1, ha.2.1⟩, ?_⟩
    have hterms : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        OsBound P (fun a => c * Real.sqrt (planarEnergy S p.1 p.2 r a)) q
          (c * (CT * Real.sqrt (Real.log (1 + r)))) := fun p _ =>
      ((hT P hP e he φ S p.1 p.2 0 r hr).2).const_mul hc0
    have hsum := osBound_finset_sum Finset.univ Finset.univ_nonempty hq1 hterms
    have hsum' : OsBound P (fun a => ∑ p : Fin 2 × Fin 2,
        c * Real.sqrt (planarEnergy S p.1 p.2 r a)) q
        (4 * c * CT * Real.sqrt (Real.log (1 + r))) := by
      convert hsum using 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hle : ∀ᵐ a ∂P, planarOscillation S r a ≤
        ∑ p : Fin 2 × Fin 2, c * Real.sqrt (planarEnergy S p.1 p.2 r a) := by
      filter_upwards [hE] with a ha
      refine ha.2.2.trans (Finset.sum_le_sum fun p _ => ?_)
      rw [hc, ← Real.sqrt_mul (by have := planarBallConstant_pos; positivity)]
    have hfin := ((hsum'.of_le_ae (measurable_planarOscillation S r) hle).mono_exponent hs hsq)
    have key : κ ^ s⁻¹ * (4 * c * CT) * Real.sqrt (Real.log (1 + r)) =
        (2 * Real.exp 1 - 1) ^ s⁻¹ * (4 * c * CT * Real.sqrt (Real.log (1 + r))) := by
      rw [hκ]; ring
    rw [key]
    exact hfin


/-! ## (6.15) by the printed route: Lemma 4.19 as in (4.6)

AKM 15612-15615: "The second and third statements follow from (6.9), (6.8) and Lemma 4.19 in
exactly the same way as (4.5) and (4.6) are proved from (4.2), (3.87) and Lemma 4.19." The proof of
(4.6) (AKM 11173-11253, (4.131)-(4.135)) is `theorem_4_1_oscillation_ball`; here it is run for an
entry `S_{e,jk}` of the flux corrector, with (6.9) (`exists_fluxCorrector_gradient_gaussian_decay`)
in place of (4.2) and (6.8) (through `exists_fluxCorrector_gradient_gaussian_square_energy_tail`)
in place of (3.87).

* (4.131): Lemma 4.19 at `σ = 1`, with (4.133) and the comparison of the weights, is
  `exists_ballOscillation_le`.
* (4.133), the first term: (6.9) at every centre and the scale `r`, squared, and Lemma A.4.
* (4.134), the small scales: `∫ Φ_{x,1} |∇S|² ≤ O_{1+δ}(C)` at every centre from (6.8), and
  Lemma A.4.
* The large scales: (6.9) at every centre and scale `√t`, squared, `∫₁^{r²} t^{-1} dt = 2 log r`,
  and Lemma A.4.

Lemma 4.19 needs `∫ Ψ_R S² < ∞`, which the print uses without comment; it is part of the heat
calculus data of the entries of `S`, taken here as the hypothesis
`planarFluxCorrector_heatCalculusData_statement`. -/

section PrintedRoute

variable {K : ℝ} {P : Measure (CoefficientField 2 K)} {e : Vec 2} {φ : Corrector P e}

/-- The entries of a flux corrector in `d = 2` almost surely carry the heat calculus data
(weak gradient, local square integrability, `∫ Ψ_R S² < ∞` for every `R`, and integrability of
`Φ_{x,s} |∇S|`). -/
def planarFluxCorrector_heatCalculusData_statement : Prop :=
  ∀ (K : ℝ), 1 ≤ K → ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
    ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ᵐ a ∂P, ∀ j k : Fin 2, HeatCalculusData (fun x => S.potential a x j k) (S.grad a j k)

/-- The normalized oscillation of one entry of the flux corrector on `B_r` around its Gaussian
average at scale `r`. -/
def planarEntryOscillation (S : FluxCorrector φ) (j k : Fin 2) (r : ℝ)
    (a : CoefficientField 2 K) : ℝ :=
  Real.sqrt (⨍ x in ball (0 : Vec 2) r,
    (S.potential a x j k - ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2)

theorem measurable_planarEntryOscillation (S : FluxCorrector φ) (j k : Fin 2) (r : ℝ) :
    Measurable (planarEntryOscillation S j k r) := by
  have hent : Continuous (fun M : Mat 2 => M j k) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℝ => M j k)
    exact (continuous_apply k).comp (continuous_apply j)
  have hpot : Measurable (fun q : CoefficientField 2 K × Vec 2 => S.potential q.1 q.2 j k) :=
    hent.measurable.comp S.measurable_potential
  have hmean : Measurable
      (fun a : CoefficientField 2 K => ∫ y, heatKernel 0 r y * S.potential a y j k) := by
    have hF : Measurable (fun q : CoefficientField 2 K × Vec 2 =>
        heatKernel 0 r q.2 * S.potential q.1 q.2 j k) :=
      ((measurable_heatKernel 0 r).comp measurable_snd).mul hpot
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec 2)))).measurable
  have hG : Measurable (fun q : CoefficientField 2 K × Vec 2 =>
      (S.potential q.1 q.2 j k - ∫ y, heatKernel 0 r y * S.potential q.1 y j k) ^ 2) :=
    (hpot.sub (hmean.comp measurable_fst)).pow_const 2
  have hI := (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (ball (0 : Vec 2) r))).measurable
  have heq : planarEntryOscillation S j k r = fun a =>
      Real.sqrt ((volume.real (ball (0 : Vec 2) r))⁻¹ • ∫ x in ball (0 : Vec 2) r,
        (S.potential a x j k - ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2) := by
    funext a
    simp only [planarEntryOscillation, setAverage_eq]
  rw [heq]
  exact (hI.const_smul (volume.real (ball (0 : Vec 2) r))⁻¹).sqrt

/-- `Φ_{x,1} ≤ c(x) Φ_{0,√2}` in `d = 2`. -/
theorem heatKernel_one_le_mul_heatKernel_sqrt_two (x y : Vec 2) :
    heatKernel x 1 y ≤ heatKernelPeak 2 1 / heatKernelPeak 2 (Real.sqrt 2) *
      Real.exp (euclideanSq x / 4) * heatKernel 0 (Real.sqrt 2) y := by
  have hP1 : 0 < heatKernelPeak 2 1 := heatKernelPeak_pos one_ne_zero
  have hP2 : 0 < heatKernelPeak 2 (Real.sqrt 2) := heatKernelPeak_pos (by positivity)
  have hsq : euclideanSq y ≤ 2 * euclideanSq (y - x) + 2 * euclideanSq x := by
    unfold euclideanSq dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (y i - 2 * x i)]
  rw [heatKernel_eq, heatKernel_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_zero,
    one_pow]
  have hexp : Real.exp (-euclideanSq (y - x) / (4 * 1)) ≤
      Real.exp (euclideanSq x / 4) * Real.exp (-euclideanSq y / (4 * 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc heatKernelPeak 2 1 * Real.exp (-euclideanSq (y - x) / (4 * 1))
      ≤ heatKernelPeak 2 1 * (Real.exp (euclideanSq x / 4) *
          Real.exp (-euclideanSq y / (4 * 2))) :=
        mul_le_mul_of_nonneg_left hexp hP1.le
    _ = _ := by field_simp

/-- The inputs (6.9) and (6.8) in `d = 2`, uniformly in the law, for `1 ≤ K`. -/
theorem exists_planar_fluxCorrector_inputs (hK : 1 ≤ K) {s₁ : ℝ} (hs₁ : 1 ≤ s₁) (hs₁2 : s₁ < 2) :
    ∃ Cg CE : ℝ, 0 < Cg ∧ 0 < CE ∧ ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (j k : Fin 2),
        (∀ (x : Vec 2) (ρ : ℝ), 1 ≤ ρ →
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x ρ y • S.grad a j k y)) s₁
            (Cg * ρ⁻¹)) ∧
        ∀ x : Vec 2, OsBound P (fun a => ∫ y, heatKernel x 1 y * euclideanSq (S.grad a j k y))
          (s₁ / 2) CE := by
  have hs₁0 : 0 < s₁ := by linarith
  have hq0 : 0 < s₁ / 2 := by positivity
  have hq1 : s₁ / 2 ≤ 1 := by linarith
  have hrho : ∀ ρ : ℝ, 0 < ρ → ρ ^ (-((2 : ℕ) : ℝ) / 2) = ρ⁻¹ := fun ρ _ => by
    rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hrho' : ∀ ρ : ℝ, 0 < ρ → ρ ^ (-((2 : ℕ) : ℝ) / 2) = ρ ^ (-(((2 : ℕ) : ℝ) / 2)) :=
    fun ρ _ => by rw [neg_div]
  have hEm : ∀ (S' : CoefficientField 2 K → Fin 2 → Fin 2 → Vec 2 → Vec 2)
      (hS' : ∀ j k, Measurable (fun p : CoefficientField 2 K × Vec 2 => S' p.1 j k p.2))
      (j k : Fin 2) (x : Vec 2),
      Measurable (fun a => ∫ y, heatKernel x 1 y * euclideanSq (S' a j k y)) := by
    intro S' hS' j k x
    have h : Measurable (Function.uncurry fun (a : CoefficientField 2 K) (y : Vec 2) =>
        euclideanSq (S' a j k y)) := by
      show Measurable fun w : CoefficientField 2 K × Vec 2 => euclideanSq (S' w.1 j k w.2)
      unfold euclideanSq dot
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp (hS' j k)).mul ((measurable_pi_apply i).comp (hS' j k))
    exact (measurable_integral_heatKernel_mul (F := fun (a : CoefficientField 2 K) y =>
      euclideanSq (S' a j k y)) h measurable_const measurable_const).comp measurable_id
  rcases hK.eq_or_lt with rfl | hK1
  · obtain ⟨Cg, hCg, hG⟩ :=
      exists_fluxCorrector_gradient_gaussian_decay_of_unit_ellipticity 2 le_rfl s₁ hs₁0
    refine ⟨Cg, 1 / Real.log 2 ^ (s₁ / 2)⁻¹,
      hCg, by have := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) (s₁ / 2)⁻¹; positivity,
      fun P hP e he φ S j k => ⟨fun x ρ hρ => ?_, fun x => ?_⟩⟩
    · have h := (hG P hP.1 e he φ S j k x ρ hρ).2
      rwa [← hrho' ρ (by linarith), hrho ρ (by linarith)] at h
    · let : IsProbabilityMeasure P := hP.1
      refine osBound_of_le_const (hEm S.grad S.measurable_grad j k x) hq0 one_pos ?_
      filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity (le_refl 2)] with a ha
      have h0 : (∫ y, heatKernel x 1 y * euclideanSq (S.grad a j k y)) = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (ha.mono fun y hy => by
          simp [hy j k, euclideanSq, dot]), integral_zero]
      rw [h0]; exact zero_le_one
  · obtain ⟨Cg, hCg, hG⟩ := exists_fluxCorrector_gradient_gaussian_decay 2 le_rfl K s₁ hK1 hs₁0 hs₁2
    obtain ⟨δ, C, hδ, hC, hE⟩ := exists_fluxCorrector_gradient_gaussian_square_energy_tail 2 le_rfl K hK1
    refine ⟨Cg, (2 * Real.exp 1 - 1) ^ (s₁ / 2)⁻¹ * C, hCg,
      by have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * Real.exp 1 - 1 by
        linarith [Real.add_one_le_exp (1 : ℝ)]) (s₁ / 2)⁻¹; positivity,
      fun P hP e he φ S j k => ⟨fun x ρ hρ => ?_, fun x => ?_⟩⟩
    · have h := (hG P hP e he φ S j k x ρ hρ).2
      rwa [← hrho' ρ (by linarith), hrho ρ (by linarith)] at h
    · let : IsProbabilityMeasure P := hP.1
      exact (hE P hP e he φ S j k x 1 le_rfl).2.mono_exponent hq0 (by linarith)


/-- The constant of Lemma A.4 at an exponent `q < 1` (`osBound_integral_of_lt_one`). -/
def lemmaA4Constant (q : ℝ) : ℝ := (1 + (1 - q) / (q * Real.log 2)) ^ q⁻¹

theorem lemmaA4Constant_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < lemmaA4Constant q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1q : 0 < 1 - q := by linarith
  exact Real.rpow_pos_of_pos (by positivity) _

theorem measurable_uncurry_grad_comp {g : CoefficientField 2 K → Vec 2 → Vec 2}
    (hgm : Measurable (fun p : CoefficientField 2 K × Vec 2 => g p.1 p.2)) {α : Type}
    [MeasurableSpace α] {A : α → CoefficientField 2 K} (hA : Measurable A) :
    Measurable (Function.uncurry fun (p : α) (z : Vec 2) => g (A p) z) :=
  hgm.comp ((hA.comp measurable_fst).prodMk measurable_snd)

/-- **The first term, (4.133)**, from a bound of the form (6.9) at every centre and Lemma A.4. -/
theorem planar_first_term [IsProbabilityMeasure P] {g : CoefficientField 2 K → Vec 2 → Vec 2}
    (hgm : Measurable (fun p : CoefficientField 2 K × Vec 2 => g p.1 p.2)) {r Cg q : ℝ}
    (hr : 1 ≤ r) (hCg : 0 < Cg) (hq1 : q < 1)
    (hG : ∀ (x : Vec 2) (ρ : ℝ), 1 ≤ ρ →
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel x ρ y • g a y)) (2 * q) (Cg * ρ⁻¹)) :
    (∀ᵐ a ∂P, Integrable (firstIntegrand r (g a)) (firstMeasure 2)) ∧
      OsBound P (fun a => ∫ p, firstIntegrand r (g a) p ∂firstMeasure 2) q
        (lemmaA4Constant q * (Cg ^ 2 * oscMass 2)) := by
  have hr0 : 0 < r := by linarith
  have hrne : r ≠ 0 := hr0.ne'
  have hX₁m : Measurable (Function.uncurry fun (p : Vec 2 × ℝ) (a : CoefficientField 2 K) =>
      firstIntegrand r (g a) p) := by
    have hA : Measurable (fun w : (Vec 2 × ℝ) × CoefficientField 2 K =>
        ∫ z, heatKernel (w.1.2 • w.1.1 + (1 - w.1.2) • (0 : Vec 2)) r z • g w.2 z) :=
      measurable_integral_heatKernel_smul
        (G := fun (w : (Vec 2 × ℝ) × CoefficientField 2 K) z => g w.2 z)
        (measurable_uncurry_grad_comp hgm measurable_snd)
        (X := fun w : (Vec 2 × ℝ) × CoefficientField 2 K =>
          w.1.2 • w.1.1 + (1 - w.1.2) • (0 : Vec 2))
        (by fun_prop) measurable_const
    have hEm : Measurable (fun w : (Vec 2 × ℝ) × CoefficientField 2 K => expMask 2 r w.1.1) :=
      (continuous_expMask r).measurable.comp (measurable_fst.comp measurable_fst)
    have hN : Measurable (fun w : (Vec 2 × ℝ) × CoefficientField 2 K => euclideanNorm w.1.1) :=
      measurable_euclideanNorm.comp (measurable_fst.comp measurable_fst)
    have hAN : Measurable (fun w : (Vec 2 × ℝ) × CoefficientField 2 K => euclideanNorm
        (∫ z, heatKernel (w.1.2 • w.1.1 + (1 - w.1.2) • (0 : Vec 2)) r z • g w.2 z)) :=
      measurable_euclideanNorm.comp hA
    show Measurable fun w : (Vec 2 × ℝ) × CoefficientField 2 K => expMask 2 r w.1.1 *
      euclideanNorm w.1.1 ^ 2 * euclideanNorm
        (∫ z, heatKernel (w.1.2 • w.1.1 + (1 - w.1.2) • (0 : Vec 2)) r z • g w.2 z) ^ 2
    exact (hEm.mul (hN.pow_const 2)).mul (hAN.pow_const 2)
  have hX₁ : ∀ p : Vec 2 × ℝ, OsBound P (fun a => firstIntegrand r (g a) p) q
      (Cg ^ 2 * oscWeight 2 r p.1) := by
    intro p
    have h1 := ((hG (p.2 • p.1 + (1 - p.2) • (0 : Vec 2)) r hr).sq
      fun a => euclideanNorm_nonneg _).const_mul
      (mul_pos (pow_pos hr0 2) (oscWeight_pos hr0 p.1))
    rw [show 2 * q / 2 = q by ring] at h1
    have hmeas : Measurable (fun a => firstIntegrand r (g a) p) := hX₁m.of_uncurry_left
    have hle : ∀ a, firstIntegrand r (g a) p ≤ r ^ 2 * oscWeight 2 r p.1 *
        euclideanNorm (∫ y, heatKernel (p.2 • p.1 + (1 - p.2) • (0 : Vec 2)) r y • g a y) ^ 2 :=
      fun a => mul_le_mul_of_nonneg_right (expMask_mul_sq_le_oscWeight hr0 p.1) (sq_nonneg _)
    have h2 := h1.of_le hmeas hle
    have hθ : r ^ 2 * oscWeight 2 r p.1 * (Cg * r⁻¹) ^ 2 = Cg ^ 2 * oscWeight 2 r p.1 := by
      field_simp
    rw [hθ] at h2
    exact h2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hθ₁i : Integrable (fun p : Vec 2 × ℝ => Cg ^ 2 * oscWeight 2 r p.1) (firstMeasure 2) :=
    ((integrable_oscWeight hr0).const_mul (Cg ^ 2)).comp_fst _
  have hθ₁ : ∫ p, Cg ^ 2 * oscWeight 2 r p.1 ∂firstMeasure 2 = Cg ^ 2 * oscMass 2 := by
    have hν : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by
      simp [measureReal_def, Real.volume_Ioc]
    rw [firstMeasure, integral_prod _ hθ₁i]
    simp_rw [integral_const, hν, one_smul]
    rw [integral_const_mul, integral_oscWeight hr0]
  obtain ⟨hI₁, hY₁⟩ := osBound_integral_of_lt_one (P := P) (μ := firstMeasure 2)
    (θ := fun p => Cg ^ 2 * oscWeight 2 r p.1) hq1 hX₁m
    (fun p a => by
      unfold firstIntegrand
      have := (expMask_pos hr0 p.1).le
      positivity)
    ((continuous_const.mul ((continuous_oscWeight r).comp continuous_fst)).measurable) hθ₁i
    (lt_of_lt_of_eq (by have := oscMass_pos (d := 2); positivity) hθ₁.symm) hX₁
  rw [hθ₁] at hY₁
  exact ⟨hI₁, hY₁⟩

theorem smallIntegrand_zero_add (r : ℝ) (g : Vec 2 → Vec 2) (x : Vec 2) :
    smallIntegrand r (fun y => (0 : Vec 2) + g y) x =
      oscWeight 2 r x * ∫ y, heatKernel x 1 y * euclideanSq (g y) := by
  simp only [smallIntegrand, zero_add]

theorem measurable_uncurry_integral_heatKernel_one_euclideanSq
    {g : CoefficientField 2 K → Vec 2 → Vec 2}
    (hgm : Measurable (fun p : CoefficientField 2 K × Vec 2 => g p.1 p.2)) :
    Measurable (Function.uncurry fun (x : Vec 2) (a : CoefficientField 2 K) =>
      ∫ y, heatKernel x 1 y * euclideanSq (g a y)) := by
  have hEm : Measurable (Function.uncurry fun (w : Vec 2 × CoefficientField 2 K) (y : Vec 2) =>
      euclideanSq (g w.2 y)) := by
    have h : Measurable (fun u : (Vec 2 × CoefficientField 2 K) × Vec 2 => g u.1.2 u.2) :=
      measurable_uncurry_grad_comp hgm (α := Vec 2 × CoefficientField 2 K) measurable_snd
    show Measurable fun u : (Vec 2 × CoefficientField 2 K) × Vec 2 => euclideanSq (g u.1.2 u.2)
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp h).mul ((measurable_pi_apply i).comp h)
  exact measurable_integral_heatKernel_mul
    (F := fun (w : Vec 2 × CoefficientField 2 K) y => euclideanSq (g w.2 y)) hEm
    measurable_fst measurable_const

/-- **The small scales, (4.134)**, from a bound of the form (6.8) at every centre and
Lemma A.4. -/
theorem planar_small_term [IsProbabilityMeasure P] {g : CoefficientField 2 K → Vec 2 → Vec 2}
    (hgm : Measurable (fun p : CoefficientField 2 K × Vec 2 => g p.1 p.2)) {r CE q : ℝ}
    (hr : 1 ≤ r) (hCE : 0 < CE) (hq1 : q < 1)
    (hE : ∀ x : Vec 2, OsBound P (fun a => ∫ y, heatKernel x 1 y * euclideanSq (g a y)) q CE) :
    (∀ᵐ a ∂P, Integrable (smallIntegrand r (fun y => (0 : Vec 2) + g a y))) ∧
      OsBound P (fun a => ∫ x, smallIntegrand r (fun y => (0 : Vec 2) + g a y) x) q
        (lemmaA4Constant q * (CE * oscMass 2)) := by
  have hr0 : 0 < r := by linarith
  have hZm := measurable_uncurry_integral_heatKernel_one_euclideanSq hgm
  have hX₂m : Measurable (Function.uncurry fun (x : Vec 2) (a : CoefficientField 2 K) =>
      smallIntegrand r (fun y => (0 : Vec 2) + g a y) x) := by
    have hW : Measurable (fun w : Vec 2 × CoefficientField 2 K => oscWeight 2 r w.1) :=
      (continuous_oscWeight r).measurable.comp measurable_fst
    have heq : (Function.uncurry fun (x : Vec 2) (a : CoefficientField 2 K) =>
        smallIntegrand r (fun y => (0 : Vec 2) + g a y) x) =
        fun w : Vec 2 × CoefficientField 2 K =>
          oscWeight 2 r w.1 * ∫ y, heatKernel w.1 1 y * euclideanSq (g w.2 y) := by
      funext w
      exact smallIntegrand_zero_add r (g w.2) w.1
    rw [heq]
    exact hW.mul hZm
  have hX₂ : ∀ x : Vec 2, OsBound P
      (fun a => smallIntegrand r (fun y => (0 : Vec 2) + g a y) x) q (CE * oscWeight 2 r x) := by
    intro x
    have h2 := (hE x).const_mul (oscWeight_pos hr0 x)
    rw [mul_comm (oscWeight 2 r x) CE] at h2
    simp_rw [smallIntegrand_zero_add]
    exact h2
  have hθ₂i : Integrable (fun x => CE * oscWeight 2 r x) :=
    (integrable_oscWeight hr0).const_mul _
  have hθ₂ : ∫ x, CE * oscWeight 2 r x = CE * oscMass 2 := by
    rw [integral_const_mul, integral_oscWeight hr0]
  obtain ⟨hI₂, hY₂⟩ := osBound_integral_of_lt_one (P := P) (μ := (volume : Measure (Vec 2)))
    (θ := fun x => CE * oscWeight 2 r x) hq1
    hX₂m (fun x a => by
      rw [smallIntegrand_zero_add]
      exact mul_nonneg (oscWeight_pos hr0 x).le (integral_nonneg fun y =>
        mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)))
    ((continuous_const.mul (continuous_oscWeight r)).measurable) hθ₂i
    (lt_of_lt_of_eq (by have := oscMass_pos (d := 2); positivity) hθ₂.symm) hX₂
  rw [hθ₂] at hY₂
  exact ⟨hI₂, hY₂⟩

theorem largeIntegrand_nonneg {r : ℝ} (hr0 : 0 < r) (g : Vec 2 → Vec 2) (p : ℝ × Vec 2) :
    0 ≤ largeIntegrand r g p := by
  unfold largeIntegrand
  have := (expMask_pos hr0 p.2).le
  positivity

/-- **The large scales**, from a bound of the form (6.9) at every centre and scale `√t`,
`∫₁^{r²} t^{-1} dt = 2 log r` and Lemma A.4 (for `r = 1` the range is empty). -/
theorem planar_large_term [IsProbabilityMeasure P] {g : CoefficientField 2 K → Vec 2 → Vec 2}
    (hgm : Measurable (fun p : CoefficientField 2 K × Vec 2 => g p.1 p.2)) {r Cg q : ℝ}
    (hr : 1 ≤ r) (hCg : 0 < Cg) (hq0 : 0 < q) (hq1 : q < 1)
    (hG : ∀ (x : Vec 2) (ρ : ℝ), 1 ≤ ρ →
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel x ρ y • g a y)) (2 * q) (Cg * ρ⁻¹)) :
    (∀ᵐ a ∂P, Integrable (largeIntegrand r (g a)) (largeMeasure 2 r)) ∧
      OsBound P (fun a => ∫ p, largeIntegrand r (g a) p ∂largeMeasure 2 r) q
        (lemmaA4Constant q * (Cg ^ 2 * (2 * Real.log (1 + r)) * oscMass 2) +
          1 / Real.log 2 ^ q⁻¹) := by
  have hr0 : 0 < r := by linarith
  have hcq := lemmaA4Constant_pos hq0 hq1
  have hm0 := oscMass_pos (d := 2)
  have hlog1 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hX₃m : Measurable (Function.uncurry fun (p : ℝ × Vec 2) (a : CoefficientField 2 K) =>
      largeIntegrand r (g a) p) := by
    have hA : Measurable (fun w : (ℝ × Vec 2) × CoefficientField 2 K =>
        ∫ z, heatKernel w.1.2 (Real.sqrt (max w.1.1 1)) z • g w.2 z) :=
      measurable_integral_heatKernel_smul
        (G := fun (w : (ℝ × Vec 2) × CoefficientField 2 K) z => g w.2 z)
        (measurable_uncurry_grad_comp hgm measurable_snd) (measurable_snd.comp measurable_fst)
        (Real.continuous_sqrt.measurable.comp ((measurable_fst.comp measurable_fst).max
          measurable_const))
    have hEm : Measurable (fun w : (ℝ × Vec 2) × CoefficientField 2 K => expMask 2 r w.1.2) :=
      (continuous_expMask r).measurable.comp (measurable_snd.comp measurable_fst)
    have hAN : Measurable (fun w : (ℝ × Vec 2) × CoefficientField 2 K => euclideanNorm
        (∫ z, heatKernel w.1.2 (Real.sqrt (max w.1.1 1)) z • g w.2 z)) :=
      measurable_euclideanNorm.comp hA
    show Measurable fun w : (ℝ × Vec 2) × CoefficientField 2 K => expMask 2 r w.1.2 *
      euclideanNorm (∫ z, heatKernel w.1.2 (Real.sqrt (max w.1.1 1)) z • g w.2 z) ^ 2
    exact hEm.mul (hAN.pow_const 2)
  rcases hr.eq_or_lt with hr1 | hr1
  · have hμ : largeMeasure 2 r = 0 := by
      rw [largeMeasure, ← hr1, one_pow, Ioc_self, Measure.restrict_empty, Measure.zero_prod]
    refine ⟨Eventually.of_forall fun a => by rw [hμ]; exact integrable_zero_measure, ?_⟩
    have h0 := osBound_of_le_const (P := P)
      (X := fun a => ∫ p, largeIntegrand r (g a) p ∂largeMeasure 2 r)
      (by simp only [hμ, integral_zero_measure]; exact measurable_const) hq0 one_pos
      (Eventually.of_forall fun a => by simp only [hμ, integral_zero_measure]; exact zero_le_one)
    refine h0.mono_scale ?_
    have : 0 ≤ lemmaA4Constant q * (Cg ^ 2 * (2 * Real.log (1 + r)) * oscMass 2) := by
      positivity
    linarith
  · have hX₃ : ∀ p : ℝ × Vec 2, OsBound P (fun a => largeIntegrand r (g a) p) q
        (Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2) := by
      intro p
      have hmax : 1 ≤ max p.1 1 := le_max_right _ _
      have hρ : 1 ≤ Real.sqrt (max p.1 1) := Real.one_le_sqrt.mpr hmax
      have h1 := ((hG p.2 (Real.sqrt (max p.1 1)) hρ).sq
        fun a => euclideanNorm_nonneg _).const_mul (oscWeight_pos hr0 p.2)
      rw [show 2 * q / 2 = q by ring] at h1
      have hmeas : Measurable (fun a => largeIntegrand r (g a) p) := hX₃m.of_uncurry_left
      have hle : ∀ a, largeIntegrand r (g a) p ≤ oscWeight 2 r p.2 * euclideanNorm
          (∫ y, heatKernel p.2 (Real.sqrt (max p.1 1)) y • g a y) ^ 2 := fun a =>
        mul_le_mul_of_nonneg_right (expMask_le_oscWeight hr0 p.2) (sq_nonneg _)
      have h2 := h1.of_le hmeas hle
      have hs : Real.sqrt (max p.1 1) ^ 2 = max p.1 1 := Real.sq_sqrt (by linarith)
      have hθ : oscWeight 2 r p.2 * (Cg * (Real.sqrt (max p.1 1))⁻¹) ^ 2 =
          Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2 := by
        rw [mul_pow, inv_pow, hs]
        ring
      rw [hθ] at h2
      exact h2
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hfi : IntegrableOn (fun t : ℝ => Cg ^ 2 / max t 1) (Ioc 1 (r ^ 2)) := by
      have hc : Continuous (fun t : ℝ => Cg ^ 2 / max t 1) :=
        continuous_const.div (continuous_id.max continuous_const) fun t =>
          (lt_of_lt_of_le one_pos (le_max_right t 1)).ne'
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hθ₃i : Integrable (fun p : ℝ × Vec 2 => Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2)
        (largeMeasure 2 r) :=
      Integrable.mul_prod (f := fun t : ℝ => Cg ^ 2 / max t 1) hfi (integrable_oscWeight hr0)
    have hθ₃ : ∫ p, Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2 ∂largeMeasure 2 r =
        Cg ^ 2 * (2 * Real.log r) * oscMass 2 := by
      rw [largeMeasure, integral_prod_mul (fun t : ℝ => Cg ^ 2 / max t 1) (oscWeight 2 r),
        integral_oscWeight hr0]
      congr 1
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t : ℝ => Cg ^ 2 * t⁻¹)
        fun t ht => by simp only [max_eq_left ht.1.le, div_eq_mul_inv]]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hr2,
        integral_inv_of_pos one_pos (by positivity), div_one, Real.log_pow]
      push_cast
      ring
    have hlogr : 0 < Real.log r := Real.log_pos hr1
    obtain ⟨hI₃, hY₃⟩ := osBound_integral_of_lt_one (P := P) (μ := largeMeasure 2 r)
      (θ := fun p => Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2) hq1 hX₃m
      (fun p a => largeIntegrand_nonneg hr0 (g a) p)
      ((((continuous_const.div (continuous_id.max continuous_const) fun t =>
          (lt_of_lt_of_le one_pos (le_max_right t 1)).ne').comp continuous_fst).mul
        ((continuous_oscWeight r).comp continuous_snd)).measurable) hθ₃i
      (lt_of_lt_of_eq (by positivity) hθ₃.symm) hX₃
    rw [hθ₃] at hY₃
    refine ⟨hI₃, hY₃.mono_scale ?_⟩
    have hlog : Real.log r ≤ Real.log (1 + r) := Real.log_le_log hr0 (by linarith)
    have h1 : lemmaA4Constant q * (Cg ^ 2 * (2 * Real.log r) * oscMass 2) ≤
        lemmaA4Constant q * (Cg ^ 2 * (2 * Real.log (1 + r)) * oscMass 2) := by
      gcongr
    have h2 : 0 ≤ 1 / Real.log 2 ^ q⁻¹ := by
      have := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) q⁻¹
      positivity
    exact h1.trans (le_add_of_nonneg_right h2)

/-- `Φ_{x,1} |∇S|²` is almost surely integrable at every centre, from the energy at the centre `0`
and the scale `√2`. -/
theorem planar_ae_forall_integrable_heatKernel_one (hK : 1 ≤ K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (S : FluxCorrector φ) (j k : Fin 2) :
    ∀ᵐ a ∂P, ∀ x : Vec 2,
      Integrable (fun y => heatKernel x 1 y * euclideanSq (S.grad a j k y)) := by
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  filter_upwards [planar_gradient_energy_integrable hK hP he S j k 0 hs2] with a ha x
  have hgm : Measurable (S.grad a j k) :=
    (S.measurable_grad j k).comp (measurable_const.prodMk measurable_id)
  have hsqm : Measurable (fun y => euclideanSq (S.grad a j k y)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
  refine (ha.const_mul (heatKernelPeak 2 1 / heatKernelPeak 2 (Real.sqrt 2) *
    Real.exp (euclideanSq x / 4))).mono'
    (((measurable_heatKernel x 1).mul hsqm).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg x 1 y)
    (euclideanSq_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatKernel_one_le_mul_heatKernel_sqrt_two x y)
    (euclideanSq_nonneg _)

/-- The almost sure path: `‖S_{e,jk} - (S_{e,jk} ∗ Φ_r)(0)‖_{L̲²(B_r)} ≤
κ (√Y₁ + √Y₂ + 1 + √Y₃)` with `κ² = K_b` of `exists_ballOscillation_le`. -/
theorem planarEntryOscillation_le_of_path {Kb : ℝ} (hKb : 0 < Kb)
    (hpath : ∀ R : ℝ, 1 ≤ R → ∀ (φ : Vec 2 → ℝ) (g : Vec 2 → Vec 2),
      HeatCalculusData φ g → Measurable g → ∀ e : Vec 2, euclideanSq e ≤ 1 →
      (∀ x, Integrable (fun y => heatKernel x 1 y * euclideanSq (e + g y))) →
      Integrable (firstIntegrand R g) (firstMeasure 2) →
      Integrable (smallIntegrand R (fun y => e + g y)) →
      Integrable (largeIntegrand R g) (largeMeasure 2 R) →
      ⨍ x in ball (0 : Vec 2) R, (φ x - ∫ y, heatKernel 0 R y * φ y) ^ 2 ≤
        Kb * ((∫ p, firstIntegrand R g p ∂firstMeasure 2) +
          (∫ x, smallIntegrand R (fun y => e + g y) x) + 1 +
          ∫ p, largeIntegrand R g p ∂largeMeasure 2 R))
    (S : FluxCorrector φ) (j k : Fin 2) {r : ℝ} (hr : 1 ≤ r) (a : CoefficientField 2 K)
    (Ha : HeatCalculusData (fun x => S.potential a x j k) (S.grad a j k))
    (hZa : ∀ x : Vec 2, Integrable (fun y => heatKernel x 1 y * euclideanSq (S.grad a j k y)))
    (h1 : Integrable (firstIntegrand r (S.grad a j k)) (firstMeasure 2))
    (h2 : Integrable (smallIntegrand r (fun y => (0 : Vec 2) + S.grad a j k y)))
    (h3 : Integrable (largeIntegrand r (S.grad a j k)) (largeMeasure 2 r)) :
    planarEntryOscillation S j k r a ≤
      Real.sqrt Kb * Real.sqrt (∫ p, firstIntegrand r (S.grad a j k) p ∂firstMeasure 2) +
        Real.sqrt Kb * Real.sqrt
          (∫ x, smallIntegrand r (fun y => (0 : Vec 2) + S.grad a j k y) x) +
        Real.sqrt Kb +
        Real.sqrt Kb * Real.sqrt (∫ p, largeIntegrand r (S.grad a j k) p ∂largeMeasure 2 r) := by
  have hr0 : 0 < r := by linarith
  have hp := hpath r hr (fun x => S.potential a x j k) (S.grad a j k) Ha
    ((S.measurable_grad j k).comp (measurable_const.prodMk measurable_id)) 0
    (by simp [euclideanSq, dot]) (fun x => by simpa only [zero_add] using hZa x) h1 h2 h3
  set Y₁ := ∫ p, firstIntegrand r (S.grad a j k) p ∂firstMeasure 2
  set Y₂ := ∫ x, smallIntegrand r (fun y => (0 : Vec 2) + S.grad a j k y) x
  set Y₃ := ∫ p, largeIntegrand r (S.grad a j k) p ∂largeMeasure 2 r
  have hY₁0 : 0 ≤ Y₁ := integral_nonneg fun p => by
    unfold firstIntegrand
    have := (expMask_pos hr0 p.1).le
    positivity
  have hY₂0 : 0 ≤ Y₂ := integral_nonneg fun x => by
    rw [smallIntegrand_zero_add]
    exact mul_nonneg (oscWeight_pos hr0 x).le (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))
  have hY₃0 : 0 ≤ Y₃ := integral_nonneg fun p => largeIntegrand_nonneg hr0 _ p
  have hκ0 : 0 ≤ Real.sqrt Kb := Real.sqrt_nonneg _
  calc planarEntryOscillation S j k r a
      ≤ Real.sqrt (Kb * (Y₁ + Y₂ + 1 + Y₃)) := Real.sqrt_le_sqrt hp
    _ = Real.sqrt Kb * Real.sqrt (Y₁ + Y₂ + 1 + Y₃) := Real.sqrt_mul hKb.le _
    _ ≤ Real.sqrt Kb * (Real.sqrt Y₁ + Real.sqrt Y₂ + 1 + Real.sqrt Y₃) := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0
        have h12 : 0 ≤ Y₁ + Y₂ := add_nonneg hY₁0 hY₂0
        have h121 : 0 ≤ Y₁ + Y₂ + 1 := by linarith
        calc Real.sqrt (Y₁ + Y₂ + 1 + Y₃) ≤ Real.sqrt (Y₁ + Y₂ + 1) + Real.sqrt Y₃ :=
              sqrt_add_le_add_sqrt h121 hY₃0
          _ ≤ Real.sqrt (Y₁ + Y₂) + Real.sqrt 1 + Real.sqrt Y₃ :=
              add_le_add (sqrt_add_le_add_sqrt h12 zero_le_one) le_rfl
          _ ≤ Real.sqrt Y₁ + Real.sqrt Y₂ + Real.sqrt 1 + Real.sqrt Y₃ :=
              add_le_add (add_le_add (sqrt_add_le_add_sqrt hY₁0 hY₂0) le_rfl) le_rfl
          _ = _ := by rw [Real.sqrt_one]
    _ = _ := by ring

/-- **(6.15) for one entry, by the printed route** (AKM 15612-15615 with 11173-11253): for
`1 ≤ s₁ < 2` and `r ≥ 1`, if the entries of `S` carry the heat calculus data almost surely, then
`‖S_{e,jk} - (S_{e,jk} ∗ Φ_r)(0)‖_{L̲²(B_r)} ≤ O_{s₁}(C log^{1/2}(1 + r))`. The steps are those of
`theorem_4_1_oscillation_ball`: (4.131) with (4.133) (`exists_ballOscillation_le`), the first term
(`planar_first_term`) and the large scales (`planar_large_term`) by (6.9), the small scales
(`planar_small_term`) by (6.8), each with Lemma A.4 (`osBound_integral_of_lt_one`). -/
theorem planar_entry_oscillation_osBound (hK : 1 ≤ K) {s₁ : ℝ} (hs₁1 : 1 ≤ s₁) (hs₁2 : s₁ < 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
        (∀ᵐ a ∂P, ∀ j k : Fin 2,
          HeatCalculusData (fun x => S.potential a x j k) (S.grad a j k)) →
        ∀ (j k : Fin 2) (r : ℝ), 1 ≤ r →
          OsBound P (planarEntryOscillation S j k r) s₁
            (C₀ * Real.sqrt (Real.log (1 + r))) := by
  have hs₁0 : 0 < s₁ := by linarith
  have hq0 : 0 < s₁ / 2 := by positivity
  have hq1 : s₁ / 2 < 1 := by linarith
  have h2q : 2 * (s₁ / 2) = s₁ := by ring
  obtain ⟨Cg, CE, hCg, hCE, hin⟩ := exists_planar_fluxCorrector_inputs hK hs₁1 hs₁2
  obtain ⟨Kb, hKb, hpath⟩ := exists_ballOscillation_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcq := lemmaA4Constant_pos hq0 hq1
  have hm0 : 0 < oscMass 2 := oscMass_pos
  have hℓ0 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hκ0 : 0 < Real.sqrt Kb := Real.sqrt_pos.mpr hKb
  have hb₀0 : 0 < 1 / Real.log 2 ^ (s₁ / 2)⁻¹ := by
    have := Real.rpow_pos_of_pos hlog2 (s₁ / 2)⁻¹
    positivity
  set ℓ : ℝ := Real.sqrt (Real.log 2) with hℓ
  set κ : ℝ := Real.sqrt Kb with hκ
  set b₀ : ℝ := 1 / Real.log 2 ^ (s₁ / 2)⁻¹ with hb₀
  set D : ℝ := κ * Real.sqrt (lemmaA4Constant (s₁ / 2) * (Cg ^ 2 * oscMass 2)) +
    κ * Real.sqrt (lemmaA4Constant (s₁ / 2) * (CE * oscMass 2)) + κ / Real.log 2 ^ s₁⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  set a₄ : ℝ := Real.sqrt (lemmaA4Constant (s₁ / 2) * (2 * Cg ^ 2 * oscMass 2)) with ha₄
  set b : ℝ := Real.sqrt b₀ with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr hb₀0
  refine ⟨D / ℓ + κ * (a₄ + b / ℓ), by positivity, ?_⟩
  intro P hP e he φ S hH j k r hr
  have := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨hG, hE⟩ := hin P hP e he φ S j k
  have hG' : ∀ (x : Vec 2) (ρ : ℝ), 1 ≤ ρ → OsBound P
      (fun a => euclideanNorm (∫ y, heatKernel x ρ y • S.grad a j k y)) (2 * (s₁ / 2))
      (Cg * ρ⁻¹) := by
    rw [h2q]; exact hG
  obtain ⟨hI₁, hY₁⟩ := planar_first_term (g := fun a => S.grad a j k) (S.measurable_grad j k)
    hr hCg hq1 hG'
  obtain ⟨hI₂, hY₂⟩ := planar_small_term (g := fun a => S.grad a j k) (S.measurable_grad j k)
    hr hCE hq1 hE
  obtain ⟨hI₃, hY₃⟩ := planar_large_term (g := fun a => S.grad a j k) (S.measurable_grad j k)
    hr hCg hq0 hq1 hG'
  have hB₁ := (hY₁.sqrt_of_nonneg fun a => integral_nonneg fun p => by
    unfold firstIntegrand
    have := (expMask_pos hr0 p.1).le
    positivity).const_mul hκ0
  have hB₂ := (hY₂.sqrt_of_nonneg fun a => integral_nonneg fun x => by
    rw [smallIntegrand_zero_add]
    exact mul_nonneg (oscWeight_pos hr0 x).le (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))).const_mul hκ0
  have hB₃ := osBound_of_le_const (P := P) (X := fun _ => κ) measurable_const hs₁0 hκ0
    (ae_of_all _ fun a => le_rfl)
  have hB₄ := (hY₃.sqrt_of_nonneg fun a => integral_nonneg fun p =>
    largeIntegrand_nonneg hr0 _ p).const_mul hκ0
  rw [h2q] at hB₁ hB₂ hB₄
  have hB := osBound_add (osBound_add (osBound_add hB₁ hB₂ hs₁1) hB₃ hs₁1) hB₄ hs₁1
  set L : ℝ := Real.sqrt (Real.log (1 + r)) with hL
  have hℓL : ℓ ≤ L := Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith))
  have hLℓ : 1 ≤ L / ℓ := (one_le_div hℓ0).mpr hℓL
  have hlog1 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hθrL : Real.sqrt (lemmaA4Constant (s₁ / 2) * (Cg ^ 2 * (2 * Real.log (1 + r)) *
      oscMass 2) + b₀) ≤ (a₄ + b / ℓ) * L := by
    have h1 := sqrt_add_le_add_sqrt (show 0 ≤ lemmaA4Constant (s₁ / 2) *
      (Cg ^ 2 * (2 * Real.log (1 + r)) * oscMass 2) by positivity) hb₀0.le
    have h2 : Real.sqrt (lemmaA4Constant (s₁ / 2) *
        (Cg ^ 2 * (2 * Real.log (1 + r)) * oscMass 2)) = a₄ * L := by
      rw [ha₄, hL, ← Real.sqrt_mul (show (0 : ℝ) ≤ lemmaA4Constant (s₁ / 2) *
        (2 * Cg ^ 2 * oscMass 2) by positivity)]
      congr 1
      ring
    have h3 : b ≤ b / ℓ * L := by
      calc b = b * 1 := (mul_one b).symm
        _ ≤ b * (L / ℓ) := mul_le_mul_of_nonneg_left hLℓ hb0.le
        _ = b / ℓ * L := by ring
    rw [h2] at h1
    calc _ ≤ a₄ * L + b := h1
      _ ≤ a₄ * L + b / ℓ * L := by linarith
      _ = (a₄ + b / ℓ) * L := by ring
  have hdiv : D ≤ D / ℓ * L := by
    calc D = D * 1 := (mul_one _).symm
      _ ≤ D * (L / ℓ) := mul_le_mul_of_nonneg_left hLℓ hD0
      _ = D / ℓ * L := by ring
  have hscale : D + κ * Real.sqrt (lemmaA4Constant (s₁ / 2) *
      (Cg ^ 2 * (2 * Real.log (1 + r)) * oscMass 2) + b₀) ≤
      (D / ℓ + κ * (a₄ + b / ℓ)) * L := by
    calc _ ≤ D / ℓ * L + κ * ((a₄ + b / ℓ) * L) :=
          add_le_add hdiv (mul_le_mul_of_nonneg_left hθrL hκ0.le)
      _ = _ := by ring
  refine (hB.mono_scale hscale).of_le_ae (measurable_planarEntryOscillation S j k r) ?_
  filter_upwards [hH, hI₁, hI₂, hI₃, planar_ae_forall_integrable_heatKernel_one hK hP he S j k]
    with a Ha h1 h2 h3 hZa
  exact planarEntryOscillation_le_of_path hKb hpath S j k hr a (Ha j k) hZa h1 h2 h3

theorem planarOscillation_le_sum_entry (S : FluxCorrector φ) {r : ℝ} (a : CoefficientField 2 K)
    (hint : ∀ j k : Fin 2, IntegrableOn (fun x =>
      (S.potential a x j k - ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2) (ball 0 r)) :
    planarOscillation S r a ≤ ∑ p : Fin 2 × Fin 2, planarEntryOscillation S p.1 p.2 r a := by
  unfold planarOscillation planarEntryOscillation
  simp only [frobeniusNorm_sub_of_sq]
  have havg : ⨍ x in ball (0 : Vec 2) r, ∑ p : Fin 2 × Fin 2, (S.potential a x p.1 p.2 -
      ∫ y, heatKernel 0 r y * S.potential a y p.1 p.2) ^ 2 =
      ∑ p : Fin 2 × Fin 2, ⨍ x in ball (0 : Vec 2) r, (S.potential a x p.1 p.2 -
        ∫ y, heatKernel 0 r y * S.potential a y p.1 p.2) ^ 2 := by
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_finsetSum _ (fun (p : Fin 2 × Fin 2) _ => hint p.1 p.2), Finset.mul_sum]
  rw [havg]
  refine planar_sqrt_sum_le_sum_sqrt _ (fun p => ?_)
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun x => sq_nonneg _)

/-- **Proposition 6.2, (6.15), by the printed route** (AKM 15612-15615): (6.9), (6.8) and
Lemma 4.19 as in the proof of (4.6), for each entry of the flux corrector, given the heat calculus
data of its entries (`planarFluxCorrector_heatCalculusData_statement`). The norm is unsquared, as
in the erratum (6.15) of `proposition_6_2_planar_oscillation`; the conclusion is that statement. -/
theorem proposition_6_2_planar_oscillation_of_heatCalculusData
    (hH : planarFluxCorrector_heatCalculusData_statement) (K s : ℝ) (hK : 1 ≤ K) (hs : 0 < s)
    (hs₂ : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ) (r : ℝ),
        1 ≤ r →
        (∀ᵐ a ∂P, (∀ j k : Fin 2, Integrable (fun y => heatKernel 0 r y * S.potential a y j k)) ∧
          IntegrableOn (fun x => frobeniusNorm (S.potential a x -
            Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2) (ball 0 r)) ∧
        OsBound P (fun a => Real.sqrt (⨍ x in ball 0 r, frobeniusNorm (S.potential a x -
            Matrix.of fun j k => ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2))
          s (C * Real.sqrt (Real.log (1 + r))) := by
  set s₁ : ℝ := max s 1 with hs₁
  have hs₁1 : 1 ≤ s₁ := le_max_right _ _
  have hs₁2 : s₁ < 2 := max_lt hs₂ one_lt_two
  have hss₁ : s ≤ s₁ := le_max_left _ _
  obtain ⟨C₀, hC₀, hent⟩ := planar_entry_oscillation_osBound hK hs₁1 hs₁2
  have hκ0 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * (4 * C₀),
    by have := Real.rpow_pos_of_pos hκ0 s⁻¹; positivity, ?_⟩
  intro P hP e he φ S r hr
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hHa := hH K hK P hP e he φ S
  have hint : ∀ᵐ a ∂P,
      (∀ j k : Fin 2, Integrable (fun y => heatKernel 0 r y * S.potential a y j k)) ∧
      ∀ j k : Fin 2, IntegrableOn (fun x =>
        (S.potential a x j k - ∫ y, heatKernel 0 r y * S.potential a y j k) ^ 2) (ball 0 r) := by
    filter_upwards [hHa] with a ha
    refine ⟨fun j k => (ha j k).integrable_heatKernel_mul 0 hr0, fun j k => ?_⟩
    exact (((ha j k).memLp_ball r hr0).sub (memLp_const _)).integrable_sq
  refine ⟨hint.mono fun a ha => ⟨ha.1, ?_⟩, ?_⟩
  · simp only [frobeniusNorm_sub_of_sq]
    exact integrable_finsetSum _ fun p _ => ha.2 p.1 p.2
  · have hterms : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        OsBound P (planarEntryOscillation S p.1 p.2 r) s₁
          (C₀ * Real.sqrt (Real.log (1 + r))) := fun p _ =>
      hent P hP e he φ S hHa p.1 p.2 r hr
    have hsum := osBound_finset_sum Finset.univ Finset.univ_nonempty hs₁1 hterms
    have hsum' : OsBound P (fun a => ∑ p : Fin 2 × Fin 2, planarEntryOscillation S p.1 p.2 r a)
        s₁ (4 * C₀ * Real.sqrt (Real.log (1 + r))) := by
      convert hsum using 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    have hle : ∀ᵐ a ∂P, planarOscillation S r a ≤
        ∑ p : Fin 2 × Fin 2, planarEntryOscillation S p.1 p.2 r a := by
      filter_upwards [hint] with a ha
      exact planarOscillation_le_sum_entry S a ha.2
    have hfin := (hsum'.of_le_ae (measurable_planarOscillation S r) hle).mono_exponent hs hss₁
    have key : (2 * Real.exp 1 - 1) ^ s⁻¹ * (4 * C₀) * Real.sqrt (Real.log (1 + r)) =
        (2 * Real.exp 1 - 1) ^ s⁻¹ * (4 * C₀ * Real.sqrt (Real.log (1 + r))) := by ring
    rw [key]
    exact hfin

end PrintedRoute

end QSH
