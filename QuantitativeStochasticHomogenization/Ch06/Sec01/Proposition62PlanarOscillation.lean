import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorFullTimeEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatWeightedSquareIntegrability
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds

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

end QSH
