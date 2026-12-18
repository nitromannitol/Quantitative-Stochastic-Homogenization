import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxLinear
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317AllCorrectors
import QuantitativeStochasticHomogenization.Ch11.Sec04.HatPairing

/-!
# A stochastic radius for corrector flux pairings

For each law, the scale `X_1` of Lemma 3.17 (p. 100, at `s = 1`) controls the pairings
of the flux of every unit-slope corrector, through the third term of (3.85) read by the duality
(0.31) (p. xxxiv). The center is the homogenized flux, and the heat-selected gradient is
unchanged when the representative is shifted to this center.

* `hasScalePairingBound_of_hatNegativeSobolevNorm_le`: a bound `C ρ^{1-κ}` of the `Ĥ⁻¹(B_ρ)` norm
  for every `ρ ≥ R₀ ≥ 1` is a pairing bound at the scales above `R₀`, by the duality (0.31).
* `exists_corrector_flux_pairing_radius`: the pairing radius, from `lemma_3_17` at `s = 1` with
  one `S` fixed by `homogenizationDataExists` before the scale (a filled gap).
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `r⁻¹ a + b ≤ √2 (r⁻² a² + b²)^{1/2}` for `a ≥ 0`. -/
theorem inv_mul_add_le_sqrt_two_mul_sqrt {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    r⁻¹ * a + b ≤ Real.sqrt 2 * Real.sqrt (r⁻¹ ^ 2 * a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have hx : 0 ≤ r⁻¹ * a := mul_nonneg (inv_pos.mpr hr).le ha
  nlinarith [sq_nonneg (r⁻¹ * a - b)]

/-- **A bound of the `Ĥ⁻¹(B_ρ)` norm is a pairing bound.** If `‖F‖_{Ĥ̲⁻¹(B_ρ)} ≤ C ρ^{1-κ}` for
every `ρ ≥ R₀ ≥ 1`, then `F` has a pairing bound at the scales above `R₀`, with amplitude
`√2 |B₁|^{1/2} max(|B₁|^{-1/d}, 1) C`: by (0.31), `|⨍_{B_ρ} F η| ≤ ‖F‖_{Ĥ̲⁻¹(B_ρ)} ‖η‖_{H̲¹(B_ρ)}`
for a smooth test `η` supported in `B_ρ`, and `ρ^{-κ} ≤ (ρ/R₀)^{-κ}`. -/
theorem hasScalePairingBound_of_hatNegativeSobolevNorm_le (hd : 0 < d) {F : Vec d → ℝ}
    {R₀ C κ : ℝ} (hR₀ : 1 ≤ R₀) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hF : ∀ ρ : ℝ, R₀ ≤ ρ →
      hatNegativeSobolevNorm (ball 0 ρ) F ≤ ENNReal.ofReal (C * ρ ^ (1 - κ))) :
    HasScalePairingBound F R₀
      (Real.sqrt 2 * Real.sqrt (volume.real (ball (0 : Vec d) 1)) *
        max (volume.real (ball (0 : Vec d) 1) ^ ((-1 : ℝ) / d)) 1 * C) κ := by
  intro ρ hρ η hη hηc hsupp
  set ω : ℝ := volume.real (ball (0 : Vec d) 1) with hω
  set m : ℝ := max (ω ^ ((-1 : ℝ) / d)) 1 with hm
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos (hR₀.trans hρ)
  set U : Set (Vec d) := ball 0 ρ with hU
  have hU0 : volume U ≠ 0 := volume_ball_ne_zero' 0 hρ0
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top' 0 ρ
  have hω0 : 0 < ω := by
    rw [hω, measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  have hV : (volume U).toReal = ρ ^ d * ω := by
    rw [← measureReal_def]
    exact volume_real_ball_eq_pow_mul 0 hρ0
  have hV0 : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  -- `η ∈ H¹(B_ρ)`
  have hb := isBounded_ball_of_pos (0 : Vec d) hρ0
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have hgc := continuous_gradient_of_contDiff hη1
  obtain ⟨M₀, hM₀⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hη.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hgc.continuousOn
  have hH1 : H1 U η (gradient η) :=
    ⟨MemLp.of_bound hη.continuous.aestronglyMeasurable M₀
      ((ae_restrict_iff' (measurableSet_ball 0 ρ)).2
        (ae_of_all _ fun x hx => hM₀ x (subset_closure hx))),
    MemLp.of_bound hgc.aestronglyMeasurable M₁
      ((ae_restrict_iff' (measurableSet_ball 0 ρ)).2
        (ae_of_all _ fun x hx => hM₁ x (subset_closure hx))),
    hasWeakGradient_of_contDiff hη⟩
  -- the integrals live on `B_ρ`
  have hzero : ∀ x ∉ U, η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
  have hgzero : ∀ x ∉ U, gradient η x = 0 := fun x hx => by
    funext i
    simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ fun h => hx (hsupp h)]
  set I₀ : ℝ := ∫ x, η x ^ 2 with hI₀
  set I₁ : ℝ := ∫ x, euclideanSq (gradient η x) with hI₁
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun x => sq_nonneg _
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun x => by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hU₀ : ∫ x in U, η x ^ 2 = I₀ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero x hx]
  have hU₁ : ∫ x in U, euclideanSq (gradient η x) = I₁ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hgzero x hx]
      simp [euclideanSq, dot]
  have hUF : ∫ y, η y * F y = ∫ x in U, F x * η x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hzero x hx]]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  -- the averages
  have hav : ∀ f : Vec d → ℝ, ⨍ x in U, f x = ((volume U).toReal)⁻¹ * ∫ x in U, f x :=
    fun f => by rw [setAverage_eq, smul_eq_mul, measureReal_def]
  set N : ℝ := h1Norm U η (gradient η) with hN
  have hNeq : N = ((volume U).toReal) ^ ((-1 : ℝ) / d) *
      Real.sqrt (((volume U).toReal)⁻¹ * I₀) + Real.sqrt (((volume U).toReal)⁻¹ * I₁) := by
    rw [hN, h1Norm, scalarRms, vectorRms, hav, hav, hU₀, hU₁]
  -- the duality (0.31)
  have hdual := ofReal_abs_setAverage_mul_le_h1Norm hU0 hUt (f := F) hH1
  have hN0 : 0 ≤ N := by
    rw [hNeq]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hV0.le _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hCρ : 0 ≤ C * ρ ^ (1 - κ) := mul_nonneg hC (Real.rpow_nonneg hρ0.le _)
  have hpair : |⨍ x in U, F x * η x| ≤ C * ρ ^ (1 - κ) * N := by
    have h1 : ENNReal.ofReal |⨍ x in U, F x * η x| ≤ ENNReal.ofReal (C * ρ ^ (1 - κ) * N) := by
      rw [ENNReal.ofReal_mul hCρ]
      exact hdual.trans (by gcongr; exact hF ρ hρ)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCρ hN0)).1 h1
  -- `|B_ρ| ‖η‖_{H̲¹(B_ρ)} ≤ √2 |B₁|^{1/2} max(|B₁|^{-1/d}, 1) ρ^{d/2} (ρ⁻² I₀ + I₁)^{1/2}`
  have hVrpow : ((volume U).toReal) ^ ((-1 : ℝ) / d) = ρ⁻¹ * ω ^ ((-1 : ℝ) / d) := by
    rw [hV, Real.mul_rpow (by positivity) hω0.le, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show (d : ℝ) * ((-1 : ℝ) / d) = -1 by field_simp, Real.rpow_neg_one]
  have hsqV : Real.sqrt ((volume U).toReal) = ρ ^ ((d : ℝ) / 2) * Real.sqrt ω := by
    rw [hV, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    ring_nf
  have hVN : (volume U).toReal * N ≤
      Real.sqrt 2 * Real.sqrt ω * m * ρ ^ ((d : ℝ) / 2) *
        Real.sqrt (ρ⁻¹ ^ 2 * I₀ + I₁) := by
    have hsplit : (volume U).toReal * N = Real.sqrt ((volume U).toReal) *
        (ρ⁻¹ * ω ^ ((-1 : ℝ) / d) * Real.sqrt I₀ + Real.sqrt I₁) := by
      have hk : (volume U).toReal * (Real.sqrt (volume U).toReal)⁻¹ =
          Real.sqrt (volume U).toReal := by
        rw [← div_eq_mul_inv, Real.div_sqrt]
      rw [hNeq, hVrpow, Real.sqrt_mul (inv_nonneg.mpr hV0.le), Real.sqrt_mul
        (inv_nonneg.mpr hV0.le), Real.sqrt_inv]
      calc (volume U).toReal * (ρ⁻¹ * ω ^ ((-1 : ℝ) / d) *
            ((Real.sqrt (volume U).toReal)⁻¹ * Real.sqrt I₀) +
            (Real.sqrt (volume U).toReal)⁻¹ * Real.sqrt I₁)
          = ((volume U).toReal * (Real.sqrt (volume U).toReal)⁻¹) *
            (ρ⁻¹ * ω ^ ((-1 : ℝ) / d) * Real.sqrt I₀ + Real.sqrt I₁) := by ring
        _ = _ := by rw [hk]
    have hm1 : ω ^ ((-1 : ℝ) / d) ≤ m := le_max_left _ _
    have hm2 : 1 ≤ m := le_max_right _ _
    have hinner : ρ⁻¹ * ω ^ ((-1 : ℝ) / d) * Real.sqrt I₀ + Real.sqrt I₁ ≤
        m * (ρ⁻¹ * Real.sqrt I₀ + Real.sqrt I₁) := by
      have h0 : 0 ≤ ρ⁻¹ * Real.sqrt I₀ := mul_nonneg (inv_pos.mpr hρ0).le (Real.sqrt_nonneg _)
      have h1 := Real.sqrt_nonneg I₁
      nlinarith [mul_le_mul_of_nonneg_left hm1 h0]
    have hcs := inv_mul_add_le_sqrt_two_mul_sqrt (b := Real.sqrt I₁) (Real.sqrt_nonneg I₀) hρ0
    rw [Real.sq_sqrt hI₀0, Real.sq_sqrt hI₁0] at hcs
    have hm0 : 0 ≤ m := zero_le_one.trans hm2
    rw [hsplit, hsqV]
    calc ρ ^ ((d : ℝ) / 2) * Real.sqrt ω *
          (ρ⁻¹ * ω ^ ((-1 : ℝ) / d) * Real.sqrt I₀ + Real.sqrt I₁)
        ≤ ρ ^ ((d : ℝ) / 2) * Real.sqrt ω * (m * (ρ⁻¹ * Real.sqrt I₀ + Real.sqrt I₁)) := by
          gcongr
      _ ≤ ρ ^ ((d : ℝ) / 2) * Real.sqrt ω *
          (m * (Real.sqrt 2 * Real.sqrt (ρ⁻¹ ^ 2 * I₀ + I₁))) := by
          gcongr
      _ = _ := by ring
  -- conclusion
  have hρκ : ρ ^ (1 - κ) * ρ ^ ((d : ℝ) / 2) ≤ ρ ^ ((d : ℝ) / 2 + 1) * (ρ / R₀) ^ (-κ) := by
    have h1 : ρ ^ (1 - κ) * ρ ^ ((d : ℝ) / 2) = ρ ^ ((d : ℝ) / 2 + 1) * ρ ^ (-κ) := by
      rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
      ring_nf
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (div_pos hρ0 (zero_lt_one.trans_le hR₀))
      (div_le_self hρ0.le hR₀) (neg_nonpos.mpr hκ)
  have hint : |∫ y, η y * F y| = (volume U).toReal * |⨍ x in U, F x * η x| := by
    rw [hUF, hav, abs_mul, abs_of_pos (inv_pos.mpr hV0), ← mul_assoc, mul_inv_cancel₀ hV0.ne',
      one_mul]
  rw [hint]
  have hQ := Real.sqrt_nonneg (ρ⁻¹ ^ 2 * I₀ + I₁)
  calc (volume U).toReal * |⨍ x in U, F x * η x|
      ≤ (volume U).toReal * (C * ρ ^ (1 - κ) * N) := by gcongr
    _ = C * ρ ^ (1 - κ) * ((volume U).toReal * N) := by ring
    _ ≤ C * ρ ^ (1 - κ) * (Real.sqrt 2 * Real.sqrt ω * m * ρ ^ ((d : ℝ) / 2) *
        Real.sqrt (ρ⁻¹ ^ 2 * I₀ + I₁)) := by gcongr
    _ = Real.sqrt 2 * Real.sqrt ω * m * C * (ρ ^ (1 - κ) * ρ ^ ((d : ℝ) / 2)) *
        Real.sqrt (ρ⁻¹ ^ 2 * I₀ + I₁) := by ring
    _ ≤ Real.sqrt 2 * Real.sqrt ω * m * C * (ρ ^ ((d : ℝ) / 2 + 1) * (ρ / R₀) ^ (-κ)) *
        Real.sqrt (ρ⁻¹ ^ 2 * I₀ + I₁) := by
        have : 0 ≤ Real.sqrt 2 * Real.sqrt ω * m * C := by positivity
        gcongr
    _ = _ := by ring

/-- Pairing and heat hypotheses for the flux of any unit-slope corrector,
without assuming a flux corrector already exists. Lemma 3.17 supplies the
common radius, its third term in (3.85) the pairing, and (3.86) the growth.
The uniqueness of Lemma 3.16 transfers the estimates to every corrector. -/
theorem exists_corrector_flux_pairing_data (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ β A Cab : ℝ, 0 < β ∧ 0 ≤ A ∧ 0 ≤ Cab ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ T : ℝ, 0 < T ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ R : CoefficientField d K → ℝ, Measurable R ∧ (∀ a, 1 ≤ R a) ∧
          OsBound P R s T ∧ ∀ (e : Vec d), euclideanNorm e = 1 →
            ∀ (φ : Corrector P e), ∃ c : Vec d,
              (∀ k, |c k| ≤ Cab) ∧ ∀ᵐ a ∂P,
                (∀ k, HasScalePairingBound
                  (fun y => ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k)
                  (R a) A (β * ((d : ℝ) - s))) ∧
                HeatFormulaHypotheses (fun y =>
                  (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c) := by
  have hK1 : 1 ≤ K := hK.le
  have hd0 : 0 < d := by omega
  obtain ⟨β, C, _, _, _, hβ, hC, -, -, -, h317⟩ := lemma_3_17 d hd K hK
  have hA : 0 ≤ Real.sqrt 2 * Real.sqrt (volume.real (ball (0 : Vec d) 1)) *
      max (volume.real (ball (0 : Vec d) 1) ^ ((-1 : ℝ) / d)) 1 * C :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (zero_le_one.trans (le_max_right _ _))) hC.le
  refine ⟨β, _, K, hβ, hA, by linarith, fun s hs hsd => ?_⟩
  obtain ⟨_, _, _, Cs, -, -, -, -, hCs, h317⟩ := h317 s hs hsd
  have hκ : 0 < β * ((d : ℝ) - s) := mul_pos hβ (sub_pos.mpr hsd)
  refine ⟨Cs, hCs, fun P hP => ?_⟩
  obtain ⟨H⟩ := homogenizationDataExists d hd K hK P hP
  obtain ⟨X, _, hXos, hX1, -, hev⟩ := h317 P hP H
  refine ⟨X, hXos.1, hX1, hXos, fun e he φ => ?_⟩
  set ψ := H.linearize.corrector e with hψ
  set c : Vec d := (homogenizedMatrix P).mulVec e with hcdef
  have hc : ∀ k, |c k| ≤ K := by
    intro k
    have he2 : euclideanSq e = 1 := by
      have h : Real.sqrt (euclideanSq e) = 1 := he
      rwa [Real.sqrt_eq_one] at h
    have h1 := euclideanSq_homogenizedMatrix_mulVec_le hP (by linarith : (0 : ℝ) ≤ K) e
    rw [he2, mul_one] at h1
    calc |c k| ≤ euclideanNorm c := abs_apply_le_euclideanNorm c k
      _ = Real.sqrt (euclideanSq c) := rfl
      _ ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt h1
      _ = K := Real.sqrt_sq (by linarith)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, Corrector.ae_eq_add_const_printed hd hK hP φ ψ,
    φ.locally_square_integrable] with a ha hu hloc
  obtain ⟨-, hg⟩ := hu
  have hgm : Measurable (φ.grad a) :=
    Measurable.of_uncurry_left (f := fun a y => φ.grad a y) φ.measurable_grad
  have hmem : ∀ R : ℝ, 0 < R → MemLp (φ.grad a) 2 (volume.restrict (ball 0 R)) :=
    fun R hR => (hloc R hR).2
  have hX0 : 0 < X a := lt_of_lt_of_le one_pos (hX1 a)
  -- (3.86) for `φ`
  have hgrow : ∀ r : ℝ, X a ≤ r →
      Real.sqrt (⨍ x in ball 0 r, euclideanSq (φ.grad a x)) ≤ C := by
    intro r hr
    have hav : (⨍ x in ball 0 r, euclideanSq (φ.grad a x)) =
        ⨍ x in ball 0 r, euclideanSq (ψ.grad a x) := by
      refine average_congr (ae_restrict_of_ae ?_)
      filter_upwards [hg] with x hx
      rw [hx]
    rw [hav]
    exact (ha.2.2.1 r hr e he).2
  -- the third term of (3.85) for `φ`
  have hflux : ∀ k, (fun y =>
      ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k) =ᵐ[volume]
      fun x => ((a x).mulVec (e + ψ.grad a x) - (homogenizedMatrix P).mulVec e) k := by
    intro k
    filter_upwards [coefficientRepresentative_ae_eq a, hg] with y hy hgy
    simp only [Pi.sub_apply, hcdef, hgy]
    rw [hy]
  have hpair : ∀ k, HasScalePairingBound
      (fun y => ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k)
      (X a) (Real.sqrt 2 * Real.sqrt (volume.real (ball (0 : Vec d) 1)) *
        max (volume.real (ball (0 : Vec d) 1) ^ ((-1 : ℝ) / d)) 1 * C)
      (β * ((d : ℝ) - s)) := by
    intro k
    refine hasScalePairingBound_of_hatNegativeSobolevNorm_le hd0 (hX1 a) hC.le hκ.le ?_
    intro ρ hρ
    rw [hatNegativeSobolevNorm_congr_ae (ae_restrict_of_ae (hflux k))]
    refine le_trans ?_ ((le_add_self.trans le_self_add).trans (ha.2.2.1 ρ hρ e he).1)
    exact Finset.single_le_sum (f := fun j => hatNegativeSobolevNorm (ball 0 ρ)
      (fun x => ((a x).mulVec (e + ψ.grad a x) - (homogenizedMatrix P).mulVec e) j))
      (fun _ _ => zero_le) (Finset.mem_univ k)
  -- the Gaussian moments, from (3.86)
  have hmom : ∀ k, HasGaussianMoments
      (fun y => ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k) := by
    intro k
    refine hasGaussianMoments_of_growth (measurable_flux a hgm e c k)
      (M := 3 * (K ^ 2 * euclideanSq e + K ^ 2 * C ^ 2 + c k ^ 2) *
        (volume (_root_.Homogenization.HighContrast.euclideanBall d 1)).toReal) ?_ hX0
      (fun R hR => lintegral_flux_sq_le hK1 a hgm hmem hX0 hgrow e c k R hR)
    exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg K) (_root_.Homogenization.vecNormSq_nonneg e))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))) ENNReal.toReal_nonneg
  refine ⟨hpair, ⟨fun k => measurable_flux a hgm e c k,
    fun k R => memLp_flux hK1 a hgm hmem e c k R, hmom, fun k i j =>
      (hpair k).hasHeatHessianDecay hX0 hA hκ (measurable_flux a hgm e c k) (hmom k) i j⟩⟩

/-- **A law admits a common stretched-exponential radius for the centered flux pairings**, from
the printed Lemma 3.17 (pp. 100–101) at `s = 1`. The scale is `R ≤ O_1(T)`:
the printed scales are `X_s ≤ O_s(C)` for `s ∈ (0, d)` (Theorem 3.8, Lemma 3.17). One `S` is
fixed by `homogenizationDataExists` before the scale; the centre is `c = ā e`, with
`|c_k| ≤ |ā e| ≤ Λ`. The pairing bound is the third term of (3.85)
(`hasScalePairingBound_of_hatNegativeSobolevNorm_le`), with `κ = β(d - 1)`; the Gaussian
moments come from (3.86). Both pass from `S.linearize.corrector e` to `φ` by
`Corrector.ae_eq_add_const_printed` (Lemma 3.16, uniqueness). The heat selection is the field
of the flux corrector.
Filled gap: AKM prints no pairing radius; its content is Lemma 3.17 (3.85) (third term,
through the duality (0.31)) and (3.86) at `s = 1`, with `homogenizationDataExists` and the
uniqueness (a1) of Lemma 3.16. -/
theorem exists_corrector_flux_pairing_radius (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ κ A Cab T : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Cab ∧ 0 < T ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ R : CoefficientField d K → ℝ, Measurable R ∧ (∀ a, 1 ≤ R a) ∧
          OsBound P R 1 T ∧ ∀ (e : Vec d), euclideanNorm e = 1 →
            ∀ (φ : Corrector P e) (S : FluxCorrector φ), ∃ c : Vec d,
              (∀ k, |c k| ≤ Cab) ∧ ∀ᵐ a ∂P,
                (∀ k, HasScalePairingBound
                  (fun y => ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k)
                  (R a) A κ) ∧
                HeatFormulaHypotheses (fun y =>
                  (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c) ∧
                IsHeatSelectedFluxGradient (fun y =>
                  (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c) (S.grad a) := by
  obtain ⟨β, A, Cab, hβ, hA, hCab, h⟩ := exists_corrector_flux_pairing_data d hd K hK
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨T, hT, h⟩ := h 1 one_pos hd1
  refine ⟨β * ((d : ℝ) - 1), A, Cab, T, mul_pos hβ (sub_pos.mpr hd1), hA, hCab, hT,
    fun P hP => ?_⟩
  obtain ⟨R, hRm, hR1, hRos, h⟩ := h P hP
  refine ⟨R, hRm, hR1, hRos, fun e he φ S => ?_⟩
  obtain ⟨c, hc, h⟩ := h e he φ
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, S.heat_selected] with a ha hS
  refine ⟨ha.1, ha.2, ?_⟩
  apply hS.of_ae_eq_add_const (meanFlux φ - c)
  filter_upwards [representativeFlux_ae_eq φ a] with y hy
  ext k
  have hk := congrFun hy k
  simp only [representativeFlux, Pi.add_apply, Pi.sub_apply] at hk ⊢
  linarith

end QSH
