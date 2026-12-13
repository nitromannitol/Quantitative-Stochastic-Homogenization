import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62SmallScaleLargeTime

/-!
# Proposition 6.2, (6.13): the small scales `Y₂`

Armstrong, Kuusi and Mourrat, Proposition 6.2, (6.13) (AKM 15618-15620): "The bound (6.13) is
proved by the same argument as Lemma 6.1, except that instead of appealing to Theorem 4.24 we
instead use the corrector bounds in Proposition 3.21." In the oscillation bound (4.131)-(4.135)
(`exists_ballOscillation_le_general`) the small scales enter through
`Y₂ = ∫ W_R(x) ∫ Φ_{x,1} |∇S_{e,ij}|²`. This file bounds `Y₂ ≤ C (1 + log R)²` above a random
scale `X = O_s(C)`.

Filled gap (route (A) of fill (3), approved lc-coord2 2026-12-12): (6.13) small scales: Lemma 6.1
Step 2 (deterministic) with Prop 3.21 / (3.103) in place of (3.87), per AKM 15618-15620.
- Lemma 6.1, Steps 1-2 stay deterministic: the shared unit-ball bound
  `exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime_of_moments` is applied at every
  centre `z` to the translate `g(· + z)` (`IsHeatSelectedFluxGradient.translate`).
- The Gaussian energy `∫ Φ(r, ·)|g|²` of the flux `g = a(e + ∇φ_e) − c` is bounded at the origin
  for `√r ≥ X(0)` by (3.103) (`lintegral_heat_mul_euclideanSq_centredFlux_le`).
- The part `t > 1` of the time integral is split at `t = s`: Cauchy–Schwarz in time with
  `dt/t` on `(1, s]` (a factor `log s`), the Gaussian tail on `s < t < |y|²`, and the heat
  Hessian bound of Proposition 3.21 (`heatHessian_correctedFlux_rate_of_gaussianRate`) on
  `t ≥ max(s, |y|²)` (`lintegral_heat_mul_largeTimeMajorant_sq_le`).
- The weight `W_R ∗ Φ_t`, `t ≤ R²`, is dominated by Gaussians at the scales `(n + 1)R`
  (`ofReal_oscWeight_le_tsum`, domination and not exact subordination), and
  `∑ (n + 1)^{d+4} e^{−n} < ∞` (`lintegral_oscWeight_heat_le`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Gaussian energy of the heat-selected gradient (Lemma 6.1, Steps 1-2 at every centre) -/

/-- Gaussian moments survive translation. -/
theorem HasGaussianMoments.comp_add_vec {f : Vec d → ℝ} (hf : HasGaussianMoments f) (z : Vec d) :
    HasGaussianMoments (fun y => f (y + z)) := by
  intro s hs ρ
  obtain ⟨B, hB⟩ := hf s hs (ρ + euclideanNorm z)
  refine ⟨B, fun x hx => ?_⟩
  have hxz : euclideanNorm (x + z) ≤ ρ + euclideanNorm z :=
    (euclideanNorm_add_le x z).trans (by linarith)
  obtain ⟨h1, h2⟩ := hB (x + z) hxz
  have hI := h1.comp_add_right z
  have hJ := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun w => euclideanHeatKernel s (x + z - w) * |f w|) z
  simp only [add_sub_add_right_eq_sub] at hI hJ
  exact ⟨hI, hJ ▸ h2⟩

/-- The heat Hessian commutes with translations. -/
theorem heatHessianConv_comp_add_vec (t : ℝ) (i j : Fin d) (f : Vec d → ℝ) (z x : Vec d) :
    heatHessianConv t i j (fun y => f (y + z)) x = heatHessianConv t i j f (x + z) := by
  unfold heatHessianConv
  have h := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun w => coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) (x + z - w) *
      f w) z
  simp only [add_sub_add_right_eq_sub] at h
  exact h

/-- A coordinate squared is below `|v|²`. -/
private theorem sq_le_euclideanSq_vec (v : Vec d) (k : Fin d) : v k ^ 2 ≤ euclideanSq v := by
  rw [← sq_abs, ← euclideanNorm_sq_eq]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_euclideanNorm v k) 2

private theorem sq_eLpNorm_two_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [ennreal_rpow_half_sq]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem sq_eLpNorm_two_ennreal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, enorm_eq_self]
  rw [ennreal_rpow_half_sq]

/-- **Lemma 6.1, Steps 1-2, at the centre `z`**: the unit-ball bound of
`exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime_of_moments` applied to the translate
`g(· + z)`, with the Gaussian average of `|g|` around `z` as the moment bound and a majorant `L` of
the part `t > 1` of the heat Hessians. -/
theorem exists_lintegral_ball_sq_heatSelectedGradient_add_le (d : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {g : Vec d → Vec d} {G : Fin d → Fin d → Vec d → Vec d},
      HeatFormulaHypotheses g → IsHeatSelectedFluxGradient g G → (∀ i j, Measurable (G i j)) →
      ∀ {Lm : Vec d → ℝ≥0∞}, Measurable Lm →
      (∀ (a b c : Fin d) (y : Vec d),
        ∫⁻ t in Ioi 1, ‖heatHessianConv t a b (fun w => g w c) y‖ₑ ≤ Lm y) →
      ∀ (i j k : Fin d) (z : Vec d),
        ∫⁻ x in ball (0 : Vec d) 1, ENNReal.ofReal (G i j (x + z) k ^ 2) ≤
          64 * (8 * (∫⁻ x in ball (0 : Vec d) 2, ENNReal.ofReal (euclideanSq (g (x + z)))) +
            2 * (ENNReal.ofReal (C₀ * (2 ^ ((d : ℝ) / 2) * Real.exp 1)) ^ 2 *
              volume (ball (0 : Vec d) 1) * ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4)
                (w - z)) * ENNReal.ofReal (euclideanSq (g w))) +
            2 * ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2) := by
  obtain ⟨C₀, hC₀, hmom⟩ := exists_eLpNorm_heatSelectedGradient_unitBall_le_largeTime_of_moments d
  refine ⟨C₀, hC₀, ?_⟩
  intro g G hg hGs hGm Lm hLm hLle i j k z
  set cK : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 1 with hcK
  have hcK0 : 0 ≤ cK := by positivity
  set V₁ := volume (ball (0 : Vec d) 1) with hV₁
  have hgm : Measurable g := measurable_pi_iff.mpr hg.measurable
  set Fg : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (euclideanSq (g w)) with hFgdef
  set Fk : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (G i j y k ^ 2) with hFkdef
  have hGk : Measurable (fun y => G i j y k) := (measurable_pi_apply k).comp (hGm i j)
  -- the Gaussian average `M` of `|g|` around `z`
  have hNfin : heatNormAverage g 4 z ≠ ⊤ := by
    have hk : ∀ c : Fin d,
        Integrable (fun w => euclideanHeatKernel (2 * 4) (z - w) * |g w c|) :=
      fun c => by
        obtain ⟨B, hB⟩ := hg.moments c (2 * 4) (by norm_num) (euclideanNorm z)
        exact (hB z le_rfl).1
    have hsum := integrable_finsetSum (Finset.univ : Finset (Fin d)) fun c _ => hk c
    refine ne_top_of_le_ne_top hsum.lintegral_lt_top.ne (lintegral_mono fun w => ?_)
    rw [← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (by norm_num) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum, ← euclideanHeatKernel_neg (2 * 4) (w - z), neg_sub]
    exact mul_le_mul_of_nonneg_left (euclideanNorm_le_sum_abs_apply (g w))
      (euclideanHeatKernel_nonneg (by norm_num) _)
  set M : ℝ := cK * (heatNormAverage g 4 z).toReal with hMdef
  have hM0 : 0 ≤ M := mul_nonneg hcK0 ENNReal.toReal_nonneg
  have hMb : ∀ (c : Fin d) (x : Vec d), euclideanNorm x ≤ 1 →
      Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g (y + z) c|) ∧
        ∫ y, euclideanHeatKernel 4 (x - y) * |g (y + z) c| ≤ M := by
    intro c x hx
    obtain ⟨B, hB⟩ := HasGaussianMoments.comp_add_vec (hg.moments c) z 4 (by norm_num) 1
    refine ⟨(hB x hx).1, ?_⟩
    have hJ := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun w => euclideanHeatKernel 4 (x + z - w) * |g w c|) z
    simp only [add_sub_add_right_eq_sub] at hJ
    rw [hJ]
    obtain ⟨B', hB'⟩ := hg.moments c 4 (by norm_num) (euclideanNorm (x + z))
    have hint2 := (hB' (x + z) le_rfl).1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w =>
        mul_nonneg (euclideanHeatKernel_nonneg (by norm_num) _) (abs_nonneg _))
        hint2.aestronglyMeasurable,
      show M = (ENNReal.ofReal cK * heatNormAverage g 4 z).toReal by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcK0]]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin) ?_
    unfold heatNormAverage
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    have h8 := euclideanHeatKernel_nonneg (d := d) (by norm_num : (0 : ℝ) ≤ 2 * 4) (w - z)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hcK0, ← ENNReal.ofReal_mul (mul_nonneg hcK0 h8)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (abs_apply_le_euclideanNorm _ _)
      (abs_nonneg _) (mul_nonneg hcK0 h8))
    have hn := euclideanNorm_nonneg x
    have hsq : euclideanSq x ≤ 4 * 4 := by
      rw [← euclideanNorm_sq_eq]
      nlinarith
    have h := euclideanHeatKernel_add_le_exp_one (by norm_num : (0 : ℝ) < 4) (z - w) x hsq
    rw [show z - w + x = x + z - w by abel, ← euclideanHeatKernel_neg (2 * 4) (z - w),
      neg_sub] at h
    exact h
  have hsub : ball z 2 ⊆ ball (0 : Vec d) (euclideanNorm z + 2) := by
    intro y hy
    have hy' : euclideanNorm (y - z) < 2 := hy
    show euclideanNorm (y - 0) < euclideanNorm z + 2
    have h := euclideanNorm_add_le (y - z) z
    rw [sub_add_cancel] at h
    rw [sub_zero]
    linarith
  have hb := hmom (g := fun y => g (y + z)) (G := fun a b x => G a b (x + z))
    (fun c => (hg.measurable c).comp (measurable_id.add_const z))
    (fun c => memLp_add_ball_of_subset z hsub (hg.memLp_ball c _))
    (fun c => HasGaussianMoments.comp_add_vec (hg.moments c) z) (hGs.translate z) hM0 hMb i j k
  beta_reduce at hb
  have ha : ∀ c : Fin d, eLpNorm (fun y => g (y + z) c) 2
      (volume.restrict (ball (0 : Vec d) 2)) ^ 2 ≤ ∫⁻ x in ball (0 : Vec d) 2, Fg (x + z) := by
    intro c
    rw [sq_eLpNorm_two_real (f := fun y => g (y + z) c) (((hg.measurable c).comp
      (measurable_id.add_const z)).aestronglyMeasurable)]
    exact lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (sq_le_euclideanSq_vec (g (x + z)) c)
  have hbb : (ENNReal.ofReal (C₀ * M) * V₁ ^ ((1 : ℝ) / 2)) ^ 2 ≤
      ENNReal.ofReal (C₀ * cK) ^ 2 * V₁ *
        ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w := by
    have e : ENNReal.ofReal (C₀ * M) = ENNReal.ofReal (C₀ * cK) * heatNormAverage g 4 z := by
      rw [show C₀ * M = (C₀ * cK) * (heatNormAverage g 4 z).toReal by rw [hMdef]; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hNfin]
    rw [mul_pow, ennreal_rpow_half_sq, e, mul_pow]
    calc ENNReal.ofReal (C₀ * cK) ^ 2 * heatNormAverage g 4 z ^ 2 * V₁
        = ENNReal.ofReal (C₀ * cK) ^ 2 * V₁ * heatNormAverage g 4 z ^ 2 := by ring
      _ ≤ _ := mul_le_mul_right (heatNormAverage_sq_le hgm (by norm_num) z) _
  have hc : ∀ a b c : Fin d, eLpNorm (fun x => ∫⁻ t in Ioi 1,
      ‖heatHessianConv t a b (fun y => g (y + z) c) x‖ₑ) 2
        (volume.restrict (ball (0 : Vec d) 1)) ^ 2 ≤
      ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2 := by
    intro a b c
    have e : ∀ x, ∫⁻ t in Ioi 1, ‖heatHessianConv t a b (fun y => g (y + z) c) x‖ₑ ≤
        Lm (x + z) := fun x => by
      have h : ∀ t, heatHessianConv t a b (fun y => g (y + z) c) x =
          heatHessianConv t a b (fun w => g w c) (x + z) := fun t =>
        heatHessianConv_comp_add_vec t a b (fun w => g w c) z x
      simp only [h]
      exact hLle a b c (x + z)
    calc _ ≤ eLpNorm (fun x => Lm (x + z)) 2 (volume.restrict (ball (0 : Vec d) 1)) ^ 2 :=
          pow_le_pow_left' (eLpNorm_mono_enorm
            (measurable_lintegral_enorm_heatHessianConv_Ioi (f := fun y => g (y + z) c)
              ((hg.measurable c).comp (measurable_id.add_const z)) a b).aestronglyMeasurable
            fun x => by simpa only [enorm_eq_self] using e x) 2
      _ = _ := sq_eLpNorm_two_ennreal (f := fun x => Lm (x + z))
          ((hLm.comp (measurable_id.add_const z)).aemeasurable)
  calc ∫⁻ x in ball (0 : Vec d) 1, Fk (x + z)
      = eLpNorm (fun x => G i j (x + z) k) 2 (volume.restrict (ball (0 : Vec d) 1)) ^ 2 :=
        (sq_eLpNorm_two_real (f := fun x => G i j (x + z) k)
          ((hGk.comp (measurable_id.add_const z)).aestronglyMeasurable)).symm
    _ ≤ _ := pow_le_pow_left' hb 2
    _ ≤ _ := ennreal_sq_bound_six (ha j) (ha i) hbb (hc i k j) (hc j k i)

/-- **The three terms of Lemma 6.1, Steps 1-2, integrated against `Φ(2s)`**: the ball averages
of `|g|²` and the Gaussian average are bounded by the Gaussian energy `E`, and the part `t > 1`
by the bound `Q` on `∫ Φ(4s) L²`. -/
theorem lintegral_heat_lintegral_ball_three_terms_le {s E : ℝ} (hs1 : 1 ≤ s)
    {Fg Lm F : Vec d → ℝ≥0∞} (hFg : Measurable Fg) (hLm : Measurable Lm) {K Q : ℝ≥0∞}
    (hE : ∀ r, s ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) * Fg y ≤ ENNReal.ofReal E)
    (hQ : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (4 * s) y) * Lm y ^ 2 ≤ Q)
    (hz : ∀ z, ∫⁻ x in ball (0 : Vec d) 1, F (x + z) ≤
      64 * (8 * (∫⁻ x in ball (0 : Vec d) 2, Fg (x + z)) +
        2 * (K * ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w) +
        2 * ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2)) :
    ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
        ∫⁻ x in ball (0 : Vec d) 1, F (x + z) ≤
      (64 * 8) * (volume (ball (0 : Vec d) 2) *
          (ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 1) * ENNReal.ofReal E)) +
        ((64 * 2 * K) * ENNReal.ofReal E +
          (64 * 2) * (volume (ball (0 : Vec d) 1) *
            (ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 1) * Q))) := by
  have hup2 := lintegral_heat_lintegral_ball_add_le hs1 (le_refl (2 : ℝ)) hFg
  have hup1 := lintegral_heat_lintegral_ball_add_le hs1 (by norm_num : (1 : ℝ) ≤ 2)
    (hLm.pow_const 2)
  have hmid : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
      ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w ≤ ENNReal.ofReal E := by
    rw [lintegral_heat_mul_lintegral_heat (by positivity) (by norm_num) hFg]
    exact hE _ (by linarith)
  have hmA : Measurable (fun z : Vec d => ∫⁻ x in ball (0 : Vec d) 2, Fg (x + z)) :=
    (hFg.comp (measurable_fst.add measurable_snd)).lintegral_prod_left'
  have hmB : Measurable (fun z : Vec d =>
      ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w) :=
    (((measurable_ofReal_euclideanHeatKernel (2 * 4)).comp
      (measurable_snd.sub measurable_fst)).mul (hFg.comp measurable_snd)).lintegral_prod_right'
  have hmC : Measurable (fun z : Vec d => ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2) :=
    ((hLm.comp (measurable_fst.add measurable_snd)).pow_const 2).lintegral_prod_left'
  have hΦ2 := measurable_ofReal_euclideanHeatKernel (d := d) (2 * s)
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
        (64 * (8 * (∫⁻ x in ball (0 : Vec d) 2, Fg (x + z)) +
          2 * (K *
            ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w) +
          2 * ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2)) :=
        lintegral_mono fun z => mul_le_mul_right (hz z) _
    _ = ∫⁻ z, (64 * 8) * (ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
          ∫⁻ x in ball (0 : Vec d) 2, Fg (x + z)) +
        ((64 * 2 * K) *
          (ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
            ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w) +
        (64 * 2) * (ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
          ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2)) :=
        lintegral_congr fun z => by ring
    _ = (64 * 8) * (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
          ∫⁻ x in ball (0 : Vec d) 2, Fg (x + z)) +
        ((64 * 2 * K) *
          (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
            ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w) +
        (64 * 2) * ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
          ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2) := by
        have mA : Measurable (fun z => ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
            ∫⁻ x in ball (0 : Vec d) 2, Fg (x + z)) := hΦ2.mul hmA
        have mB : Measurable (fun z => ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
            ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w) := hΦ2.mul hmB
        have mC : Measurable (fun z => ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
            ∫⁻ x in ball (0 : Vec d) 1, Lm (x + z) ^ 2) := hΦ2.mul hmC
        have mA' : Measurable (fun z => (64 * 8) * (ENNReal.ofReal
            (euclideanHeatKernel (2 * s) z) * ∫⁻ x in ball (0 : Vec d) 2, Fg (x + z))) :=
          measurable_const.mul mA
        have mB' : Measurable (fun z => (64 * 2 * K) *
            (ENNReal.ofReal (euclideanHeatKernel (2 * s) z) *
              ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (2 * 4) (w - z)) * Fg w)) :=
          measurable_const.mul mB
        rw [lintegral_add_left mA', lintegral_add_left mB', lintegral_const_mul _ mA,
          lintegral_const_mul _ mB, lintegral_const_mul _ mC]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_right (hup2.trans (mul_le_mul_right
          (mul_le_mul_right (hE _ (by linarith)) _) _)) _)
          (add_le_add (mul_le_mul_right hmid _) (mul_le_mul_right
            (hup1.trans (mul_le_mul_right (mul_le_mul_right hQ _) _)) _))

/-- **Lemma 6.1, Steps 1-2, at every centre, in Gaussian energy.** For a flux `g` satisfying the
heat-formula hypotheses, with heat-selected gradient `G`, whose Gaussian energy is bounded by `E`
at the scales `r ≥ R₀²` and whose heat Hessians decay like `C_f t^{−1−μ/2}` at `|y|² ≤ t`,
`t ≥ R₀²`, the Gaussian energy of `G` at every scale `s ≥ R₀²` is at most
`κ (E + (C_f/μ)²)(1 + log s)²`. The constant `κ` depends only on `d`. -/
theorem exists_lintegral_heat_mul_sq_heatSelectedGradient_le (d : ℕ) :
    ∃ κ : ℝ≥0∞, κ ≠ ⊤ ∧ ∀ {g : Vec d → Vec d} {G : Fin d → Fin d → Vec d → Vec d},
      HeatFormulaHypotheses g → IsHeatSelectedFluxGradient g G → (∀ i j, Measurable (G i j)) →
      ∀ {R₀ E Cf μ : ℝ}, 1 ≤ R₀ → 0 ≤ E → 0 ≤ Cf → 0 < μ →
      (∀ r, R₀ ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
        ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal E) →
      (∀ (i k j : Fin d) (t : ℝ) (y : Vec d), R₀ ^ 2 ≤ t → euclideanSq y ≤ t →
        |heatHessianConv t i k (fun w => g w j) y| ≤ Cf * t ^ (-(1 + μ / 2))) →
      ∀ (i j : Fin d) (s : ℝ), R₀ ^ 2 ≤ s →
        ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * ENNReal.ofReal (euclideanSq (G i j y)) ≤
          κ * ((ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
            (1 + ENNReal.ofReal (Real.log s)) ^ 2) := by
  obtain ⟨C₀, -, hz0⟩ := exists_lintegral_ball_sq_heatSelectedGradient_add_le d
  set cK : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 1 with hcK
  set V₁ := volume (ball (0 : Vec d) 1) with hV₁
  set V₂ := volume (ball (0 : Vec d) 2) with hV₂
  have hV₁0 : V₁ ≠ 0 := (isOpen_ball (0 : Vec d) 1).measure_ne_zero volume
    ⟨0, show euclideanNorm ((0 : Vec d) - 0) < 1 by
      rw [sub_zero]
      unfold euclideanNorm euclideanSq dot
      simp⟩
  have hV₁t : V₁ ≠ ⊤ := (volume_ball_lt_top 0 1).ne
  have hV₂t : V₂ ≠ ⊤ := (volume_ball_lt_top 0 2).ne
  set W : ℝ≥0∞ := ENNReal.ofReal cK * (64 * (8 * (V₂ * ENNReal.ofReal cK) +
    2 * (ENNReal.ofReal (C₀ * cK) ^ 2 * V₁) +
      2 * (V₁ * (ENNReal.ofReal cK * (9 * largeTimeConst d))))) with hW
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hV₂t ENNReal.ofReal_ne_top),
        ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hV₁t)⟩,
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hV₁t (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) (largeTimeConst_ne_top d))))⟩))
  refine ⟨(d : ℝ≥0∞) * (V₁⁻¹ * W), ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hV₁0) hWt), ?_⟩
  intro g G hg hGs hGm R₀ E Cf μ hR₀ hE0 hCf hμ hE hF i j s hs
  have hs1 : 1 ≤ s := by nlinarith
  have hgm : Measurable g := measurable_pi_iff.mpr hg.measurable
  set Fg : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (euclideanSq (g w)) with hFgdef
  have hFg : Measurable Fg := ENNReal.measurable_ofReal.comp (measurable_euclideanSq_vec.comp hgm)
  set Z := (ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
    (1 + ENNReal.ofReal (Real.log s)) ^ 2 with hZ
  set Lm := largeTimeMajorant g Cf μ (4 * s) with hLmdef
  have hLm : Measurable Lm := measurable_largeTimeMajorant hgm Cf μ (4 * s)
  have hLle : ∀ (a b c : Fin d) (y : Vec d),
      ∫⁻ t in Ioi 1, ‖heatHessianConv t a b (fun w => g w c) y‖ₑ ≤ Lm y := fun a b c y =>
    lintegral_enorm_heatHessianConv_le_largeTimeMajorant
      (fun w => abs_apply_le_euclideanNorm (g w) c) hμ hCf (by linarith) a b y
      (fun t ht hty => hF a b c t y (by linarith) hty)
  -- the scales
  have hEZ : ENNReal.ofReal E ≤ Z :=
    calc ENNReal.ofReal E = ENNReal.ofReal E * 1 := (mul_one _).symm
      _ ≤ Z := mul_le_mul' le_self_add (one_le_pow_of_one_le' le_self_add 2)
  have hlog : (1 + ENNReal.ofReal (Real.log (4 * s))) ^ 2 ≤
      9 * (1 + ENNReal.ofReal (Real.log s)) ^ 2 := by
    have h4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h1 : ENNReal.ofReal (Real.log (4 * s)) ≤ 2 + ENNReal.ofReal (Real.log s) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
      calc ENNReal.ofReal (Real.log 4) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal h4
        _ = 2 := ENNReal.ofReal_ofNat 2
    have h2 : 1 + ENNReal.ofReal (Real.log (4 * s)) ≤ 3 * (1 + ENNReal.ofReal (Real.log s)) := by
      calc 1 + ENNReal.ofReal (Real.log (4 * s)) ≤ 1 + (2 + ENNReal.ofReal (Real.log s)) :=
            add_le_add le_rfl h1
        _ = 3 + ENNReal.ofReal (Real.log s) := by ring
        _ ≤ 3 + 3 * ENNReal.ofReal (Real.log s) :=
            add_le_add le_rfl (le_mul_of_one_le_left' (by norm_num))
        _ = 3 * (1 + ENNReal.ofReal (Real.log s)) := by ring
    calc (1 + ENNReal.ofReal (Real.log (4 * s))) ^ 2
        ≤ (3 * (1 + ENNReal.ofReal (Real.log s))) ^ 2 := pow_le_pow_left' h2 2
      _ = 9 * (1 + ENNReal.ofReal (Real.log s)) ^ 2 := by ring
  have hQ := lintegral_heat_mul_largeTimeMajorant_sq_le (Cf := Cf) (μ := μ) hgm
    (by linarith : 1 ≤ 4 * s)
    (fun r hr => hE r (by linarith))
  have hcomp : ∀ k : Fin d, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) *
      ENNReal.ofReal (G i j y k ^ 2) ≤ V₁⁻¹ * W * Z := by
    intro k
    set Fk : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (G i j y k ^ 2) with hFkdef
    have hGk : Measurable (fun y => G i j y k) := (measurable_pi_apply k).comp (hGm i j)
    have hFk : Measurable Fk := ENNReal.measurable_ofReal.comp (hGk.pow_const 2)
    -- Lemma 6.1, Steps 1-2 at the centre `z`
    have hz := hz0 hg hGs hGm hLm hLle i j k
    -- integrate against `Φ(2s)`
    have hdown := le_lintegral_heat_lintegral_ball_add hs1 hFk
    have hint := lintegral_heat_lintegral_ball_three_terms_le (F := Fk) hs1 hFg hLm
      (fun r hr => hE r (by linarith)) hQ hz
    have hfin : V₁ * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * Fk y ≤
        V₁ * (V₁⁻¹ * W * Z) := by
      have e : V₁ * (V₁⁻¹ * W * Z) = W * Z := by
        rw [mul_assoc V₁⁻¹ W Z, ← mul_assoc V₁ V₁⁻¹ (W * Z), ENNReal.mul_inv_cancel hV₁0 hV₁t,
          one_mul]
      refine le_trans ?_ e.ge
      refine hdown.trans ((mul_le_mul_right hint _).trans ?_)
      have hL : largeTimeConst d * ((ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
          (1 + ENNReal.ofReal (Real.log (4 * s))) ^ 2) ≤ 9 * largeTimeConst d * Z := by
        rw [hZ]
        calc largeTimeConst d * ((ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
              (1 + ENNReal.ofReal (Real.log (4 * s))) ^ 2)
            ≤ largeTimeConst d * ((ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
              (9 * (1 + ENNReal.ofReal (Real.log s)) ^ 2)) :=
              mul_le_mul_right (mul_le_mul_right hlog _) _
          _ = _ := by ring
      calc ENNReal.ofReal cK * ((64 * 8) * (V₂ * (ENNReal.ofReal cK * ENNReal.ofReal E)) +
            ((64 * 2 * (ENNReal.ofReal (C₀ * cK) ^ 2 * V₁)) * ENNReal.ofReal E +
              (64 * 2) * (V₁ * (ENNReal.ofReal cK * (largeTimeConst d *
                ((ENNReal.ofReal E + ENNReal.ofReal (Cf / μ) ^ 2) *
                  (1 + ENNReal.ofReal (Real.log (4 * s))) ^ 2))))))
          ≤ ENNReal.ofReal cK * ((64 * 8) * (V₂ * (ENNReal.ofReal cK * Z)) +
            ((64 * 2 * (ENNReal.ofReal (C₀ * cK) ^ 2 * V₁)) * Z +
              (64 * 2) * (V₁ * (ENNReal.ofReal cK * (9 * largeTimeConst d * Z))))) := by
            gcongr
        _ = W * Z := by
            rw [hW]
            ring
    calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * Fk y
        = V₁⁻¹ * (V₁ * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * Fk y) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hV₁0 hV₁t, one_mul]
      _ ≤ V₁⁻¹ * (V₁ * (V₁⁻¹ * W * Z)) := mul_le_mul_right hfin _
      _ = V₁⁻¹ * W * Z := by rw [← mul_assoc V₁⁻¹, ENNReal.inv_mul_cancel hV₁0 hV₁t, one_mul]
  have hsplit : ∀ y, ENNReal.ofReal (euclideanSq (G i j y)) =
      ∑ k, ENNReal.ofReal (G i j y k ^ 2) := by
    intro y
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
    congr 1
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * ENNReal.ofReal (euclideanSq (G i j y))
      = ∫⁻ y, ∑ k, ENNReal.ofReal (euclideanHeatKernel s y) * ENNReal.ofReal (G i j y k ^ 2) :=
        lintegral_congr fun y => by rw [hsplit, Finset.mul_sum]
    _ = ∑ k, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s y) * ENNReal.ofReal (G i j y k ^ 2) :=
        lintegral_finsetSum _ fun k _ => (measurable_ofReal_euclideanHeatKernel s).mul
          (ENNReal.measurable_ofReal.comp
            (((measurable_pi_apply k).comp (hGm i j)).pow_const 2))
    _ ≤ ∑ _k : Fin d, V₁⁻¹ * W * Z := Finset.sum_le_sum fun k _ => hcomp k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ## The weight `W_R` dominated by Gaussians, and `Y₂` -/

/-- The constant `2 (4π)^{d/2} e^{1/4}` of the shell domination. -/
def oscShellConst (d : ℕ) : ℝ := 2 * (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 4)

theorem oscShellConst_pos (d : ℕ) : 0 < oscShellConst d := by
  unfold oscShellConst
  positivity

/-- **Shell domination (N2)**: on the shell `n R ≤ |x| < (n + 1)R`, `n = ⌊|x|/R⌋`,
`W_R(x) ≤ c (n + 1)^{d+2} e^{−n} Φ(((n + 1)R)², x)`. -/
theorem oscWeight_le_shell {R : ℝ} (hR : 0 < R) (x : Vec d) :
    oscWeight d R x ≤ oscShellConst d *
      ((((⌊euclideanNorm x / R⌋₊ : ℕ) : ℝ) + 1) ^ (d + 2) *
        Real.exp (-((⌊euclideanNorm x / R⌋₊ : ℕ) : ℝ))) *
      euclideanHeatKernel (((((⌊euclideanNorm x / R⌋₊ : ℕ) : ℝ) + 1) * R) ^ 2) x := by
  set u := euclideanNorm x / R with hu
  set k : ℝ := ((⌊u⌋₊ : ℕ) : ℝ) with hk
  have hnx := euclideanNorm_nonneg x
  have hu0 : 0 ≤ u := div_nonneg hnx hR.le
  have hku : k ≤ u := Nat.floor_le hu0
  have hk1 : u < k + 1 := Nat.lt_floor_add_one u
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set κ := k + 1 with hκ
  have hκ1 : 1 ≤ κ := by linarith
  set ρ := κ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hxρ : euclideanNorm x < ρ := by
    rw [hu, div_lt_iff₀ hR] at hk1
    linarith
  set A := (4 * Real.pi) ^ ((d : ℝ) / 2) with hA
  have hA0 : 0 < A := by positivity
  have h1 : (4 * Real.pi * ρ ^ 2) ^ (-(d : ℝ) / 2) = A⁻¹ * ρ ^ (-(d : ℝ)) := by
    have hρ2 : (ρ ^ 2) ^ ((d : ℝ) / 2) = ρ ^ (d : ℝ) := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le]
      congr 1
      push_cast
      ring
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
      hρ2, mul_inv, Real.rpow_neg hρ0.le]
  have hΦ : A⁻¹ * ρ ^ (-(d : ℝ)) * (Real.exp (1 / 4))⁻¹ ≤
      euclideanHeatKernel (ρ ^ 2) x := by
    unfold euclideanHeatKernel
    rw [h1, ← Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity), ← euclideanNorm_sq_eq]
    nlinarith
  have hRd : R ^ (-(d : ℝ)) = κ ^ d * ρ ^ (-(d : ℝ)) := by
    rw [hρ, Real.mul_rpow (by positivity) hR.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ κ),
      Real.rpow_natCast]
    field_simp
  have he : Real.exp (-euclideanNorm x / R) ≤ Real.exp (-k) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff]
    exact hku
  have hw : 1 + euclideanNorm x ^ 2 / R ^ 2 ≤ 2 * κ ^ 2 := by
    have : euclideanNorm x ^ 2 / R ^ 2 = u ^ 2 := by rw [hu, div_pow]
    rw [this]
    nlinarith
  have hρd : 0 ≤ ρ ^ (-(d : ℝ)) := by positivity
  calc oscWeight d R x = R ^ (-(d : ℝ)) * Real.exp (-euclideanNorm x / R) *
        (1 + euclideanNorm x ^ 2 / R ^ 2) := rfl
    _ ≤ κ ^ d * ρ ^ (-(d : ℝ)) * Real.exp (-k) * (2 * κ ^ 2) := by
        rw [hRd]
        gcongr
    _ = oscShellConst d * (κ ^ (d + 2) * Real.exp (-k)) *
          (A⁻¹ * ρ ^ (-(d : ℝ)) * (Real.exp (1 / 4))⁻¹) := by
        unfold oscShellConst
        rw [← hA]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΦ (by
        have := oscShellConst_pos d
        positivity)

/-- The shell domination in `[0, ∞]`, as a sum over all shells. -/
theorem ofReal_oscWeight_le_tsum {R : ℝ} (hR : 0 < R) (x : Vec d) :
    ENNReal.ofReal (oscWeight d R x) ≤ ∑' n : ℕ,
      ENNReal.ofReal (oscShellConst d * (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(n : ℝ)))) *
        ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2) x) := by
  refine (ENNReal.ofReal_le_ofReal (oscWeight_le_shell hR x)).trans ?_
  rw [ENNReal.ofReal_mul (by have := oscShellConst_pos d; positivity)]
  exact ENNReal.le_tsum (f := fun n : ℕ =>
    ENNReal.ofReal (oscShellConst d * (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(n : ℝ)))) *
      ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2) x))
    ⌊euclideanNorm x / R⌋₊

theorem summable_succ_pow_mul_exp_neg (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-(n : ℝ))) := by
  refine (summable_pow_mul_exp_neg_div one_pos k 1).congr fun n => ?_
  simp

/-- The constant of `lintegral_oscWeight_heat_le`. -/
def smallScaleWeightConst (d : ℕ) : ℝ :=
  4 * oscShellConst d * ∑' n : ℕ, ((n : ℝ) + 1) ^ (d + 4) * Real.exp (-(n : ℝ))

theorem smallScaleWeightConst_nonneg (d : ℕ) : 0 ≤ smallScaleWeightConst d := by
  unfold smallScaleWeightConst
  have := oscShellConst_pos d
  have : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (d + 4) * Real.exp (-(n : ℝ)) :=
    tsum_nonneg fun n => by positivity
  positivity

/-- **The weighted small-scale bound (C3: one lemma for every weight `W_R ∗ Φ_t`, `t ≤ R²`)**:
if `∫ Φ(r, ·) F ≤ B (1 + log r)²` for every `r ≥ R²`, then
`∫ W_R(x) ∫ Φ(t, y − x) F(y) dy dx ≤ C B (1 + log R)²` for `0 < t ≤ R²`. -/
theorem lintegral_oscWeight_heat_le {R t B : ℝ} (hR : 1 ≤ R) (ht : 0 < t) (htR : t ≤ R ^ 2)
    (hB : 0 ≤ B) {F : Vec d → ℝ≥0∞} (hF : Measurable F)
    (hE : ∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) * F y ≤
      ENNReal.ofReal (B * (1 + Real.log r) ^ 2)) :
    ∫⁻ x, ENNReal.ofReal (oscWeight d R x) *
        ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) * F y ≤
      ENNReal.ofReal (smallScaleWeightConst d * B * (1 + Real.log R) ^ 2) := by
  have hR0 : 0 < R := by linarith
  have hL : 0 ≤ Real.log R := Real.log_nonneg hR
  set a : ℕ → ℝ := fun n => oscShellConst d * (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(n : ℝ)))
    with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have := oscShellConst_pos d
    positivity
  set I : Vec d → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (y - x)) * F y
    with hI
  have hIm : Measurable I :=
    (((measurable_ofReal_euclideanHeatKernel t).comp (measurable_snd.sub measurable_fst)).mul
      (hF.comp measurable_snd)).lintegral_prod_right'
  set b : ℕ → ℝ := fun n => 4 * B * (1 + Real.log R) ^ 2 * oscShellConst d *
    (((n : ℝ) + 1) ^ (d + 4) * Real.exp (-(n : ℝ))) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    have := oscShellConst_pos d
    positivity
  have hbs : Summable b := ((summable_succ_pow_mul_exp_neg (d + 4)).mul_left
    (4 * B * (1 + Real.log R) ^ 2 * oscShellConst d)).congr fun n => by rw [hb]
  -- the logarithm at the scale `(n + 1)R`
  have hlog : ∀ n : ℕ, a n * (B * (1 + Real.log ((((n : ℝ) + 1) * R) ^ 2 + t)) ^ 2) ≤ b n := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set ρ := ((n : ℝ) + 1) * R with hρ
    have hρR : R ≤ ρ := by rw [hρ]; nlinarith
    have hρ0 : 0 < ρ := by linarith
    have harg : ρ ^ 2 + t ≤ 2 * ρ ^ 2 := by nlinarith
    have harg1 : 1 ≤ ρ ^ 2 + t := by nlinarith
    have hlog1 : Real.log (ρ ^ 2 + t) ≤ 1 + 2 * (n : ℝ) + 2 * Real.log R := by
      have h2 := Real.log_two_lt_d9
      have hn1 : Real.log ((n : ℝ) + 1) ≤ n := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        linarith
      calc Real.log (ρ ^ 2 + t) ≤ Real.log (2 * ρ ^ 2) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log 2 + 2 * (Real.log ((n : ℝ) + 1) + Real.log R) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hρ,
              Real.log_mul (by positivity) hR0.ne']
            push_cast
            ring
        _ ≤ _ := by nlinarith
    have hl0 : 0 ≤ 1 + Real.log (ρ ^ 2 + t) := by
      have := Real.log_nonneg harg1
      linarith
    have hsq : (1 + Real.log (ρ ^ 2 + t)) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 * (1 + Real.log R) ^ 2 := by
      have h3 : 1 + Real.log (ρ ^ 2 + t) ≤ 2 * ((n : ℝ) + 1) * (1 + Real.log R) := by
        nlinarith
      calc (1 + Real.log (ρ ^ 2 + t)) ^ 2 ≤ (2 * ((n : ℝ) + 1) * (1 + Real.log R)) ^ 2 :=
            pow_le_pow_left₀ hl0 h3 2
        _ = _ := by ring
    calc a n * (B * (1 + Real.log (ρ ^ 2 + t)) ^ 2)
        ≤ a n * (B * (4 * ((n : ℝ) + 1) ^ 2 * (1 + Real.log R) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hB) (ha0 n)
      _ = b n := by
          rw [ha, hb]
          ring
  calc ∫⁻ x, ENNReal.ofReal (oscWeight d R x) * I x
      ≤ ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (a n) *
          (ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2) x) * I x) :=
        lintegral_mono fun x => by
          simp_rw [← mul_assoc]
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul_left (ofReal_oscWeight_le_tsum hR0 x) _
    _ = ∑' n : ℕ, ENNReal.ofReal (a n) * ∫⁻ x,
          ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2) x) * I x := by
        have hmn : ∀ n : ℕ, Measurable (fun x =>
            ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2) x) * I x) :=
          fun n => (measurable_ofReal_euclideanHeatKernel _).mul hIm
        have hmn' : ∀ n : ℕ, Measurable (fun x => ENNReal.ofReal (a n) *
            (ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2) x) * I x)) :=
          fun n => measurable_const.mul (hmn n)
        rw [lintegral_tsum fun n => (hmn' n).aemeasurable]
        exact tsum_congr fun n => lintegral_const_mul _ (hmn n)
    _ = ∑' n : ℕ, ENNReal.ofReal (a n) * ∫⁻ y,
          ENNReal.ofReal (euclideanHeatKernel ((((n : ℝ) + 1) * R) ^ 2 + t) y) * F y :=
        tsum_congr fun n => by
          rw [hI, lintegral_heat_mul_lintegral_heat (by positivity) ht hF]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (a n) *
          ENNReal.ofReal (B * (1 + Real.log ((((n : ℝ) + 1) * R) ^ 2 + t)) ^ 2) :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul_right (hE _ (by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h1 : R ≤ ((n : ℝ) + 1) * R := by nlinarith
          have h2 : R ^ 2 ≤ (((n : ℝ) + 1) * R) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
          linarith)) _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (b n) :=
        ENNReal.tsum_le_tsum fun n => by
          rw [← ENNReal.ofReal_mul (ha0 n)]
          exact ENNReal.ofReal_le_ofReal (hlog n)
    _ = ENNReal.ofReal (∑' n, b n) := (ENNReal.ofReal_tsum_of_nonneg hb0 hbs).symm
    _ = _ := by
        congr 1
        rw [hb, tsum_mul_left]
        unfold smallScaleWeightConst
        ring

/-- **`Y₂` from the Gaussian energy**: if `∫ Φ(r, ·)|G|² ≤ B (1 + log r)²` for every `r ≥ R²`,
then `Y₂ = ∫ W_R(x) ∫ Φ_{x,1}|G|²` is finite and `Y₂ ≤ C B (1 + log R)²`. -/
theorem integrable_smallIntegrand_and_le {G : Vec d → Vec d} (hG : Measurable G) {R B : ℝ}
    (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hE : ∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (G y)) ≤ ENNReal.ofReal (B * (1 + Real.log r) ^ 2)) :
    Integrable (smallIntegrand R G) ∧
      ∫ x, smallIntegrand R G x ≤ smallScaleWeightConst d * B * (1 + Real.log R) ^ 2 := by
  have hR0 : 0 < R := by linarith
  set F : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanSq (G y)) with hFdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_euclideanSq_vec.comp hG)
  set J : Vec d → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel 1 (y - x)) * F y
    with hJ
  have hJm : Measurable J :=
    (((measurable_ofReal_euclideanHeatKernel 1).comp (measurable_snd.sub measurable_fst)).mul
      (hF.comp measurable_snd)).lintegral_prod_right'
  have hWm : Measurable (fun x => ENNReal.ofReal (oscWeight d R x) * J x) :=
    (ENNReal.measurable_ofReal.comp (continuous_oscWeight R).measurable).mul hJm
  have hpt : ∀ x, smallIntegrand R G x = (ENNReal.ofReal (oscWeight d R x) * J x).toReal := by
    intro x
    have hk : ∀ y : Vec d, heatKernel x 1 y = euclideanHeatKernel 1 (y - x) := fun y => by
      show euclideanHeatKernel ((1 : ℝ) ^ 2) (y - x) = _
      rw [one_pow]
    unfold smallIntegrand
    simp only [hk]
    have hm : AEStronglyMeasurable
        (fun y => euclideanHeatKernel 1 (y - x) * euclideanSq (G y)) volume :=
      (((continuous_euclideanHeatKernel 1).measurable.comp (measurable_id.sub_const x)).mul
        (measurable_euclideanSq_vec.comp hG)).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y =>
        mul_nonneg (euclideanHeatKernel_nonneg zero_le_one _) (euclideanSq_nonneg _)) hm,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (oscWeight_pos hR0 x).le]
    congr 2
    exact lintegral_congr fun y => ENNReal.ofReal_mul (euclideanHeatKernel_nonneg zero_le_one _)
  have hfin := lintegral_oscWeight_heat_le (d := d) hR one_pos (by nlinarith) hB hF hE
  have hne : ∫⁻ x, ENNReal.ofReal (oscWeight d R x) * J x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin
  refine ⟨(integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hne).congr
    (ae_of_all _ fun x => (hpt x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_toReal hWm.aemeasurable (ae_lt_top hWm hne)]
  exact ENNReal.toReal_le_of_le_ofReal (by
    have := smallScaleWeightConst_nonneg d
    have := sq_nonneg (1 + Real.log R)
    positivity) hfin

/-! ## The small scales of (6.13) above a random scale -/

/-- The Gaussian energy at the origin of the centred flux `a(e + ∇φ_e) − c` from (3.103): for
`√r ≥ X(0)`, `∫ Φ(r, ·)|g|² ≤ 2Λ²(Λ + 2C₀) + 2d C_ab²`. -/
theorem lintegral_heat_mul_euclideanSq_centredFlux_le {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (hΛ : 1 < Λ) (hA : HomogenizedMatrixBounds H.homogenized Λ)
    {a : CoefficientField d Λ} {e cv : Vec d} (he : euclideanNorm e = 1) {Cab C₀ μ₀ r : ℝ}
    (hCab : 0 ≤ Cab) (hcv : ∀ k, |cv k| ≤ Cab) (hC₀ : 0 < C₀) (hr : 1 ≤ r)
    (hG : GaussianAverageBounds a H.homogenized (correctedField H a) 0 (Real.sqrt r)
      (C₀ * Real.sqrt r ^ (-μ₀))) (hμ₀ : 0 < μ₀) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) * ENNReal.ofReal (euclideanSq
        ((coefficientRepresentative a y).mulVec (e + (H.linearize.corrector e).grad a y) - cv)) ≤
      ENNReal.ofReal (2 * Λ ^ 2 * (Λ + 2 * C₀) + 2 * d * Cab ^ 2) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr0 : 0 < r := by linarith
  have hsr : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr
  set ε := C₀ * Real.sqrt r ^ (-μ₀) with hε
  have hε1 : ε ≤ C₀ := by
    rw [hε]
    exact mul_le_of_le_one_right hC₀.le (Real.rpow_le_one_of_one_le_of_nonpos hsr (by linarith))
  obtain ⟨-, -, hi3, -, -, h6⟩ := hG e
  set G := correctedField H a e with hGdef
  have hkern : ∀ y : Vec d, heatKernel 0 (Real.sqrt r) y = euclideanHeatKernel r y := fun y => by
    show euclideanHeatKernel (Real.sqrt r ^ 2) (y - 0) = _
    rw [Real.sq_sqrt hr0.le, sub_zero]
  simp only [hkern] at hi3 h6
  have hQ : ∫ y, euclideanHeatKernel r y * dot (G y) ((a y).mulVec (G y)) ≤ Λ + 2 * C₀ := by
    have h1 := (abs_le.mp h6).2
    have h2 := (hA e).2
    have he2 : euclideanSq e = 1 := by
      rw [← euclideanNorm_sq_eq, he, one_pow]
    have hn2 : euclideanNorm e ^ 2 = 1 := by rw [he, one_pow]
    rw [he2] at h2
    rw [hn2] at h1
    nlinarith
  have hcv2 : euclideanSq cv ≤ d * Cab ^ 2 := by
    unfold euclideanSq dot
    calc ∑ k, cv k * cv k ≤ ∑ _k : Fin d, Cab ^ 2 := Finset.sum_le_sum fun k _ => by
          have := hcv k
          nlinarith [abs_nonneg (cv k), sq_abs (cv k)]
      _ = d * Cab ^ 2 := by simp
  have hpt : ∀ᵐ y, ENNReal.ofReal (euclideanHeatKernel r y) * ENNReal.ofReal (euclideanSq
      ((coefficientRepresentative a y).mulVec (e + (H.linearize.corrector e).grad a y) - cv)) ≤
      ENNReal.ofReal (2 * Λ ^ 2 * (euclideanHeatKernel r y * dot (G y) ((a y).mulVec (G y))) +
        2 * d * Cab ^ 2 * euclideanHeatKernel r y) := by
    filter_upwards [coefficientRepresentative_ae_eq a] with y hy
    rw [hy, H.add_linearize_grad, ← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg hr0.le y)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hΦ := euclideanHeatKernel_nonneg hr0.le y (d := d)
    have h1 := euclideanSq_sub_le ((a y).mulVec (G y)) cv
    have h2 : euclideanSq ((a y).mulVec (G y)) ≤ Λ ^ 2 * euclideanSq (G y) :=
      euclideanSq_mulVec_le_of_dot_le (a.symmetric y) (fun v => (euclideanSq_nonneg v).trans
        (a.elliptic y v).1) (fun v => (a.elliptic y v).2) (G y)
    have h3 := (a.elliptic y (G y)).1
    have h4 : euclideanSq ((a y).mulVec (G y) - cv) ≤
        2 * Λ ^ 2 * dot (G y) ((a y).mulVec (G y)) + 2 * d * Cab ^ 2 := by
      nlinarith [sq_nonneg Λ]
    calc euclideanHeatKernel r y * euclideanSq ((a y).mulVec (G y) - cv)
        ≤ euclideanHeatKernel r y * (2 * Λ ^ 2 * dot (G y) ((a y).mulVec (G y)) +
          2 * d * Cab ^ 2) := mul_le_mul_of_nonneg_left h4 hΦ
      _ = _ := by ring
  have hint : Integrable (fun y => 2 * Λ ^ 2 * (euclideanHeatKernel r y *
      dot (G y) ((a y).mulVec (G y))) + 2 * d * Cab ^ 2 * euclideanHeatKernel r y) :=
    (hi3.const_mul _).add ((integrable_euclideanHeatKernel hr0).const_mul _)
  have hnn : 0 ≤ᵐ[volume] (fun y => 2 * Λ ^ 2 * (euclideanHeatKernel r y *
      dot (G y) ((a y).mulVec (G y))) + 2 * d * Cab ^ 2 * euclideanHeatKernel r y) :=
    ae_of_all _ fun y => by
      have hΦ := euclideanHeatKernel_nonneg hr0.le y (d := d)
      have h3 := (euclideanSq_nonneg (G y)).trans (a.elliptic y (G y)).1
      positivity
  refine (lintegral_mono_ae hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (hi3.const_mul _) ((integrable_euclideanHeatKernel hr0).const_mul _),
    integral_const_mul, integral_const_mul, integral_euclideanHeatKernel hr0, mul_one]
  have : 2 * Λ ^ 2 * ∫ y, euclideanHeatKernel r y * dot (G y) ((a y).mulVec (G y)) ≤
      2 * Λ ^ 2 * (Λ + 2 * C₀) := mul_le_mul_of_nonneg_left hQ (by positivity)
  linarith

/-- **(6.13), the small scales `Y₂`** (Lemma 6.1, Step 2, with Proposition 3.21 / (3.103) in place
of (3.87), AKM 15618-15620). Given the rate `GaussianCorrectorRate` of Proposition 3.21 at the
exponent `τ > s`, above a random scale `X = O_s(C_s)`, every flux corrector `S` of the linearized
homogenization data satisfies, for every `R ≥ X`, the Gaussian energy bound
`∫ Φ(r, ·)|∇S_{e,ij}|² ≤ C (1 + log r)²` at the scales `r ≥ R²`, and
`Y₂ = ∫ W_R(x) ∫ Φ_{x,1}|∇S_{e,ij}|² ≤ C (1 + log R)²` (with existence of the integral).

Filled gap (route (A), fill (3), approved lc-coord2 2026-12-12): (6.13) small scales: Lemma 6.1
Step 2 (deterministic) with Prop 3.21 / (3.103) in place of (3.87), per AKM 15618-15620. -/
theorem exists_fluxCorrector_smallScale_bound (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ)
    {C₀ μ₀ τ s : ℝ} (hC₀ : 0 < C₀) (hμ₀ : 0 < μ₀) (hs : 0 < s) (hsτ : s < τ) :
    ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ H : HomogenizationData P,
        GaussianCorrectorRate P H τ C₀ μ₀ →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ (∀ᵐ a ∂P, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ S : FluxCorrector (H.linearize.corrector e),
            ∀ᵐ a ∂P, ∀ (i j : Fin d) (R : ℝ), X a ≤ R →
              (∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
                ENNReal.ofReal (euclideanSq (S.grad a i j y)) ≤
                  ENNReal.ofReal (C * (1 + Real.log r) ^ 2)) ∧
              Integrable (smallIntegrand R (S.grad a i j)) ∧
              ∫ x, smallIntegrand R (S.grad a i j) x ≤ C * (1 + Real.log R) ^ 2 := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Cf, μ, Cs', hCf, hμ, -, hCs', hrate⟩ :=
    heatHessian_correctedFlux_rate_of_gaussianRate hd hΛ hC₀ hμ₀ hs hsτ
  obtain ⟨_κ', _A', Cab, _T', -, -, hCab, -, hpair⟩ :=
    exists_corrector_flux_pairing_radius d hd Λ hΛ
  obtain ⟨κ, hκ, hkey⟩ := exists_lintegral_heat_mul_sq_heatSelectedGradient_le d
  set E : ℝ := 2 * Λ ^ 2 * (Λ + 2 * C₀) + 2 * d * Cab ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set B : ℝ := κ.toReal * (E + (Cf / μ) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set cY := smallScaleWeightConst d with hcY
  have hcY0 : 0 ≤ cY := smallScaleWeightConst_nonneg d
  set θ₀ : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹ * C₀ with hθ₀
  refine ⟨(1 + cY) * (B + 1), (2 : ℝ) ^ s⁻¹ * max θ₀ Cs', by positivity, by
    have : 0 < θ₀ := by
      have : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      positivity
    positivity, ?_⟩
  intro P hP H hH
  have hprob : IsProbabilityMeasure P := hP.1
  have hĀ : HomogenizedMatrixBounds H.homogenized Λ := by
    rw [H.homogenized_eq_homogenizedMatrix hP (by linarith)]
    exact fun ξ => ⟨euclideanSq_le_dot_homogenizedMatrix hP (by linarith) ξ,
      (homogenizedMatrix_dot_bounds hP (by linarith) ξ).2⟩
  obtain ⟨X', hX'os, hX'⟩ := hrate P hP H hH
  obtain ⟨Xg, -, hXg⟩ := hH
  obtain ⟨hXg0os, hXg0⟩ := hXg 0
  refine ⟨fun a => max (Xg a 0) (X' a), osBound_max (hXg0os.mono_exponent hs hsτ.le) hX'os,
    hX'.mono fun a ha => ha.1.trans (le_max_right _ _), ?_⟩
  intro e he S
  obtain ⟨R₁, -, -, -, hpe⟩ := hpair P hP
  obtain ⟨cv, hcv, hpa⟩ := hpe e he (H.linearize.corrector e) S
  filter_upwards [hpa, hX', hXg0] with a ha hX'a hXga
  intro i j R hR
  set g : Vec d → Vec d := fun y =>
    (coefficientRepresentative a y).mulVec (e + (H.linearize.corrector e).grad a y) - cv with hg
  set R₀ := max (Xg a 0) (X' a) with hR₀
  have hR₀1 : 1 ≤ R₀ := hX'a.1.trans (le_max_right _ _)
  have hR1 : 1 ≤ R := hR₀1.trans hR
  have hGm : ∀ i j, Measurable (S.grad a i j) := fun i j =>
    (S.measurable_grad i j).comp (measurable_const.prodMk measurable_id)
  -- the Gaussian energy of the flux at the origin
  have hEg : ∀ r, R₀ ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal E := by
    intro r hr
    have hr1 : 1 ≤ r := by nlinarith
    have hsq : R₀ ≤ Real.sqrt r := Real.le_sqrt_of_sq_le hr
    exact lintegral_heat_mul_euclideanSq_centredFlux_le H hΛ hĀ he hCab hcv hC₀ hr1
      (hXga (Real.sqrt r) (Real.one_le_sqrt.mpr hr1) ((le_max_left _ _).trans hsq)) hμ₀
  -- the heat Hessian rate of Proposition 3.21
  have hFg : ∀ (b l k : Fin d) (t : ℝ) (y : Vec d), R₀ ^ 2 ≤ t → euclideanSq y ≤ t →
      |heatHessianConv t b l (fun w => g w k) y| ≤ Cf * t ^ (-(1 + μ / 2)) := by
    intro b l k t y ht hy
    have ht0 : 0 < t := by nlinarith
    have hsq : R₀ ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ht
    have hny : euclideanNorm y ≤ Real.sqrt t := Real.sqrt_le_sqrt hy
    rw [heatHessianConv_centredRepresentativeFlux_eq H e a cv ht0 b l k y
      ((ha.2.1.moments k).integrable_heatHessian_mul ht0 b l (ha.2.1.measurable k) y)]
    exact hX'a.2 e he.le b l k t y ((le_max_right _ _).trans hsq) hny
  have hgrad := hkey ha.2.1 ha.2.2 hGm hR₀1 hE0 hCf.le hμ hEg hFg
  -- the bound at every scale `r ≥ R²`
  have hEG : ∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (S.grad a i j y)) ≤
        ENNReal.ofReal (B * (1 + Real.log r) ^ 2) := by
    intro r hr
    have hr1 : 1 ≤ r := by nlinarith
    have hlog := Real.log_nonneg hr1
    refine (hgrad i j r (le_trans (by nlinarith) hr)).trans (le_of_eq ?_)
    rw [hB, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg
        (by positivity : (0 : ℝ) ≤ E + (Cf / μ) ^ 2)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hκ,
      ENNReal.ofReal_add hE0 (sq_nonneg _), ENNReal.ofReal_pow (div_nonneg hCf.le hμ.le) 2,
      ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ 1 + Real.log r) 2,
      ENNReal.ofReal_add zero_le_one hlog, ENNReal.ofReal_one]
    ring
  obtain ⟨hI, hY⟩ := integrable_smallIntegrand_and_le (hGm i j) hR1 hB0 hEG
  have hlogR := Real.log_nonneg hR1
  refine ⟨fun r hr => (hEG r hr).trans (ENNReal.ofReal_le_ofReal ?_), hI, hY.trans ?_⟩
  · have hr1 : 1 ≤ r := by nlinarith
    have := Real.log_nonneg hr1
    have h2 : B ≤ (1 + cY) * (B + 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · have h2 : cY * B ≤ (1 + cY) * (B + 1) := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

end QSH

end
