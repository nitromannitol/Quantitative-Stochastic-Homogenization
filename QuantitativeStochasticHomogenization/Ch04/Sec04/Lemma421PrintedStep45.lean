import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.MultiscalePoincareWeight
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore

/-!
# Lemma 4.21 by the printed route: Steps 4 and 5, (4.101) and (4.102)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21 (pp. 160-161), AKM 10378-10459.

Step 4 (AKM 10378-10400): "Applying statement (iii)₁ of Theorem 3.8 and using that `r ⩾ Y_γs`, we
deduce, for each `j`, the existence of `u_j ∈ A₁` satisfying, for every `ρ ∈ [r, S/2]`,
`‖w_j − u_j‖_{L̲²(B_{2ρ})} ⩽ C (ρ/S)² ‖w_j − v_j‖_{L̲²(B_S)}`. By the Caccioppoli inequality, this
yields `‖∇w_j − ∇u_j‖_{L̲²(B_ρ)} ⩽ C (ρ/S) (1/S) ‖w_j − v_j‖_{L̲²(B_S)}`. Applying (4.99) [...]
Taking the supremum over `ρ ∈ [r, S/2]`, we obtain (4.101)."

Step 5 (AKM 10401-10459): the layer-cake formula for `‖∇w_j − ∇u_j‖²_{L²(Ψ_r^δ)}`, split at
`rt = S/2`: below, (4.101); above, "we just give up the volume factor", `‖∇w_j‖_{L̲²(B_T)}` and
`‖∇u_j‖_{L̲²(B_T)}` bounded by `C`; then Lemma A.4 and `(r/S)² S^{−2α} = r^{−2γ}`.

Contents (all deterministic; Steps 2-3 enter through the hypothesis (4.99) on
`‖w_j − v_j‖_{L̲²(B_S)}`, the form in which Step 3 states it, `∫_{B_S} (w − v)² ≤ S^d Z²`):

* `estimate_4_101_det`: Step 4 for one coefficient field `a` on the event, with the conclusion of
  Theorem 3.8 (iii)₁ at the origin as the hypothesis `hiii`: there is `u ∈ A₁` and a weak gradient
  `g` of `w − u` on `B_T` with `ρ⁻¹ ‖g‖_{L̲²(B_ρ)} ⩽ C S⁻² ‖w − v‖_{L̲²(B_S)}` for `ρ ∈ [r, S/2]`.
* `estimate_4_101`: the same with `hiii` supplied by `theorem_3_8_iii_one_at` (almost surely, on
  `r ≥ X`).
* `scalarRms_le_of_lintegral_le`: (4.99) in Step 3's form gives
  `‖w − v‖_{L̲²(B_S)} ≤ |B₁|^{-1/2} Z`.
* `lintegral_expMask_mul_eq`: the layer-cake identity for `Ψ_r`,
  `∫ Ψ_r F = ∫_0^∞ r^{-d} e^{-t} ∫_{B_{tr}} F dt`.
* `estimate_4_102_det`: Step 5, the split at `rt = S/2`.
* `scale_4_102`: `(r/S)² S^{−2α} ≤ r^{−2γ}` for `S = r^{1+δ−ε}`, `ε` as on p. 155.
* `tail_4_102`: the part above `S/2` is `≤ C r^{−2γ}` (the print's `≤ C S^{−100d}`).

ROUTE DEVIATION (erratum E-4.102-Psi, question raised, drafts/qa-249e-erratum.md): Step 5 applies
"the layer-cake formula (4.90)" to `Ψ_r = r^{-d} exp(−|x|/r)` ((4.71), (4.89)); (4.90) is the
formula for the heat kernel `Φ_r`, with the weight `t^{d+1} exp(−t²/4)`, which does not bound
`Ψ_r ∗ |f|` (the tail of `Ψ_r` is exponential, not Gaussian). The exact layer-cake identity for
`Ψ_r`, with the weight `e^{−t}`, is used in its place; the split at `rt = S/2` and both bounds are
the printed ones, and the conclusion is unchanged. Lemma A.4 is not needed: below `S/2` the bound
is a deterministic multiple of the single random variable `‖w_j − v_j‖_{L̲²(B_S)}` of (4.99).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Step 4: (4.101) -/

/-- The constant of (4.101): `256 √Λ 2^{d/2} C₀`. -/
def constant4101 (d : ℕ) (Λ C₀ : ℝ) : ℝ := 256 * Real.sqrt Λ * Real.sqrt (2 ^ d) * C₀

theorem constant4101_nonneg {Λ C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 ≤ constant4101 d Λ C₀ := by
  unfold constant4101; positivity

/-- **Step 4 of the proof of Lemma 4.21, (4.101)**, for one coefficient field on the event
`r ≥ X`: `hiii` is the conclusion of Theorem 3.8 (iii)₁ at the origin. For `w ∈ A(B_T)`,
`v ∈ A₁` and `2r ≤ S ≤ T`, there are `u ∈ A₁` and a weak gradient `g = ∇w − ∇u` on `B_T` with
`ρ⁻¹ ‖g‖_{L̲²(B_ρ)} ≤ C S⁻² ‖w − v‖_{L̲²(B_S)}` for every `ρ ∈ [r, S/2]`, `C = C(d, Λ, C₀)`.

Proof as printed: (iii)₁ for the solution `w − v` in `B_S` gives `φ ∈ A₁` with
`‖w − v − φ‖_{L̲²(B_{2ρ})} ≤ C₀ (2ρ/S)² ‖w − v‖_{L̲²(B_S)}`; `u := v + φ`; the Caccioppoli
inequality on `B_ρ ⊆ B_{2ρ}` (`caccioppoli_ball`) gives the gradient. -/
theorem estimate_4_101_det {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {C₀ X : ℝ}
    (hiii : ∀ R : ℝ, X ≤ R → ∀ u, IsSolutionBallAt a 0 R u →
      ∃ φ ∈ solutionGrowthSpace a 1, ∀ ρ : ℝ, X ≤ ρ → ρ ≤ R →
        scalarRms volume (ball 0 ρ) (fun y => u y - φ y) ≤
          C₀ * (ρ / R) ^ 2 * scalarRms volume (ball 0 R) u)
    {r S T : ℝ} (hr : 0 < r) (hXr : X ≤ r) (hrS : 2 * r ≤ S) (hST : S ≤ T) {w v : Vec d → ℝ}
    (hw : IsSolutionBall a T w) (hv : v ∈ solutionGrowthSpace a 1) :
    ∃ u ∈ solutionGrowthSpace a 1, ∃ g : Vec d → Vec d,
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 T))) ∧
      HasWeakGradient (ball 0 T) (fun x => w x - u x) g ∧
      ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
        ρ⁻¹ * vectorRms volume (ball 0 ρ) g ≤
          constant4101 d Λ C₀ * (S ^ 2)⁻¹ * scalarRms volume (ball 0 S) (fun x => w x - v x) := by
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have hvT : IsSolutionBall a T v := isSolutionBall_of_mem_solutionGrowthSpace hv hT
  have hwv : IsSolutionBall a T (fun x => w x - v x) := hw.sub hvT
  obtain ⟨φ, hφ, hφest⟩ := hiii S (by linarith) _ (hwv.mono hST)
  refine ⟨fun x => v x + φ x, add_mem_solutionGrowthSpace hv hφ, ?_⟩
  have hsol : IsSolutionBall a T (fun x => (w x - v x) - φ x) :=
    hwv.sub (isSolutionBall_of_mem_solutionGrowthSpace hφ hT)
  have he : (fun x => w x - (v x + φ x)) = fun x => (w x - v x) - φ x := by
    funext x; ring
  rw [he]
  obtain ⟨hL2, g, hg, hgrad, hdiv⟩ := hsol
  refine ⟨g, hg, hgrad, fun ρ hrρ h2ρ => ?_⟩
  have hρ : 0 < ρ := hr.trans_le hrρ
  have h2ρT : 2 * ρ ≤ T := h2ρ.trans hST
  have hsub := ball_zero_subset_ball_zero (d := d) h2ρT
  have hle : volume.restrict (ball (0 : Vec d) (2 * ρ)) ≤ volume.restrict (ball 0 T) :=
    Measure.restrict_mono hsub le_rfl
  have hcacc := caccioppoli_ball hΛ a (z := 0) hρ (by linarith : ρ < 2 * ρ)
    (hL2.mono_measure hle) (fun i => (hg i).mono_measure hle) (hgrad.mono hsub)
    (hdiv.mono' hsub) 0
  simp only [sub_zero, show 2 * ρ - ρ = ρ by ring] at hcacc
  -- (iii)₁ at radius `2ρ`
  have hiii2 := hφest (2 * ρ) (by linarith) h2ρ
  set Z := scalarRms volume (ball (0 : Vec d) S) (fun x => w x - v x) with hZ
  set Q := scalarRms volume (ball (0 : Vec d) (2 * ρ)) (fun y => (w y - v y) - φ y) with hQ
  set A := vectorRms volume (ball (0 : Vec d) ρ) g with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hvρ : 0 < volume.real (ball (0 : Vec d) ρ) := volume_real_ball_pos 0 hρ
  have hv2 : volume.real (ball (0 : Vec d) (2 * ρ)) = 2 ^ d * volume.real (ball (0 : Vec d) ρ) :=
    volume_real_ball_mul two_pos ρ
  -- `A² ≤ 4Λ (32/ρ)² 2^d Q²`
  have hA2 : A ^ 2 ≤ 4 * Λ * (32 / ρ) ^ 2 * 2 ^ d * Q ^ 2 := by
    rw [hA, hQ, Lemma415Energy.vectorRms_sq_eq, Lemma415Energy.scalarRms_sq_eq, hv2]
    have h1 : (volume.real (ball (0 : Vec d) ρ))⁻¹ * ∫ x in ball 0 ρ, euclideanSq (g x) ≤
        (volume.real (ball (0 : Vec d) ρ))⁻¹ *
          (4 * Λ * (32 / ρ) ^ 2 * ∫ x in ball 0 (2 * ρ), (w x - v x - φ x) ^ 2) :=
      mul_le_mul_of_nonneg_left hcacc (inv_nonneg.2 hvρ.le)
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hB0 : 0 ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q := by positivity
  have hAB : A ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q := by
    refine (pow_le_pow_iff_left₀ hA0 hB0 two_ne_zero).1 (hA2.trans (le_of_eq ?_))
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by positivity)]
    ring
  have hQZ : Q ≤ C₀ * (2 * ρ / S) ^ 2 * Z := hiii2
  have hc0 : 0 ≤ 2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) := by positivity
  calc ρ⁻¹ * A ≤ ρ⁻¹ * (2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * Q) :=
        mul_le_mul_of_nonneg_left hAB (inv_nonneg.2 hρ.le)
    _ ≤ ρ⁻¹ * (2 * Real.sqrt Λ * (32 / ρ) * Real.sqrt (2 ^ d) * (C₀ * (2 * ρ / S) ^ 2 * Z)) := by
        gcongr
    _ = constant4101 d Λ C₀ * (S ^ 2)⁻¹ * Z := by
        unfold constant4101
        field_simp
        ring

/-- **(4.101) almost surely**: Theorem 3.8 (iii)₁ (`theorem_3_8_iii_one_at`) supplies the
hypothesis of `estimate_4_101_det` with a scale `X ≤ O_s(C_X)`: almost surely, for all
`X ≤ r`, `2r ≤ S ≤ T`, `w ∈ A(B_T)` and `v ∈ A₁`, there is `u ∈ A₁` with
`ρ⁻¹ ‖∇w − ∇u‖_{L̲²(B_ρ)} ≤ C S⁻² ‖w − v‖_{L̲²(B_S)}` for `ρ ∈ [r, S/2]`. -/
theorem estimate_4_101 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, Measurable X ∧ OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧
        ∀ᵐ a ∂P, ∀ r S T : ℝ, X a ≤ r → 2 * r ≤ S → S ≤ T → ∀ w v : Vec d → ℝ,
          IsSolutionBall a T w → v ∈ solutionGrowthSpace a 1 →
          ∃ u ∈ solutionGrowthSpace a 1, ∃ g : Vec d → Vec d,
            (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 T))) ∧
            HasWeakGradient (ball 0 T) (fun x => w x - u x) g ∧
            ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
              ρ⁻¹ * vectorRms volume (ball 0 ρ) g ≤
                C * (S ^ 2)⁻¹ * scalarRms volume (ball 0 S) (fun x => w x - v x) := by
  obtain ⟨C₀, CX, hC₀, hCX, h⟩ := theorem_3_8_iii_one_at hd hΛ hs hsd
  refine ⟨constant4101 d Λ C₀, CX, constant4101_nonneg hC₀, hCX, fun P hP => ?_⟩
  obtain ⟨X, hXm, hXos, hX1, hae⟩ := h P hP
  refine ⟨fun a => X a 0, hXm.comp (measurable_id.prodMk measurable_const), hXos 0,
    fun a => hX1 a 0, ?_⟩
  filter_upwards [hae] with a ha
  intro r S T hXr hrS hST w v hw hv
  have hr : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (hX1 a 0)) hXr
  exact estimate_4_101_det hΛ.le a (fun R hR u hu => ha 0 R hR u hu) hr hXr hrS hST hw hv

/-- (4.99) in the form of Step 3, `∫_{B_S} f² ≤ S^d Z²`, gives `‖f‖_{L̲²(B_S)} ≤ |B₁|^{-1/2} Z`. -/
theorem scalarRms_le_of_lintegral_le {S Z : ℝ} (hS : 0 < S) (hZ : 0 ≤ Z) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 S)))
    (h : ∫⁻ x in ball 0 S, ENNReal.ofReal (f x ^ 2) ≤ ENNReal.ofReal (S ^ d * Z ^ 2)) :
    scalarRms volume (ball (0 : Vec d) S) f ≤
      (Real.sqrt (volume.real (ball (0 : Vec d) 1)))⁻¹ * Z := by
  have hv1 : 0 < volume.real (ball (0 : Vec d) 1) := volume_real_ball_pos 0 one_pos
  have hvS : volume.real (ball (0 : Vec d) S) = S ^ d * volume.real (ball (0 : Vec d) 1) := by
    simpa using volume_real_ball_mul (d := d) hS 1
  have hint : Integrable (fun x => f x ^ 2) (volume.restrict (ball 0 S)) :=
    hf.integrable_sq
  have hI : ∫ x in ball 0 S, f x ^ 2 ≤ S ^ d * Z ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      hint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hB0 : 0 ≤ (Real.sqrt (volume.real (ball (0 : Vec d) 1)))⁻¹ * Z := by positivity
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hB0 two_ne_zero).1 ?_
  show scalarRms volume (ball (0 : Vec d) S) f ^ 2 ≤ _
  rw [Lemma415Energy.scalarRms_sq_eq, hvS, mul_pow, inv_pow, Real.sq_sqrt hv1.le]
  calc (S ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ x in ball 0 S, f x ^ 2
      ≤ (S ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * (S ^ d * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (volume.real (ball (0 : Vec d) 1))⁻¹ * Z ^ 2 := by
        field_simp

/-! ## Step 5: (4.102) -/

/-- `∫_a^∞ e^{-t} dt = e^{-a}`, as a lower integral. -/
private theorem lintegral_Ioi_exp_neg (a : ℝ) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-t)) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi]

/-- `∫_0^∞ e^{-t} t^n dt = n!`, as a lower integral. -/
private theorem lintegral_Ioi_exp_neg_mul_pow (n : ℕ) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t) * t ^ n) = ENNReal.ofReal (n.factorial) := by
  have hs : (0 : ℝ) < n + 1 := by positivity
  have he : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n + 1 : ℝ) - 1) = Real.exp (-t) * t ^ n := by
    intro t _
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Ioi 0) :=
    (Real.GammaIntegral_convergent hs).congr_fun he measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint ?_]
  · congr 1
    rw [← setIntegral_congr_fun measurableSet_Ioi he, ← Real.Gamma_eq_integral hs,
      Real.Gamma_nat_eq_factorial]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt ht) n)

/-- `e^{-|x|/r} = ∫_0^∞ 1_{t > |x|/r} e^{-t} dt`. -/
private theorem ofReal_expMask_eq_lintegral {r : ℝ} (hr : 0 < r) (x : Vec d) :
    ENNReal.ofReal (expMask d r x) =
      ∫⁻ t in Ioi 0, (Ioi (euclideanNorm x / r)).indicator
        (fun t => ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t))) t := by
  have hx0 : 0 ≤ euclideanNorm x / r := div_nonneg (euclideanNorm_nonneg' x) hr.le
  have hc : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg hr.le _
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hx0)]
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t))),
    lintegral_Ioi_exp_neg, ← ENNReal.ofReal_mul hc]
  unfold expMask
  congr 2
  ring

/-- **The layer-cake identity for `Ψ_r`** (the replacement of (4.90) in Step 5, erratum
E-4.102-Psi): for `F ≥ 0`, `∫ Ψ_r F = ∫_0^∞ r^{-d} e^{-t} ∫_{B_{tr}} F dt`. -/
theorem lintegral_expMask_mul_eq {r : ℝ} (hr : 0 < r) {F : Vec d → ℝ≥0∞}
    (hF : AEMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (expMask d r x) * F x =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
        ∫⁻ x in ball 0 (t * r), F x := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) with hw
  have hwm : Measurable w := by
    rw [hw]
    exact (by fun_prop : Continuous fun t : ℝ =>
      r ^ (-(d : ℝ)) * Real.exp (-t)).measurable.ennreal_ofReal
  have hnorm : Measurable fun x : Vec d => euclideanNorm x / r :=
    continuous_euclideanNorm_weight.measurable.div_const r
  have hS : MeasurableSet {p : Vec d × ℝ | euclideanNorm p.1 / r < p.2} :=
    measurableSet_lt (hnorm.comp measurable_fst) measurable_snd
  have hprod : AEMeasurable (Function.uncurry fun (x : Vec d) (t : ℝ) =>
      (Ioi (euclideanNorm x / r)).indicator w t * F x)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have e : (Function.uncurry fun (x : Vec d) (t : ℝ) =>
        (Ioi (euclideanNorm x / r)).indicator w t * F x) =
        fun p => {p : Vec d × ℝ | euclideanNorm p.1 / r < p.2}.indicator
          (fun p => w p.2) p * F p.1 := by
      funext p
      simp only [Function.uncurry, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [e]
    exact ((hwm.comp measurable_snd).indicator hS).aemeasurable.mul hF.comp_fst
  calc ∫⁻ x, ENNReal.ofReal (expMask d r x) * F x
      = ∫⁻ x, ∫⁻ t in Ioi 0, (Ioi (euclideanNorm x / r)).indicator w t * F x := by
        refine lintegral_congr fun x => ?_
        rw [ofReal_expMask_eq_lintegral hr x,
          lintegral_mul_const _ (hwm.indicator measurableSet_Ioi)]
    _ = ∫⁻ t in Ioi 0, ∫⁻ x, (Ioi (euclideanNorm x / r)).indicator w t * F x :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ t in Ioi 0, w t * ∫⁻ x in ball 0 (t * r), F x := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator (measurableSet_ball' 0 _), ← lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have hiff : euclideanNorm x / r < t ↔ x ∈ ball (0 : Vec d) (t * r) := by
          rw [div_lt_iff₀ hr]
          show _ ↔ euclideanNorm (x - 0) < t * r
          rw [sub_zero]
        by_cases h : euclideanNorm x / r < t
        · rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (hiff.mp h)]
        · rw [indicator_of_notMem (fun h' => h (mem_Ioi.mp h')),
            indicator_of_notMem (fun h' => h (hiff.mpr h')), zero_mul, mul_zero]

/-- The bound for one `t > 0` in Step 5: below `S/2` by (4.101) at `ρ = max(t, 1) r`, above by
the energy on `B_T`. -/
private theorem step5_pointwise {r S T K M t : ℝ} (hr : 0 < r) (h2rS : 2 * r ≤ S)
    (ht : 0 < t) {F : Vec d → ℝ≥0∞}
    (h4101 : ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
      ∫⁻ x in ball 0 ρ, F x ≤ volume (ball (0 : Vec d) ρ) * ENNReal.ofReal ((ρ * K) ^ 2))
    (hT : ∫⁻ x in ball 0 T, F x ≤ volume (ball (0 : Vec d) T) * ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
        ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal (Real.exp (-t) * (1 + t ^ (d + 2)) *
        (r * K) ^ 2) +
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((T / r) ^ d * M ^ 2) *
        (Ioi (S / (2 * r))).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
  have hc : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg hr.le _
  have hrd : r ^ (-(d : ℝ)) * r ^ d = 1 := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  by_cases hts : t ≤ S / (2 * r)
  · -- below `S/2`: (4.101) at `ρ = m r`, `m = max t 1`
    rw [indicator_of_notMem (fun h => absurd (mem_Ioi.mp h) (not_lt.mpr hts)), mul_zero, add_zero]
    set m := max t 1 with hm
    have hm1 : 1 ≤ m := le_max_right _ _
    have hm0 : 0 < m := one_pos.trans_le hm1
    have htm : t ≤ m := le_max_left _ _
    have hmS : 2 * (m * r) ≤ S := by
      rcases le_total t 1 with h | h
      · rw [hm, max_eq_right h]; linarith
      · rw [hm, max_eq_left h]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).1 hts
        linarith
    have hsub : ball (0 : Vec d) (t * r) ⊆ ball 0 (m * r) :=
      ball_zero_subset_ball_zero (mul_le_mul_of_nonneg_right htm hr.le)
    have h1 : ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x ≤
        volume (ball (0 : Vec d) (m * r)) * ENNReal.ofReal ((m * r * K) ^ 2) := by
      refine (lintegral_mono_set hsub).trans ((lintegral_mono fun x => ?_).trans
        (h4101 (m * r) (le_mul_of_one_le_left hr.le hm1) hmS))
      exact indicator_le_self _ _ x
    have hvol : volume (ball (0 : Vec d) (m * r)) =
        ENNReal.ofReal ((m * r) ^ d) * volume (ball (0 : Vec d) 1) := by
      rw [← volume_ball_zero_mul (mul_pos hm0 hr) 1, mul_one]
    calc ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
          ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x
        ≤ ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
            (ENNReal.ofReal ((m * r) ^ d) * volume (ball (0 : Vec d) 1) *
              ENNReal.ofReal ((m * r * K) ^ 2)) := by
          rw [← hvol]; gcongr
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (Real.exp (-t) * m ^ (d + 2) *
            (r * K) ^ 2) := by
          rw [mul_comm (ENNReal.ofReal ((m * r) ^ d)), mul_assoc, ← mul_assoc,
            mul_comm (ENNReal.ofReal _) (volume _), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [pow_add, mul_pow, mul_pow]
          linear_combination (Real.exp (-t) * m ^ d * m ^ 2 * K ^ 2 * r ^ 2) * hrd
      _ ≤ volume (ball (0 : Vec d) 1) * ENNReal.ofReal (Real.exp (-t) * (1 + t ^ (d + 2)) *
            (r * K) ^ 2) := by
          gcongr
          rcases le_total t 1 with h | h
          · rw [hm, max_eq_right h, one_pow]; linarith [pow_nonneg ht.le (d + 2)]
          · rw [hm, max_eq_left h]; linarith
  · -- above `S/2`: give up the volume factor
    have hts' : S / (2 * r) < t := not_le.mp hts
    rw [indicator_of_mem (mem_Ioi.mpr hts')]
    have h1 : ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x ≤
        volume (ball (0 : Vec d) T) * ENNReal.ofReal (M ^ 2) := by
      refine le_trans ?_ hT
      rw [lintegral_indicator (measurableSet_ball 0 T),
        Measure.restrict_restrict (measurableSet_ball 0 T)]
      exact lintegral_mono_set inter_subset_left
    have hT0 : 0 < T ∨ T ≤ 0 := lt_or_ge 0 T
    rcases hT0 with hT0 | hT0
    · have hvol : volume (ball (0 : Vec d) T) =
          ENNReal.ofReal ((T / r) ^ d * r ^ d) * volume (ball (0 : Vec d) 1) := by
        rw [← mul_pow, div_mul_cancel₀ _ hr.ne', ← volume_ball_zero_mul hT0 1,
          mul_one]
      refine le_add_left ?_
      calc ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
            ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x
          ≤ ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
              (ENNReal.ofReal ((T / r) ^ d * r ^ d) * volume (ball (0 : Vec d) 1) *
                ENNReal.ofReal (M ^ 2)) := by
            rw [← hvol]; gcongr
        _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((T / r) ^ d * M ^ 2) *
              ENNReal.ofReal (Real.exp (-t)) := by
            rw [mul_comm (ENNReal.ofReal ((T / r) ^ d * r ^ d)), mul_assoc, ← mul_assoc,
              mul_comm (ENNReal.ofReal _) (volume _), mul_assoc, mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            linear_combination (Real.exp (-t) * (T / r) ^ d * M ^ 2) * hrd
    · have hempty : ball (0 : Vec d) T = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        have hx' : euclideanNorm (x - 0) < T := hx
        linarith [euclideanNorm_nonneg' (x - 0)]
      rw [hempty]
      simp

/-- ROUTE DEVIATION (erratum E-4.102-Psi, question raised, drafts/qa-249e-erratum.md): the print
applies the heat-kernel layer-cake formula (4.90) to `Ψ_r`, for which its Gaussian weight is false;
the exact layer-cake identity for `Ψ_r` (`lintegral_expMask_mul_eq`) is used in its place.

**Step 5 of the proof of Lemma 4.21, (4.102)**, deterministic: let `F = |∇w − ∇u|²` with
(4.101) in the form `∫_{B_ρ} F ≤ |B_ρ| (ρK)²` for `ρ ∈ [r, S/2]` (`K = C S^{−2} ‖w − v‖_{L̲²(B_S)}`
from `estimate_4_101_det`) and the energy bound `∫_{B_T} F ≤ |B_T| M²`. Then
`‖(∇w − ∇u) 1_{B_T}‖²_{L²(Ψ_r)} ≤ |B₁| ((1 + (d+2)!) (rK)² + e^{−S/(2r)} (T/r)^d M²)`.

Proof as printed, with the layer-cake identity for `Ψ_r` (erratum E-4.102-Psi): the split at
`rt = S/2`; below, (4.101) at `ρ = max(t, 1) r`; above, "we just give up the volume factor". -/
theorem estimate_4_102_det {r S T K M : ℝ} (hr : 0 < r) (h2rS : 2 * r ≤ S) (hST : S ≤ T)
    {F : Vec d → ℝ≥0∞}
    (hF : AEMeasurable F volume)
    (h4101 : ∀ ρ : ℝ, r ≤ ρ → 2 * ρ ≤ S →
      ∫⁻ x in ball 0 ρ, F x ≤ volume (ball (0 : Vec d) ρ) * ENNReal.ofReal ((ρ * K) ^ 2))
    (hT : ∫⁻ x in ball 0 T, F x ≤ volume (ball (0 : Vec d) T) * ENNReal.ofReal (M ^ 2)) :
    ∫⁻ x, ENNReal.ofReal (expMask d r x) * (ball (0 : Vec d) T).indicator F x ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((1 + (d + 2).factorial) * (r * K) ^ 2 +
        Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2) := by
  have hS : 0 < S := by linarith
  have hS0 : 0 ≤ S / (2 * r) := by positivity
  have hTr : 0 ≤ T / r := div_nonneg (hS.le.trans hST) hr.le
  have hTM : 0 ≤ (T / r) ^ d * M ^ 2 := mul_nonneg (pow_nonneg hTr d) (sq_nonneg M)
  rw [lintegral_expMask_mul_eq hr (hF.indicator (measurableSet_ball 0 T))]
  have hm1 : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t) * (1 + t ^ (d + 2)) *
      (r * K) ^ 2) := by fun_prop
  have hm2 : Measurable ((Ioi (S / (2 * r))).indicator
      fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t))).indicator
      measurableSet_Ioi
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (r ^ (-(d : ℝ)) * Real.exp (-t)) *
        ∫⁻ x in ball 0 (t * r), (ball (0 : Vec d) T).indicator F x
      ≤ ∫⁻ t in Ioi 0, (volume (ball (0 : Vec d) 1) * ENNReal.ofReal (Real.exp (-t) *
          (1 + t ^ (d + 2)) * (r * K) ^ 2) +
          volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((T / r) ^ d * M ^ 2) *
            (Ioi (S / (2 * r))).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        exact step5_pointwise hr h2rS (mem_Ioi.mp ht) h4101 hT
    _ = volume (ball (0 : Vec d) 1) * (∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t) *
          (1 + t ^ (d + 2)) * (r * K) ^ 2)) +
        volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((T / r) ^ d * M ^ 2) *
          ∫⁻ t in Ioi 0, (Ioi (S / (2 * r))).indicator
            (fun t => ENNReal.ofReal (Real.exp (-t))) t := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2]
    _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((1 + (d + 2).factorial) * (r * K) ^ 2 +
          Real.exp (-(S / (2 * r))) * (T / r) ^ d * M ^ 2) := by
        have hI1 : ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t) * (1 + t ^ (d + 2)) *
            (r * K) ^ 2) = ENNReal.ofReal ((1 + (d + 2).factorial) * (r * K) ^ 2) := by
          have hc : 0 ≤ (r * K) ^ 2 := sq_nonneg _
          have e : EqOn (fun t : ℝ => ENNReal.ofReal (Real.exp (-t) * (1 + t ^ (d + 2)) *
              (r * K) ^ 2)) (fun t => ENNReal.ofReal ((r * K) ^ 2) *
                (ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t) * t ^ (d + 2))))
              (Ioi 0) := by
            intro t ht
            have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
            simp only
            rw [show Real.exp (-t) * (1 + t ^ (d + 2)) * (r * K) ^ 2 =
                (r * K) ^ 2 * (Real.exp (-t) + Real.exp (-t) * t ^ (d + 2)) by ring,
              ENNReal.ofReal_mul hc, ENNReal.ofReal_add (Real.exp_pos _).le
                (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0 _))]
          rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul _ (by fun_prop),
            lintegral_add_left (by fun_prop), lintegral_Ioi_exp_neg 0,
            lintegral_Ioi_exp_neg_mul_pow, neg_zero, Real.exp_zero,
            ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul hc]
          congr 1
          ring
        have hI2 : ∫⁻ t in Ioi 0, (Ioi (S / (2 * r))).indicator
            (fun t => ENNReal.ofReal (Real.exp (-t))) t =
            ENNReal.ofReal (Real.exp (-(S / (2 * r)))) := by
          rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_left.mpr (Ioi_subset_Ioi hS0), lintegral_Ioi_exp_neg]
        rw [hI1, hI2, mul_assoc, ← ENNReal.ofReal_mul hTM, ← mul_add,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hTM (Real.exp_pos _).le)]
        congr 2
        ring

/-- `r^q e^{−r^κ/2}` is bounded on `r ≥ 1`, by `2^n n!` with `n = ⌈q/κ⌉`. -/
private theorem rpow_mul_exp_neg_le {κ q : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → r ^ q * Real.exp (-(r ^ κ / 2)) ≤ C := by
  set n : ℕ := ⌈q / κ⌉₊
  refine ⟨2 ^ n * n.factorial, by positivity, fun r hr => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set x := r ^ κ with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hr hκ.le
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hrq : r ^ q = x ^ (q / κ) := by
    rw [hx, ← Real.rpow_mul hr0, mul_div_cancel₀ _ hκ.ne']
  have h1 : x ^ (q / κ) ≤ x ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
  have h2 : x ^ n ≤ 2 ^ n * n.factorial * Real.exp (x / 2) := by
    have h := Real.pow_div_factorial_le_exp (x / 2) (div_nonneg hx0 zero_le_two) n
    rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos : (0 : ℝ) < n.factorial), div_pow] at h
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    calc x ^ n = 2 ^ n * (x ^ n / 2 ^ n) := by field_simp
      _ ≤ 2 ^ n * (Real.exp (x / 2) * n.factorial) := by gcongr
      _ = 2 ^ n * n.factorial * Real.exp (x / 2) := by ring
  have he : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc r ^ q * Real.exp (-(x / 2)) ≤ 2 ^ n * n.factorial * Real.exp (x / 2) *
        Real.exp (-(x / 2)) := by
        rw [hrq]; gcongr; exact h1.trans h2
    _ = 2 ^ n * n.factorial := by rw [mul_assoc, he, mul_one]

/-- **The exponents of Step 5**: with `S = r^{1+δ−ε}` and `ε ≤ (α(1+δ) + δ − γ)/(1+α)` (the
definition of `ε`, AKM 10063-10066), `(r/S)² S^{−2α} ≤ r^{−2γ}` for `r ≥ 1` (the print writes `=`,
which holds when `ε` is the first term of the minimum). -/
theorem scale_4_102 {r α δ γ ε : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    (hε : ε ≤ (α * (1 + δ) + δ - γ) / (1 + α)) :
    (r / r ^ (1 + δ - ε)) ^ 2 * (r ^ (1 + δ - ε)) ^ (-2 * α) ≤ r ^ (-2 * γ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hε' : ε * (1 + α) ≤ α * (1 + δ) + δ - γ := (le_div_iff₀ (by linarith)).1 hε
  have e1 : r / r ^ (1 + δ - ε) = r ^ (1 - (1 + δ - ε)) := by
    rw [Real.rpow_sub hr0 1 (1 + δ - ε), Real.rpow_one]
  rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le,
    ← Real.rpow_add hr0]
  refine Real.rpow_le_rpow_of_exponent_le hr ?_
  push_cast
  nlinarith

/-- **The tail of Step 5**: with `S = r^{1+δ−ε}`, `T = r^{1+δ}` and `0 < ε < δ`,
`e^{−S/(2r)} (T/r)^d ≤ C r^{−2γ}` for `r ≥ 1` (the print: `≤ C S^{−100d}`). -/
theorem tail_4_102 {δ ε γ : ℝ} (hεδ : ε < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      Real.exp (-(r ^ (1 + δ - ε) / (2 * r))) * (r ^ (1 + δ) / r) ^ d ≤ C * r ^ (-2 * γ) := by
  obtain ⟨C, hC, h⟩ := rpow_mul_exp_neg_le (sub_pos.2 hεδ) (q := δ * d + 2 * γ)
  refine ⟨C, hC, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have e1 : r ^ (1 + δ - ε) / (2 * r) = r ^ (δ - ε) / 2 := by
    rw [show 1 + δ - ε = 1 + (δ - ε) by ring, Real.rpow_add hr0, Real.rpow_one]
    field_simp
  have e2 : (r ^ (1 + δ) / r) ^ d = r ^ (δ * d) := by
    rw [Real.rpow_add hr0, Real.rpow_one, mul_div_cancel_left₀ _ hr0.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hr0.le]
  have e3 : r ^ (δ * d) = r ^ (δ * d + 2 * γ) * r ^ (-2 * γ) := by
    rw [← Real.rpow_add hr0]; ring_nf
  rw [e1, e2, e3]
  have hpos : 0 ≤ r ^ (-2 * γ) := Real.rpow_nonneg hr0.le _
  calc Real.exp (-(r ^ (δ - ε) / 2)) * (r ^ (δ * d + 2 * γ) * r ^ (-2 * γ))
      = (r ^ (δ * d + 2 * γ) * Real.exp (-(r ^ (δ - ε) / 2))) * r ^ (-2 * γ) := by ring
    _ ≤ C * r ^ (-2 * γ) := mul_le_mul_of_nonneg_right (h r hr) hpos

/-- **The `O_s` bookkeeping of Step 5**: if `Y ≤ A Z² + B` with `Z ≥ 0`, `Z ≤ O_s(θ)` (this is
(4.99) through (4.101): `Z = ‖w_j − v_j‖_{L̲²(B_S)} ≤ O_s(C S^{1−α})`), then
`Y − B ≤ O_{s/2}(A θ²)`. -/
theorem osBound_4_102 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {s θ A B : ℝ} (hA : 0 < A) (hZ : OsBound P Z s θ) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hY : Measurable Y) (hle : ∀ ω, Y ω ≤ A * Z ω ^ 2 + B) :
    OsBound P (fun ω => Y ω - B) (s / 2) (A * θ ^ 2) :=
  ((hZ.sq hZ0).const_mul hA).of_le (hY.sub_const B) fun ω => by linarith [hle ω]

end QSH
