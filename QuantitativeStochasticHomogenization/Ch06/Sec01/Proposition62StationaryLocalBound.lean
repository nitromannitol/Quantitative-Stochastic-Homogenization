import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LocalBound

/-!
# The local bound at scale one for a random potential ((4.131)-(4.134) at `R = 1`)

Armstrong–Kuusi–Mourrat, proof of Theorem 4.1, Step 2, (4.131)-(4.134) at `R = 1`, for a jointly
measurable random potential `F` with jointly measurable gradient `G` satisfying the heat calculus
almost surely: `‖F - (F ∗ Φ_1)(0)‖_{L²(□₀)} ≤ O_s(C)` from

* (4.131): Lemma 4.19 at `R = σ = 1` (`exists_unitCell_oscillation_le`);
* the first term: (4.133) and `|∫ Φ_{x,1} G| ≤ O_{s₁}(C₁)` at every centre, with Lemma A.4;
* the small scales (4.134): `∫ Φ_{x,1} |G|² ≤ O_{s₂/2}(C₂)` at every centre, with Lemma A.4.

This is the proof of `theorem_4_1_localBoundAtOne` written for a general random potential, so that
Proposition 6.2 can run it "in exactly the same way" for the flux correctors.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **(4.131)-(4.134) at `R = 1`** for a random potential: there is `K(d)` such that if
`|∫ Φ_{x,1} G| ≤ O_{s₁}(C₁)` and `∫ Φ_{x,1} |G|² ≤ O_{s₂/2}(C₂)` at every centre, with
`s₁, s₂ ≥ 2`, and almost surely `Φ_{x,1} |G|²` is integrable at every centre, then
`‖F - (F ∗ Φ_1)(0)‖_{L²(□₀)} ≤ O_s(√K κ_s (√(m C₁²) + √(m C₂)))` with `s = min s₁ s₂`,
`m = oscMass d` and `κ_s = (2e - 1)^{1/s}`. -/
theorem exists_unitCell_heatOscillation_osBound :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → Vec d → ℝ)
      (G : Ω → Vec d → Vec d), (Measurable fun p : Ω × Vec d => F p.1 p.2) →
      (Measurable fun p : Ω × Vec d => G p.1 p.2) →
      (∀ᵐ a ∂P, HeatCalculusData (F a) (G a)) → ∀ {s₁ s₂ C₁ C₂ : ℝ}, 2 ≤ s₁ → 2 ≤ s₂ →
      (∀ x, OsBound P (fun a => euclideanNorm (∫ y, heatKernel x 1 y • G a y)) s₁ C₁) →
      (∀ x, OsBound P (fun a => ∫ y, heatKernel x 1 y * euclideanSq (G a y)) (s₂ / 2) C₂) →
      (∀ᵐ a ∂P, ∀ x, Integrable (fun y => heatKernel x 1 y * euclideanSq (G a y))) →
      OsBound P (fun a => Real.sqrt (∫ x in unitCell d,
          (F a x - ∫ y, heatKernel 0 1 y * F a y) ^ 2)) (min s₁ s₂)
        (Real.sqrt K * ((2 * Real.exp 1 - 1) ^ (min s₁ s₂)⁻¹ *
            Real.sqrt (oscMass d * C₁ ^ 2)) +
          Real.sqrt K * ((2 * Real.exp 1 - 1) ^ (min s₁ s₂)⁻¹ * Real.sqrt (oscMass d * C₂))) := by
  obtain ⟨K, hK, hdet⟩ := exists_unitCell_oscillation_le (d := d)
  refine ⟨K, hK, fun P _ F G hF hG hH s₁ s₂ C₁ C₂ hs₁ hs₂ hgrad hZ hZint => ?_⟩
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hC₁ : 0 < C₁ := (hgrad 0).scale_pos
  have hC₂ : 0 < C₂ := (hZ 0).scale_pos
  set s : ℝ := min s₁ s₂ with hsdef
  have hs2 : 2 ≤ s := le_min hs₁ hs₂
  /- the first term -/
  have hX₁m : Measurable (Function.uncurry fun (p : Vec d × ℝ) (a : Ω) =>
      firstIntegrand 1 (G a) p) := by
    have hA : Measurable (fun q : (Vec d × ℝ) × Ω =>
        ∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d)) 1 z • G q.2 z) :=
      measurable_integral_heatKernel_smul
        (G := fun (q : (Vec d × ℝ) × Ω) z => G q.2 z)
        (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (X := fun q : (Vec d × ℝ) × Ω => q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d))
        (by fun_prop) measurable_const
    have hE : Measurable (fun q : (Vec d × ℝ) × Ω => expMask d 1 q.1.1) :=
      (continuous_expMask 1).measurable.comp (measurable_fst.comp measurable_fst)
    have hN : Measurable (fun q : (Vec d × ℝ) × Ω => euclideanNorm q.1.1) :=
      measurable_euclideanNorm.comp (measurable_fst.comp measurable_fst)
    have hAN : Measurable (fun q : (Vec d × ℝ) × Ω => euclideanNorm
        (∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d)) 1 z • G q.2 z)) :=
      measurable_euclideanNorm.comp hA
    show Measurable fun q : (Vec d × ℝ) × Ω => expMask d 1 q.1.1 *
      euclideanNorm q.1.1 ^ 2 * euclideanNorm
        (∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d)) 1 z • G q.2 z) ^ 2
    exact (hE.mul (hN.pow_const 2)).mul (hAN.pow_const 2)
  have hX₁ : ∀ p : Vec d × ℝ, OsBound P (fun a => firstIntegrand 1 (G a) p)
      (s₁ / 2) (oscWeight d 1 p.1 * C₁ ^ 2) := by
    intro p
    have h1 := ((hgrad (p.2 • p.1 + (1 - p.2) • (0 : Vec d))).sq
      fun a => euclideanNorm_nonneg _).const_mul (oscWeight_pos one_pos p.1)
    have hmeas : Measurable (fun a => firstIntegrand 1 (G a) p) := hX₁m.of_uncurry_left
    refine h1.of_le hmeas fun a => ?_
    have h := expMask_mul_sq_le_oscWeight (d := d) one_pos p.1
    rw [one_pow, one_mul] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hθ₁i : Integrable (fun p : Vec d × ℝ => oscWeight d 1 p.1 * C₁ ^ 2) (firstMeasure d) :=
    ((integrable_oscWeight one_pos).mul_const (C₁ ^ 2)).comp_fst _
  have hθ₁ : ∫ p, oscWeight d 1 p.1 * C₁ ^ 2 ∂firstMeasure d = oscMass d * C₁ ^ 2 := by
    have hν : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by
      simp [measureReal_def, Real.volume_Ioc]
    rw [firstMeasure, integral_prod _ hθ₁i]
    simp_rw [integral_const, hν, one_smul]
    rw [integral_mul_const, integral_oscWeight one_pos]
  have hs₁' : 1 ≤ s₁ / 2 := by linarith
  obtain ⟨hI₁, hY₁⟩ := osBound_integral (P := P) (μ := firstMeasure d)
    (θ := fun p => oscWeight d 1 p.1 * C₁ ^ 2) hs₁' hX₁m
    (fun p a => by
      unfold firstIntegrand
      have := (expMask_pos one_pos p.1).le
      positivity)
    ((((continuous_oscWeight 1).comp continuous_fst).mul continuous_const).measurable) hθ₁i
    (lt_of_lt_of_eq (mul_pos oscMass_pos (pow_pos hC₁ 2)) hθ₁.symm) hX₁
  rw [hθ₁] at hY₁
  /- the small scales -/
  have hEm : Measurable (Function.uncurry fun (q : Vec d × Ω) (y : Vec d) =>
      euclideanSq (G q.2 y)) := by
    have h : Measurable (fun w : (Vec d × Ω) × Vec d => G w.1.2 w.2) :=
      hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    show Measurable fun w : (Vec d × Ω) × Vec d => euclideanSq (G w.1.2 w.2)
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp h).mul ((measurable_pi_apply i).comp h)
  have hZm : Measurable (Function.uncurry fun (x : Vec d) (a : Ω) =>
      ∫ y, heatKernel x 1 y * euclideanSq (G a y)) :=
    measurable_integral_heatKernel_mul
      (F := fun (q : Vec d × Ω) y => euclideanSq (G q.2 y)) hEm measurable_fst measurable_const
  have hX₂m : Measurable (Function.uncurry fun (x : Vec d) (a : Ω) =>
      expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (G a y)) := by
    have hE : Measurable (fun q : Vec d × Ω => expMask d 1 q.1) :=
      (continuous_expMask 1).measurable.comp measurable_fst
    have hZ' : Measurable (fun q : Vec d × Ω =>
        ∫ y, heatKernel q.1 1 y * euclideanSq (G q.2 y)) := hZm
    show Measurable fun q : Vec d × Ω =>
      expMask d 1 q.1 * ∫ y, heatKernel q.1 1 y * euclideanSq (G q.2 y)
    exact hE.mul hZ'
  have hX₂ : ∀ x : Vec d, OsBound P (fun a => expMask d 1 x *
      ∫ y, heatKernel x 1 y * euclideanSq (G a y)) (s₂ / 2) (oscWeight d 1 x * C₂) := by
    intro x
    refine ((hZ x).const_mul (oscWeight_pos one_pos x)).of_le hX₂m.of_uncurry_left fun a => ?_
    exact mul_le_mul_of_nonneg_right (expMask_le_oscWeight one_pos x)
      (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))
  have hθ₂i : Integrable (fun x => oscWeight d 1 x * C₂) :=
    (integrable_oscWeight one_pos).mul_const _
  have hθ₂ : ∫ x, oscWeight d 1 x * C₂ = oscMass d * C₂ := by
    rw [integral_mul_const, integral_oscWeight one_pos]
  have hs₂' : 1 ≤ s₂ / 2 := by linarith
  obtain ⟨hI₂, hY₂⟩ := osBound_integral (P := P) (μ := (volume : Measure (Vec d)))
    (θ := fun x => oscWeight d 1 x * C₂) hs₂' hX₂m
    (fun x a => mul_nonneg (expMask_pos one_pos x).le (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)))
    (((continuous_oscWeight 1).mul continuous_const).measurable) hθ₂i
    (lt_of_lt_of_eq (mul_pos oscMass_pos hC₂) hθ₂.symm) hX₂
  rw [hθ₂] at hY₂
  /- the square roots -/
  have hY₁0 : ∀ a, 0 ≤ ∫ p, firstIntegrand 1 (G a) p ∂firstMeasure d := fun a =>
    integral_nonneg fun p => by
      unfold firstIntegrand
      have := (expMask_pos one_pos p.1).le
      positivity
  have hY₂0 : ∀ a, 0 ≤ ∫ x, expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (G a y) :=
    fun a => integral_nonneg fun x => mul_nonneg (expMask_pos one_pos x).le
      (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))
  have hB₁ := hY₁.sqrt_of_nonneg hY₁0
  have hB₂ := hY₂.sqrt_of_nonneg hY₂0
  rw [show 2 * (s₁ / 2) = s₁ by ring] at hB₁
  rw [show 2 * (s₂ / 2) = s₂ by ring] at hB₂
  have hB₁' := (hB₁.mono_exponent (s' := s) (by linarith) (min_le_left _ _)).const_mul hsK
  have hB₂' := (hB₂.mono_exponent (s' := s) (by linarith) (min_le_right _ _)).const_mul hsK
  have hsum := osBound_add hB₁' hB₂' (by linarith)
  /- measurability -/
  have hcm : Measurable fun a => ∫ y, heatKernel 0 1 y * F a y :=
    measurable_integral_heatKernel_mul (F := F) hF measurable_const measurable_const
  have hTm : Measurable fun a => Real.sqrt (∫ x in unitCell d,
      (F a x - ∫ y, heatKernel 0 1 y * F a y) ^ 2) := by
    have hm : StronglyMeasurable (Function.uncurry fun (a : Ω) (x : Vec d) =>
        (F a x - ∫ y, heatKernel 0 1 y * F a y) ^ 2) :=
      ((hF.sub (hcm.comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact Real.continuous_sqrt.measurable.comp
      (hm.integral_prod_right (ν := volume.restrict (unitCell d))).measurable
  /- (4.131)-(4.135) at `R = 1` -/
  refine hsum.of_le_ae hTm ?_
  filter_upwards [hH, hI₁, hI₂, hZint] with a Ha h1 h2 hZa
  have hp := hdet (F a) (G a) Ha (hG.comp measurable_prodMk_left) hZa h1 h2
  have h₁ := hY₁0 a
  have h₂ := hY₂0 a
  set Y₁ := ∫ p, firstIntegrand 1 (G a) p ∂firstMeasure d
  set Y₂ := ∫ x, expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (G a y)
  calc _ ≤ Real.sqrt (K * (Y₁ + Y₂)) := Real.sqrt_le_sqrt hp
    _ = Real.sqrt K * Real.sqrt (Y₁ + Y₂) := Real.sqrt_mul hK.le _
    _ ≤ Real.sqrt K * (Real.sqrt Y₁ + Real.sqrt Y₂) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt h₁ h₂) hsK.le
    _ = Real.sqrt K * Real.sqrt Y₁ + Real.sqrt K * Real.sqrt Y₂ := by ring

end QSH
