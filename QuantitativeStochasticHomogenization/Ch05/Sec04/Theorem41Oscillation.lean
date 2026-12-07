import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps

/-!
# Theorem 4.1, (4.6): the oscillation of the corrector on a ball in `d = 2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.1, (4.6), and Step 2 of its proof in `d = 2` ((4.131)-(4.135)): for `s ∈ (0, 2)`,
`e ∈ B₁` and `r ≥ 2`, `‖φ_e − (φ_e ∗ Φ_r)(0)‖_{L̲²(B_r)} ≤ O_s(C log^{1/2} r)`.

Fix `s₁ = max(s, 1) ∈ [1, 2)`. By `exists_ballOscillation_le` (Lemma 4.19 at `σ = 1`, (4.133),
Jensen's inequality and the weight under the heat flow),
`⨍_{B_r} |φ_e − (φ_e ∗ Φ_r)(0)|² ≤ K (Y₁ + Y₂ + 1 + Y₃)` almost surely, with
* `Y₁ = ∫∫ Ψ_r(y)|y|²|∇φ_e ∗ Φ_r(τy)|² dy dτ ≤ O_{s₁/2}(C)`: (4.2) at every centre (decay `r^{-1}`
  in `d = 2`, so `s̄ = 2` and no interpolation is needed), squared, and Lemma A.4;
* `Y₂ = ∫ W_r(x) ∫ Φ_{x,1}|e + ∇φ_e|² dx ≤ O_{s₁/2}(C)`: the energy of the corrected fields at
  scale one (`lemma_4_17_corrected_energy`, which carries (3.87)), squared, and Lemma A.4;
* `Y₃ = ∫₁^{r²} ∫ Ψ_r(y)|∇φ_e ∗ Φ_{√t}(y)|² dy dt ≤ O_{s₁/2}(C log r)`: (4.2) at every centre and
  scale `√t`, squared, `∫₁^{r²} t^{-1} dt = 2 log r`, and Lemma A.4.

Lemma A.4 is used in the form `osBound_integral_of_lt_one` (`s₁/2 < 1`); the square roots of the
three terms are `O_{s₁}`, they are added with the triangle inequality for `s₁ ≥ 1`, and the
exponent is lowered from `s₁` to `s` at the end (`OsBound.mono_exponent`). The constant is chosen
before the law and holds for every homogenization datum `S`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {Λ : ℝ}

section Rules

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `0 ≤ X ≤ O_s(θ)` gives `√X ≤ O_{2s}(√θ)`. -/
theorem OsBound.sqrt_of_nonneg {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P X s θ)
    (hX0 : ∀ ω, 0 ≤ X ω) : OsBound P (fun ω => Real.sqrt (X ω)) (2 * s) (Real.sqrt θ) := by
  have h' := h.rpow hX0 (t := 1 / 2) (by norm_num)
  rw [show s / (1 / 2) = 2 * s by ring] at h'
  simpa only [← Real.sqrt_eq_rpow] using h'

end Rules

/-- **Theorem 4.1, (4.6)**, `d = 2`, `s ∈ (0, 2)`, every `S`, `e ∈ B₁`, `r ≥ 2`:
`‖φ_e − (φ_e ∗ Φ_r)(0)‖_{L̲²(B_r)} ≤ O_s(C log^{1/2} r)` (independent of the additive constant of
the potential). -/
theorem theorem_4_1_oscillation_ball (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 → ∀ r : ℝ, 2 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel 0 r y * (S.corrector e).potential a y) volume) ∧
        AEOsBound P (fun a => Real.sqrt (⨍ x in ball (0 : Vec 2) r,
            ((S.corrector e).potential a x -
              ∫ y, heatKernel 0 r y * (S.corrector e).potential a y) ^ 2 ∂volume))
          s (C * Real.sqrt (Real.log r)) := by
  -- the exponents
  set s₁ : ℝ := max s 1 with hs₁
  have hs₁1 : 1 ≤ s₁ := le_max_right _ _
  have hs₁2 : s₁ < 2 := max_lt hs2 (by norm_num)
  have hss₁ : s ≤ s₁ := le_max_left _ _
  have hs₁0 : 0 < s₁ := by linarith
  set q : ℝ := s₁ / 2 with hq
  have hq1 : q < 1 := by rw [hq]; linarith
  have h2q : 2 * q = s₁ := by rw [hq]; ring
  -- the constants, chosen before the law
  obtain ⟨Cg, hCg, hG⟩ := theorem_4_1_gradient (d := 2) le_rfl hΛ hs₁0 hs₁2
  obtain ⟨CE, hCE, hE⟩ := lemma_4_17_corrected_energy (d := 2) le_rfl hΛ hs₁0 hs₁2
  obtain ⟨K, hK, hpath⟩ := exists_ballOscillation_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set cq : ℝ := (1 + (1 - q) / (q * Real.log 2)) ^ q⁻¹ with hcq
  have hcq0 : 0 < cq := by
    have h1q : 0 < 1 - q := by linarith
    have hq0 : 0 < q := by rw [hq]; positivity
    exact Real.rpow_pos_of_pos (by positivity) _
  set m : ℝ := oscMass 2 with hm
  have hm0 : 0 < m := oscMass_pos
  set ℓ : ℝ := Real.sqrt (Real.log 2) with hℓ
  have hℓ0 : 0 < ℓ := Real.sqrt_pos.mpr hlog2
  set κ : ℝ := Real.sqrt K with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr hK
  set a₁ : ℝ := Real.sqrt (cq * (Cg ^ 2 * m)) with ha₁
  set a₂ : ℝ := Real.sqrt (cq * (CE ^ 2 * m)) with ha₂
  set a₃ : ℝ := κ / Real.log 2 ^ s₁⁻¹ with ha₃
  set a₄ : ℝ := Real.sqrt (cq * (2 * Cg ^ 2 * m)) with ha₄
  have ha₃0 : 0 ≤ a₃ := by positivity
  set C₀ : ℝ := (κ * (a₁ + a₂) + a₃) / ℓ + κ * a₄ with hC₀
  have ha₁0 : 0 ≤ a₁ := Real.sqrt_nonneg _
  have ha₂0 : 0 ≤ a₂ := Real.sqrt_nonneg _
  have ha₄0 : 0 < a₄ := Real.sqrt_pos.mpr (by positivity)
  have hC₀pos : 0 < C₀ := by positivity
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * C₀, mul_pos (Real.rpow_pos_of_pos he1 _) hC₀pos, ?_⟩
  intro P hP S e he r hr
  have := hP.1
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set φ := S.corrector e with hφ
  have he2 : euclideanSq e ≤ 1 := by
    rw [← euclideanNorm_sq_eq]
    nlinarith [euclideanNorm_nonneg e]
  refine ⟨(φ.ae_heatCalculus hΛ.le).mono fun a ha => ha.2.1 0 r hr0, ?_⟩
  have hgrad : ∀ {α : Type} [MeasurableSpace α] {A : α → CoefficientField 2 Λ}, Measurable A →
      Measurable (Function.uncurry fun (p : α) (z : Vec 2) => φ.grad (A p) z) := fun hA =>
    φ.measurable_grad.comp ((hA.comp measurable_fst).prodMk measurable_snd)
  /- the first term -/
  have hX₁m : Measurable (Function.uncurry fun (p : Vec 2 × ℝ) (a : CoefficientField 2 Λ) =>
      firstIntegrand r (φ.grad a) p) := by
    have hA : Measurable (fun q : (Vec 2 × ℝ) × CoefficientField 2 Λ =>
        ∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec 2)) r z • φ.grad q.2 z) :=
      measurable_integral_heatKernel_smul
        (G := fun (q : (Vec 2 × ℝ) × CoefficientField 2 Λ) z => φ.grad q.2 z)
        (hgrad measurable_snd)
        (X := fun q : (Vec 2 × ℝ) × CoefficientField 2 Λ =>
          q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec 2))
        (by fun_prop) measurable_const
    have hE : Measurable (fun q : (Vec 2 × ℝ) × CoefficientField 2 Λ => expMask 2 r q.1.1) :=
      (continuous_expMask r).measurable.comp (measurable_fst.comp measurable_fst)
    have hN : Measurable (fun q : (Vec 2 × ℝ) × CoefficientField 2 Λ => euclideanNorm q.1.1) :=
      measurable_euclideanNorm.comp (measurable_fst.comp measurable_fst)
    have hAN : Measurable (fun q : (Vec 2 × ℝ) × CoefficientField 2 Λ => euclideanNorm
        (∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec 2)) r z • φ.grad q.2 z)) :=
      measurable_euclideanNorm.comp hA
    show Measurable fun q : (Vec 2 × ℝ) × CoefficientField 2 Λ => expMask 2 r q.1.1 *
      euclideanNorm q.1.1 ^ 2 * euclideanNorm
        (∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec 2)) r z • φ.grad q.2 z) ^ 2
    exact (hE.mul (hN.pow_const 2)).mul (hAN.pow_const 2)
  have hX₁ : ∀ p : Vec 2 × ℝ, OsBound P (fun a => firstIntegrand r (φ.grad a) p) q
      (Cg ^ 2 * oscWeight 2 r p.1) := by
    intro p
    obtain ⟨-, hGp⟩ := hG P hP S e he (p.2 • p.1 + (1 - p.2) • (0 : Vec 2)) r hr1
    have h1 := ((hGp.osBound_of_measurable (measurable_euclideanNorm_integral_heatKernel_grad φ _
      r)).sq fun a => euclideanNorm_nonneg _).const_mul
      (mul_pos (pow_pos hr0 2) (oscWeight_pos hr0 p.1))
    have hmeas : Measurable (fun a => firstIntegrand r (φ.grad a) p) :=
      hX₁m.of_uncurry_left
    have hle : ∀ a, firstIntegrand r (φ.grad a) p ≤ r ^ 2 * oscWeight 2 r p.1 * euclideanNorm
        (∫ y, heatKernel (p.2 • p.1 + (1 - p.2) • (0 : Vec 2)) r y • φ.grad a y) ^ 2 := fun a =>
      mul_le_mul_of_nonneg_right (expMask_mul_sq_le_oscWeight hr0 p.1) (sq_nonneg _)
    have h2 := h1.of_le hmeas hle
    have hθ : r ^ 2 * oscWeight 2 r p.1 * (Cg * r ^ (-((2 : ℕ) : ℝ) / 2)) ^ 2 =
        Cg ^ 2 * oscWeight 2 r p.1 := by
      rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
      field_simp
    rw [hθ] at h2
    exact h2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hθ₁i : Integrable (fun p : Vec 2 × ℝ => Cg ^ 2 * oscWeight 2 r p.1) (firstMeasure 2) :=
    ((integrable_oscWeight hr0).const_mul (Cg ^ 2)).comp_fst _
  have hθ₁ : ∫ p, Cg ^ 2 * oscWeight 2 r p.1 ∂firstMeasure 2 = Cg ^ 2 * m := by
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
    (lt_of_lt_of_eq (by positivity) hθ₁.symm) hX₁
  rw [hθ₁] at hY₁
  /- the small scales -/
  have hEm : Measurable (Function.uncurry fun (q : Vec 2 × CoefficientField 2 Λ) (y : Vec 2) =>
      euclideanSq (e + φ.grad q.2 y)) := by
    have h : Measurable (fun w : (Vec 2 × CoefficientField 2 Λ) × Vec 2 => φ.grad w.1.2 w.2) :=
      hgrad (α := Vec 2 × CoefficientField 2 Λ) measurable_snd
    show Measurable fun w : (Vec 2 × CoefficientField 2 Λ) × Vec 2 =>
      euclideanSq (e + φ.grad w.1.2 w.2)
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_const.add h)).mul
        ((measurable_pi_apply i).comp (measurable_const.add h))
  have hZm : Measurable (Function.uncurry fun (x : Vec 2) (a : CoefficientField 2 Λ) =>
      ∫ y, heatKernel x 1 y * euclideanSq (e + φ.grad a y)) :=
    measurable_integral_heatKernel_mul
      (F := fun (q : Vec 2 × CoefficientField 2 Λ) y => euclideanSq (e + φ.grad q.2 y)) hEm
      measurable_fst measurable_const
  have hX₂m : Measurable (Function.uncurry fun (x : Vec 2) (a : CoefficientField 2 Λ) =>
      smallIntegrand r (fun y => e + φ.grad a y) x) := by
    have hW : Measurable (fun q : Vec 2 × CoefficientField 2 Λ => oscWeight 2 r q.1) :=
      (continuous_oscWeight r).measurable.comp measurable_fst
    have hZ' : Measurable (fun q : Vec 2 × CoefficientField 2 Λ =>
        ∫ y, heatKernel q.1 1 y * euclideanSq (e + φ.grad q.2 y)) := hZm
    show Measurable fun q : Vec 2 × CoefficientField 2 Λ =>
      oscWeight 2 r q.1 * ∫ y, heatKernel q.1 1 y * euclideanSq (e + φ.grad q.2 y)
    exact hW.mul hZ'
  have hX₂ : ∀ x : Vec 2, OsBound P (fun a => smallIntegrand r (fun y => e + φ.grad a y) x) q
      (CE ^ 2 * oscWeight 2 r x) := by
    intro x
    obtain ⟨X, hXos, hX0, hXae⟩ := hE P hP S x
    have hZle : ∀ᵐ a ∂P, (∫ y, heatKernel x 1 y * euclideanSq (e + φ.grad a y)) ≤ X a ^ 2 := by
      filter_upwards [hXae, ae_corrector_ae_eq_correctedField_l417 le_rfl hΛ hP S S e]
        with a ha hcf
      obtain ⟨-, hle⟩ := ha 1 le_rfl e
      have heq : (∫ y, heatKernel x 1 y * euclideanSq (e + φ.grad a y)) =
          ∫ y, heatKernel x 1 y * euclideanNorm (correctedField S a e y) ^ 2 :=
        integral_congr_ae (hcf.mono fun y hy => by
          have hy' : e + φ.grad a y = correctedField S a e y := hy
          show heatKernel x 1 y * euclideanSq (e + φ.grad a y) =
            heatKernel x 1 y * euclideanNorm (correctedField S a e y) ^ 2
          rw [hy', euclideanNorm_sq_eq])
      have hI0 : 0 ≤ ∫ y, heatKernel x 1 y * euclideanNorm (correctedField S a e y) ^ 2 :=
        integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (sq_nonneg _)
      have hle' : X a * euclideanNorm e ≤ X a :=
        mul_le_of_le_one_right (hX0 a) he.le
      rw [heq, ← Real.sq_sqrt hI0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hle.trans hle') 2
    have hZm' : Measurable (fun a => ∫ y, heatKernel x 1 y * euclideanSq (e + φ.grad a y)) :=
      hZm.of_uncurry_left
    have hZ := (hXos.sq hX0).of_le_ae hZm' hZle
    have h2 := hZ.const_mul (oscWeight_pos hr0 x)
    rw [mul_comm (oscWeight 2 r x) (CE ^ 2)] at h2
    exact h2
  have hθ₂i : Integrable (fun x => CE ^ 2 * oscWeight 2 r x) :=
    (integrable_oscWeight hr0).const_mul _
  have hθ₂ : ∫ x, CE ^ 2 * oscWeight 2 r x = CE ^ 2 * m := by
    rw [integral_const_mul, integral_oscWeight hr0]
  obtain ⟨hI₂, hY₂⟩ := osBound_integral_of_lt_one (P := P) (μ := (volume : Measure (Vec 2)))
    (θ := fun x => CE ^ 2 * oscWeight 2 r x) hq1
    hX₂m (fun x a => mul_nonneg (oscWeight_pos hr0 x).le (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)))
    ((continuous_const.mul (continuous_oscWeight r)).measurable) hθ₂i
    (lt_of_lt_of_eq (by positivity) hθ₂.symm) hX₂
  rw [hθ₂] at hY₂
  /- the large scales -/
  have hX₃m : Measurable (Function.uncurry fun (p : ℝ × Vec 2) (a : CoefficientField 2 Λ) =>
      largeIntegrand r (φ.grad a) p) := by
    have hA : Measurable (fun q : (ℝ × Vec 2) × CoefficientField 2 Λ =>
        ∫ z, heatKernel q.1.2 (Real.sqrt (max q.1.1 1)) z • φ.grad q.2 z) :=
      measurable_integral_heatKernel_smul
        (G := fun (q : (ℝ × Vec 2) × CoefficientField 2 Λ) z => φ.grad q.2 z)
        (hgrad measurable_snd) (measurable_snd.comp measurable_fst)
        (Real.continuous_sqrt.measurable.comp ((measurable_fst.comp measurable_fst).max
          measurable_const))
    have hE : Measurable (fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => expMask 2 r q.1.2) :=
      (continuous_expMask r).measurable.comp (measurable_snd.comp measurable_fst)
    have hAN : Measurable (fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => euclideanNorm
        (∫ z, heatKernel q.1.2 (Real.sqrt (max q.1.1 1)) z • φ.grad q.2 z)) :=
      measurable_euclideanNorm.comp hA
    show Measurable fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => expMask 2 r q.1.2 *
      euclideanNorm (∫ z, heatKernel q.1.2 (Real.sqrt (max q.1.1 1)) z • φ.grad q.2 z) ^ 2
    exact hE.mul (hAN.pow_const 2)
  have hX₃ : ∀ p : ℝ × Vec 2, OsBound P (fun a => largeIntegrand r (φ.grad a) p) q
      (Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2) := by
    intro p
    have hmax : 1 ≤ max p.1 1 := le_max_right _ _
    have hρ : 1 ≤ Real.sqrt (max p.1 1) := Real.one_le_sqrt.mpr hmax
    obtain ⟨-, hGp⟩ := hG P hP S e he p.2 (Real.sqrt (max p.1 1)) hρ
    have h1 := ((hGp.osBound_of_measurable (measurable_euclideanNorm_integral_heatKernel_grad φ _
      _)).sq fun a => euclideanNorm_nonneg _).const_mul (oscWeight_pos hr0 p.2)
    have hmeas : Measurable (fun a => largeIntegrand r (φ.grad a) p) :=
      hX₃m.of_uncurry_left
    have hle : ∀ a, largeIntegrand r (φ.grad a) p ≤ oscWeight 2 r p.2 * euclideanNorm
        (∫ y, heatKernel p.2 (Real.sqrt (max p.1 1)) y • φ.grad a y) ^ 2 := fun a =>
      mul_le_mul_of_nonneg_right (expMask_le_oscWeight hr0 p.2) (sq_nonneg _)
    have h2 := h1.of_le hmeas hle
    have hs : Real.sqrt (max p.1 1) ^ 2 = max p.1 1 := Real.sq_sqrt (by linarith)
    have hsq : (Cg * (Real.sqrt (max p.1 1))⁻¹) ^ 2 = Cg ^ 2 / max p.1 1 := by
      rw [mul_pow, inv_pow, hs, div_eq_mul_inv]
    have hθ : oscWeight 2 r p.2 * (Cg * Real.sqrt (max p.1 1) ^ (-((2 : ℕ) : ℝ) / 2)) ^ 2 =
        Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2 := by
      rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, hsq]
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
      Cg ^ 2 * (2 * Real.log r) * m := by
    rw [largeMeasure, integral_prod_mul (fun t : ℝ => Cg ^ 2 / max t 1) (oscWeight 2 r),
      integral_oscWeight hr0]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t : ℝ => Cg ^ 2 * t⁻¹)
      fun t ht => by simp only [max_eq_left ht.1.le, div_eq_mul_inv]]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hr2,
      integral_inv_of_pos one_pos (by positivity), div_one, Real.log_pow]
    push_cast
    ring
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  obtain ⟨hI₃, hY₃⟩ := osBound_integral_of_lt_one (P := P) (μ := largeMeasure 2 r)
    (θ := fun p => Cg ^ 2 / max p.1 1 * oscWeight 2 r p.2) hq1 hX₃m
    (fun p a => by
      unfold largeIntegrand
      have := (expMask_pos hr0 p.2).le
      positivity)
    ((((continuous_const.div (continuous_id.max continuous_const) fun t =>
        (lt_of_lt_of_le one_pos (le_max_right t 1)).ne').comp continuous_fst).mul
      ((continuous_oscWeight r).comp continuous_snd)).measurable) hθ₃i
    (lt_of_lt_of_eq (by positivity) hθ₃.symm) hX₃
  rw [hθ₃] at hY₃
  /- (4.135) and (4.6) -/
  have hY0 : ∀ {E : Type} [MeasurableSpace E] {μ : Measure E} {F : E → ℝ}, (∀ x, 0 ≤ F x) →
      0 ≤ ∫ x, F x ∂μ := fun hF => integral_nonneg hF
  have hB₁ := (hY₁.sqrt_of_nonneg fun a => hY0 fun p => by
    unfold firstIntegrand
    have := (expMask_pos hr0 p.1).le
    positivity).const_mul hκ0
  have hB₂ := (hY₂.sqrt_of_nonneg fun a => hY0 fun x =>
    mul_nonneg (oscWeight_pos hr0 x).le (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))).const_mul hκ0
  have hB₃ := osBound_of_le_const (P := P) (X := fun _ => κ) measurable_const hs₁0 hκ0
    (ae_of_all _ fun a => le_rfl)
  have hB₄ := (hY₃.sqrt_of_nonneg fun a => hY0 fun p => by
    unfold largeIntegrand
    have := (expMask_pos hr0 p.2).le
    positivity).const_mul hκ0
  rw [h2q] at hB₁ hB₂ hB₄
  have hB := osBound_add (osBound_add (osBound_add hB₁ hB₂ hs₁1) hB₃ hs₁1) hB₄ hs₁1
  set L : ℝ := Real.sqrt (Real.log r) with hL
  have hℓL : ℓ ≤ L := Real.sqrt_le_sqrt (Real.log_le_log two_pos hr)
  have hscale : κ * Real.sqrt (cq * (Cg ^ 2 * m)) + κ * Real.sqrt (cq * (CE ^ 2 * m)) +
      κ / Real.log 2 ^ s₁⁻¹ + κ * Real.sqrt (cq * (Cg ^ 2 * (2 * Real.log r) * m)) ≤ C₀ * L := by
    have h4 : Real.sqrt (cq * (Cg ^ 2 * (2 * Real.log r) * m)) = a₄ * L := by
      rw [ha₄, hL, ← Real.sqrt_mul (show (0 : ℝ) ≤ cq * (2 * Cg ^ 2 * m) by positivity)]
      congr 1
      ring
    rw [h4, ← ha₁, ← ha₂, ← ha₃]
    have hX0 : 0 ≤ κ * (a₁ + a₂) + a₃ := by positivity
    have hdiv : κ * (a₁ + a₂) + a₃ ≤ (κ * (a₁ + a₂) + a₃) / ℓ * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hℓ0]
      exact mul_le_mul_of_nonneg_left hℓL hX0
    rw [hC₀]
    nlinarith
  have hfin := (hB.mono_scale hscale).mono_exponent hs0 hss₁
  rw [← mul_assoc] at hfin
  refine (hfin.aeOsBound_of_ae_eq (ae_eq_refl _)).of_le_ae
    (Real.continuous_sqrt.measurable.comp_aemeasurable
      (φ.aemeasurable_ballOscillation hΛ.le hr0)) ?_
  filter_upwards [φ.ae_heatCalculusData hΛ.le, hI₁, hI₂, hI₃,
    ae_integrable_heatKernel_mul_euclideanSq_correctorColumn le_rfl hΛ hP S,
    ae_corrector_ae_eq_correctedField_l417 le_rfl hΛ hP S S e] with a Ha h1 h2 h3 hW hcf
  have hZa : ∀ x, Integrable (fun y => heatKernel x 1 y * euclideanSq (e + φ.grad a y)) := by
    intro x
    have hint : ∀ i : Fin 2, Integrable (fun y => heatKernel x 1 y *
        euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)) := fun i =>
      hW i x 1 one_pos
    refine (integrable_heatKernel_mul_euclideanSq_correctedField S x one_pos hint e).congr ?_
    filter_upwards [hcf] with y hy
    have hy' : e + φ.grad a y = correctedField S a e y := hy
    rw [hy']
  have hp := hpath r hr1 (φ.potential a) (φ.grad a) Ha
    (φ.measurable_grad.comp measurable_prodMk_left) e he2 hZa h1 h2 h3
  set Y₁ := ∫ p, firstIntegrand r (φ.grad a) p ∂firstMeasure 2
  set Y₂ := ∫ x, smallIntegrand r (fun y => e + φ.grad a y) x
  set Y₃ := ∫ p, largeIntegrand r (φ.grad a) p ∂largeMeasure 2 r
  have hY₁0 : 0 ≤ Y₁ := hY0 fun p => by
    unfold firstIntegrand
    have := (expMask_pos hr0 p.1).le
    positivity
  have hY₂0 : 0 ≤ Y₂ := hY0 fun x => mul_nonneg (oscWeight_pos hr0 x).le
    (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))
  have hY₃0 : 0 ≤ Y₃ := hY0 fun p => by
    unfold largeIntegrand
    have := (expMask_pos hr0 p.2).le
    positivity
  calc Real.sqrt (⨍ x in ball (0 : Vec 2) r,
        (φ.potential a x - ∫ y, heatKernel 0 r y * φ.potential a y) ^ 2)
      ≤ Real.sqrt (K * (Y₁ + Y₂ + 1 + Y₃)) := Real.sqrt_le_sqrt hp
    _ = κ * Real.sqrt (Y₁ + Y₂ + 1 + Y₃) := Real.sqrt_mul hK.le _
    _ ≤ κ * (Real.sqrt Y₁ + Real.sqrt Y₂ + 1 + Real.sqrt Y₃) := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0.le
        have h12 : 0 ≤ Y₁ + Y₂ := add_nonneg hY₁0 hY₂0
        have h121 : 0 ≤ Y₁ + Y₂ + 1 := by linarith
        calc Real.sqrt (Y₁ + Y₂ + 1 + Y₃) ≤ Real.sqrt (Y₁ + Y₂ + 1) + Real.sqrt Y₃ :=
              sqrt_add_le_add_sqrt h121 hY₃0
          _ ≤ Real.sqrt (Y₁ + Y₂) + Real.sqrt 1 + Real.sqrt Y₃ :=
              add_le_add (sqrt_add_le_add_sqrt h12 zero_le_one) le_rfl
          _ ≤ Real.sqrt Y₁ + Real.sqrt Y₂ + Real.sqrt 1 + Real.sqrt Y₃ :=
              add_le_add (add_le_add (sqrt_add_le_add_sqrt hY₁0 hY₂0) le_rfl) le_rfl
          _ = _ := by rw [Real.sqrt_one]
    _ = κ * Real.sqrt Y₁ + κ * Real.sqrt Y₂ + κ + κ * Real.sqrt Y₃ := by ring

end QSH

end
