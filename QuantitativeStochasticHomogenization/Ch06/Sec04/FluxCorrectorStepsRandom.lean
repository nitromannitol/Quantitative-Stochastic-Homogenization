import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorStep0
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Step4

/-!
# Proposition 6.2, (6.16): the heat identity and the random bounds of Steps 2–4

Armstrong–Kuusi–Mourrat, Sections 6.1 and 4.7. The proof of (6.16) mirrors Proposition 4.27
(p. 250). The heat identity uses the weak gradient of the `(0, 1)` flux-corrector
entry in the adapted frame. The random estimates (4.154), (4.157) and (4.159) apply the
field-parametric bounds to this entry's gradient, with the negative-Sobolev bound supplied by
`p616_step2_field`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-- Departure from the printed proof (erratum E-4.27-S6), item 2: (4.150^ā) for `S_{e,12}` (mirror of
`p427_ae_formula_4_150`; the deterministic `p427_integral_adaptedHeat_sub_eq` reused, heat
calculus from `FluxCorrector.ae_heatCalculusData` at the entry `(0, 1)`). -/
theorem p616_ae_formula_4_150 :
  ∀ Λ : ℝ, 1 ≤ Λ → ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
    ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
    ∀ U : Mat 2, U.transpose * U = 1 → ∀ lam : Fin 2 → ℝ, (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
    ∀ A : Mat 2, (∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
    ∀ᵐ a ∂P, ∀ r R : ℝ, 0 < r → r ≤ R →
      (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) *
          S.potential a y 0 1) -
          ∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (R ^ 2) (0 - y) *
            S.potential a y 0 1 =
        ∫ y, dot (A *ᵥ gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y)
          (S.grad a 0 1 y) := by
  intro Λ hΛ P hP e he φ S U hU lam hlam A hA
  filter_upwards [S.ae_heatCalculusData le_rfl hΛ hP he] with w hw r R hr hrR
  have h := hw 0 1
  exact p427_integral_adaptedHeat_sub_eq hU hΛ hlam hA hr hrR h.weak_gradient
    ⟨h.aestronglyMeasurable, fun t ht x => h.integrable_abs ht x⟩
    (fun k => ⟨h.aestronglyMeasurable_grad k, fun t ht x => h.integrable_grad t ht x k⟩)

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.154^ā) per term for the `G^ā` term,
`S_e` form (instance of `p427_step2_term_of_field`). Filled gap: the printed (4.154) is for `H`,
and Step 7 uses the same bound for `G` (as in `p427_step2_term_of_field`, for (6.16)). -/
theorem p616_step2_term :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ K : ℝ,
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ) (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ ρ : ℝ, 1 ≤ ρ →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)|) s θ := by
  intro Λ hΛ s hs0 hs2 η a b ha hη h0 h1 K
  obtain ⟨C₀, hC₀, hF'⟩ := p616_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step2_term_of_field (s := s) hΛ ha hη h0 h1 K hC₀
  exact ⟨θ, hθ, fun P hP H e he φ S =>
    h P hP H (fun w x => S.grad w 0 1 x) (hF' P hP e he φ S)⟩

/-- Departure from the printed proof (erratum E-4.154-scale): Proposition 4.27, Step 2 (p. 183). The
printed reduction "by (4.149) it suffices that `‖η_k∇H‖_{H²(B_r)} ⩽ C r^{−3}
exp(−(r2^k)²/(CR²))`" fails for k ⩾ 1: `η_k∇H` is supported in `B_{r2^k}`, not `B_r`, and (4.149)
at `L = r2^k` turns the bound `r^{−3}` into `O_s(C 2^{3k} exp(…))`, which does not give (4.154)
or the tail k > k* of Step 4. Same steps at the scale `r2^k`: on `A_k`,
`|∇^m H| ⩽ C (r2^k)^{−m} exp(−(r2^k)²/(CR²))` (the printed time integral, bounded with
`|x| ⩾ r2^{k−2}` over `(0, ∞)`), hence (4.155) with `(r2^k)^{−(m+1)}`,
`‖η_k∇H‖_{H̲²(B_{r2^k})} ⩽ C (r2^k)^{−3} exp(…)`, and (4.154) as printed. k = 0 is as printed.
(extended to (6.16))

Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.154^ā) for the `H^ā` terms, `S_e` form,
(4.149^S) in place of (4.149) (instance of `p427_step2_heat_term_of_field`). -/
theorem p616_step2_heat_term :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ K : ℝ,
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ) (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R : ℝ, 0 < r → r ≤ R → ∀ ρ : ℝ, 1 ≤ ρ →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (H.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
              (S.grad w 0 1 x)|) s
            (θ * Real.exp (-c * (ρ / R) ^ 2)) := by
  intro Λ hΛ s hs0 hs2 η a b ha hη h0 h1 K
  obtain ⟨C₀, hC₀, hF'⟩ := p616_step2_field hΛ hs0 hs2
  obtain ⟨θ, c, hθ, hc, h⟩ := p427_step2_heat_term_of_field (s := s) hΛ ha hη h0 h1 K hC₀
  exact ⟨θ, c, hθ, hc, fun P hP H e he φ S =>
    h P hP H (fun w x => S.grad w 0 1 x) (hF' P hP e he φ S)⟩

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.154^ā) at `k = 0`, the ball piece,
`S_e` form (instance of `p427_step2_ball_term_of_field`). -/
theorem p616_step2_ball_term :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 → ∀ K : ℝ,
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ) (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R : ℝ, 1 ≤ r → r ≤ R →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (p427PartCutoff r 0) x *
            dot (H.homogenized *ᵥ gradient (p427AdaptedHeatPotential Q r R) x)
              (S.grad w 0 1 x)|) s θ := by
  intro Λ hΛ s hs0 hs2 K
  obtain ⟨C₀, hC₀, hF'⟩ := p616_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step2_ball_term_of_field (s := s) hΛ K hC₀
  exact ⟨θ, hθ, fun P hP H e he φ S =>
    h P hP H (fun w x => S.grad w 0 1 x) (hF' P hP e he φ S)⟩

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.157^ā) per term, `S_e` form (instance of
`p427_step3_term_of_field`). -/
theorem p616_step3_term :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ K : ℝ,
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ) (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ r R ρ : ℝ, 1 ≤ r → r ≤ R → r ≤ ρ →
          r ^ 2 ≤ 4 * (ρ ^ 2 * a) → ρ ≤ 2 * R →
          AEOsBound P (fun w => |∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (H.homogenized *ᵥ (gradient (p427Green Q) x -
              gradient (p427AdaptedHeatPotential Q r R) x)) (S.grad w 0 1 x)|) s
            (θ * ((ρ / r) ^ 3 * Real.exp (-(a / 16) * (ρ / r) ^ 2) + ρ / R)) := by
  intro Λ hΛ s hs0 hs2 η a b ha hη h0 h1 K
  obtain ⟨C₀, hC₀, hF'⟩ := p616_step2_field hΛ hs0 hs2
  obtain ⟨θ, hθ, h⟩ := p427_step3_term_of_field (s := s) hΛ ha hη h0 h1 K hC₀
  exact ⟨θ, hθ, fun P hP H e he φ S =>
    h P hP H (fun w x => S.grad w 0 1 x) (hF' P hP e he φ S)⟩

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: (4.157^ā), the sum of Step 3 over
`k ∈ {1, …, k*}`, `S_e` form (instance of `p427_step3_sum_of_field`). Filled gaps as in
`p427_step3_sum_of_field`, for (6.16): Step 3 sum (geometric summation) and (4.158)
on `A₁` (`estimate_4_158_half_adapted`). -/
theorem p616_step3_sum :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 1 ≤ s → s < 2 → ∀ K : ℝ,
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ) (Q : Mat 2),
        IsUnit Q.det → 1 ≤ |Q.det| → (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) →
        ‖p427MulVecCLM Q⁻¹‖ ≤ K → ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R →
          r * 2 ^ kstar ≤ 2 * R →
          AEOsBound P (fun w => ∑ k ∈ Finset.range kstar,
            |∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
              dot (H.homogenized *ᵥ (gradient (p427Green Q) x -
                gradient (p427AdaptedHeatPotential Q r R) x)) (S.grad w 0 1 x)|) s θ := by
  intro Λ hΛ s hs1 hs2 K
  obtain ⟨C₀, hC₀, hF'⟩ := p616_step2_field hΛ (by linarith) hs2
  obtain ⟨θ, hθ, h⟩ := p427_step3_sum_of_field hΛ hs1 K hC₀
  exact ⟨θ, hθ, fun P hP H e he φ S =>
    h P hP H (fun w x => S.grad w 0 1 x) (hF' P hP e he φ S)⟩

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3: **(4.159^ā) for the flux corrector**.
The random field in `p427_step4_random_of_field` is `∇S_{e,12}`. Its Gaussian integrability
and joint measurability follow from the flux-corrector heat calculus. -/
theorem p616_step4_random {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec 2), euclideanNorm e = 1 →
      ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 →
      (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (H.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
      ∀ Q : Mat 2, Q = p427FrameRoot U lam → IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ (r R : ℝ) (kstar : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ kstar → r * 2 ^ kstar ≤ 2 * R →
        AEOsBound P (fun w => |(∫ x, dot (H.homogenized *ᵥ
            gradient (p427AdaptedHeatPotential Q r R) x) (S.grad w 0 1 x)) -
          ∑ k ∈ Finset.range kstar, ∫ x, p427Cutoff Q (p427PartCutoff r (k + 1)) x *
            dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)|) s θ := by
  obtain ⟨C₀, hC₀, hF⟩ := p616_step2_field hΛ (by linarith) hs2
  obtain ⟨θ, hθ, h⟩ := p427_step4_random_of_field hΛ hs1 K hC₀
  refine ⟨θ, hθ, fun P hP H e he φ S => ?_⟩
  have hGaussian : ∀ᵐ w ∂P, ∀ k, GaussianIntegrable (fun x => S.grad w 0 1 x k) := by
    filter_upwards [S.ae_heatCalculusData le_rfl hΛ.le hP he] with w hw k
    exact ⟨(hw 0 1).aestronglyMeasurable_grad k,
      fun t ht x => (hw 0 1).integrable_grad t ht x k⟩
  exact h P hP H (fun w x => S.grad w 0 1 x) (hF P hP e he φ S)
    hGaussian (S.measurable_grad 0 1)

end QSH
