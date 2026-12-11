import QuantitativeStochasticHomogenization.AppE.LemmaE8Limit
import QuantitativeStochasticHomogenization.AppE.LemmaE8MassLimit

/-!
# Appendix E: Lemma E.8 — the clauses proved so far for the limit (pole `0`)

Armstrong–Kuusi–Mourrat, Lemma E.8 (AKM.txt 30603-30660) and its proof (AKM.txt 30661-30752).

* `exists_limit_partial`: for `d ⩾ 1`, with constants independent of the coefficient field, the
  limit `u` of Step 1 (`uDelta_limit`) is nonnegative (E.27), solves the equation in
  `(0, ∞) × ℝ^d`, has unit mass (E.29), the Gaussian bound (E.30) for every `α ∈ (0, Λ⁻¹)`, the
  initial value `δ_0` and the limit (E.33). The clauses (E.28), (E.31) and the weak gradient of
  `u(t, ·)` for every `t > 0` are the remaining ones of the body of `lemmaE8_statement` at `y = 0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **The limit of Step 1 with (E.27), (E.29), (E.30) and (E.33)** at the pole `0`, `d ⩾ 1`
(AKM.txt 30661-30752, Steps 1, 2, 4, 5). The constants `Cf α` of (E.30) and `C'f α'` of (E.35)
do not depend on `a`. -/
theorem exists_limit_partial (hd : 1 ≤ d) {Λ γ₃ CE : ℝ} (hΛ : 1 ≤ Λ)
    (hCD : cauchyDirichletBall_existence_statement d Λ) (hγ₃ : 0 < γ₃)
    (hC : propositionE3_balls_inner d Λ γ₃ CE) (hAA : localArzelaAscoli_statement d)
    (hWL : weakL2Compactness_statement d Λ) :
    ∃ Cf C'f : ℝ → ℝ, ∀ a : CoefficientField d Λ, ∃ (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k)
      (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0))
      (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
      Tendsto δs atTop (𝓝 0) ∧ (∀ k, δs k ≤ 1 / 2) ∧
      (∀ α' ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ k, IsUDelta Λ α' (C'f α') (hδs k) a (us k)) ∧
      (∀ k, ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) (1 / δs k) →
        (us k).toFun z = 0 ∧ (us k).grad z = 0) ∧
      (∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
        TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K) ∧
      ContinuousOn u (univ ×ˢ Ioi 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) ∧
      (∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ : ℝ, 0 < t₀ →
        ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq (Du z)) ≤
          liminf (fun k => ∫⁻ z in U ×ˢ Icc t₀ t₁, ENNReal.ofReal (euclideanSq ((us k).grad z)))
            atTop) ∧
      -- (E.27)
      (∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z) ∧ IsHalfSpaceParabolicSolution a u Du ∧
      HasInitialDirac u 0 ∧
      (∀ t : ℝ, 0 < t →
        -- (E.29)
        ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 ∧
        -- (E.30)
        ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ x : Vec d,
          |u (x, t)| ≤ Cf α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t))) ∧
      -- (E.32)–(E.33)
      ∀ (f : Vec d → ℝ) (k : ℝ), 0 < k → Integrable f volume →
        Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - 0))) volume →
        Tendsto (fun h => ⨍ x in ball 0 h, |f x - f 0|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun t => ∫ x, u (x, t) * f x) (𝓝[>] 0) (𝓝 (f 0)) := by
  have hΛ0 : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  have hα₀ : Λ⁻¹ / 2 ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by linarith⟩
  obtain ⟨C, hC0, C', hlim⟩ := uDelta_limit hd hCD hγ₃ hC hAA hWL hα₀
  have hE30 : ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ K : ℝ, ∀ (δs : ℕ → ℝ) (hδs : ∀ k, 0 < δs k),
      Tendsto δs atTop (𝓝 0) → ∀ (a : CoefficientField d Λ)
        (us : ∀ k, PDE.ParH1Function (ball (0 : Vec d) (1 / δs k)) (Ici 0)),
      (∀ k, IsUDelta Λ ((α + Λ⁻¹) / 2) (C' ((α + Λ⁻¹) / 2)) (hδs k) a (us k)) →
      ∀ u : Vec d × ℝ → ℝ,
      (∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K →
        TendstoUniformlyOn (fun k => HolderRep.holderRep (us k).toFun) u atTop K) →
      ∀ (x : Vec d) (t : ℝ), 0 < t →
        |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x / (4 * t))) :=
    fun α hα => E30_limit hγ₃ hC hα.1 (by linarith [hα.2])
  choose! Kf hKf using hE30
  refine ⟨Kf, C', fun a => ?_⟩
  obtain ⟨δs, hδs, us, u, Du, hl, hδ2, hU, hU', hext, hconv, hcont, hsol, hgr, hen⟩ := hlim a
  have hnn := limit_nonneg hΛ hγ₃ hC hα₀.1 δs hδs hl a us hU u hconv
  have hmass : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 := fun t ht =>
    limit_mass hΛ hγ₃ hC hα₀.1 hC0 δs hδs hl hδ2 a us hU u hconv hcont hnn ht
  have hbd : ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ Kf α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t)) := by
    intro α hα t ht x
    have hmem : (α + Λ⁻¹) / 2 ∈ Ioo (0 : ℝ) Λ⁻¹ :=
      ⟨by linarith [hα.1, hα.2], by linarith [hα.2]⟩
    have h := hKf α hα δs hδs hl a us (fun k => hU' _ hmem k) u hconv x t ht
    rw [sub_zero, show -α * euclideanSq x / (4 * t) = -(α * euclideanSq x / (4 * t)) by ring]
    exact h
  have hu0 : ∀ t : ℝ, 0 < t → ∀ x, 0 ≤ u (x, t) := fun t ht x => hnn (x, t) ht
  have hum : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (fun x => u (x, t)) volume := fun t ht =>
    (hcont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => ⟨mem_univ _, ht⟩).aestronglyMeasurable
  refine ⟨δs, hδs, us, u, Du, hl, hδ2, hU', hext, hconv, hcont, hgr, hen, hnn, hsol,
    hasInitialDirac_of_gaussian hα₀.1 hu0 hum hmass (hbd _ hα₀), fun t ht =>
      ⟨hmass t ht, fun α hα x => hbd α hα t ht x⟩, fun f _ _ hf _ hleb => ?_⟩
  exact tendsto_integral_mul_of_gaussian hα₀.1 hu0 hum hmass (hbd _ hα₀) hf hleb

end E8

end QSH
