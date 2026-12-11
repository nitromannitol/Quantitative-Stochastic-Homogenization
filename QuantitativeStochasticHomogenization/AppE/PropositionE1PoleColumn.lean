import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleEnergy

/-!
# Proposition E.1, (E.9): Lemma E.4 for `P(·, ·, z)`

Step 2 of the proof of Proposition E.1 (AKM.txt 30809-30810): "by (E.3),
`∇_yP(t, x, y) = ∇ₓP(t, y, x)`. Thus, applying E.4 once more ...". For each `z`,
`(x, s) ↦ P(s, x, z)` is the column of pole `z` (`isHalfSpaceParabolicSolution_green_fst`), with
spatial gradient `∇ₓP(s, x, z)`, and Lemma E.4 applies to it (`lintegral_gradX_le_E4`). As a
consequence `∇ₓP` is square integrable on bounded sets of `ℝ^d × (0, ∞) × ℝ^d` away from `s = 0`
(`lintegral_gradX_lt_top`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ} {β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ}
  {u : Vec d → Vec d × ℝ → ℝ} {Du : Vec d → Vec d × ℝ → Vec d}

/-- **`(x, s) ↦ P(s, x, z)` solves**, with gradient `∇ₓP(s, x, z)` (AKM.txt 30807: "by (E.3),
`∇_yP(t, x, y) = ∇ₓP(t, y, x)`"): it is the column of pole `z`. -/
theorem isHalfSpaceParabolicSolution_green_fst (hE : ∀ y, E8Column β C a y (u y) (Du y))
    (z : Vec d) :
    IsHalfSpaceParabolicSolution a (u z) (fun q : Vec d × ℝ => gradX u q.2 q.1 z) := by
  refine isHalfSpaceParabolicSolution_congr (hE z).solves (fun _ _ => rfl) ?_ fun t ht => ?_
  · exact measurable_gradY_comp hE (f := fun q : Vec d × ℝ => (q.2, z, q.1)) (by fun_prop)
  · filter_upwards [gradY_ae_eq hE ht z] with w hw
    exact hw

/-- **Lemma E.4 for `P(·, ·, z)`** (AKM.txt 30808-30809, "applying E.4 once more"): for `ε > 0`,
`σ' ∈ (0, 1)` there is `K` with, for `εR² < T`,
`∫_{B_{σ'R}(c) × (T - εσ'R², T)} |∇ₓP(s, x, z)|² ≤ K R⁻² ∫_{B_R(c) × (T - εR², T)} P(s, x, z)²`. -/
theorem lintegral_gradX_le_E4 (Λ : ℝ) {ε σ' : ℝ} (hε : 0 < ε) (hσ' : 0 < σ') (hσ'1 : σ' < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {β : ℝ} {C : ℝ → ℝ} (a : CoefficientField d Λ)
      (u : Vec d → Vec d × ℝ → ℝ) (Du : Vec d → Vec d × ℝ → Vec d),
      (∀ y, E8Column β C a y (u y) (Du y)) → ∀ (z c : Vec d) (T R : ℝ), 0 < R → ε * R ^ 2 < T →
        ∫⁻ q in ball c (σ' * R) ×ˢ Ioo (T - ε * σ' * R ^ 2) T,
            ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) ≤
          ENNReal.ofReal (K / R ^ 2) *
            ∫⁻ q in ball c R ×ˢ Ioo (T - ε * R ^ 2) T, ENNReal.ofReal (green u q.2 q.1 z ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := lintegral_grad_le_E4 (d := d) Λ hε hσ' hσ'1
  refine ⟨K, hK0, fun a u Du hE z c T R hR hT => ?_⟩
  refine (hK a _ _ (isHalfSpaceParabolicSolution_green_fst hE z) c T R hR hT).trans (le_of_eq ?_)
  congr 1
  refine setLIntegral_congr_fun (measurableSet_cylinder c T R _) fun q hq => ?_
  have hq0 : 0 < q.2 := by have := hq.2.1; linarith
  rw [green_of_pos hq0]

/-- **`∇ₓP` is square integrable on bounded sets away from `s = 0`**: for `0 < t₀ < t₁`,
`∫_{B_{ρ₂}(c₂)} ∫_{B_{ρ₁}(c₁) × (t₀, t₁)} |∇ₓP(s, x, z)|² < ∞`. Lemma E.4 for `P(·, ·, z)`
(`lintegral_gradX_le_E4`) and the bound `|P(s, ·, ·)| ≤ C' s^{-d/2}`. -/
theorem lintegral_gradX_lt_top (hE : ∀ y, E8Column β C a y (u y) (Du y)) (c₁ c₂ : Vec d)
    {ρ₁ : ℝ} (ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) :
    ∫⁻ z in ball c₂ ρ₂, ∫⁻ q in ball c₁ ρ₁ ×ˢ Ioo t₀ t₁,
        ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) < ⊤ := by
  have ht₁ : 0 < t₁ := ht₀.trans ht₀₁
  set σ' : ℝ := 1 - t₀ / (2 * t₁) with hσ'
  have hq : t₀ / (2 * t₁) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hq0 : 0 < t₀ / (2 * t₁) := by positivity
  have hσ'0 : 0 < σ' := by linarith
  have hσ'1 : σ' < 1 := by linarith
  set R : ℝ := ρ₁ / σ' with hR
  have hR0 : 0 < R := div_pos hρ₁ hσ'0
  set ε : ℝ := (t₁ - t₀) / (σ' * R ^ 2) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεR : ε * R ^ 2 = (t₁ - t₀) / σ' := by
    rw [hε]; field_simp
  have hT : ε * R ^ 2 < t₁ := by
    rw [hεR, div_lt_iff₀ hσ'0, hσ']
    have : t₁ * (t₀ / (2 * t₁)) = t₀ / 2 := by field_simp
    nlinarith
  have hin1 : σ' * R = ρ₁ := by rw [hR]; field_simp
  have hin2 : t₁ - ε * σ' * R ^ 2 = t₀ := by
    rw [show ε * σ' * R ^ 2 = σ' * (ε * R ^ 2) by ring, hεR]; field_simp; ring
  obtain ⟨K, hK0, hK⟩ := lintegral_gradX_le_E4 (d := d) Λ hε0 hσ'0 hσ'1
  obtain ⟨C', hC'0, hC'⟩ := exists_green_le hE
  set s₀ : ℝ := t₁ - ε * R ^ 2 with hs₀
  have hs₀0 : 0 < s₀ := by linarith
  set B : ℝ := C' * s₀ ^ (-(d : ℝ) / 2) with hB
  have hbound : ∀ z, ∫⁻ q in ball c₁ ρ₁ ×ˢ Ioo t₀ t₁,
      ENNReal.ofReal (euclideanSq (gradX u q.2 q.1 z)) ≤
        ENNReal.ofReal (K / R ^ 2) * (ENNReal.ofReal (B ^ 2) *
          volume (ball c₁ R ×ˢ Ioo (t₁ - ε * R ^ 2) t₁)) := by
    intro z
    have h := hK a u Du hE z c₁ t₁ R hR0 hT
    rw [hin1, hin2] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_cylinder c₁ t₁ R _) fun q hq => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hqs : s₀ < q.2 := hq.2.1
    have hq0 : 0 < q.2 := hs₀0.trans hqs
    have h1 := hC' q.2 hq0 q.1 z
    have h2 : q.2 ^ (-(d : ℝ) / 2) ≤ s₀ ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hs₀0 hqs.le (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have h3 : |green u q.2 q.1 z| ≤ B := h1.trans (mul_le_mul_of_nonneg_left h2 hC'0)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hvol : volume (ball c₁ R ×ˢ Ioo (t₁ - ε * R ^ 2) t₁) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_ball_ne_top' c₁ R) (by simp)
  calc _ ≤ ∫⁻ z in ball c₂ ρ₂, ENNReal.ofReal (K / R ^ 2) * (ENNReal.ofReal (B ^ 2) *
          volume (ball c₁ R ×ˢ Ioo (t₁ - ε * R ^ 2) t₁)) := lintegral_mono fun z => hbound z
    _ = _ := setLIntegral_const _ _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ (volume_ball_lt_top c₂ ρ₂)
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hvol))

end PropositionE1

end QSH
