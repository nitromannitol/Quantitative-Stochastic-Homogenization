import QuantitativeStochasticHomogenization.AppE.PropositionE3TruncInitial
import QuantitativeStochasticHomogenization.AppE.PropositionE3Linfty
import QuantitativeStochasticHomogenization.AppE.PropositionE3Of

/-!
# Proposition E.3

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289, statement 30267–30287,
proof 30288–30289, with errata E3-r and E3-gamma). Filled gap: the book proves E.3 in one sentence
by the parabolic De Giorgi–Nash–Moser theory. `propositionE3_of` (AppE/PropositionE3Of.lean)
derives E.3 from the named hypothesis `PropositionE3Inputs`; here the inputs are proved:

* the exterior density of `Ω = U × (t₀, t₁)`, `exteriorDensity_of_isLipschitzDomain`, with
  `η = e3Eta d U`;
* the weak Harnack inequality for the truncations of `u` and of `-u`,
  `E3.truncationWeakHarnack_holds` (AppE/PropositionE3TruncHarnack.lean and
  AppE/PropositionE3TruncInitial.lean), for `ψ` and `-ψ`, continuous and bounded since they are
  in `C^{0,β}_par`;
* the local `L^∞` bound, `localLinftyBound_holds` (AppE/PropositionE3Linfty.lean).

For `d = 0` the radii `0 < ρ ≤ diam U = 0` are empty (`e3Diam_dim_zero`); for `d ≥ 1` and
`Λ < 1` there is no coefficient field.

CORRESPONDENCE: Proposition E.3 (AKM.txt 30267–30289) is `propositionE3_holds`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `TruncationWeakHarnack` with a larger constant. -/
theorem truncationWeakHarnack_mono {Ω : Set (Vec d × ℝ)} {u ψ : Vec d × ℝ → ℝ}
    {T ρ₀ η C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (h : TruncationWeakHarnack Ω u ψ T ρ₀ η C) : TruncationWeakHarnack Ω u ψ T ρ₀ η C' := by
  intro z hz ρ hρ k M halt hkM hM hLW
  filter_upwards [h z hz ρ hρ k M halt hkM hM hLW] with w hw
  have : (M - k) / C' ≤ (M - k) / C := div_le_div_of_nonneg_left (by linarith) hC hCC
  linarith

/-- **The inputs of Proposition E.3 hold** (`PropositionE3Inputs d Λ`): the exterior density,
the weak Harnack inequality for the truncations of `u` and `-u`, and the local `L^∞` bound. -/
theorem propositionE3Inputs_holds (d : ℕ) (Λ : ℝ) : PropositionE3Inputs d Λ := by
  intro U hUL hb
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1 / 2, 2, 0, by norm_num, le_rfl, le_rfl, le_rfl, fun t₀ t₁ _ =>
      ⟨?_, fun β _ a ψ u _ _ _ => ⟨?_, ?_, ?_⟩⟩⟩ <;>
    · intro z _ ρ hρ
      rw [e3Diam_dim_zero] at hρ
      exact absurd hρ.2 (not_le.2 hρ.1)
  have hd1 : 1 ≤ d := hd
  have hη := e3Eta_pos (d := d) U
  have hη2 := e3Eta_le_half (d := d) U
  by_cases hΛ : 1 ≤ Λ
  · obtain ⟨C₁, hC₁, hW⟩ := E3.truncationWeakHarnack_holds (Λ := Λ) hd1 hΛ hη
    obtain ⟨C₂, hC₂, hL⟩ := localLinftyBound_holds hd1 hΛ
    refine ⟨e3Eta d U, max 2 C₁, C₂, hη, hη2, le_max_left _ _, hC₂.le, fun t₀ t₁ _ =>
      ⟨exteriorDensity_of_isLipschitzDomain hUL hb t₀ t₁ _, fun β _ a ψ u hψ hu hD =>
        ⟨?_, ?_, hL a U hUL hb t₀ t₁ β ψ u hψ hu hD _⟩⟩⟩
    · exact truncationWeakHarnack_mono hC₁ (le_max_right _ _)
        (hW ψ u a hUL hb hψ.1 (exists_abs_le_of_isParabolicHolder hψ) hu hD _)
    · have hD' : IsParabolicDirichletZero U t₀ t₁
          (fun z => (E3.negParH1 u).toFun z - (E3.negParH1 ψ).toFun z)
          (fun z => (E3.negParH1 u).grad z - (E3.negParH1 ψ).grad z) := by
        have e1 : (fun z => (E3.negParH1 u).toFun z - (E3.negParH1 ψ).toFun z) =
            fun z => -(u.toFun z - ψ.toFun z) := funext fun z => by
          simp only [E3.negParH1]; ring
        have e2 : (fun z => (E3.negParH1 u).grad z - (E3.negParH1 ψ).grad z) =
            fun z => -(u.grad z - ψ.grad z) := funext fun z => by
          simp only [E3.negParH1]; rw [neg_sub_neg, neg_sub]
        rw [e1, e2]
        exact E3.isParabolicDirichletZero_neg hD
      obtain ⟨M, hM⟩ := exists_abs_le_of_isParabolicHolder hψ
      have hW' := hW (E3.negParH1 ψ) (E3.negParH1 u) a hUL hb hψ.1.neg
        ⟨M, fun z hz => by
          rw [show (E3.negParH1 ψ).toFun z = -ψ.toFun z from rfl, abs_neg]; exact hM z hz⟩
        (E3.isParabolicSolution_negParH1 a hu) hD' (e3Diam U)
      exact truncationWeakHarnack_mono hC₁ (le_max_right _ _) hW'
  · have : NeZero d := ⟨by omega⟩
    exact ⟨e3Eta d U, 2, 0, hη, hη2, le_rfl, le_rfl, fun t₀ t₁ _ =>
      ⟨exteriorDensity_of_isLipschitzDomain hUL hb t₀ t₁ _, fun β _ a =>
        absurd (one_le_of_coefficientField a) hΛ⟩⟩

/-- **Proposition E.3** (AKM.txt 30267–30289, with errata E3-r and E3-gamma):
`propositionE3_of` applied to `propositionE3Inputs_holds`. -/
theorem propositionE3_holds (d : ℕ) (Λ : ℝ) : propositionE3_statement d Λ :=
  propositionE3_of d Λ (propositionE3Inputs_holds d Λ)

end QSH
