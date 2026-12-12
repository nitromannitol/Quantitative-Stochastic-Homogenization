import QuantitativeStochasticHomogenization.Ch09.Sec02.HeatKernelGreen
import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectors

/-!
# (8.76) for the data of Section 9.2 from Theorem 8.20, and Lemma 9.18 with Theorem 8.20 as input

Library bridge (no book step): (8.76) of Theorem 8.20 (AKM.txt 20707-20713) for the data of
Section 9.2; inputs open (`theorem_8_20_statement`, team B; Proposition E.1).

`greenScale_8_76_of` derives `greenScale_8_76` (`Ch09/Sec02/Lemma918Of.lean`) from
`theorem_8_20_statement` (`Ch08/Sec06/Statements.lean`) and `propositionE1_statement`:
* `Λ = 1`: `greenScale_8_76_one_proved` (`Ch09/Sec02/HeatKernelGreen.lean`, `a = Id`);
* `Λ > 1`: Theorem 8.20 at `σ := τ`, with the Nash–Aronson constant `CA` of Proposition E.1
  (`Lemma918Bridges.green_gaussian_bound`), homogenization data with continuous corrector
  potentials (`homogenizationDataExists_continuous`), the Green family of the data
  (`Lemma918Bridges.green_hypotheses_of_data`) and its semigroup property
  (`Lemma918Bridges.green_semigroup_integrable`); the conclusion is the last conjunct (8.76) of
  Theorem 8.20, with `gaussianDecay` written out.

`lemma_9_18_of_8_20` is `lemma_9_18_of` with this input and `parabolicGreenFunction_unique`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open Lemma918Bridges

/-- **(8.76) for the data of Section 9.2 from Theorem 8.20.** Library bridge (no book step): (8.76)
of Theorem 8.20 for the data of Section 9.2; hypotheses 8.20 and E.1 (both proved: `theorem_8_20`,
`propositionE1_holds`). For `Λ = 1` it is
`greenScale_8_76_one_proved`; for `Λ > 1` it is the last conjunct of `theorem_8_20_statement` at
`σ := τ`, with `CA` the constant of Proposition E.1. -/
theorem greenScale_8_76_of (h820 : theorem_8_20_statement)
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    greenScale_8_76 := by
  intro d hd Λ hΛ
  rcases hΛ.eq_or_lt with h1 | hΛ1
  · subst h1
    exact greenScale_8_76_one_proved
  obtain ⟨δ, hδ, h⟩ := h820 d Λ hd hΛ1
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨C₀, θ, hC₀, -, h'⟩ := h τ hτ.1 hτ.2
  obtain ⟨CA, hCA⟩ := green_gaussian_bound (hE1 d hd Λ hΛ)
  obtain ⟨C, hCpos, hmain⟩ := h' CA
  refine ⟨C₀, hC₀, C, hCpos, fun P G DxG DyG hdata => ?_⟩
  obtain ⟨S, hS⟩ := homogenizationDataExists_continuous d hd Λ hΛ1 P hdata.law
  obtain ⟨hgreen, hgrad⟩ := green_hypotheses_of_data hdata
  obtain ⟨Y, hYm, hYc, hYos, -, -, hY⟩ := hmain P hdata.law S G DxG DyG (fun e => (hS e).2)
    hgreen hgrad (fun a => green_semigroup_integrable (by omega) a (hgreen a))
    (fun a α h0 h1 t ht x y => hCA a _ _ _ (hgreen a) α h0 h1 t ht x y)
  refine ⟨Y, hYm, hYc, hYos, fun α hα => ?_⟩
  filter_upwards [hY α hα.1 hα.2] with a ha x y t ht hmin
  have hb := (ha x y t ht).2.2.2 hmin
  rw [gaussianDecay, show -(α * euclideanSq (x - y)) = -α * euclideanSq (x - y) by ring,
    ← mul_assoc] at hb
  exact hb

/-- **Lemma 9.18 with Theorem 8.20 as input**: `lemma_9_18_of` with (8.76) from
`greenScale_8_76_of` and the uniqueness `parabolicGreenFunction_unique`. Library bridge (no book
step); inputs open: `theorem_8_20_statement` (team B), Lemma 9.15, (9.70), Proposition E.1. -/
theorem lemma_9_18_of_8_20 (h820 : theorem_8_20_statement)
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ)
    (h915 : lemma_9_15_statement) (h970 : estimate_9_70_statement) :
    lemma_9_18_statement :=
  lemma_9_18_of (greenScale_8_76_of h820 hE1) h915 h970 hE1
    (fun d _ Λ _ => parabolicGreenFunction_unique d Λ)

end QSH
