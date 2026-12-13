import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem816Green
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Proved
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GreenInputs

/-!
# Theorem 8.16 for `G = ellipticGreenOf P` with (E.8) and the `d = 2` Hölder input discharged

Armstrong–Kuusi–Mourrat, Section 8.5, Theorem 8.16 (AKM.txt 20070-20090), for the elliptic Green
function `G = ellipticGreenOf P` as in `Theorem816Green.lean`. Two of the named inputs of
`theorem_8_16_ellipticGreenOf` and `theorem_8_16_ellipticGreenOf_two` hold for every parabolic
Green function, and are discharged here:

* (E.8) of Proposition E.1 (AKM 30198-30237), `GreenGradientEnergyBound DxP DyP α₂ K₂` with
  `0 ≤ K₂`, `0 < α₂`: `greenGradientEnergyBound_of_propositionE1 propositionE1_holds`
  (`Ch08/Sec06/Theorem820GreenInputs.lean`) at `α₂ = (2Λ)⁻¹ ∈ (0, Λ⁻¹)`, `K₂ = CE α₂`;
* for `d = 2`, the oscillation of `P` on backward cylinders `NashHolderOscillationPar P γp Kp`
  (AKM 20222-20229, from (8.47) and Nash's Hölder estimate, Proposition E.3):
  `nashHolderOscillationPar_two_of_pos`, the form of `nashHolderOscillationPar_two`
  (`Ch08/Sec06/Theorem820Proved.lean`) for every `Λ > 0`, hence for every `Λ ≥ 1`.

The exponents and constants `α₂`, `K₂`, `γp`, `Kp` depend on `Λ` only; they are chosen before the
coefficient field, and the constant `C` is that of `theorem_8_16`. The open inputs that remain
named hypotheses are those listed in `Theorem816Green.lean`: `GreenGradJointMeasurable DxP`,
`GreenMixedJointMeasurable DDP`, `MixedTimeSq DxP DDP x` and `MixedTimeWeighted DxP x` for a.e.
`x`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- **The parabolic Hölder oscillation of the Green function in `d = 2`, for every `Λ > 0`**
(AKM 20222-20229): b24 (`greenHolderGain_statement 2 Λ`, from Proposition E.3 on balls,
`propositionE3_balls_holds`) at `α = (2Λ)⁻¹ ∈ (0, Λ⁻¹)`, with exponent `γ`, gives
`NashHolderOscillationPar P (γ/2) (max (C α) 0)` for every parabolic Green function `P`
(`nashHolderOscillationPar_of_holderGain`). The proof of `nashHolderOscillationPar_two`, which
uses `1 < Λ` only through `0 < Λ`. -/
theorem nashHolderOscillationPar_two_of_pos :
    ∀ Λ : ℝ, 0 < Λ → ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField 2 Λ)
      (P : ℝ → Vec 2 → Vec 2 → ℝ) (DxP DyP : ℝ → Vec 2 → Vec 2 → Vec 2),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp := by
  intro Λ hΛ0
  obtain ⟨γ, hγ, C, hC⟩ := E8.greenHolderGain_of_E3 (propositionE3_balls_holds 2 Λ)
  have hα : (2 * Λ)⁻¹ ∈ Set.Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  refine ⟨γ / 2, max (C (2 * Λ)⁻¹) 0, by positivity, le_max_right _ _, ?_⟩
  intro a P DxP DyP hP
  exact nashHolderOscillationPar_of_holderGain hP hα.1.le (hC a P DxP DyP hP _ hα)

/-- `(2Λ)⁻¹ ∈ (0, Λ⁻¹)` for `Λ ≥ 1`: the exponent at which (E.8) is used below. -/
private theorem half_inv_mem_Ioo_t816 {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 < (2 * Λ)⁻¹ ∧ (2 * Λ)⁻¹ < Λ⁻¹ := by
  have hΛ0 : 0 < Λ := by linarith
  exact ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩

/-- **Theorem 8.16 for `G = ellipticGreenOf P`, `d ≥ 3`, without (E.8)**: the conclusion of
`theorem_8_16_ellipticGreenOf` (same constant, that of `theorem_8_16`) with its named input (E.8)
(`GreenGradientEnergyBound DxP DyP α₂ K₂`, `0 ≤ K₂`, `0 < α₂`) discharged by
`greenGradientEnergyBound_of_propositionE1 propositionE1_holds` at `α₂ = (2Λ)⁻¹` (AKM
30198-30237). Open inputs (named hypotheses): the joint measurability of `∇ₓP` and `∇_y∇ₓP`,
`MixedTimeSq` and `MixedTimeWeighted`. -/
theorem theorem_8_16_ellipticGreenOf' (d : ℕ) (Λ α₁ K γ KH CL : ℝ) (hd : 2 < d) (hΛ : 1 ≤ Λ)
    (hα₁ : 0 < α₁) (hK : 0 < K) (hγ : 0 < γ) (hKH : 0 < KH) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d)
      (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → NashHolderOscillation P γ KH →
      GreenGradJointMeasurable DxP → GreenMixedJointMeasurable DDP →
      (∀ᵐ x, MixedTimeSq DxP DDP x) → (∀ᵐ x, MixedTimeWeighted DxP x) →
      (∀ x, 1 ≤ X x) → LipschitzEstimateAbove a X CL →
      (∀ x y : Vec d, X x < euclideanNorm (x - y) / 2 →
        ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun x' => greenGradOf DxP x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (greenGradOf DxP x' y)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
      (∀ x y : Vec d, X y < euclideanNorm (y - x) / 2 →
        ∀ r : ℝ, X y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
          MemLp (fun y' => greenGradOf DxP y' x) 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (greenGradOf DxP y' x)) ≤
            ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) ∧
      ∀ x y : Vec d, max (X x) (X y) < euclideanNorm (x - y) / 4 →
        ∀ r r' : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
          X y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
          MemLp (fun q : Vec d × Vec d => fun i j => greenMixedOf DDP q.1 q.2 i j) 2
            (volume.restrict (ball x r ×ˢ ball y r')) ∧
          setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
              (fun q => matFrobeniusNorm (greenMixedOf DDP q.1 q.2)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ))) := by
  obtain ⟨CE, hCE0, hCE⟩ := greenGradientEnergyBound_of_propositionE1 (propositionE1_holds d Λ)
  obtain ⟨hα₂, hα₂Λ⟩ := half_inv_mem_Ioo_t816 hΛ
  obtain ⟨C, hC, h⟩ := theorem_8_16_ellipticGreenOf d Λ α₁ K γ KH CL hd hΛ hα₁ hK hγ hKH hCL
  refine ⟨C, hC, fun a P DxP DyP DDP X hP hR hNA hH hJ hJM hT hW hX1 hL => ?_⟩
  exact h a P DxP DyP DDP X (2 * Λ)⁻¹ (CE (2 * Λ)⁻¹) hP hR hNA hH
    (hCE a P DxP DyP hP _ hα₂ hα₂Λ) (hCE0 _) hα₂ hJ hJM hT hW hX1 hL

/-- **Theorem 8.16 for `G = ellipticGreenOf P`, `d = 2`, without (E.8) and without the parabolic
Hölder input, for every `Λ ≥ 1`**: the conclusion of `theorem_8_16_ellipticGreenOf_two` (same
constant, that of `theorem_8_16`) with its named inputs (E.8) (`GreenGradientEnergyBound DxP DyP
α₂ K₂`, `0 ≤ K₂`, `0 < α₂`) and `NashHolderOscillationPar P γp Kp` discharged:
(E.8) by `greenGradientEnergyBound_of_propositionE1 propositionE1_holds` at `α₂ = (2Λ)⁻¹` (AKM
30198-30237), and the oscillation on backward cylinders by `nashHolderOscillationPar_two_of_pos`
(AKM 20222-20229), with `γp`, `Kp` fixed by `Λ` before the constant. Open inputs (named
hypotheses): the joint measurability of `∇ₓP` and `∇_y∇ₓP`, `MixedTimeSq` and
`MixedTimeWeighted`. -/
theorem theorem_8_16_ellipticGreenOf_two' (d : ℕ) (Λ α₁ K γ KH CL : ℝ) (hd : d = 2)
    (hΛ : 1 ≤ Λ) (hα₁ : 0 < α₁) (hK : 0 < K) (hγ : 0 < γ) (hKH : 0 < KH) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d)
      (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → NashHolderOscillation P γ KH →
      GreenGradJointMeasurable DxP → GreenMixedJointMeasurable DDP →
      (∀ᵐ x, MixedTimeSq DxP DDP x) → (∀ᵐ x, MixedTimeWeighted DxP x) →
      (∀ x, 1 ≤ X x) → LipschitzEstimateAbove a X CL →
      (∀ x y : Vec d, X x < euclideanNorm (x - y) / 2 →
        ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun x' => greenGradOf DxP x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (greenGradOf DxP x' y)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
      (∀ x y : Vec d, X y < euclideanNorm (y - x) / 2 →
        ∀ r : ℝ, X y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
          MemLp (fun y' => greenGradOf DxP y' x) 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (greenGradOf DxP y' x)) ≤
            ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) ∧
      ∀ x y : Vec d, max (X x) (X y) < euclideanNorm (x - y) / 4 →
        ∀ r r' : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
          X y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
          MemLp (fun q : Vec d × Vec d => fun i j => greenMixedOf DDP q.1 q.2 i j) 2
            (volume.restrict (ball x r ×ˢ ball y r')) ∧
          setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
              (fun q => matFrobeniusNorm (greenMixedOf DDP q.1 q.2)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ))) := by
  subst hd
  obtain ⟨CE, hCE0, hCE⟩ := greenGradientEnergyBound_of_propositionE1 (propositionE1_holds 2 Λ)
  obtain ⟨hα₂, hα₂Λ⟩ := half_inv_mem_Ioo_t816 hΛ
  obtain ⟨γp, Kp, hγp, hKp, hpar⟩ := nashHolderOscillationPar_two_of_pos Λ (by linarith)
  obtain ⟨C, hC, h⟩ := theorem_8_16_ellipticGreenOf_two 2 Λ α₁ K γ KH CL γp Kp rfl hΛ hα₁ hK hγ
    hKH hCL hγp hKp
  refine ⟨C, hC, fun a P DxP DyP DDP X hP hR hNA hH hJ hJM hT hW hX1 hL => ?_⟩
  exact h a P DxP DyP DDP X (2 * Λ)⁻¹ (CE (2 * Λ)⁻¹) hP hR hNA hH (hpar a P DxP DyP hP)
    (hCE a P DxP DyP hP _ hα₂ hα₂Λ) (hCE0 _) hα₂ hJ hJM hT hW hX1 hL

end QSH
