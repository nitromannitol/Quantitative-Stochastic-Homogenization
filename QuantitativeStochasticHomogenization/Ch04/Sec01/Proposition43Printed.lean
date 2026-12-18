import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleMaximizers
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBoundsFromMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorEndpoint
import QuantitativeStochasticHomogenization.Ch03.Sec04.Theorem38Endpoint

/-! Proposition 4.3, assembled from its already-proved quantitative estimate and
nondegeneracy lemma. Enlarge the scale by a deterministic threshold so all masks
above it are nondegenerate, preserving the same stochastic exponent. -/

open MeasureTheory Filter
noncomputable section

namespace QSH
open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- Proposition 4.3 including the nondegeneracy conclusion and Λ = 1. -/
theorem proposition_4_3_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs : 0 < s) (hsd : s < d) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ (S : HomogenizationData P) (X : CoefficientField d Λ → Vec d → ℝ),
        Measurable (Function.uncurry X) ∧ (∀ a z, 1 ≤ X a z) ∧ ∀ z : Vec d,
        OsBound P (fun a => X a z) s C ∧ ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r →
          (∀ p q : Vec d, |J1Heat a z r p q - homogenizedJ1 S.homogenized p q| ≤
            C * r ^ (-β) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) ∧
          J1Nondegenerate S a (heatKernel z r) := by
  obtain ⟨Cg, μg, hCg, hG⟩ := proposition_3_21_printed_of_one_le d hd Λ hΛ
  obtain ⟨hC, hμ⟩ := hCg s hs hsd
  let T := max 1 ((4 * Λ * (7 * Cg s)) ^ (μg s)⁻¹)
  let K := (2 : ℝ) ^ s⁻¹ * max (Cg s) (max 1 ((5 * Cg s) ^ (μg s)⁻¹) / Real.log 2 ^ s⁻¹)
  let CX := (2 : ℝ) ^ s⁻¹ * max K (T / Real.log 2 ^ s⁻¹)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT : 0 < T := one_pos.trans_le hT1
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC)
  have hCX : 0 < CX := mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hK)
  refine ⟨μg s, max (7 * Cg s) CX, hμ, lt_max_of_lt_right hCX, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S, hS⟩ := hG P hP
  have hA := S.homogenizedMatrixBounds (zero_le_one.trans hΛ)
  obtain ⟨X, hXm, hX1, hX⟩ := proposition43_at S hA
    (ae_gradientsOfA1AreCorrected_printed_of_one_le hd hΛ hP S) hs hμ (hS s hs hsd)
  refine ⟨S, fun a z => max (X a z) T, hXm.max measurable_const,
    fun a z => (hX1 a z).trans (le_max_left _ _), fun z => ?_⟩
  obtain ⟨hXos, hXae⟩ := hX z
  have hconst : OsBound P (fun _ => T) s (T / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hT (Eventually.of_forall fun _ => le_rfl)
  have hXos' : OsBound P (fun a => X a z) s K := hXos
  refine ⟨(osBound_max hXos' hconst).mono_scale (le_max_right _ _), ?_⟩
  filter_upwards [hXae] with a ha
  intro r hr
  have hTr : T ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := hT.trans_le hTr
  have H := ha r ((le_max_left _ _).trans hr)
  have hTpow : 4 * Λ * (7 * Cg s) ≤ r ^ (μg s) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) ((μg s)⁻¹))
      ((le_max_right _ _).trans hTr) hμ.le
    rwa [Real.rpow_inv_rpow (by positivity) hμ.ne'] at h
  have hε : 7 * (Cg s * r ^ (-μg s)) ≤ 1 / (4 * Λ) := by
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀
      (Real.rpow_pos_of_pos hr0 _) (by positivity)]
    nlinarith
  refine ⟨fun p q => (H p q).trans ?_,
    J1Nondegenerate_of_abs_sub_le (S := S) (a := a) (Ψ := heatKernel z r) hA hΛ hε H⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)

end QSH
