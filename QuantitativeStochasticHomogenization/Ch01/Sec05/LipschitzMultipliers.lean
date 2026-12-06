import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSetup
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryCutoff
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryLayer

/-!
# The multipliers of the two-scale expansion on Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, the objects of the proof of Theorem 1.17 on a bounded Lipschitz domain `U`
(`exists_multipliers_of_isLipschitzDomain`): the multipliers `G_j = η_r ∂_j ũ` with `η_r` the
boundary cutoff of (11.77) (`exists_boundaryCutoff`), which equals `1` where `dist(x, ∂U) > 3 r`
and is supported where `dist(x, ∂U) ≥ 2 r`. The layer `{x ∈ U : η_r(x) ≠ 1}` has measure at most
`K r` by the boundary layer estimate (`exists_volume_boundaryLayer_le`), and the multipliers satisfy
the bounds of `exists_multipliers_of_cutoff`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- **The multipliers of the two-scale expansion on a bounded Lipschitz domain.** -/
theorem exists_multipliers_of_isLipschitzDomain (hd : 0 < d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Mat d), A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), MemLp u 2 (volume.restrict U) →
      MemLp g 2 (volume.restrict U) → HasWeakGradient U u g →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 → ∃ (η : Vec d → ℝ) (G : Fin d → Vec d → ℝ),
        Continuous η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        volume.real {x ∈ U | η x ≠ 1} ≤ K * r ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧ (∀ j, HasCompactSupport (G j)) ∧
        (∀ j, tsupport (G j) ⊆ U) ∧
        (∀ᵐ x ∂(volume.restrict U), (fun j => G j x) = η x • g x) ∧
        (∀ j x, |G j x| ≤ K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
          Real.sqrt (∫ x in U, euclideanSq (g x))) ∧
        (∀ j i x, |coordinateDerivative i (G j) x| ≤ K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
          Real.sqrt (∫ x in U, euclideanSq (g x))) ∧
        (∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤
          K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) * Real.sqrt (∫ x in U, euclideanSq (g x))) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨Cη, hCη, hcut⟩ := exists_boundaryCutoff d
  obtain ⟨CL, hCL, hlayer⟩ := exists_volume_boundaryLayer_le hU hUb
  obtain ⟨K₁, hK₁, hmult⟩ := exists_multipliers_of_cutoff hd hΛ hU.1 (c := 1) one_pos hCη.le
    (fun r => 3 * CL * r) fun r hr _ => by
      obtain ⟨η, h1, h2, h3, h4, h5, h6, h7⟩ := hcut U hUb r hr
      refine ⟨η, h1, h2, fun x hx z hz => ?_, h3, h6, h7, ?_⟩
      · by_contra hzU
        have h8 := h5 x hx
        have h9 : Metric.infDist x Uᶜ ≤ dist x z := Metric.infDist_le_dist_of_mem hzU
        have h10 : dist x z ≤ euclideanNorm (z - x) := by
          rw [dist_eq_norm, ← norm_neg, neg_sub]
          exact euclideanNorm_le_of_norm
        linarith
      · calc volume.real {x ∈ U | η x ≠ 1}
            ≤ volume.real {x ∈ U | Metric.infDist x Uᶜ ≤ 3 * r} := by
              refine measureReal_mono (fun x hx => ⟨hx.1, ?_⟩) (measure_ne_top_of_subset
                (fun x hx => hx.1) hUb.measure_lt_top.ne)
              by_contra hlt
              exact hx.2 (h4 x (not_le.1 hlt))
          _ ≤ CL * (3 * r) := hlayer _ (by positivity)
          _ = 3 * CL * r := by ring
  refine ⟨max K₁ (3 * CL), le_max_of_le_left hK₁, fun A hA hA0 hA1 u g hu hg hw hdiv r hr hr1 => ?_⟩
  obtain ⟨η, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hmult A hA hA0 hA1 u g hu hg hw hdiv r hr hr1
  have hP : 0 ≤ r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) * Real.sqrt (∫ x in U, euclideanSq (g x)) := by
    positivity
  have hle : ∀ B : ℝ, B ≤ K₁ * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
      Real.sqrt (∫ x in U, euclideanSq (g x)) → B ≤ max K₁ (3 * CL) * r⁻¹ ^ 2 *
      Real.sqrt (r⁻¹ ^ d) * Real.sqrt (∫ x in U, euclideanSq (g x)) := fun B hB =>
    hB.trans (by
      have := mul_le_mul_of_nonneg_right (le_max_left K₁ (3 * CL)) hP
      linarith)
  refine ⟨η, G, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le), h4, h5,
    h6, h7, fun j x => hle _ (h8 j x), fun j i x => hle _ (h9 j i x),
    fun j i k x => hle _ (h10 j i k x)⟩

end TwoScale

end QSH
