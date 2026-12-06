import QuantitativeStochasticHomogenization.AppB.LipschitzSobolevPoincare
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma116

/-!
# Lemma 1.16 on bounded Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 1.16 (the div-curl lemma) for a bounded Lipschitz domain `U`: for `q ∈ [1, d/(d-1))`,
`u₁, u₂ ∈ H¹(U)` and `g₁, g₂ ∈ L²_sol(U)`,
`‖∇u₁ · g₁ - ∇u₂ · g₂‖_{W^{-2,q}(U)} ≤ C (‖∇u₁‖_{L²(U)} ‖g₁ - g₂‖_{H^{-1}(U)} +
‖g₂‖_{L²(U)} ‖u₁ - u₂‖_{L²(U)})` with `C(U, q, d)` (`lemma_1_16_of_isLipschitzDomain`).

The only property of the domain used in the proof of Lemma 1.16 is the Sobolev–Poincaré inequality
for the exponents `s ∈ [1, 2)`, `s < d`. For a bounded Lipschitz domain it is
`exists_sobolevPoincare_H1_of_isLipschitzDomain`; its constant is written as `C_s / δ` times a
diameter bound, where `δ > 0` is the distance between two points of the domain.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_pos_of_ne {z : Vec d} (hz : z ≠ 0) : 0 < euclideanNorm z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  refine Real.sqrt_pos.2 ?_
  have h : 0 < z i * z i := mul_self_pos.2 hi
  exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun j => z j * z j)
    (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i))

/-- **Lemma 1.16** (div-curl lemma) on bounded Lipschitz domains: for `d ≥ 2`, a bounded
Lipschitz domain `U` and `q ∈ [1, d/(d-1))` there is `C(U, q, d)` such that for `u₁, u₂ ∈ H¹(U)`
with gradients `G₁, G₂` and `g₁, g₂ ∈ L²_sol(U)`,
`‖G₁ · g₁ - G₂ · g₂‖_{W̲^{-2,q}(U)} ≤ C (‖G₁‖_{L̲²(U)} ‖g₁ - g₂‖_{H̲^{-1}(U)} +
‖g₂‖_{L̲²(U)} ‖u₁ - u₂‖_{L̲²(U)})`, (1.54). -/
theorem lemma_1_16_of_isLipschitzDomain (hd : 2 ≤ d) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {q : ℝ} (hq : 1 ≤ q)
    (hqd : q < d / (d - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u₁ u₂ : Vec d → ℝ) (G₁ G₂ g₁ g₂ : Vec d → Vec d),
      H1 U u₁ G₁ → H1 U u₂ G₂ → IsL2Sol U g₁ → IsL2Sol U g₂ →
      negativeSobolevTwoNorm (ENNReal.ofReal q) U
          (fun x => dot (G₁ x) (g₁ x) - dot (G₂ x) (g₂ x)) ≤
        ENNReal.ofReal C *
          (PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G₁ x)) *
              vectorNegativeSobolevOneNorm 2 U (fun x => g₁ x - g₂ x) +
            PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g₂ x)) *
              PDE.eLpMeanNormOn U 2 (fun x => u₁ x - u₂ x)) := by
  have hUo : IsOpen U := hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.1.nonempty
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y₀, hy₀U, hy₀⟩ : ∃ y ∈ U, y ≠ x₀ :=
    Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (hUo.mem_nhds hx₀))
      (self_mem_nhdsWithin : {y | y ≠ x₀} ∈ 𝓝[≠] x₀))
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = euclideanNorm (y₀ - x₀) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ euclideanNorm_pos_of_ne (sub_ne_zero.2 hy₀)
  obtain ⟨D, hD, hDU⟩ := exists_hasEuclideanDiameterLE hUb
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume ⟨x₀, hx₀⟩).ne'
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  obtain ⟨C, hC, h⟩ := lemma_1_16_of_sobolevPoincare hd hq hqd
    (κ := (volume U).toReal / D ^ d) (by positivity) (fun U' => U' = U) (fun {s} hs1 hs2 hsd => by
      obtain ⟨Cs, hCs, hSP⟩ := exists_sobolevPoincare_H1_of_isLipschitzDomain hd hs1 hs2 hsd hU hUb
      refine ⟨Cs / δ, by positivity, fun U' D' _ _ hU' _ hD' u G hu => ?_⟩
      subst hU'
      have hδD : δ ≤ D' := hδdef ▸ hD' y₀ hy₀U x₀ hx₀
      refine (hSP u G hu).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      calc Cs = Cs / δ * δ := by field_simp
        _ ≤ Cs / δ * D' := by gcongr)
  refine ⟨C * D, mul_pos hC hD, fun u₁ u₂ G₁ G₂ g₁ g₂ hu₁ hu₂ hg₁ hg₂ => ?_⟩
  refine h U D hUo rfl ⟨x₀, hx₀⟩ hD hDU (le_of_eq ?_) u₁ u₂ G₁ G₂ g₁ g₂ hu₁ hu₂ hg₁ hg₂
  rw [div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_toReal hUt]

end QSH
