import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSetup
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryCutoff
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderPoincare2
import QuantitativeStochasticHomogenization.AppC.GlobalMeyersUniform

/-!
# Theorem 1.17 on the class `G_η`, with the constants before the domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 1.17 (AKM 2997-3000) on the members of the class `G_η` of graph cylinders of side `b`
(`InGraphClass η b`, rotated charts) contained in `□₀`. Filled gap (L331-unif): the proof of
Lemma 3.31 applies Theorem 2.18, hence Theorem 1.17, on the domains `W_t` of the class with
constants that must not depend on `W_t`. On `G_η`, `η ∈ [0, 1/8]`, the exponent `β(δ, d, Λ, η)`
and the constant `C(δ, d, Λ, η, b)` are chosen before the domain (the printed order of AKM 2998:
`β` does not depend on `U`; for a general `U` see erratum E-1.62-delta0).

The proof is `theorem_1_17_of_estimates_class` with the inputs, all uniform on the class:
* the Meyers estimate (1.62): `meyers_constantCoefficient_of_inGraphClass`;
* the multipliers: `exists_multipliers_of_inGraphClass`, from the boundary cutoff (11.77)
  (`exists_boundaryCutoff`), `exists_multipliers_of_cutoff_uniform` and the boundary layer of the
  class (`volume_boundaryLayer_le_of_inGraphClass`);
* the energy estimate (C.17): `lemma_C_8_energy_of_subset_cube` with the constant
  `energyConstantC8 d W 1`, which is the same for all `W` since `|W| = b^{d-1} ω_{d-1} b`
  (`volume_of_inGraphClass`);
* the div-curl lemma (Lemma 1.16 with `q = 1`): `lemma_1_16_of_inGraphClass`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

namespace TwoScale

open GraphCylinderGeometry

variable {d : ℕ} {Λ : ℝ}

/-- **The multipliers of the two-scale expansion on the class `G_η`, with the constants before
the domain** (Filled gap (L331-unif)): for `d ≥ 2`, `η ≥ 0` and `b > 0` there are `K, L` such
that the multipliers of `exists_multipliers_of_cutoff` exist on every `W ∈ G_η` of side `b`, with
`|{x ∈ W : η_r x ≠ 1}| ≤ L r`. -/
theorem exists_multipliers_of_inGraphClass (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {η : ℝ} (hη : 0 ≤ η)
    {b : ℝ} (hb : 0 < b) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ W : Set (Vec d), InGraphClass η b W →
      ∀ (A : Mat d), A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) →
      (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), MemLp u 2 (volume.restrict W) →
      MemLp g 2 (volume.restrict W) → HasWeakGradient W u g →
      HasWeakDivergence W (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 → ∃ (η : Vec d → ℝ) (G : Fin d → Vec d → ℝ),
        Continuous η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        volume.real {x ∈ W | η x ≠ 1} ≤ L * r ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j)) ∧ (∀ j, HasCompactSupport (G j)) ∧
        (∀ j, tsupport (G j) ⊆ W) ∧
        (∀ᵐ x ∂(volume.restrict W), (fun j => G j x) = η x • g x) ∧
        (∀ j x, |G j x| ≤ K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
          Real.sqrt (∫ x in W, euclideanSq (g x))) ∧
        (∀ j i x, |coordinateDerivative i (G j) x| ≤ K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) *
          Real.sqrt (∫ x in W, euclideanSq (g x))) ∧
        (∀ j i k x, |coordinateDerivative k (coordinateDerivative i (G j)) x| ≤
          K * r⁻¹ ^ 2 * Real.sqrt (r⁻¹ ^ d) * Real.sqrt (∫ x in W, euclideanSq (g x))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Cη, hCη, hcut⟩ := exists_boundaryCutoff d
  obtain ⟨K, hK, hmult⟩ := exists_multipliers_of_cutoff_uniform (d := d) hd0 hΛ (c := 1) one_pos
    hCη.le
  set CL : ℝ := layerConst d η * b ^ (d - 1) with hCL
  have hCL0 : 0 ≤ CL := mul_nonneg (layerConst_nonneg d hη) (by positivity)
  refine ⟨K, 3 * CL, hK, by positivity, fun W hW => ?_⟩
  have hWb := isBounded_of_inGraphClass hη hb hW
  have hm := hmult W (isOpen_of_inGraphClass hW) (fun r => 3 * CL * r) fun r hr _ => by
    obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7⟩ := hcut W hWb r hr
    refine ⟨χ, h1, h2, fun x hx z hz => ?_, h3, h6, h7, ?_⟩
    · by_contra hzW
      have h8 := h5 x hx
      have h9 : Metric.infDist x Wᶜ ≤ dist x z := Metric.infDist_le_dist_of_mem hzW
      have h10 : dist x z ≤ euclideanNorm (z - x) := by
        rw [dist_eq_norm, ← norm_neg, neg_sub]
        exact euclideanNorm_le_of_norm
      linarith
    · calc volume.real {x ∈ W | χ x ≠ 1}
          ≤ volume.real {x ∈ W | Metric.infDist x Wᶜ ≤ 3 * r} := by
            refine measureReal_mono (fun x hx => ⟨hx.1, ?_⟩) (measure_ne_top_of_subset
              (fun x hx => hx.1) hWb.measure_lt_top.ne)
            by_contra hlt
            exact hx.2 (h4 x (not_le.1 hlt))
        _ ≤ layerConst d η * b ^ (d - 1) * (3 * r) :=
            volume_boundaryLayer_le_of_inGraphClass hd hη hb hW (by positivity)
        _ = 3 * CL * r := by rw [hCL]; ring
  exact hm

/-- **Theorem 1.17 on the class `G_η`, with the constants before the domain** (Filled gap
(L331-unif); on `G_η` the exponent `β(δ, d, Λ, η)` is chosen before `W`, the printed order of
AKM 2998; for a general `U` see erratum E-1.62-delta0). For `d ≥ 2`, `η ∈ [0, 1/8]`, `b > 0` and
`δ > 0` there are `β > 0` and `C < ∞` such that the conclusion of
`theorem_1_17_of_isLipschitzDomain` holds with these `β, C` on every `U ∈ G_η` of side `b` with
`U ⊆ □₀`. -/
theorem theorem_1_17_of_inGraphClass (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {η : ℝ} (hη : 0 ≤ η)
    (hη8 : η ≤ 1 / 8) {b : ℝ} (hb : 0 < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β C : ℝ, 0 < β ∧ 0 ≤ C ∧
      ∀ U : Set (Vec d), InGraphClass η b U → U ⊆ triadicCube d 0 →
      ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) → (∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
      (∀ k, IsDirichletMinimizer a (triadicCube d (triadicScale ε)) (unitVector k) (φ k) (Dφ k)) →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => A.mulVec (g x)) (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) +
          vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
          vectorHatNegativeSobolevNorm U
            (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - A.mulVec (g x)) ≤
        ENNReal.ofReal C *
          PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) *
          (ENNReal.ofReal (r ^ β) + ENNReal.ofReal (r ^ (-(2 + (d : ℝ) / 2))) *
            twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)) ∧
      negativeSobolevTwoNorm (ENNReal.ofReal 1) U (fun x =>
          (1 / 2 : ℝ) * dot (gε x) ((a (ε⁻¹ • x)).mulVec (gε x)) -
            (1 / 2 : ℝ) * dot (g x) (A.mulVec (g x))) ≤
        ENNReal.ofReal C *
          PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
          (ENNReal.ofReal (r ^ β) + ENNReal.ofReal (r ^ (-(2 + (d : ℝ) / 2))) *
            twoScaleDeviation a A ε φ Dφ ^ (1 / 2 : ℝ)) := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  set S : Set (Vec d) → Prop := fun W => InGraphClass η b W ∧ W ⊆ triadicCube d 0
  set vU : ℝ≥0∞ := ENNReal.ofReal b ^ (d - 1) * diskConst d * ENNReal.ofReal b
  have hne : ∀ W : Set (Vec d), InGraphClass η b W → W.Nonempty := fun W hW => by
    obtain ⟨Q, i, ψ, hQ, hψ0, -, rfl⟩ := hW
    exact ⟨_, transpose_single_mem hQ hψ0 (half_pos hb) (half_lt_self hb)⟩
  have hS : ∀ W, S W → IsOpen W ∧ W.Nonempty ∧ W ⊆ triadicCube d 0 ∧ volume W = vU :=
    fun W hW => ⟨isOpen_of_inGraphClass hW.1, hne W hW.1, hW.2,
      volume_of_inGraphClass hd hb.le hW.1⟩
  -- the Meyers estimate (1.62) on the class
  obtain ⟨δ₀, hδ₀, hM⟩ := meyers_constantCoefficient_of_inGraphClass hd hΛ hη
  obtain ⟨CM, hCM, hM⟩ := hM hb
  -- the multipliers on the class
  obtain ⟨K, L, hK, hL, hmult⟩ := exists_multipliers_of_inGraphClass hd hΛ hη hb
  -- the energy estimate (C.17) on the class
  set C8 : ℝ := vU.toReal ^ (-(1 : ℝ) / d) * Real.sqrt (testPoincareConstant d * 1 ^ 2) + d
    with hC8def
  have hC8 : 0 < C8 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.sqrt_nonneg _)) (by exact_mod_cast hd0)
  have h8 : ∀ W : Set (Vec d), S W →
      ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (f : Vec d → ℝ) (F : Vec d → Vec d), H01 W u g →
      MemLp f 2 (volume.restrict W) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict W)) →
      HasWeakDivergence W (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
      ENNReal.ofReal (vectorRms volume W g) ≤
        ENNReal.ofReal C8 * negativeSobolevOneNorm 2 W f F := fun W hW => by
    obtain ⟨hWo, hWne, hWsub, hWv⟩ := hS W hW
    have hWb := isBounded_of_inGraphClass hη hb hW.1
    have e : energyConstantC8 d W 1 = C8 := by
      rw [energyConstantC8, hWv]
    rw [← e]
    exact lemma_C_8_energy_of_subset_cube hΛ hWo hWb (hWo.measure_pos volume hWne).ne' one_pos
      (subset_cube_of_subset_triadicCube_zero hWsub)
  -- the div-curl lemma on the class
  have hq1 : (1 : ℝ) < d / (d - 1) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨C16, hC16, h16⟩ := lemma_1_16_of_inGraphClass hd hη hη8 hb le_rfl hq1
  obtain ⟨β, C, hβ, hC, h⟩ := theorem_1_17_of_estimates_class hd hΛ (S := S) (δ := δ)
    (fun W hW => ⟨(hS W hW).1, (hS W hW).2.1, hW.2⟩)
    (exists_twoScale_estimate_of_meyers_class hd hΛ (S := S) (vU := vU) hS hδ
      ⟨δ₀, CM, hδ₀, hCM, fun W hW => hM W hW.1⟩
      ⟨K, L, hK, hL, fun W hW => hmult W hW.1⟩ ⟨C8, hC8, h8⟩)
    ⟨C16, hC16, fun W hW => h16 W hW.1⟩
  exact ⟨β, C, hβ, hC, fun U hU hUsub => h U ⟨hU, hUsub⟩⟩

end TwoScale

end QSH
