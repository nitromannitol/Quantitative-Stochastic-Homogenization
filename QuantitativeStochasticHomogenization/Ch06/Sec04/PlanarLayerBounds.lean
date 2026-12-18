import QuantitativeStochasticHomogenization.Ch06.Sec04.PlanarTwoScaleX
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomLayerBounds

/-!
# Lemma 6.13 and Proposition 6.18 at `d = 2`: the layer norms

Armstrong-Kuusi-Mourrat, (6.46)-(6.47) ("By Theorem 4.1, (3.87) and Lemma A.4", p. 261)
and the layer norms of width `ρ ≥ R(ε)` of (6.63) (p. 270), at `d = 2`, with
`R(ε) = ε |log ε|^{1/2}`. The route is the `d ≥ 3` route of `RandomLayerBounds` with the per-cube
majorants of `PlanarTwoScaleX` in `layerMajorant`:
* `X¹_ε`, `layerCorrectorX` and the flux layer: the cube norm of `φ^ε_{e_k}` (of `S^ε_{e_k}`) at
  `εn` is at most `corrCubeBound` (`fluxCubeBound`) (`PlanarCorrectorFields.cubeMeanL2_corr_le`,
  `cubeMeanL2Matrix_flux_le`); the per-cube bounds are `O_s(K |log ε|^{1/2})` on the lattice box
  (`exists_osBound_planarCubeBounds`), the layer lies in the box, and
  `exists_osBound_layerMajorant_linear` (`ε ≤ 2ρ`, from `ρ ≥ R(ε) ≥ ε / 2`) gives
  `O_s(K' |log ε|^{1/2})`;
* `X²_ε`, `layerCorrectorGradX`: the gradient chain of `RandomLayerBounds` for `G = Dφ`,
  `O_{2+δ}(K)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {Λ : ℝ}

/-! ## The layer norms at `d = 2` -/

namespace PlanarCorrectorFields

variable {P : Measure (CoefficientField 2 Λ)} {δ s C : ℝ}

/-- **The layer norms of `φ^ε_{e_k}` at `d = 2`**, almost surely for all `p`, `ε`, `ρ`
at once: `layerCorrectorX U ρ ε p D.φ ≤ layerMajorant U ρ ε q (F.corrCubeBound ε)`. With
`boundaryLayerCorrectorX_eq` at `ρ = 3R(ε)`, this gives `X¹_ε` of (6.46). -/
theorem ae_layerCorrectorX_le (F : PlanarCorrectorFields P δ s C) {U : Set (Vec 2)}
    (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.φ e x = ∑ k, e k * F.φ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < ρ →
        layerCorrectorX U ρ ε p D.φ ≤
          ENNReal.ofReal (layerMajorant U ρ ε (dualExponent p) (F.corrCubeBound ε) a) := by
  filter_upwards [F.ae_memLp_ball] with a hL2 D hD p hp ρ ε hε hε2 hρ
  have hDk : ∀ k, D.φ (unitVector k) = F.φ k a := fun k => funext fun x => by
    rw [hD]
    exact sum_unitVector_mul_eq k _
  rw [layerCorrectorX]
  simp_rw [hDk]
  exact sum_layerLatticeNorm_le_layerMajorant hUb hρ hε hε2 hp
    (fun k n => F.corrCubeBound_nonneg ε k n a)
    fun k n => F.cubeMeanL2_corr_le (fun R hR => (hL2 k R hR).1) hε n

/-- **`X¹_ε` of (6.46) at `d = 2`**, almost surely for all `p`, `ε` at once:
`X¹_ε ≤ 3^{1/q} layerMajorant U (3R(ε)) ε q (F.corrCubeBound ε)`. -/
theorem ae_boundaryLayerCorrectorX_le (F : PlanarCorrectorFields P δ s C) {U : Set (Vec 2)}
    (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.φ e x = ∑ k, e k * F.φ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (3 ^ (1 / dualExponent p) *
          layerMajorant U (3 * boundaryLayerWidth 2 ε) ε (dualExponent p)
            (F.corrCubeBound ε) a) := by
  filter_upwards [F.ae_layerCorrectorX_le hUb] with a ha D hD p hp ε hε hε2
  have hR : 0 < boundaryLayerWidth 2 ε := boundaryLayerWidth_pos hε hε2
  rw [boundaryLayerCorrectorX_eq U hR, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ha D hD p hp _ ε hε hε2 (by positivity))

/-- **The layer norm of the flux correctors at `d = 2`** (for Section 6.3), almost
surely for all `p`, `ε` at once:
`boundaryLayerFluxX U ε p D.S ≤ 3^{1/q} layerMajorant U (3R(ε)) ε q (F.fluxCubeBound ε)`. -/
theorem ae_boundaryLayerFluxX_le (F : PlanarCorrectorFields P δ s C) {U : Set (Vec 2)}
    (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.S e x = ∑ k, e k • F.S k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        boundaryLayerFluxX U ε p D.S ≤ ENNReal.ofReal (3 ^ (1 / dualExponent p) *
          layerMajorant U (3 * boundaryLayerWidth 2 ε) ε (dualExponent p)
            (F.fluxCubeBound ε) a) := by
  filter_upwards [F.ae_memLp_ball] with a hL2 D hD p hp ε hε hε2
  have hR : 0 < boundaryLayerWidth 2 ε := boundaryLayerWidth_pos hε hε2
  have hDk : ∀ k, D.S (unitVector k) = F.S k a := fun k => funext fun x => by
    rw [hD]
    exact sum_unitVector_smul_eq k _
  rw [boundaryLayerFluxX]
  simp_rw [hDk, boundaryLayerLatticeNorm_eq_mul_layerLatticeNorm U hR p]
  rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (sum_layerLatticeNorm_le_layerMajorant hUb (by positivity) hε hε2 hp
    (fun k n => F.fluxCubeBound_nonneg ε k n a)
    fun k n => F.cubeMeanL2Matrix_flux_le (fun R hR => (hL2 k R hR).2) hε n)

/-- **The layer norms of `(∇φ_{e_k})(·/ε)` at `d = 2`**, almost surely for all `p`,
`ε`, `ρ` at once: the gradient chain of `RandomLayerBounds` for the stationary gradient field
`G = F.Dφ`. -/
theorem ae_layerCorrectorGradX_le (F : PlanarCorrectorFields P δ s C) (hP : LawHypotheses P)
    {U : Set (Vec 2)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.Dφ e x = ∑ k, e k • F.Dφ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ρ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < ρ →
        layerCorrectorGradX U ρ ε p D.Dφ ≤
          ENNReal.ofReal (layerMajorant U ρ ε (dualExponent p) (gradFieldCubeBound F.Dφ) a) :=
  ae_layerCorrectorGradX_le_gradField hP F.stationary_Dφ F.integrableOn_Dφ hUb

/-- **`X²_ε` of (6.46) at `d = 2`**, almost surely for all `p`, `ε` at once:
`X²_ε ≤ 3^{1/q} layerMajorant U (3R(ε)) ε q (gradFieldCubeBound F.Dφ)`. -/
theorem ae_boundaryLayerCorrectorGradX_le (F : PlanarCorrectorFields P δ s C)
    (hP : LawHypotheses P) {U : Set (Vec 2)} (hUb : Bornology.IsBounded U) :
    ∀ᵐ a ∂P, ∀ D : CorrectorData a (homogenizedMatrix P),
      (∀ e x, D.Dφ e x = ∑ k, e k • F.Dφ k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (3 ^ (1 / dualExponent p) *
          layerMajorant U (3 * boundaryLayerWidth 2 ε) ε (dualExponent p)
            (gradFieldCubeBound F.Dφ) a) := by
  filter_upwards [F.ae_layerCorrectorGradX_le hP hUb] with a ha D hD p hp ε hε hε2
  have hR : 0 < boundaryLayerWidth 2 ε := boundaryLayerWidth_pos hε hε2
  rw [boundaryLayerCorrectorGradX_eq U hR, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ha D hD p hp _ ε hε hε2 (by positivity))

end PlanarCorrectorFields

/-- **The layer majorants at `d = 2` are `O_s(K |log ε|^{1/2})`** ((6.47) for `X¹_ε`,
p. 261, and the layer norms of (6.63), p. 270), for every `ε ∈ (0, 1/2]` and
`ρ ≥ R(ε)`, `K` chosen before the law. -/
theorem exists_osBound_planarLayerMajorants {U : Set (Vec 2)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {δ s C : ℝ} (hs : 1 ≤ s) (hC : 0 < C) {p : ℝ≥0∞}
    (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ F : PlanarCorrectorFields P δ s C, ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 →
      boundaryLayerWidth 2 ε ≤ ρ →
        OsBound P (layerMajorant U ρ ε (dualExponent p) (F.corrCubeBound ε)) s
            (K * Real.sqrt |Real.log ε|) ∧
          OsBound P (layerMajorant U ρ ε (dualExponent p) (F.fluxCubeBound ε)) s
            (K * Real.sqrt |Real.log ε|) := by
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hUb
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i =>
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  obtain ⟨K₁, hK₁, hcube⟩ := exists_osBound_planarCubeBounds (Λ := Λ) (δ := δ)
    (le_max_right R₁ 0) hs hC
  obtain ⟨K₂, hK₂, hlayer⟩ := exists_osBound_layerMajorant_linear hU hUb hs (dualExponent_pos hp)
  refine ⟨K₂ * K₁, mul_pos hK₂ hK₁, fun P hP F ε ρ hε hε2 hρ => ?_⟩
  have hL : 0 < Real.sqrt |Real.log ε| :=
    Real.sqrt_pos.2 (abs_pos.2 (Real.log_neg hε (by linarith)).ne)
  have h2ρ : ε ≤ 2 * ρ := (le_two_mul_boundaryLayerWidth (d := 2) hε hε2).trans (by linarith)
  have hbox : ∀ n ∈ latticeFinset (cubeThickening (boundaryLayer U ρ) ε) ε,
      n ∈ latticeBox 2 (⌈max R₁ 0 / ε⌉₊ + 1) := fun n hn =>
    mem_latticeBox_of_mem_cubeThickening hε hU' (mem_cubeThickening_of_boundaryLayer
      ((mem_latticeFinset (finite_latticePoints_layer hUb ρ hε hε2)).1 hn))
  have hθ : 0 < K₁ * Real.sqrt |Real.log ε| := mul_pos hK₁ hL
  rw [mul_assoc]
  exact ⟨hlayer P hP.1 ρ ε _ hε hε2 h2ρ hθ _ (F.corrCubeBound_nonneg ε)
      fun k n hn => (hcube P hP F ε hε hε2 n (hbox n hn) k).1,
    hlayer P hP.1 ρ ε _ hε hε2 h2ρ hθ _ (F.fluxCubeBound_nonneg ε)
      fun k n hn => (hcube P hP F ε hε hε2 n (hbox n hn) k).2⟩

/-- **The gradient layer majorants at `d = 2` are `O_{2+δ}(K)`** ((6.47) for `X²_ε`,
p. 261, by (3.87) and Lemma A.4), for every `ε ∈ (0, 1/2]` and `ρ ≥ R(ε)`, `K` chosen
before the law and uniform in the exponent `s` of the fields:
`exists_osBound_layerGradFieldMajorant` at `d = 2`. -/
theorem exists_osBound_planarLayerGradMajorant {U : Set (Vec 2)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {p : ℝ≥0∞}
    (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ s : ℝ, ∀ F : PlanarCorrectorFields P δ s C, ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 →
      boundaryLayerWidth 2 ε ≤ ρ →
        OsBound P (layerMajorant U ρ ε (dualExponent p) (gradFieldCubeBound F.Dφ)) (2 + δ) K :=
  (exists_osBound_layerGradFieldMajorant (Λ := Λ) le_rfl hU hUb hδ hC hp).imp fun _ h =>
    ⟨h.1, fun P hP _ F => h.2 P hP F.Dφ F.stationary_Dφ F.osBound_Dφ⟩

end QSH
