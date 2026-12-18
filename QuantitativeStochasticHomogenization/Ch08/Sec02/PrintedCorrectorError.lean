import QuantitativeStochasticHomogenization.Ch08.Sec02.CorrectorErrorNecas
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma85Boundary
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma86
import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Proved

/-!
# Section 8.2: Lemmas 8.4-8.6 with the printed `E(ε)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, p. 309 (the quantity `E(ε)`), (8.19) (p. 311) and Lemmas 8.4-8.6
(pp. 309–314).

The statements (`lemma_8_4_statement`, `lemma_8_5_statement`, `lemma_8_6_statement`)
use the corrector term `‖ε φ̃^ε_{e_k}‖_{L̲²(□₀)}` in `E(ε)` (`cauchyDirichletCorrectorError`). The
print has `‖∇φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}` (`cauchyDirichletCorrectorErrorPrinted` below). The printed
proofs pass from the corrector to `E(ε)` by (8.19), `‖ε φ^ε‖_{L²(U)} ≤ C ‖∇φ(·/ε)‖_{H⁻¹(□₀)}`,
citing Lemma 1.13; Lemma 1.13 gives only the larger `Ĥ̲⁻¹(□₀)` norm, and (8.19) is the Nečas
inequality on `□₀` (`necas_triadicCube_zero`, a filled gap), applied here to the corrector
`ε φ̃^ε_{e_k}` of mean zero on `□₀` (`scalarRms_lemma84Corrector_le_printed`).

Contents:

* `cauchyDirichletCorrectorErrorPrinted`: the printed `E(ε)`;
* (8.19): `scalarRms_lemma84Corrector_le_printed`, and `cauchyDirichletCorrectorError_le_printed`
  (`E(ε)` is at most `C(d)` times the printed one);
* the statements `lemma_8_4_printed_statement`, `lemma_8_5_printed_statement`,
  `lemma_8_6_printed_statement` (the statements with the printed `E(ε)`);
* Lemma 8.4 (`lemma_8_4_printed`): the proof of `lemma_8_4_of_inputs`, whose terms 1 and 3 stop at
  `‖ε φ̃^ε_{e_k}‖`, exactly where the print applies (8.19);
* Lemma 8.5 (`lemma_8_5_printed`): the proof of `lemma_8_5`, whose only appeal to `E(ε)` is
  Lemma 8.4, then (8.19);
* Lemma 8.6 (`lemma_8_6_printed`): step 1 as printed (pp. 312–313), the term
  `‖∇φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}` bounded by `E(ε)` by its definition and the corrector term by
  (8.19) (`negativeSobolevOneNorm_lemma86Grad_le_printed`,
  `timeVectorNegativeSobolevNorm_lemma86Grad_le_printed`); step 2 (erratum E7) and the fluxes as in
  `lemma_8_6_of_inputs`, then (8.19); (8.17) from `meyers_8_17`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The printed-form statements -/

/-- **Lemma 8.4**, (8.18), with the printed `E(ε)` (`cauchyDirichletCorrectorErrorPrinted`); the other
differences with the print are those of `lemma_8_4_statement` (errata E1 of Section 8.2 and
E-1.62-delta0, and the differences of form listed there). -/
def lemma_8_4_printed_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
    ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
          (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **Lemma 8.5** with the printed `E(ε)`; the other differences are those of `lemma_8_5_statement`. -/
def lemma_8_5_printed_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
    ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ uε u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - f.toFun z)
      (fun z => uε.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      parH1Norm U (Ioo t₀ t₁) (fun z => uε.toFun z - w.toFun z)
          (fun z => uε.grad z - w.grad z) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- **Lemma 8.6**, (8.20), with the printed `E(ε)`; the other differences are those of
`lemma_8_6_statement`. -/
def lemma_8_6_printed_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 → ∀ K : ℝ, 0 < K →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, ε ≤ r → r < 1 →
    ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ w : PDE.ParH1Function U (Ioo t₀ t₁),
    (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => w.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(2 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-! ## Lemmas 8.4 and 8.5 -/

private theorem printed_algebra_p846 {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (A B E Ep N : ℝ≥0∞)
    (hE : E ≤ ENNReal.ofReal C₀ * Ep) :
    ENNReal.ofReal C * (A + B * E) * N ≤ ENNReal.ofReal (C * (1 + C₀)) * (A + B * Ep) * N := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + C₀) := ENNReal.one_le_ofReal.mpr (by linarith)
  have key : A + B * E ≤ ENNReal.ofReal (1 + C₀) * (A + B * Ep) := by
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left' h1) ?_
    calc B * E ≤ B * (ENNReal.ofReal C₀ * Ep) := by gcongr
      _ = ENNReal.ofReal C₀ * (B * Ep) := by ring
      _ ≤ ENNReal.ofReal (1 + C₀) * (B * Ep) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
  calc ENNReal.ofReal C * (A + B * E) * N
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (1 + C₀) * (A + B * Ep)) * N := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ring

/-- **Lemma 8.4 with the printed `E(ε)`** (pp. 309–311): the proof of `lemma_8_4_of_inputs`
with (8.17) from `meyers_8_17`, whose terms 1 and 3 are bounded by `‖ε φ̃^ε_{e_k}‖_{L̲²(□₀)}`
(`eLpMeanNormOn_lemma84Corrector_mul_le`, `Lemma84.lean:620`), then (8.19)
(`cauchyDirichletCorrectorError_le_printed`), as printed (p. 311). -/
theorem lemma_8_4_printed : lemma_8_4_printed_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, h⟩ := lemma_8_4_of_inputs meyers_8_17 d Λ hd U hUL hUsub
  obtain ⟨C₀, hC₀, hE⟩ := cauchyDirichletCorrectorError_le_printed (d := d) (by omega)
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK => ?_⟩
  obtain ⟨C, hC, hC'⟩ := h δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK
  refine ⟨C * (1 + C₀), by positivity, ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  exact (hC' a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw).trans
    (printed_algebra_p846 hC.le hC₀ _ _ _ _ _ (hE a aBar φ Dφ hφ ε hε))

/-- **Lemma 8.5 with the printed `E(ε)`** (pp. 311–312). The boundary
membership permits the residual estimate for `u^ε - w`. Apply Lemma 8.4 with
the printed corrector error to that residual. -/
theorem lemma_8_5_printed : lemma_8_5_printed_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, h84⟩ := lemma_8_4_printed d Λ hd U hUL hUsub
  have hd0 : 0 < d := by omega
  have hU : IsOpen U := hUL.1
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := hU.measure_ne_zero volume hUL.2.1.nonempty
  obtain ⟨C5, hC5, hcore⟩ := exists_parH1Norm_sub_le_residual (Λ := Λ) hd0 hU hUb hU0
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK => ?_⟩
  obtain ⟨C4, hC4, h4⟩ := h84 δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK
  refine ⟨C5 * C4, mul_pos hC5 hC4, ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG uε u hDirε huε hDir hu w hw
  -- item 1: `u^ε - w ∈ H¹_par,⊔(I × U)`
  have h1 : IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - u.toFun z)
      (fun z => uε.grad z - u.grad z) := isParabolicDirichletZero_sub_of_sub ht₀₁ hDirε hDir
  have h2 := expansion_parabolicDirichletZero d hd U hUL hUsub t₀ t₁ ht₀ ht₀₁ ht₁ K hK φ ε hε hε2 r hεr hr1 η hη u w hw
  have hz := isParabolicDirichletZero_sub_trans ht₀₁ h1 h2
  -- the appeal to Lemma 8.4
  have hR := h4 a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  calc parH1Norm U (Ioo t₀ t₁) (fun z => uε.toFun z - w.toFun z)
        (fun z => uε.grad z - w.grad z)
      ≤ ENNReal.ofReal C5 * parabolicResidualNorm U (Ioo t₀ t₁) w.toFun
          (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z)) :=
        hcore a ε hε t₀ t₁ ht₀₁ uε w hz huε
    _ ≤ ENNReal.ofReal C5 * (ENNReal.ofReal C4 *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G) :=
        mul_le_mul_of_nonneg_left hR zero_le
    _ = _ := by
        rw [ENNReal.ofReal_mul hC5.le]
        ring

/-! ## Lemma 8.6, step 1 as printed -/

/-- `U ⊆ □₀` of positive measure has `0 < |U| ≤ 1` (copy of the private `volume_facts_l86`). -/
private theorem volume_facts_p846 {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) :
    volume U ≠ ⊤ ∧ 0 < volume.real U ∧ volume.real U ≤ 1 ∧ volume (triadicCube d 0) = 1 := by
  have hQvol : volume (triadicCube d 0) = 1 := by rw [volume_triadicCube]; simp
  have hUle : volume U ≤ 1 := (measure_mono hUsub).trans_eq hQvol
  have hUt : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hUle
  refine ⟨hUt, ENNReal.toReal_pos hU0 hUt, ?_, hQvol⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hUle)

/-- A bounded measurable factor preserves square integrability (copy of the private
`memLp_bdd_mul_l86`). -/
private theorem memLp_bdd_mul_p846 {μ : Measure (Vec d)} {c g : Vec d → ℝ} (hg : MemLp g 2 μ)
    (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |c x| ≤ M) :
    MemLp (fun x => c x * g x) 2 μ :=
  hg.of_le_mul (hc.mul hg.aestronglyMeasurable) (hM.mono fun x hx => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))

/-- The slices of the derivatives of a `C¹` function on `U × I` are continuous on `U` (copy of
the private `continuousOn_fderiv_slice_l86`). -/
private theorem continuousOn_fderiv_slice_p846 {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {Ψ : Vec d × ℝ → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (U ×ˢ Ioo t₀ t₁)) (v : Vec d × ℝ) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) : ContinuousOn (fun x => fderiv ℝ Ψ (x, t) v) U :=
  ((hΨ.continuousOn_fderiv_of_isOpen (hU.prod isOpen_Ioo) le_rfl).clm_apply
    continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx => ⟨hx, ht⟩

/-- Slices of an almost-everywhere statement on `U × I` hold for almost every time (copy of the
private `ae_ae_slice_l86`). -/
private theorem ae_ae_slice_p846 {U : Set (Vec d)} {I : Set ℝ} {p : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), p z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), p (x, t) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have h2 : ∀ᵐ w ∂((volume.restrict I).prod (volume.restrict U)), p w.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict I)
      (ν := volume.restrict U)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

/-- **Step 1 of the proof of Lemma 8.6 at a time, as printed** (pp. 312–313). Let `t ∈ I`, let
the slice `ψ_k(·, t)` be `C¹` on `ℝ^d` with `|ψ_k|`, `|∂_jψ_k| ≤ M` on `U`, and let
`f = ∑_k (ψ_k ∂_iφ_{e_k}(·/ε) + εφ̃^ε_k ∂_iψ_k)` almost everywhere on `U` (the `i`-th coordinate of
`∇w^ε - ∇u` at the time `t`). Then `‖f‖_{H̲⁻¹(U)} ≤ C M |U|⁻¹ E(ε)` with the printed `E(ε)`: the
product bound (`negativeSobolevOneNorm_lemma86GradSlice_le`), the term
`‖∂_iφ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}` bounded by `E(ε)` by its definition (pp. 312–313), and the
corrector term `‖εφ̃^ε_k‖_{L̲²(U)}` by (8.19) (`scalarRms_lemma84Corrector_le_printed`). This is the
printed route; it replaces `negativeSobolevOneNorm_lemma86Grad_le`, which bounds the first term by
the corrector term of `E(ε)`. -/
theorem negativeSobolevOneNorm_lemma86Grad_le_printed (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} {a : CoefficientField d Λ} (aBar : Mat d)
      {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d},
      IsCoordinateCorrectorFamily a φ Dφ → ∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (Vec d)},
      IsOpen U → volume U ≠ 0 → U ⊆ triadicCube d 0 → ∀ {t₀ t₁ : ℝ}
      {ψ : Fin d → Vec d × ℝ → ℝ}, (∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) → ∀ {M t : ℝ},
      t ∈ Ioo t₀ t₁ → (∀ k, ContDiff ℝ 1 (fun x => ψ k (x, t))) →
      (∀ k, ∀ x ∈ U, |ψ k (x, t)| ≤ M ∧
        (∀ j, |coordinateDerivative j (fun y => ψ k (y, t)) x| ≤ M) ∧
        ∀ j, |PDE.parSpaceGrad (ψ k) (x, t) j| ≤ M) →
      ∀ (i : Fin d) {f : Vec d → ℝ},
      (∀ᵐ x ∂(volume.restrict U), f x = ∑ k, (ψ k (x, t) * Dφ (unitVector k) (ε⁻¹ • x) i +
        lemma84Corrector ε φ k x * PDE.parSpaceGrad (ψ k) (x, t) i)) →
      negativeSobolevOneNorm 2 U f 0 ≤
        ENNReal.ofReal (C * M * (volume.real U)⁻¹) *
          cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ := by
  obtain ⟨CN, hCN, hN⟩ := scalarRms_lemma84Corrector_le_printed hd
  refine ⟨(3 + d) * (1 + CN), by positivity, ?_⟩
  intro Λ a aBar φ Dφ hφ ε hε U hU hU0 hUsub t₀ t₁ ψ hψ M t ht hψs hM i f hf
  -- the set-up, as in `negativeSobolevOneNorm_lemma86Grad_le` (`Lemma86.lean:318-347`)
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨hUt, hUr, hUr1, -⟩ := volume_facts_p846 hU0 hUsub
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hd⟩ x₀ hx₀).1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hUmem : ∀ᵐ x ∂(volume.restrict U), x ∈ U := ae_restrict_mem hUm
  have hΦQ := fun k => memLp_lemma84Corrector hd hφ hε k
  have hΦ : ∀ k, MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) := fun k =>
    (hΦQ k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hDQ := fun k => memLp_correctorGrad_triadicCube_zero hd hφ hε k i
  have hDU : ∀ k, MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 2 (volume.restrict U) := fun k =>
    (hDQ k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hh : ∀ k, AEStronglyMeasurable (fun x => PDE.parSpaceGrad (ψ k) (x, t) i)
      (volume.restrict U) := fun k =>
    (continuousOn_fderiv_slice_p846 hU (hψ k) (PDE.basisVec i, 0) ht).aestronglyMeasurable hUm
  have hgD : ∀ k, IntegrableOn (fun x => ψ k (x, t) * Dφ (unitVector k) (ε⁻¹ • x) i) U :=
    fun k => (memLp_bdd_mul_p846 (hDU k) (hψs k).continuous.aestronglyMeasurable
      (hUmem.mono fun x hx => (hM k x hx).1)).integrable one_le_two
  have hΦh : ∀ k, IntegrableOn (fun x => lemma84Corrector ε φ k x *
      PDE.parSpaceGrad (ψ k) (x, t) i) U := fun k =>
    ((memLp_bdd_mul_p846 (hΦ k) (hh k) (hUmem.mono fun x hx => (hM k x hx).2.2 i)).ae_eq
      (ae_of_all _ fun x => mul_comm _ _)).integrable one_le_two
  rw [negativeSobolevOneNorm_congr_ae_zero hf]
  refine (negativeSobolevOneNorm_lemma86GradSlice_le hU0 hUt hUm hUsub hM0
    (g := fun k x => ψ k (x, t)) (Φ := fun k => lemma84Corrector ε φ k)
    (D := fun k x => Dφ (unitVector k) (ε⁻¹ • x) i)
    (h := fun k x => PDE.parSpaceGrad (ψ k) (x, t) i) hψs (fun k x hx => (hM k x hx).1)
    (fun k x hx j => (hM k x hx).2.1 j) hDQ hΦ hh (fun k x hx => (hM k x hx).2.2 i) hgD hΦh).trans ?_
  -- the constants
  have hp : volume.real U ^ (-(1 / 2 : ℝ)) ≤ (volume.real U)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hUr hUr1 (by norm_num)
  have hq0 : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hq1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg (by rw [← measureReal_def]; exact hUr1) (by positivity)
  have hv0 : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 hUr.le
  have hc1 : 0 ≤ volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) :=
    mul_nonneg (Real.rpow_nonneg hUr.le _) (by positivity)
  have hMv : 0 ≤ M * (volume.real U)⁻¹ := mul_nonneg hM0 hv0
  have hMvC : 0 ≤ M * (volume.real U)⁻¹ * CN := mul_nonneg hMv hCN
  have key : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) +
      (volume U).toReal ^ ((1 : ℝ) / d) * (M * (volume.real U)⁻¹ * CN) ≤
      (3 + d) * (1 + CN) * M * (volume.real U)⁻¹ := by
    have h1 : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) ≤
        (volume.real U)⁻¹ * (2 * M + d * M) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    have h2 : (volume U).toReal ^ ((1 : ℝ) / d) * (M * (volume.real U)⁻¹ * CN) ≤
        1 * (M * (volume.real U)⁻¹ * CN) := mul_le_mul_of_nonneg_right hq1 hMvC
    have h3 : 0 ≤ (d : ℝ) * (M * (volume.real U)⁻¹ * CN) := mul_nonneg hd0 hMvC
    -- Expand the products of the monomials `M V`, `d M V`, `M V CN`, `d M V CN` (`V = |U|⁻¹`)
    nlinarith [h1, h2, h3, hMv, hMvC]
  unfold cauchyDirichletCorrectorErrorPrinted
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  -- the printed term `‖∂_iφ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}`: by the definition of `E(ε)` (p. 312)
  have e1 : negativeSobolevOneNorm 2 (triadicCube d 0)
      (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 0 ≤
      vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x => Dφ (unitVector k) (ε⁻¹ • x)) := by
    unfold vectorNegativeSobolevOneNorm
    exact Finset.single_le_sum (f := fun i' => negativeSobolevOneNorm 2 (triadicCube d 0)
      (fun x => Dφ (unitVector k) (ε⁻¹ • x) i') 0) (fun _ _ => zero_le) (Finset.mem_univ i)
  -- the corrector term on `U` by its norm on `□₀` (`Lemma86.lean:375-380`)
  have e2 : PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k) ≤
      ENNReal.ofReal ((volume.real U)⁻¹) *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
    have h := eLpMeanNormOn_lemma84Corrector_mul_le hd hφ hε hUm hU0 hUsub k
      (m := fun _ => 1) aestronglyMeasurable_const (B := 1) (fun x _ => by simp)
    simpa only [mul_one, one_mul] using h
  -- (8.19) (p. 313, "(8.19)")
  have e3 := hN a φ Dφ hφ ε hε k
  calc ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M)) *
        negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 0 +
      ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
        (ENNReal.ofReal M * PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k))
      ≤ ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M)) *
          vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
            (fun x => Dφ (unitVector k) (ε⁻¹ • x)) +
        ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
          (ENNReal.ofReal M * (ENNReal.ofReal ((volume.real U)⁻¹) * (ENNReal.ofReal CN *
            vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
              (fun x => Dφ (unitVector k) (ε⁻¹ • x))))) :=
        add_le_add (mul_le_mul' le_rfl e1)
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl (e2.trans (mul_le_mul' le_rfl e3))))
    _ = ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) +
          (volume U).toReal ^ ((1 : ℝ) / d) * (M * (volume.real U)⁻¹ * CN)) *
          vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
            (fun x => Dφ (unitVector k) (ε⁻¹ • x)) := by
        rw [ENNReal.ofReal_add hc1 (mul_nonneg hq0 hMvC), ENNReal.ofReal_mul hq0,
          ENNReal.ofReal_mul hMv, ENNReal.ofReal_mul hM0]
        ring
    _ ≤ ENNReal.ofReal ((3 + d) * (1 + CN) * M * (volume.real U)⁻¹) *
          vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
            (fun x => Dφ (unitVector k) (ε⁻¹ • x)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal key) le_rfl
    _ ≤ _ := mul_le_mul' le_rfl le_self_add

/-- **Step 1 of the proof of Lemma 8.6, as printed** (pp. 312–313), over time: with the
multipliers `ψ_k = η∂_{x_k}u` (almost everywhere), `C¹` on `U × I`, with `C¹` slices and `|ψ_k|`,
`|∂_jψ_k| ≤ M` on `U × I`, `‖∇w^ε - ∇u‖_{L̲²(I; H̲⁻¹(U))} ≤ d C M |U|⁻¹ E(ε)` with the printed
`E(ε)` (`negativeSobolevOneNorm_lemma86Grad_le_printed` at almost every time; the same time
integration as `timeVectorNegativeSobolevNorm_lemma86Grad_le`). -/
theorem timeVectorNegativeSobolevNorm_lemma86Grad_le_printed (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} {a : CoefficientField d Λ} (aBar : Mat d)
      {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d},
      IsCoordinateCorrectorFamily a φ Dφ → ∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (Vec d)},
      IsOpen U → volume U ≠ 0 → U ⊆ triadicCube d 0 → ∀ {t₀ t₁ : ℝ}, t₀ < t₁ →
      ∀ {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ},
      (∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) →
      (∀ k, ∀ t ∈ Ioo t₀ t₁, ContDiff ℝ 1 (fun x => ψ k (x, t))) → ∀ {M : ℝ},
      (∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ k z| ≤ M ∧
        (∀ j, |coordinateDerivative j (fun y => ψ k (y, z.2)) z.1| ≤ M) ∧
        ∀ j, |PDE.parSpaceGrad (ψ k) z j| ≤ M) →
      ∀ (u w : PDE.ParH1Function U (Ioo t₀ t₁)),
      (∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k) →
      (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
        w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) →
      timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) ≤
        ENNReal.ofReal (d * (C * M * (volume.real U)⁻¹)) *
          cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ := by
  obtain ⟨C, hC, h1⟩ := negativeSobolevOneNorm_lemma86Grad_le_printed hd
  refine ⟨C, hC, ?_⟩
  intro Λ a aBar φ Dφ hφ ε hε U hU hU0 hUsub t₀ t₁ ht η ψ hψ hψs M hM u w hψu hw
  -- as `timeVectorNegativeSobolevNorm_lemma86Grad_le` (`Lemma86.lean:420-440`)
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := measure_Ioo_lt_top.ne
  rw [timeVectorNegativeSobolevNorm_eq_timeMeanL2]
  refine (timeMeanL2_mono_ae ?_).trans_eq (timeMeanL2_const hI0 hIt _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_ae_slice_p846 (ae_grad_eq_lemma84Gradient hφ hε hU hψ u w hψu hw)] with t ht hgt
  unfold vectorNegativeSobolevOneNorm
  have hone : ∀ i, negativeSobolevOneNorm 2 U (fun x => (w.grad (x, t) - u.grad (x, t)) i) 0 ≤
      ENNReal.ofReal (C * M * (volume.real U)⁻¹) *
        cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ := fun i =>
    h1 aBar hφ hε hU hU0 hUsub hψ ht (fun k => hψs k t ht) (fun k x hx => hM k (x, t) ⟨hx, ht⟩) i
      (hgt.mono fun x hx => by
        simp only [hx, lemma84Gradient, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, add_sub_cancel_left])
  refine (Finset.sum_le_sum fun i _ => hone i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact (mul_assoc _ _ _).symm

/-! ## Lemma 8.6 -/

/-- The final algebra of Lemma 8.6 (copy of the private `final_algebra_l86`). -/
private theorem final_algebra_p846 {Ca Cb CE CH ρ ρe N : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hρ : 0 ≤ ρ) {E P F : ℝ≥0∞}
    (hNF : ENNReal.ofReal N ≤ ENNReal.ofReal CE * F) (hP : P ≤ ENNReal.ofReal CH * F) :
    ENNReal.ofReal (Ca * ρ * N) * E + ENNReal.ofReal Cb * ENNReal.ofReal ρe * P ≤
      ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe + ENNReal.ofReal ρ * E) *
        F := by
  have hb := mul_nonneg (by linarith : (0 : ℝ) ≤ Cb + 1) hCH
  have hae := mul_nonneg hCa hCE
  have h1 : ENNReal.ofReal Ca * ENNReal.ofReal CE ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) := by
    rw [← ENNReal.ofReal_mul hCa]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal Cb * ENNReal.ofReal CH ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) := by
    rw [← ENNReal.ofReal_mul hCb]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [ENNReal.ofReal_mul (mul_nonneg hCa hρ), ENNReal.ofReal_mul hCa]
  calc ENNReal.ofReal Ca * ENNReal.ofReal ρ * ENNReal.ofReal N * E +
        ENNReal.ofReal Cb * ENNReal.ofReal ρe * P
      ≤ ENNReal.ofReal Ca * ENNReal.ofReal ρ * (ENNReal.ofReal CE * F) * E +
          ENNReal.ofReal Cb * ENNReal.ofReal ρe * (ENNReal.ofReal CH * F) := by
        gcongr
    _ = (ENNReal.ofReal Ca * ENNReal.ofReal CE) * (ENNReal.ofReal ρ * E * F) +
          (ENNReal.ofReal Cb * ENNReal.ofReal CH) * (ENNReal.ofReal ρe * F) := by ring
    _ ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρ * E * F) +
          ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe * F) := by
        gcongr
    _ = ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe + ENNReal.ofReal ρ * E) *
          F := by ring

/-- **Lemma 8.6 with the printed `E(ε)`** (pp. 312–314), with (8.17) from `meyers_8_17`. The
proof of `lemma_8_6_of_inputs` (`Lemma86.lean:847-1009`) with step 1 as printed
(`timeVectorNegativeSobolevNorm_lemma86Grad_le_printed`: the term `‖∇φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}` by
the definition of `E(ε)`, the corrector term by (8.19)); step 2 by erratum E7
(`ofReal_scalarRms_lemma86_le`, the corrector term `‖εφ̃^ε_k‖`, then (8.19)); the fluxes
(`timeVectorNegativeSobolevNorm_lemma86Flux_le`: the first term by the field term of `E(ε)`, the
second by `‖εφ̃^ε_k‖`, then (8.19), the third by Hölder's inequality and (8.17),
`timeMeanL2_lemma84Term4_le`); (8.19) is `cauchyDirichletCorrectorError_le_printed`. -/
theorem lemma_8_6_printed : lemma_8_6_printed_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, hM3⟩ := meyers_8_17 d Λ hd U hUL hUsub
  have hd0 : 0 < d := by omega
  obtain ⟨C₀, hC₀, hE3⟩ := cauchyDirichletCorrectorError_le_printed (d := d) hd0
  obtain ⟨Cg, hCg, hGrP⟩ := timeVectorNegativeSobolevNorm_lemma86Grad_le_printed (d := d) hd0
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK => ?_⟩
  obtain ⟨CH, hCH, hH⟩ := hM3 δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁
  have : NeZero d := ⟨by omega⟩
  have hU : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := hU.measure_ne_zero volume hUL.2.1.nonempty
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hUr : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hVeq : volume (U ×ˢ Ioo t₀ t₁) = volume U * ENNReal.ofReal (t₁ - t₀) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVeq]
    exact mul_ne_zero hU0 (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hVt : volume (U ×ˢ Ioo t₀ t₁) ≠ ⊤ := by
    rw [hVeq]
    exact ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top
  have hVr : 0 < volume.real (U ×ˢ Ioo t₀ t₁) := ENNReal.toReal_pos hV0 hVt
  by_cases hΛ : 1 ≤ Λ
  swap
  · refine ⟨1, one_pos, fun a aBar _ haBar => ?_⟩
    exfalso
    have h := haBar (unitVector ⟨0, hd0⟩)
    have h1 : euclideanSq (unitVector (⟨0, hd0⟩ : Fin d)) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [h1] at h
    linarith [h.1.trans h.2]
  obtain ⟨CM, hCM, hmult⟩ := exists_lemma84_multipliers_slices d hΛ U hU hUb t₀ t₁ K hK.le
  obtain ⟨CS, hCS, hS⟩ := exists_volume_cauchyDirichletCutoff_ne_one_le hUL hUb ht₀₁.le
  have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hv0 : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 hUr.le
  have hc3 : (0 : ℝ) ≤ 3 + d + d * (d * Λ) := by
    have := mul_nonneg hd0' (mul_nonneg hd0' hΛ0)
    linarith
  -- the constant of the `E(ε)` terms: step 2 and the fluxes through (8.19) (`C₀`), step 1 (`Cg`)
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ,
      Ka = (C₀ + d * Cg + d * (3 + d + d * (d * Λ)) * C₀) * (volume.real U)⁻¹ * CM := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by
    rw [hKa]
    have : (0 : ℝ) ≤ C₀ + d * Cg + d * (3 + d + d * (d * Λ)) * C₀ := by
      have := mul_nonneg (mul_nonneg hd0' hc3) hC₀
      have := mul_nonneg hd0' hCg
      linarith
    exact mul_nonneg (mul_nonneg this hv0) hCM.le
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = d * (2 * d * (d * Λ) *
      (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) := ⟨_, rfl⟩
  have hc4 : 0 ≤ 2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd0') (mul_nonneg hd0' hΛ0))
      (Real.rpow_nonneg (div_nonneg hCS.le hVr.le) _)
  have hKb0 : 0 ≤ Kb := by rw [hKb]; exact mul_nonneg hd0' hc4
  have hCE : (0 : ℝ) ≤ 2 * |Λ| + 2 := by positivity
  refine ⟨Ka * (2 * |Λ| + 2) + (Kb + 1) * CH,
    by nlinarith [mul_nonneg hKa0 hCE, mul_pos (by linarith : (0 : ℝ) < Kb + 1) hCH], ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  have hr : 0 < r := hε.trans_le hεr
  obtain ⟨ψ, hψ, hψu, -, hψs, hψb⟩ := hmult aBar hsym haBar r hr η hη u hu
  have hη1 : ∀ z, |1 - η z| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [(hη.2.1 z).2], by linarith [(hη.2.1 z).1]⟩
  have hN0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := Real.sqrt_nonneg _
  have hρ : 0 ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) := Real.rpow_nonneg hr.le _
  have hp0 : r ^ (-((2 + (d : ℝ)) / 2)) ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have hp1 : r ^ (-(1 + (2 + (d : ℝ)) / 2)) ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = CM * r ^ (-(2 + (2 + (d : ℝ)) / 2)) *
      vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (mul_nonneg hCM.le hρ) hN0
  have hle : ∀ {s : ℝ}, r ^ s ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) →
      CM * r ^ s * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ≤ M := fun h => by
    rw [hM]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hCM.le) hN0
  have hMb : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ k z| ≤ M ∧
      (∀ j, |coordinateDerivative j (fun y => ψ k (y, z.2)) z.1| ≤ M) ∧
      ∀ j, |PDE.parSpaceGrad (ψ k) z j| ≤ M := by
    intro k z hz
    obtain ⟨h0, h1, -, h3, -, -⟩ := hψb k z hz
    exact ⟨h1.trans (hle hp0), fun j => (h0 j).trans (hle hp1), fun j => (h3 j).trans (hle hp1)⟩
  have hMt : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |PDE.parTimeDeriv (ψ k) z| ≤ M := fun k z hz =>
    (hψb k z hz).2.2.1.trans (hle le_rfl)
  -- `|aBar_{ij}| ≤ Λ`, from the constant coefficient field `aBar`
  have haBar' : ∀ i j, |aBar i j| ≤ Λ := fun i j =>
    abs_coefficient_entry_le (⟨fun _ => aBar, fun _ _ => locallyIntegrable_const _,
      fun _ => hsym, fun _ => haBar⟩ : CoefficientField d Λ) 0 i j
  have hE := hE3 a aBar φ Dφ hφ ε hε
  have h1n' : 0 ≤ M * (volume.real U)⁻¹ := mul_nonneg hM0 hv0
  have h3n' : 0 ≤ (d : ℝ) * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) :=
    mul_nonneg hd0' (mul_nonneg (mul_nonneg hc3 hM0) hv0)
  -- step 2 (erratum E7), then (8.19)
  have hL2 : ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => w.toFun z - u.toFun z)) ≤
      ENNReal.ofReal (M * (volume.real U)⁻¹ * C₀) *
        cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ := by
    refine (ofReal_scalarRms_lemma86_le hd0 aBar hφ hε hU hU0 hUsub ht₀₁ hψ
      (fun k z hz => (hMb k z hz).1) u w hψu hw).trans ?_
    rw [ENNReal.ofReal_mul h1n']
    exact (mul_le_mul' le_rfl hE).trans_eq (mul_assoc _ _ _).symm
  -- step 1, as printed
  have hGr := hGrP aBar hφ hε hU hU0 hUsub ht₀₁ hψ hψs hMb u w hψu hw
  -- the fluxes, then (8.19) in the first two terms
  obtain ⟨hLm, hL⟩ := timeMeanL2_lemma84Term4_le hd0 haBar' hε hUm hUb hU0 ht₀₁
    hη.1.continuous hη1 hCS hr (hS r K η hr hr1.le hη) hδ (Du := u.grad) u.gradMemL2
  have hFl := (timeVectorNegativeSobolevNorm_lemma86Flux_le hd0 hφ hε hU hU0 hUsub ht₀₁
    hη.1.continuous hη1 hψ hψs hMb hMt u w hψu hw hLm).trans (add_le_add
      (show ENNReal.ofReal (d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹)) *
          cauchyDirichletCorrectorError a aBar ε φ Dφ ≤
        ENNReal.ofReal (d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) * C₀) *
          cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ by
        rw [ENNReal.ofReal_mul h3n']
        exact (mul_le_mul' le_rfl hE).trans_eq (mul_assoc _ _ _).symm) le_rfl)
  -- the factor `‖∇u‖_{L̲²}` by the energy estimate, and (8.17) for the third flux term
  have hP := hH aBar hsym haBar f G hfG u hDir hu
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : IsFiniteMeasure (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    isFiniteMeasure_restrict.2 hVt
  have hG2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fun i => (hfG.2.2.1 i).mono_exponent hq2
  have hEn := vectorRms_grad_le_of_parabolicDirichlet hU ht₀₁ hsym haBar f u hG2 hfG.2.2.2 hDir hu
  have hJ := ofReal_vectorRms_add_le_parabolicSobolevNorm (f := f.toFun) hV0 hVt f.gradMemL2 hG2
    hq2
  have hNF : ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ≤
      ENNReal.ofReal (2 * |Λ| + 2) *
        parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G := by
    have hf0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad := Real.sqrt_nonneg _
    have hG0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) G := Real.sqrt_nonneg _
    have h2 : (2 : ℝ) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G ≤
        (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Λ]) hG0
    calc ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad)
        ≤ ENNReal.ofReal ((2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad +
            (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G) :=
          ENNReal.ofReal_le_ofReal (hEn.trans (add_le_add le_rfl h2))
      _ = ENNReal.ofReal (2 * |Λ| + 2) *
            (ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad) +
              ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) G)) := by
          rw [← mul_add, ENNReal.ofReal_mul hCE, ENNReal.ofReal_add hf0 hG0]
      _ ≤ _ := mul_le_mul' le_rfl hJ
  -- the assembly
  have h1n : 0 ≤ M * (volume.real U)⁻¹ * C₀ := mul_nonneg h1n' hC₀
  have h2n : 0 ≤ (d : ℝ) * (Cg * M * (volume.real U)⁻¹) :=
    mul_nonneg hd0' (mul_nonneg (mul_nonneg hCg hM0) hv0)
  have h3n : 0 ≤ (d : ℝ) * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) * C₀ :=
    mul_nonneg h3n' hC₀
  have hsum : M * (volume.real U)⁻¹ * C₀ + d * (Cg * M * (volume.real U)⁻¹) +
      d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) * C₀ =
      Ka * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := by
    rw [hM, hKa]
    ring
  have hKbE : ENNReal.ofReal Kb = (d : ℝ≥0∞) *
      ENNReal.ofReal (2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) := by
    rw [hKb, ENNReal.ofReal_mul hd0', ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => w.toFun z - u.toFun z)) +
        timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) +
        timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
          (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z))
      ≤ ENNReal.ofReal (M * (volume.real U)⁻¹ * C₀) *
            cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ +
          ENNReal.ofReal (d * (Cg * M * (volume.real U)⁻¹)) *
            cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ +
          (ENNReal.ofReal (d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) * C₀) *
              cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ +
            (d : ℝ≥0∞) * (ENNReal.ofReal (2 * d * (d * Λ) *
                (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) *
              ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) *
              spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
                (fun z => euclideanNorm (u.grad z)))) :=
        add_le_add (add_le_add hL2 hGr) (hFl.trans (add_le_add le_rfl (mul_le_mul' le_rfl hL)))
    _ = ENNReal.ofReal (Ka * r ^ (-(2 + (2 + (d : ℝ)) / 2)) *
            vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) *
          cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ +
        ENNReal.ofReal Kb * ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) *
          spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
            (fun z => euclideanNorm (u.grad z)) := by
        rw [← hsum, ENNReal.ofReal_add (add_nonneg h1n h2n) h3n, ENNReal.ofReal_add h1n h2n, hKbE]
        ring
    _ ≤ _ := final_algebra_p846 hKa0 hKb0 hCE hCH.le hρ hNF hP

/-! ## Theorem 8.3, deterministic estimate (8.21) -/

/-- The deterministic estimate of Theorem 8.3 with the printed `E(ε)`; all other hypotheses
and the norms of `theorem_8_3_statement` are retained. -/
def theorem_8_3_printed_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ uε u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - f.toFun z)
      (fun z => uε.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∀ r : ℝ, ε ≤ r → r < 1 →
      ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => uε.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => uε.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z) - aBar.mulVec (u.grad z)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) +
            ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2))) *
              cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ) *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G

/-- Estimate (8.21) with the printed corrector error. The estimate through the two-scale
expansion is `theorem_8_3`, and (8.19) bounds its corrector error by the printed one. -/
theorem theorem_8_3_printed : theorem_8_3_printed_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, h83⟩ := theorem_8_3 d Λ hd U hUL hUsub
  obtain ⟨K, hK, hE⟩ := cauchyDirichletCorrectorError_le_printed (d := d) (by omega)
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ => ?_⟩
  obtain ⟨C, hC, H⟩ := h83 δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁
  refine ⟨C * (1 + K), mul_pos hC (by linarith), ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 f G hfG uε u hDirε huε hDir hu r hεr hr1
  refine (H a aBar hsym haBar φ Dφ hφ ε hε hε2 f G hfG uε u hDirε huε hDir hu r hεr hr1).trans ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + K) := ENNReal.one_le_ofReal.mpr (by linarith)
  have h2 : ENNReal.ofReal K ≤ ENNReal.ofReal (1 + K) := ENNReal.ofReal_le_ofReal (by linarith)
  rw [ENNReal.ofReal_mul hC.le]
  set A := ENNReal.ofReal (r ^ (δ / (4 + 2 * δ)))
  set B := ENNReal.ofReal (r ^ (-(3 + (2 + (d : ℝ)) / 2)))
  set E := cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ
  set P := parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G
  calc ENNReal.ofReal C * (A + B * cauchyDirichletCorrectorError a aBar ε φ Dφ) * P
      ≤ ENNReal.ofReal C * (A + B * (ENNReal.ofReal K * E)) * P :=
        mul_le_mul' (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
          (hE a aBar φ Dφ hφ ε hε)))) le_rfl
    _ = ENNReal.ofReal C * (1 * A + ENNReal.ofReal K * (B * E)) * P := by ring
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (1 + K) * A +
          ENNReal.ofReal (1 + K) * (B * E)) * P := by gcongr
    _ = ENNReal.ofReal C * ENNReal.ofReal (1 + K) * (A + B * E) * P := by ring

end QSH
