import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelTwoScale
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Duhamel
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Induction973Of

/-!
# The Duhamel formula (9.74) (piece D8 of c80p)

Filled gap (through b20): (9.74) (AKM.txt 23340-23353, stated without derivation) is the case
W = K of the Duhamel identity b20 (`duhamelTwoScale`, FILL check lc-chk2 c80pfill: ACCEPT)
together with the semigroup property; this file is a composition (lc-chk2 c80pfill D8: no further
FILL). The semigroup property: `P(t + s, x, y) = ∫ P(t, z, y) P(s, x, z)` (text of b20-draft §2).

* b20 for `K` is `Lemma919.duhamel_kernel` (the coefficients of `K` are in the class on
  `[t, t + s]`, `kernel_isTwoScaleCoefficients`), with its hypotheses supplied: `ā` symmetric and
  bounded (`Estimate970.homogenizedMatrix_symm_bounds`), `m(·, y)` differentiable with `∂ₜm`
  bounded on `[t, t + s]` ((9.63), `Lemma914.estimate_9_63_of`,
  `Lemma919.deriv_greenFirstMoment_le`);
* the semigroup property: `green_semigroup_integrable`;
* `K(t, ·, y) P(s, x, ·)` is integrable: the class bound (`exists_classBound`) and the Gaussian
  bound of `P` (`integrable_green_mul_of_gauss`).

Compositions: `induction_9_73_of_remaining_inputs`, (9.73) proved from Lemma 9.15, b23b and
(4.147) (named inputs); `theorem_9_12_of_remaining_inputs`, Theorem 9.12 proved from Lemma 9.15,
b23b and (4.147) (named inputs).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

open Duhamel CorrectorRepresentation in
/-- **The Duhamel formula (9.74)**, proved. Filled gap (through b20): (9.74) (AKM.txt
23340-23353, stated without derivation) is the case W = K of the Duhamel identity b20
(`duhamelTwoScale`, FILL check lc-chk2 c80pfill: ACCEPT) together with the semigroup property;
this file is a composition (lc-chk2 c80pfill D8: no further FILL). -/
theorem duhamel_9_74 : duhamel_9_74_statement := by
  intro d hd Λ hΛ P G DxG DyG φ hG
  have hE1 := propositionE1_holds d Λ
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hG.law hΛ
  obtain ⟨C', hC'⟩ := Lemma914.estimate_9_63_of hE1 hΛ
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  filter_upwards [Lemma919.duhamel_kernel duhamelTwoScale hd hΛ P G DxG DyG φ hG hsymm hA,
    ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ, corrector_ae_classPotentials hΛ φ]
    with a hK hH hφ hc t s ht hs x y
  have hm : ∀ r, 0 < r → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) r :=
    fun r hr => (hC' G DxG DyG hG.family a r hr y).1
  have hmb := Lemma919.deriv_greenFirstMoment_le (t₁ := t + s) ht fun r hr => by
    have h := (hC' G DxG DyG hG.family a r hr y).2
    linarith [zero_le_euclideanNorm (greenFirstMoment (G a) r y)]
  obtain ⟨hII, hid⟩ := hK hc y hm t s ht hs _ hmb x
  refine ⟨hII, ?_⟩
  -- `K(t, ·, y) P(s, x, ·)` is integrable
  have hh := fun k => (Lemma919.hasDerivAt_correctorHeatAverage (hH k) y).1
  have hh' := fun k => (Lemma919.hasDerivAt_correctorHeatAverage (hH k) y).2
  have hts : t ≤ t + s := by linarith
  have hW := Lemma919.kernel_isTwoScaleCoefficients (A := homogenizedMatrix P) (G := G a)
    (φ := fun k => (φ k).potential a) (y := y)
    (h' := fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) hsymm hA hΛ0 hm
    (fun k r hr => hh k r hr) (fun k r hr => hh' k r hr) ht hts hmb
  have hct : Lemma919.clampTime t (t + s) t = t := Lemma919.clampTime_of_mem ⟨le_rfl, hts⟩
  have hKe : ∀ z, twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
      t z y = twoScaleClass (fun r z => Lemma919.kernelCoeffA (homogenizedMatrix P) (G a)
        (fun k => (φ k).potential a) y (Lemma919.clampTime t (t + s) r) z)
        (fun k r z => Lemma919.kernelCoeffB (homogenizedMatrix P) (G a) y k
          (Lemma919.clampTime t (t + s) r) z) (fun k => (φ k).potential a) t z := fun z => by
    rw [Lemma919.kernel_eq_twoScaleClass]
    simp only [twoScaleClass, hct]
  obtain ⟨M, -, N, hb⟩ := hW.exists_classBound (fun k => (φ k).potential a)
    (fun k => (φ k).grad a)
  obtain ⟨-, hGa, -⟩ := hbd a (G a) (DxG a) (DyG a) (hG.family.green a) (hG.family.sliceGradY a)
  have hmt := (hW.aestronglyMeasurable_slice hφ ⟨le_rfl, hts⟩).1
  have hKI : Integrable (fun z => twoScaleFirstMoment (homogenizedMatrix P) (G a)
      (fun k => (φ k).potential a) t z y * G a s x z) := by
    refine ((integrable_green_mul_of_gauss hGa hα hs x
      (continuous_green_slice_cr (hG.family.green a) hs x) hmt fun γ hγ =>
        gauss_of_abs_le hmt (fun z => (hb t ⟨le_rfl, hts⟩ z).1)
          (fun γ hγ => hφ.gauss_weight N hγ) hγ).congr
      (Eventually.of_forall fun z => ?_))
    simp only [hKe, mul_comm]
  -- the semigroup property
  obtain ⟨hGI, hsg⟩ := Lemma918Bridges.green_semigroup_integrable (by omega : 0 < d) a
    (hG.family.green a) s t hs ht x y
  have hGI' : Integrable (fun z => G a t z y * G a s x z) :=
    hGI.congr (Eventually.of_forall fun z => mul_comm _ _)
  have e1 : (∫ z, (G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
      (fun k => (φ k).potential a) t z y) * G a s x z) = (∫ z, G a t z y * G a s x z) -
      ∫ z, twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y *
        G a s x z := by
    rw [← integral_sub hGI' hKI]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have e2 : G a (t + s) x y = ∫ z, G a t z y * G a s x z := by
    rw [add_comm, hsg]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hid, e1, e2]
  ring

/-- **(9.73) proved from Lemma 9.15, b23b and (4.147)** (named inputs):
`induction_9_73_of_lemma_9_15` with (9.74) (`duhamel_9_74`), Lemma 9.18
(`lemma_9_18_of_open_inputs`, (9.70) from Lemma 9.14,
`Lemma914.lemma_9_14_of_open_inputs`) and Lemma 9.19 (`Lemma919.lemma_9_19_of_remaining_inputs`)
supplied. -/
theorem induction_9_73_of_remaining_inputs (h915 : lemma_9_15_statement)
    (h428 : remark_4_28_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    induction_9_73_statement :=
  induction_9_73_of_lemma_9_15 duhamel_9_74 h915
    (lemma_9_18_of_open_inputs h915
      (estimate_9_70_of_lemma_9_14 (Lemma914.lemma_9_14_of_open_inputs h428 h427)))
    (Lemma919.lemma_9_19_of_remaining_inputs h428 h427)

/-- **Theorem 9.12 proved from Lemma 9.15, b23b and (4.147)** (named inputs):
`theorem_9_12_of_open_inputs` with (9.73) (`induction_9_73_of_remaining_inputs`) and Lemma 9.14
(`Lemma914.lemma_9_14_of_open_inputs`) supplied. -/
theorem theorem_9_12_of_remaining_inputs (h915 : lemma_9_15_statement)
    (h428 : remark_4_28_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    theorem_9_12_statement :=
  theorem_9_12_of_open_inputs (induction_9_73_of_remaining_inputs h915 h428 h427) h915
    (Lemma914.lemma_9_14_of_open_inputs h428 h427)

end QSH
