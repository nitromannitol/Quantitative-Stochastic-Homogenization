import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationShift
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41StationaryCorrectorSteps
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps

/-!
# The representation (9.3) of the corrector: measurability in `a` (library, piece E7 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r). The probability bound of route b23r-chk2 (c) takes expectations of functionals of
`∇v_T`, `v_T = P(T)φ_e`; this piece shows that they are almost surely equal to measurable
functions of `a` (lc-chk NOTE 2; RULING c80-E7: proved, no measurability FILL).

* `measurable_gradYVersion_param`: the measurable version `gradYVersion` of `∇_yP` (mollified
  difference quotients) is jointly measurable in `(a, x, y)`, from `IsGreenFamily.measurable_green`.
* `gradSemigroup_ae_eq_of_ae_eq_sub_const`: `∇P(T)φ` does not see an additive constant of `φ`
  (mass `∫ P(T, x, y) dx = 1` and uniqueness of weak gradients).
* `ae_gradSemigroup_eq_gradPotential`: almost surely, `∇v_T` equals the same expression built on
  the jointly measurable potential `gradPotential (∇φ_e(a))` of Chapter 5 (Theorem 4.1, (4.5)),
  which differs from `φ_e(a)` by a constant.
* `ae_forall_gradSemigroup_eq_gradPotential`: the same, with one null set for all `T > 0`.
* `measurable_lintegral_gradSemigroup_gradPotential`: on the measurable potential, the weighted
  norms `a ↦ ∫ W(y) |∇P(T)(gradPotential (∇φ_e(a)))(y)| dy` are measurable.
* `aemeasurable_lintegral_gradSemigroup`: for a measurable weight `W`,
  `a ↦ ∫ W(y) |∇v_T(a)(y)| dy` is almost everywhere measurable.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- **Joint measurability of the measurable version of `∇_yP` in the coefficient field.** -/
theorem measurable_gradYVersion_param {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → ℝ → Vec d → Vec d → ℝ}
    (hG : Measurable (fun p : Ω × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2)) (T : ℝ) :
    Measurable (fun p : Ω × Vec d × Vec d =>
      GreenGradientVersion.gradYVersion (G p.1) T p.2.1 p.2.2) := by
  have hpos : Measurable (fun q : (Ω × Vec d × Vec d) × Vec d =>
      SemigroupRegularity.greenPos (G q.1.1) T q.1.2.1 q.2) := by
    unfold SemigroupRegularity.greenPos
    split_ifs
    · exact hG.comp (measurable_fst.fst.prodMk (measurable_const.prodMk
        (measurable_fst.snd.fst.prodMk measurable_snd)))
    · exact measurable_const
  have hmol : ∀ (n : ℕ) (i : Fin d), Measurable (fun p : Ω × Vec d × Vec d =>
      GreenGradientVersion.mollifiedPartial (G p.1) n i (T, p.2.1, p.2.2)) := fun n i => by
    have hm : Measurable (fun q : (Ω × Vec d × Vec d) × Vec d =>
        SemigroupRegularity.greenPos (G q.1.1) T q.1.2.1 q.2 *
          fderiv ℝ (GreenGradientVersion.mollifier n) (q.1.2.2 - q.2) (unitVector i)) :=
      hpos.mul ((GreenGradientVersion.continuous_fderiv_mollifier_apply n _).measurable.comp
        (measurable_fst.snd.snd.sub measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  refine measurable_pi_iff.2 fun i => ?_
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : Ω × Vec d × Vec d) =>
      GreenGradientVersion.mollifiedPartial (G p.1) n i (T, p.2.1, p.2.2))
    fun n => (hmol n i).stronglyMeasurable).measurable

/-- `∫ e^{-|z|} < ∞`. -/
theorem lintegral_exp_neg_euclideanNorm_lt_top :
    ∫⁻ z : Vec d, ENNReal.ofReal (Real.exp (-euclideanNorm z)) < ⊤ := by
  have h := (integrable_expMask (d := d) one_pos).2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by unfold expMask; positivity)]
    at h
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) h
  unfold expMask
  rw [Real.one_rpow, one_mul, div_one]

section Green

variable {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG D : ℝ → Vec d → Vec d → Vec d}

/-- **`∇P(T)φ` does not see an additive constant**: if `ψ = φ − c` almost everywhere, then
`∇P(T)ψ = ∇P(T)φ` almost everywhere. -/
theorem gradSemigroup_ae_eq_of_ae_eq_sub_const (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ ψ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤) {c : ℝ}
    (hψ : ψ =ᵐ[volume] fun x => φ x - c) {T : ℝ} (hT : 0 < T) :
    gradSemigroup D ψ T =ᵐ[volume] gradSemigroup D φ T := by
  have hψm : AEStronglyMeasurable ψ volume :=
    (hφm.sub aestronglyMeasurable_const).congr hψ.symm
  have hψw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * ψ z ^ 2) < ⊤ := by
    have hle : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * ψ z ^ 2) ≤
        ∫⁻ z, (ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) +
          ENNReal.ofReal (2 * c ^ 2) * ENNReal.ofReal (Real.exp (-euclideanNorm z))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hψ] with z hz
      rw [hz, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have he := (Real.exp_pos (-euclideanNorm z)).le
      nlinarith [sq_nonneg (φ z + c), mul_nonneg he (sq_nonneg (φ z + c))]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_add_left' (by
        exact ((Real.continuous_exp.comp euclideanNorm_continuous.neg).aemeasurable.mul
          (hφm.aemeasurable.pow_const 2)).ennreal_ofReal.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφw,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_exp_neg_euclideanNorm_lt_top⟩
  have h1 := hasWeakGradient_correctorSemigroup hE1 hΛ hG hm hY hGa hCG hα hψm hψw hT
  have h2 := (hasWeakGradient_correctorSemigroup hE1 hΛ hG hm hY hGa hCG hα hφm hφw
    hT).sub_const c
  refine hasWeakGradient_ae_eq h1 h2 (Eventually.of_forall fun y => ?_)
  have hi := integrable_green_mul_cr hG hGa hCG hα hφm hφw hT y
  have hmi : Integrable (fun x => G T x y) := integrable_green_slice hG hT _
  have hmass : ∫ x, G T x y = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hG.nonneg T hT x _)
      (continuous_green_slice hG hT _).aestronglyMeasurable, lintegral_green_slice hG hT _,
      ENNReal.toReal_one]
  show ∫ x, G T x y * ψ x = (∫ x, G T x y * φ x) - c
  calc ∫ x, G T x y * ψ x = ∫ x, (G T x y * φ x - c * G T x y) := by
        refine integral_congr_ae ?_
        filter_upwards [hψ] with x hx
        rw [hx]
        ring
    _ = (∫ x, G T x y * φ x) - c := by
        rw [integral_sub hi (hmi.const_mul c), integral_const_mul, hmass, mul_one]

end Green

/-- **`∇v_T` through the jointly measurable potential**: almost surely, `∇v_T` built on `φ_e(a)`
equals, almost everywhere, the one built on `gradPotential (∇φ_e(a))`. -/
theorem ae_gradSemigroup_eq_gradPotential (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ a ∂P, gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T =ᵐ[volume]
      gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (gradPotential (φ.grad a)) T := by
  obtain ⟨CG, α, hCG, hα, hGa⟩ := exists_hasGaussianBound_cr hE1 hΛ
  filter_upwards [corrector_ae_expWeight hΛ φ, φ.ae_heatCalculusData hΛ] with a hφ H
  obtain ⟨hD, hDm, hDY⟩ := gradYVersion_data (hdata.family.green a) (hdata.family.sliceGradY a)
  exact (gradSemigroup_ae_eq_of_ae_eq_sub_const hE1 hΛ hD hDm hDY (hGa _ _ _ _ hD) hCG hα
    hφ.1 hφ.2 (H.ae_gradPotential_eq hd) hT).symm

/-- **`∇v_T` through the jointly measurable potential, uniformly in `T`**: almost surely, for every
`T > 0`, `∇v_T` built on `φ_e(a)` equals, almost everywhere, the one built on
`gradPotential (∇φ_e(a))`. -/
theorem ae_forall_gradSemigroup_eq_gradPotential (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ T : ℝ, 0 < T →
      gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T =ᵐ[volume]
        gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (gradPotential (φ.grad a)) T := by
  obtain ⟨CG, α, hCG, hα, hGa⟩ := exists_hasGaussianBound_cr hE1 hΛ
  filter_upwards [corrector_ae_expWeight hΛ φ, φ.ae_heatCalculusData hΛ] with a hφ H
  intro T hT
  obtain ⟨hD, hDm, hDY⟩ := gradYVersion_data (hdata.family.green a) (hdata.family.sliceGradY a)
  exact (gradSemigroup_ae_eq_of_ae_eq_sub_const hE1 hΛ hD hDm hDY (hGa _ _ _ _ hD) hCG hα
    hφ.1 hφ.2 (H.ae_gradPotential_eq hd) hT).symm

/-- **Measurability of the weighted `L¹` norms of `∇v_T` on the measurable potential**: for a
measurable weight `W`, `a ↦ ∫ W(y) |∇P(T)(gradPotential (∇φ_e(a)))(y)| dy` is measurable. -/
theorem measurable_lintegral_gradSemigroup_gradPotential {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e)
    (T : ℝ) {W : Vec d → ℝ≥0∞} (hW : Measurable W) :
    Measurable (fun a => ∫⁻ y, W y * ENNReal.ofReal (euclideanNorm
      (gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (gradPotential (φ.grad a)) T
        y))) := by
  have hDm := measurable_gradYVersion_param hdata.family.measurable_green T
  have hψm := measurable_gradPotential φ.measurable_grad
  have hNm : Measurable (fun q : CoefficientField d Λ × Vec d =>
      gradSemigroup (GreenGradientVersion.gradYVersion (G q.1)) (gradPotential (φ.grad q.1)) T
        q.2) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hp1 : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
        ((q.1.1, q.2, q.1.2) : CoefficientField d Λ × Vec d × Vec d)) := by fun_prop
    have hp2 : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
        ((q.1.1, q.2) : CoefficientField d Λ × Vec d)) := by fun_prop
    have hm := ((measurable_pi_apply i).comp (hDm.comp hp1)).mul (hψm.comp hp2)
    simp only [Function.comp_def] at hm
    unfold gradSemigroup
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  refine Measurable.lintegral_prod_right' (f := fun q : CoefficientField d Λ × Vec d =>
    W q.2 * ENNReal.ofReal (euclideanNorm (gradSemigroup
      (GreenGradientVersion.gradYVersion (G q.1)) (gradPotential (φ.grad q.1)) T q.2))) ?_
  exact (hW.comp measurable_snd).mul
    (continuous_euclideanNorm'.measurable.comp hNm).ennreal_ofReal

/-- **Measurability of the weighted `L¹` norms of `∇v_T`**: for a measurable weight `W`,
`a ↦ ∫ W(y) |∇v_T(a)(y)| dy` is almost everywhere measurable under `P`. -/
theorem aemeasurable_lintegral_gradSemigroup (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e)
    {T : ℝ} (hT : 0 < T) {W : Vec d → ℝ≥0∞} (hW : Measurable W) :
    AEMeasurable (fun a => ∫⁻ y, W y * ENNReal.ofReal (euclideanNorm
      (gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y))) P := by
  refine ⟨_, measurable_lintegral_gradSemigroup_gradPotential hdata φ T hW, ?_⟩
  filter_upwards [ae_gradSemigroup_eq_gradPotential hE1 hΛ hd hdata φ hT] with a ha
  refine lintegral_congr_ae ?_
  filter_upwards [ha] with y hy
  rw [hy]

end CorrectorRepresentation

end QSH
