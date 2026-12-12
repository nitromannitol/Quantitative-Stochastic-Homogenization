import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationScale
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroWeakGradientConstant
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestCorrectorTranslation

/-!
# The representation (9.3) of the corrector: stationarity of `∇P(T)φ_e` (library, piece E6 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r). By the route sketched in batches/b23r-chk2.md (c) (lc-team-c), item 2
(`ℤ^d`-stationarity): the gradient of `v_T = P(T)φ_e` is a stationary field,
`∇v_T(τ_z a)(y) = ∇v_T(a)(z + y)` for almost every `y`, almost surely, for every lattice
vector `z`.

* `exists_hasGaussianBound_cr`: the Gaussian bound (E.7) with constants uniform in `a`.
* `correctorSemigroup_translate`: if `φ' = φ(· + v) − κ` almost everywhere, then
  `P(T)φ'` for `τ_v a` is `(P(T)φ)(v + ·) − κ`, by the translation covariance of the Green function
  (`parabolicGreenFunction_translate`, uniqueness) and the mass `∫ P(T, x, y) dx = 1` (E.4).
* `gradSemigroup_translate_ae`: the same for the gradients, by the uniqueness of weak gradients.
* `corrector_ae_exists_potential_translate`: `φ_e(τ_v a) = φ_e(a)(· + v) − κ(a)` almost
  everywhere, almost surely (`Corrector.stationary` and `ae_eq_const_of_zero_weak_gradient`, as in
  the proof of Theorem 4.1, `Corrector.isStationaryRandomField_stationaryPotential`).
* `ae_gradSemigroup_translate`: the stationarity of `∇v_T`, with the measurable version
  `gradYVersion` of `∇_yP` for every coefficient field.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- **The Gaussian bound (E.7), uniformly in the coefficient field**. -/
theorem exists_hasGaussianBound_cr (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ CG α : ℝ, 0 ≤ CG ∧ 0 < α ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
        SemigroupRegularity.HasGaussianBound G CG α := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  refine ⟨|Cf (2 * Λ)⁻¹|, (2 * Λ)⁻¹, abs_nonneg _, hα.1, fun a G DxG DyG hG t ht x y => ?_⟩
  refine ((hCf a G DxG DyG hG _ hα t ht x y).1).trans ?_
  gcongr
  exact le_abs_self _

/-- The measurable version `gradYVersion` of `∇_yP` has all the properties used in E3. -/
theorem gradYVersion_data {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) :
    IsParabolicGreenFunction a G DxG (GreenGradientVersion.gradYVersion G) ∧
      Measurable (fun p : ℝ × Vec d × Vec d =>
        GreenGradientVersion.gradYVersion G p.1 p.2.1 p.2.2) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (G t x) (GreenGradientVersion.gradYVersion G t x) :=
  ⟨GreenGradientVersion.isParabolicGreenFunction_gradYVersion hG hY,
    GreenGradientVersion.measurable_gradYVersion hG.continuousOn, fun t ht x =>
      GreenGradientVersion.hasWeakGradient_congr_ae (hY t ht x)
        (GreenGradientVersion.gradYVersion_ae_eq hY ht x).symm⟩

section Green

variable {a : CoefficientField d Λ} {G G' : ℝ → Vec d → Vec d → ℝ}
  {DxG D DxG' D' : ℝ → Vec d → Vec d → Vec d}

/-- `x ↦ P(T, x, y) φ(x)` is integrable (Gaussian bound and `∫ e^{-|x|} φ² < ∞`). -/
theorem integrable_green_mul_cr (hG : IsParabolicGreenFunction a G DxG D)
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    {T : ℝ} (hT : 0 < T) (y : Vec d) :
    Integrable (fun x => G T x y * φ x) := by
  obtain ⟨C, hC, hb⟩ := exists_gaussBound_of_le (k := fun x => G T x y)
    (M := CG * T ^ (-(d : ℝ) / 2)) (c := α / (4 * T)) (by positivity) (by positivity) y
    fun x => by
      refine (hGa T hT x y).trans (le_of_eq ?_)
      rw [euclideanSq_sub_comm x y]
      congr 2
      ring
  have h := integrable_mul_of_expWeight hφm hφw
    (continuous_green_slice hG hT y).aestronglyMeasurable hC hb
  exact h.congr (Eventually.of_forall fun x => mul_comm _ _)

/-- **Translation of `P(T)φ`**: if `φ' = φ(· + v) − κ` almost everywhere, then
`(P(T)φ')(y) = (P(T)φ)(v + y) − κ` for the Green function `P'` of `τ_v a`. -/
theorem correctorSemigroup_translate {v : Vec d} (hG : IsParabolicGreenFunction a G DxG D)
    (hG' : IsParabolicGreenFunction (translate v a) G' DxG' D')
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ φ' : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤) {κ : ℝ}
    (hφ' : φ' =ᵐ[volume] fun x => φ (x + v) - κ) {T : ℝ} (hT : 0 < T) (y : Vec d) :
    correctorSemigroup G' φ' T y = correctorSemigroup G φ T (v + y) - κ := by
  unfold correctorSemigroup
  have hi := integrable_green_mul_cr hG hGa hCG hα hφm hφw hT (v + y)
  have hm : Integrable (fun x => G T x (v + y)) := integrable_green_slice hG hT _
  have hmass : ∫ x, G T x (v + y) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hG.nonneg T hT x _)
      (continuous_green_slice hG hT _).aestronglyMeasurable, lintegral_green_slice hG hT _,
      ENNReal.toReal_one]
  have h1 := integral_add_right_eq_self (μ := volume) (fun x => G T x (v + y) * φ x) v
  have h2 := integral_add_right_eq_self (μ := volume) (fun x => G T x (v + y)) v
  calc ∫ x, G' T x y * φ' x
      = ∫ x, (G T (x + v) (v + y) * φ (x + v) - κ * G T (x + v) (v + y)) := by
        refine integral_congr_ae ?_
        filter_upwards [hφ'] with x hx
        rw [hx, parabolicGreenFunction_translate a v hG hG' hT x y, add_comm v x]
        ring
    _ = (∫ x, G T (x + v) (v + y) * φ (x + v)) - ∫ x, κ * G T (x + v) (v + y) :=
        integral_sub (hi.comp_add_right v) ((hm.comp_add_right v).const_mul κ)
    _ = (∫ x, G T x (v + y) * φ x) - κ := by
        rw [h1, integral_const_mul, h2, hmass, mul_one]

/-- **Translation of `∇P(T)φ`**: under the hypotheses of `correctorSemigroup_translate`,
`∇v_T(τ_v a) = ∇v_T(a)(v + ·)` almost everywhere. -/
theorem gradSemigroup_translate_ae (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) {v : Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (hG' : IsParabolicGreenFunction (translate v a) G' DxG' D')
    (hm' : Measurable (fun p : ℝ × Vec d × Vec d => D' p.1 p.2.1 p.2.2))
    (hY' : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G' t x) (D' t x))
    {CG α : ℝ} (hGa : SemigroupRegularity.HasGaussianBound G CG α)
    (hGa' : SemigroupRegularity.HasGaussianBound G' CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {φ φ' : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    (hφm' : AEStronglyMeasurable φ' volume)
    (hφw' : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ' z ^ 2) < ⊤) {κ : ℝ}
    (hφ' : φ' =ᵐ[volume] fun x => φ (x + v) - κ) {T : ℝ} (hT : 0 < T) :
    gradSemigroup D' φ' T =ᵐ[volume] fun y => gradSemigroup D φ T (v + y) := by
  have h1 := hasWeakGradient_correctorSemigroup hE1 hΛ hG' hm' hY' hGa' hCG hα hφm' hφw' hT
  have h2 := ((hasWeakGradient_correctorSemigroup hE1 hΛ hG hm hY hGa hCG hα hφm hφw
    hT).comp_add_left v).sub_const κ
  exact hasWeakGradient_ae_eq h1 h2 (Eventually.of_forall fun y =>
    correctorSemigroup_translate hG hG' hGa hCG hα hφm hφw hφ' hT y)

end Green

/-- **The translated potential** (`ℤ^d`-stationarity of `∇φ_e`): almost surely,
`φ_e(τ_v a) = φ_e(a)(· + v) − κ` almost everywhere, for a constant `κ = κ(a)`. -/
theorem corrector_ae_exists_potential_translate (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {e : Vec d} (φ : Corrector P e) (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∃ κ : ℝ, φ.potential (translate (latticeShift z) a) =ᵐ[volume]
      fun x => φ.potential a (x + latticeShift z) - κ := by
  set v := latticeShift z with hv
  have hT : MeasurePreserving (translate v) P P := ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hq := hT.quasiMeasurePreserving
  filter_upwards [φ.stationary z, φ.weak_gradient, hq.ae φ.weak_gradient] with a hstat hw hwT
  have hleft : HasWeakGradient Set.univ (fun x => φ.potential a (x + v))
      (φ.grad (translate v a)) := by
    have h1 : HasWeakGradient Set.univ (fun x => φ.potential a (x + v))
        (fun x => φ.grad a (x + v)) := by
      simpa only [add_comm] using hw.comp_add_left v
    refine hasWeakGradient_congr_ae isOpen_univ h1 (ae_eq_refl _) ?_
    rw [Measure.restrict_univ]
    exact hstat
  have hwf := hasWeakGradient_sub hleft hwT
  have hloc : LocallyIntegrable
      (fun x => φ.potential a (x + v) - φ.potential (translate v a) x) volume :=
    locallyIntegrableOn_univ.mp (hwf ⟨0, hd⟩).1
  obtain ⟨κ, hκ⟩ := ae_eq_const_of_zero_weak_gradient hloc (fun l ψ hψ => by
    have h := (hwf l).2.2 ψ hψ
    simpa only [Measure.restrict_univ, Pi.sub_apply, sub_self, zero_mul, integral_zero,
      neg_zero] using h)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ] with x hx
  have h : φ.potential a (x + v) - φ.potential (translate v a) x = κ := hx
  linarith

/-- **Stationarity of `∇v_T`** (b23r-chk2 (c), item 2): almost surely,
`∇v_T(τ_z a)(y) = ∇v_T(a)(z + y)` for almost every `y`, with `∇_yP` taken in its measurable
version `gradYVersion` for every coefficient field. -/
theorem ae_gradSemigroup_translate (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) (hd : 0 < d)
    {P : Measure (CoefficientField d Λ)} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hdata : IsGreenFunctionData P G DxG DyG) {e : Vec d} (φ : Corrector P e)
    (z : LatticeIndex d) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ a ∂P, gradSemigroup (GreenGradientVersion.gradYVersion (G (translate (latticeShift z) a)))
        (φ.potential (translate (latticeShift z) a)) T =ᵐ[volume]
      fun y => gradSemigroup (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T
        (latticeShift z + y) := by
  obtain ⟨CG, α, hCG, hα, hGa⟩ := exists_hasGaussianBound_cr hE1 hΛ
  set v := latticeShift z with hv
  have hTr : MeasurePreserving (translate v) P P :=
    ⟨measurable_translateCoefficient _, hdata.law.2.1 z⟩
  have hq := hTr.quasiMeasurePreserving
  filter_upwards [corrector_ae_expWeight hΛ φ, hq.ae (corrector_ae_expWeight hΛ φ),
    corrector_ae_exists_potential_translate hd hdata.law φ z] with a hφ hφ' hκ
  obtain ⟨κ, hκ⟩ := hκ
  obtain ⟨hD, hDm, hDY⟩ := gradYVersion_data (hdata.family.green a) (hdata.family.sliceGradY a)
  obtain ⟨hD', hDm', hDY'⟩ := gradYVersion_data (hdata.family.green (translate v a))
    (hdata.family.sliceGradY (translate v a))
  exact gradSemigroup_translate_ae hE1 hΛ hD hDm hDY hD' hDm' hDY' (hGa _ _ _ _ hD)
    (hGa _ _ _ _ hD') hCG hα hφ.1 hφ.2 hφ'.1 hφ'.2 hκ hT

end CorrectorRepresentation

end QSH
