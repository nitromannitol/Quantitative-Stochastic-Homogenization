import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationGrowth
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenGradientVersion
import QuantitativeStochasticHomogenization.Ch04.Sec01.GramSpace
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Moment

/-!
# The representation (9.3) of the corrector: the bound on `u_e` (library, piece P1 of card c80)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595).
The book takes `g = a e` in (9.1)–(9.2), `u_e(t, y) = -∫ a(z)e · ∇_zP(t, y, z) dz`. Since
`|a(z)e| ≤ Λ|e|`, the `L∞` bound of (9.8) (AKM.txt 21676–21677, there for `|g| ≤ 1`) gives
`|u_e(t, y)| ≤ Λ|e| C t^{-1/2}`; this file records it for a single coefficient field, with no
joint measurability of `∇_yP` assumed (the measurable version `gradYVersion` of Section 9.2 is
used inside the proof). Consequence: `t ↦ ∫ u_e(t, y) K(y) dy` is interval integrable on `[0, T]`
for every integrable `K` (the second half of the first conjunct of b23).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

theorem continuous_dot_cr : Continuous (fun p : Vec d × Vec d => dot p.1 p.2) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- `|a(z)e| ≤ Λ|e|`. -/
theorem euclideanNorm_coeff_mulVec_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) (z e : Vec d) :
    euclideanNorm ((a z).mulVec e) ≤ Λ * euclideanNorm e :=
  Lemma914.euclideanNorm_coefficient_mulVec_le (by linarith) a z e

/-- **The `L∞` bound of `u_e`** (from (9.8), AKM.txt 21676–21677, with `g = a e`):
`|∫ a(z)e · ∇_zP(t, y, z) dz| ≤ Λ|e| C t^{-1/2}` for a single parabolic Green function with
weak `z`-gradients at every time; `C` depends only on `d, Λ` (Proposition E.1). -/
theorem exists_abs_coeffSolution_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ (e : Vec d) (t : ℝ), 0 < t → ∀ y : Vec d,
        |∫ z, dot ((a z).mulVec e) (DyG t y z)| ≤ Λ * euclideanNorm e * (C / Real.sqrt t) := by
  obtain ⟨C, hC, h1⟩ := exists_lintegral_greenGradient_le hE1 hΛ
  refine ⟨C, hC, fun a G DxG DyG hG hY e t ht y => ?_⟩
  obtain ⟨D, hD, hDY, hDm, hDe⟩ := GreenGradientVersion.exists_measurable_gradY hG hY
  have hL := h1 a G DxG D hD hDm hDY t ht y
  have hcongr : ∫⁻ z, ENNReal.ofReal (euclideanNorm (D t y z)) =
      ∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG t y z)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hDe t ht y] with z hz
    rw [hz]
  rw [hcongr] at hL
  have hc : 0 ≤ Λ * euclideanNorm e := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hdot : ∫⁻ z, ENNReal.ofReal ‖dot ((a z).mulVec e) (DyG t y z)‖ ≤
      ∫⁻ z, ENNReal.ofReal (Λ * euclideanNorm e) *
        ENNReal.ofReal (euclideanNorm (DyG t y z)) := by
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    exact (abs_dot_le_euclideanNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (euclideanNorm_coeff_mulVec_le hΛ a z e) (Real.sqrt_nonneg _))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hdot
  have hb : ∫⁻ z, ENNReal.ofReal ‖dot ((a z).mulVec e) (DyG t y z)‖ ≤
      ENNReal.ofReal (Λ * euclideanNorm e * (C / Real.sqrt t)) := by
    refine hdot.trans ?_
    rw [ENNReal.ofReal_mul hc]
    gcongr
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hb)

/-- **`u_e` through the measurable version**: for `t > 0`, `u_e(t, y)` computed with `DyG` equals
`u_e(t, y)` computed with any `D` equal to `DyG t y` almost everywhere. -/
theorem integral_coeff_dot_congr {a : CoefficientField d Λ} {e : Vec d}
    {D D' : Vec d → Vec d} (h : D =ᵐ[volume] D') :
    ∫ z, dot ((a z).mulVec e) (D z) = ∫ z, dot ((a z).mulVec e) (D' z) := by
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-- The measurable `y`-integral of the `u_e` built from a jointly measurable `D`: the function
`t ↦ ∫ (∫ a(z)e · D(t, y, z) dz) K(y) dy` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_integral_coeffSolution_mul (a : CoefficientField d Λ) (e : Vec d)
    {D : ℝ → Vec d → Vec d → Vec d}
    (hDm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2)) {K : Vec d → ℝ}
    (hK : AEStronglyMeasurable K volume) :
    AEStronglyMeasurable
      (fun t => ∫ y, (-∫ z, dot ((a z).mulVec e) (D t y z)) * K y) volume := by
  have hA : AEStronglyMeasurable (fun z => (a z).mulVec e) volume :=
    (aemeasurable_mulVec a aemeasurable_const).aestronglyMeasurable
  have hD3 : Measurable (fun q : (ℝ × Vec d) × Vec d => D q.1.1 q.1.2 q.2) :=
    hDm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hf : AEStronglyMeasurable (fun q : (ℝ × Vec d) × Vec d =>
      dot ((a q.2).mulVec e) (D q.1.1 q.1.2 q.2))
      (((volume : Measure ℝ).prod (volume : Measure (Vec d))).prod (volume : Measure (Vec d))) :=
    continuous_dot_cr.comp_aestronglyMeasurable (hA.comp_snd.prodMk hD3.aestronglyMeasurable)
  have hU : AEStronglyMeasurable (fun p : ℝ × Vec d =>
      ∫ z, dot ((a z).mulVec e) (D p.1 p.2 z))
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))) :=
    hf.integral_prod_right'
  have hg : AEStronglyMeasurable (fun p : ℝ × Vec d =>
      (-∫ z, dot ((a z).mulVec e) (D p.1 p.2 z)) * K p.2)
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))) :=
    hU.neg.mul hK.comp_snd
  exact hg.integral_prod_right'

/-- **Interval integrability in time** (second half of the first conjunct of b23): for an
integrable `K` and `T ≥ 0`, `t ↦ ∫ u_e(t, y) K(y) dy` is interval integrable on `[0, T]`, where
`u_e = semigroupSolution (a ·) e`; from `|u_e(t, ·)| ≤ Λ|e| C t^{-1/2}`
(`exists_abs_coeffSolution_le`). -/
theorem intervalIntegrable_integral_semigroupSolution_mul (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} (a : CoefficientField d Λ)
    (hG : IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x))
    (e : Vec d) {K : Vec d → ℝ} (hK : Integrable K) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y *
      K y) volume 0 T := by
  obtain ⟨C, hC, hb⟩ := exists_abs_coeffSolution_le hE1 hΛ
  obtain ⟨D, -, -, hDm, hDe⟩ := GreenGradientVersion.exists_measurable_gradY hG hY
  set M : ℝ := Λ * euclideanNorm e * C * ∫ y, ‖K y‖ with hM
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hpow : IntegrableOn (fun t : ℝ => M * t ^ (-(1 / 2 : ℝ))) (Ioc 0 T) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul M
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 h
  have heq : ∀ t ∈ Ioc (0 : ℝ) T,
      (∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y * K y) =
        ∫ y, (-∫ z, dot ((a z).mulVec e) (D t y z)) * K y := by
    intro t ht
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [semigroupSolution]
    rw [integral_coeff_dot_congr (hDe t ht.1 y)]
  have hmeas : AEStronglyMeasurable
      (fun t => ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y * K y)
      (volume.restrict (Ioc 0 T)) := by
    refine ((aestronglyMeasurable_integral_coeffSolution_mul a e hDm
      hK.aestronglyMeasurable).restrict).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (heq t ht).symm
  refine hpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hbt : ∀ y, ‖semigroupSolution (fun a y => (a y).mulVec e) DyG a t y * K y‖ ≤
      Λ * euclideanNorm e * (C / Real.sqrt t) * ‖K y‖ := fun y => by
    rw [norm_mul, Real.norm_eq_abs, semigroupSolution, abs_neg]
    exact mul_le_mul_of_nonneg_right (hb a (G a) (DxG a) (DyG a) hG hY e t ht0 y)
      (norm_nonneg _)
  refine (norm_integral_le_of_norm_le (hK.norm.const_mul _) (Eventually.of_forall hbt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, hM, Real.sqrt_eq_rpow, Real.rpow_neg ht0.le, div_eq_mul_inv]
  ring

end CorrectorRepresentation

end QSH
