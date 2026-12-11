import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# A jointly measurable version of `∇_yP`

Filled gap (batch c64, Lemma 9.14, AKM.txt 23166–23180): the book uses `∇_yP(t, x, ·)` and
`∇ₓP(t, ·, y)` as functions of `(t, x, y)` (integrals in time of (9.67) and Lemma A.4). The
hypothesis `IsGreenFamily` pins the slices `DyG t x ·` as weak gradients but carries no joint
measurability of `DyG`. Ruling of the team director (c64, Q2): no statement change; a measurable
version is built.

For `t > 0` the slice `y ↦ P(t, x, y)` has the locally integrable weak gradient `DyG t x`. Its
mollifications `ρₙ ⋆ ∂_iP(t, x, ·)` are written with `P` alone,
`(ρₙ ⋆ ∂_iP(t, x, ·))(y) = ∫ P(t, x, y') ∂_iρₙ(y − y') dy'` (`mollifiedPartial_eq_convolution`), so
they are measurable in `(t, x, y)`; their limit `gradYVersion` is measurable
(`measurable_gradYVersion`) and equals `DyG t x` almost everywhere in `y` (Lebesgue
differentiation, `gradYVersion_ae_eq`). Since weak gradients enter every statement only through
integrals, `G` is a parabolic Green function also with `gradYVersion` in place of `DyG`
(`isParabolicGreenFunction_gradYVersion`).
-/

open MeasureTheory Set Filter
open scoped Topology Convolution

noncomputable section

namespace QSH

open SemigroupRegularity

namespace GreenGradientVersion

variable {d : ℕ}

/-- The bump function of radii `1/(n + 1)` and `2/(n + 1)` at `0`. -/
def bump (n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 * (1 / ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The mollifier `ρₙ`, of integral `1`. -/
def mollifier (n : ℕ) : Vec d → ℝ := (bump n).normed volume

theorem contDiff_mollifier (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier (d := d) n) :=
  (bump n).contDiff_normed

theorem continuous_fderiv_mollifier_apply (n : ℕ) (v : Vec d) :
    Continuous (fun y => fderiv ℝ (mollifier (d := d) n) y v) :=
  ((contDiff_mollifier n).continuous_fderiv (by simp)).clm_apply continuous_const

/-- `y' ↦ ρₙ(y − y')` is a test function. -/
theorem isSpatialTest_mollifier_sub (n : ℕ) (y : Vec d) :
    IsSpatialTest univ (fun y' => mollifier (d := d) n (y - y')) :=
  ⟨(contDiff_mollifier n).comp (contDiff_const.sub contDiff_id),
    (bump n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft y), subset_univ _⟩

theorem coordinateDerivative_mollifier_sub (n : ℕ) (y : Vec d) (i : Fin d) (y' : Vec d) :
    coordinateDerivative i (fun y' => mollifier (d := d) n (y - y')) y' =
      -fderiv ℝ (mollifier n) (y - y') (unitVector i) := by
  have hρ : DifferentiableAt ℝ (mollifier (d := d) n) (y - y') :=
    ((contDiff_mollifier n).differentiable (by simp)) _
  have h : HasFDerivAt (fun y' => mollifier (d := d) n (y - y'))
      ((fderiv ℝ (mollifier n) (y - y')).comp (-ContinuousLinearMap.id ℝ (Vec d))) y' :=
    hρ.hasFDerivAt.comp y' ((hasFDerivAt_id y').const_sub y)
  unfold coordinateDerivative
  rw [h.fderiv]
  simp

/-- `∫ P(t, x, y') ∂_iρₙ(y − y') dy'`, with `P` extended by `0` to `t ≤ 0`. -/
def mollifiedPartial (G : ℝ → Vec d → Vec d → ℝ) (n : ℕ) (i : Fin d)
    (p : ℝ × Vec d × Vec d) : ℝ :=
  ∫ y', greenPos G p.1 p.2.1 y' * fderiv ℝ (mollifier n) (p.2.2 - y') (unitVector i)

/-- **The measurable version of `∇_yP`**: the limit of the mollified partial derivatives (and `0`
where the limit does not exist). -/
def gradYVersion (G : ℝ → Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : Vec d :=
  fun i => limUnder atTop (fun n => mollifiedPartial G n i (t, x, y))

variable {Λ : ℝ} {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : ℝ → Vec d → Vec d → Vec d}

theorem measurable_mollifiedPartial
    (hG : ContinuousOn (fun p : ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (n : ℕ) (i : Fin d) : Measurable (mollifiedPartial G n i) := by
  have hm : Measurable (fun q : (ℝ × Vec d × Vec d) × Vec d =>
      greenPos G q.1.1 q.1.2.1 q.2 * fderiv ℝ (mollifier n) (q.1.2.2 - q.2) (unitVector i)) :=
    ((measurable_greenPos hG).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd))).mul
      ((continuous_fderiv_mollifier_apply n _).measurable.comp
        (measurable_fst.snd.snd.sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

theorem measurable_gradYVersion
    (hG : ContinuousOn (fun p : ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ)) :
    Measurable (fun p : ℝ × Vec d × Vec d => gradYVersion G p.1 p.2.1 p.2.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : ℝ × Vec d × Vec d) => mollifiedPartial G n i p)
    fun n => (measurable_mollifiedPartial hG n i).stronglyMeasurable).measurable

/-- The mollified partial derivative is the mollification of the weak partial derivative. -/
theorem mollifiedPartial_eq_convolution
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) {t : ℝ}
    (ht : 0 < t) (x : Vec d) (n : ℕ) (i : Fin d) (y : Vec d) :
    mollifiedPartial G n i (t, x, y) =
      (mollifier n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y' => DyG t x y' i) y := by
  have hw := (hY t ht x i).2.2 _ (isSpatialTest_mollifier_sub n y)
  simp only [Measure.restrict_univ, coordinateDerivative_mollifier_sub, mul_neg,
    integral_neg, neg_inj] at hw
  rw [convolution_lsmul_swap]
  unfold mollifiedPartial
  simp only [greenPos_of_pos ht, smul_eq_mul]
  rw [hw]
  exact integral_congr_ae (Eventually.of_forall fun y' => mul_comm _ _)

theorem gradYVersion_ae_eq
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) {t : ℝ}
    (ht : 0 < t) (x : Vec d) : gradYVersion G t x =ᵐ[volume] DyG t x := by
  have hcomp : ∀ i : Fin d, ∀ᵐ y ∂(volume : Measure (Vec d)),
      gradYVersion G t x y i = DyG t x y i := by
    intro i
    have hloc : LocallyIntegrable (fun y' => DyG t x y' i) volume :=
      locallyIntegrableOn_univ.1 (hY t ht x i).2.1
    have hφ : Tendsto (fun n => (bump (d := d) n).rOut) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      rw [mul_zero] at h
      exact h
    have h'φ : ∀ᶠ n in atTop, (bump (d := d) n).rOut ≤ 2 * (bump (d := d) n).rIn :=
      Eventually.of_forall fun n => le_rfl
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ h'φ hloc]
      with y hy
    show limUnder atTop (fun n => mollifiedPartial G n i (t, x, y)) = _
    have e : (fun n => mollifiedPartial G n i (t, x, y)) =
        fun n => ((bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y' => DyG t x y' i) y :=
      funext fun n => mollifiedPartial_eq_convolution hY ht x n i y
    rw [e]
    exact hy.limUnder_eq
  filter_upwards [ae_all_iff.2 hcomp] with y hy
  exact funext hy

/-- A weak gradient may be changed on a null set. -/
theorem hasWeakGradient_congr_ae {f : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : HasWeakGradient univ f g) (hg : g =ᵐ[volume] g') : HasWeakGradient univ f g' := by
  intro i
  have hi : (fun y => g y i) =ᵐ[volume] fun y => g' y i := hg.mono fun y hy => congrFun hy i
  refine ⟨(h i).1, ?_, fun φ hφ => ?_⟩
  · exact locallyIntegrableOn_univ.2 ((locallyIntegrableOn_univ.1 (h i).2.1).congr hi)
  · rw [(h i).2.2 φ hφ]
    exact congrArg Neg.neg (integral_congr_ae ((ae_restrict_of_ae hi).mono
      fun y (hy : g y i = g' y i) => by
      show g y i * φ y = g' y i * φ y
      rw [hy]))

theorem restrict_ball_prod_eq (R t₀ t₁ : ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) =
      ((volume : Measure (Vec d)).restrict (ball (0 : Vec d) R)).prod
        ((volume : Measure ℝ).restrict (Icc t₀ t₁)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem grad_comp_ae_eq_gradYVersion
    (hG : ContinuousOn (fun p : ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) (x : Vec d)
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (gw : Vec d × ℝ → Vec d) (i : Fin d)
    (h1 : AEStronglyMeasurable (fun z => gw z i)
      (((volume : Measure (Vec d)).restrict (ball (0 : Vec d) R)).prod
        ((volume : Measure ℝ).restrict (Icc t₀ t₁))))
    (hw : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, gw z = DyG z.2 x z.1) :
    (fun z => gw z i) =ᵐ[((volume : Measure (Vec d)).restrict (ball (0 : Vec d) R)).prod
        ((volume : Measure ℝ).restrict (Icc t₀ t₁))]
      fun z => gradYVersion G z.2 x z.1 i := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball 0 R).measurableSet
  have hvm : Measurable (fun z : Vec d × ℝ => gradYVersion G z.2 x z.1 i) :=
    (measurable_pi_apply i).comp ((measurable_gradYVersion hG).comp (measurable_snd.prodMk
      (measurable_const.prodMk measurable_fst)))
  refine ae_eq_of_ae_ae_swap h1 hvm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t htI
  have ht : 0 < t := ht₀.trans_le htI.1
  filter_upwards [ae_restrict_of_ae (gradYVersion_ae_eq hY ht x), ae_restrict_mem hBm]
    with y hy hyB
  have e1 : gw (y, t) = DyG t x y := hw (y, t) ⟨hyB, htI⟩
  have e2 : gradYVersion G t x y i = DyG t x y i := congrFun hy i
  exact (congrFun e1 i).trans e2.symm

/-- On every bounded cylinder the gradient of a piece of `solves_snd` agrees almost everywhere
with the version. -/
theorem grad_ae_eq_gradYVersion
    (hG : ContinuousOn (fun p : ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) (x : Vec d)
    {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (w : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁))
    (hw : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, w.grad z = DyG z.2 x z.1) :
    w.grad =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)]
      fun z => gradYVersion G z.2 x z.1 := by
  have hcomp : ∀ i : Fin d, (fun z => w.grad z i)
      =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)]
        fun z => gradYVersion G z.2 x z.1 i := by
    intro i
    have h1 := (w.gradMemL2 i).aestronglyMeasurable
    rw [restrict_ball_prod_eq] at h1 ⊢
    exact grad_comp_ae_eq_gradYVersion hG hY x ht₀ w.grad i h1 hw
  filter_upwards [ae_all_iff.2 hcomp] with z hz
  exact funext hz

/-- **`G` is a parabolic Green function with the measurable version of `∇_yP`.** -/
theorem isParabolicGreenFunction_gradYVersion (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) :
    IsParabolicGreenFunction a G DxG (gradYVersion G) where
  continuousOn := hG.continuousOn
  nonneg := hG.nonneg
  solves_fst := hG.solves_fst
  initial_fst := hG.initial_fst
  solves_snd x := by
    intro R hR t₀ t₁ ht₀ ht₀₁
    obtain ⟨w, hw, hsol⟩ := hG.solves_snd x R hR t₀ t₁ ht₀ ht₀₁
    have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball 0 R).measurableSet
    have hae := grad_ae_eq_gradYVersion hG.continuousOn hY x ht₀ w fun z hz => (hw z hz).2
    let w' : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁) :=
      { toFun := w.toFun
        grad := fun z => gradYVersion G z.2 x z.1
        memL2 := w.memL2
        gradMemL2 := fun i => (w.gradMemL2 i).ae_eq (hae.mono fun z hz => by rw [hz])
        sliceWeakGradient := by
          filter_upwards [w.sliceWeakGradient, ae_restrict_mem measurableSet_Icc] with t h htI
          have ht : 0 < t := ht₀.trans_le htI.1
          intro i φ hφ hφc hφs
          rw [h i φ hφ hφc hφs]
          refine congrArg Neg.neg (setIntegral_congr_ae hBm ?_)
          filter_upwards [gradYVersion_ae_eq hY ht x] with y hy hyB
          simp only [PDE.parSlice]
          rw [(hw (y, t) ⟨hyB, htI⟩).2, hy]
        sliceL2loc := w.sliceL2loc
        weakCont := w.weakCont }
    refine ⟨w', fun z hz => ⟨(hw z hz).1, rfl⟩, fun φ => ?_⟩
    obtain ⟨h1, h2⟩ := hsol φ
    have he : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)),
        -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot ((a z.1).mulVec (w.grad z) + (fun _ => (0 : Vec d)) z)
              (PDE.parSpaceGrad φ.toFun z) =
          -(w'.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot ((a z.1).mulVec (w'.grad z) + (fun _ => (0 : Vec d)) z)
              (PDE.parSpaceGrad φ.toFun z) :=
      hae.mono fun z hz => by
        show _ = -(w.toFun z * _) + dot ((a z.1).mulVec (gradYVersion G z.2 x z.1) + _) _
        rw [hz]
    exact ⟨h1.congr_fun_ae he, (integral_congr_ae he).symm.trans h2⟩
  initial_snd := hG.initial_snd
  symm := hG.symm
  mass_fst := hG.mass_fst
  mass_snd := hG.mass_snd

/-- **A jointly measurable `∇_yP`** (Filled gap): from a parabolic Green function with weak
`y`-gradients `DyG t x` at every time, a jointly measurable `D` with the same properties, equal to
`DyG t x` almost everywhere for every `t > 0` and `x`. -/
theorem exists_measurable_gradY (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) :
    ∃ D : ℝ → Vec d → Vec d → Vec d, IsParabolicGreenFunction a G DxG D ∧
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x)) ∧
      Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, D t x =ᵐ[volume] DyG t x :=
  ⟨gradYVersion G, isParabolicGreenFunction_gradYVersion hG hY,
    fun t ht x => hasWeakGradient_congr_ae (hY t ht x) (gradYVersion_ae_eq hY ht x).symm,
    measurable_gradYVersion hG.continuousOn, fun _ ht x => gradYVersion_ae_eq hY ht x⟩

end GreenGradientVersion

end QSH
