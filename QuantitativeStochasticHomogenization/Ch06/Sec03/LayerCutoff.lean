import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub

/-!
# Section 6.3: the boundary layer cutoff and the test function `T_ε` of (6.41)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, (6.41)-(6.42).

The cutoff `η = 1_{ℝ^d \ U_{2R}} ∗ ζ_R` (`boundaryLayerCutoff`) and the test function
`T_ε = η (w^ε - u)` (`boundaryLayerTest`).

* the cutoff is `C^∞` (`contDiff_boundaryLayerCutoff`), takes values in `[0, 1]`
  (`boundaryLayerCutoff_nonneg`, `boundaryLayerCutoff_le_one`), equals `1` where
  `dist(x, Uᶜ) < R` (`boundaryLayerCutoff_eq_one_of_infDist_lt`) and `0` where
  `dist(x, Uᶜ) ≥ 3R` (`boundaryLayerCutoff_eq_zero_of_le_infDist`), and `|∂_k η| ≤ C(d)/R`
  (`exists_abs_coordinateDerivative_boundaryLayerCutoff_le`); for a bounded `U`, `1 - η` has
  compact support contained in `U` (`hasCompactSupport_one_sub_boundaryLayerCutoff`,
  `tsupport_one_sub_boundaryLayerCutoff_subset`);
* `T_ε` has the explicit weak gradient `boundaryLayerTestGradient` on `ℝ^d`
  (`hasWeakGradient_boundaryLayerTest`), the product rule for `η (w^ε - u)` with the weak gradient
  of `w^ε` of `hasWeakGradient_twoScaleExpansion`;
* `T_ε - (w^ε - u) = -(1 - η)(w^ε - u)` has compact support in the bounded open set `U`, hence
  lies in `H¹₀(U)` as soon as `w^ε - u ∈ H¹(U)` (`h01_boundaryLayerTest_sub`), with gradient
  `DT - (Dw - Du)` for every weak gradient `DT` of `T_ε` and `Dw` of `w^ε` in `U`; this uses the
  uniqueness of weak gradients on an open set (`hasWeakGradient_ae_eq_of_isOpen`) and the
  invariance of `H01` under an almost everywhere change of the gradient (`H01.congr_gradient_ae`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)} {R : ℝ}

/-! ## The cutoff -/

private theorem measurableSet_compl_innerParallelSet (hU : MeasurableSet U) (r : ℝ) :
    MeasurableSet (innerParallelSet U r)ᶜ := by
  have h : innerParallelSet U r = U ∩ {x | r < Metric.infDist x Uᶜ} := rfl
  rw [h]
  exact (hU.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).measurableSet).compl

private theorem locallyIntegrable_indicator_layer (hU : MeasurableSet U) (r : ℝ) :
    LocallyIntegrable ((innerParallelSet U r)ᶜ.indicator fun _ => (1 : ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_compl_innerParallelSet hU r)

private theorem integrable_mul_indicator_one {g : Vec d → ℝ} (hg : Integrable g) {A : Set (Vec d)}
    (hA : MeasurableSet A) : Integrable (fun y => g y * A.indicator (fun _ => (1 : ℝ)) y) :=
  hg.mul_bdd (c := 1) (measurable_const.indicator hA).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      by_cases h : y ∈ A
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h])

private theorem dist_le_euclideanNorm_sub (x y : Vec d) : dist y x ≤ euclideanNorm (y - x) := by
  rw [dist_eq_norm]
  exact mollifier_norm_le_euclideanNorm _

/-- **The cutoff of (6.41) is `C^∞`.** -/
theorem contDiff_boundaryLayerCutoff (hU : MeasurableSet U) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (boundaryLayerCutoff U R) :=
  contDiff_mollifierConv hR (locallyIntegrable_indicator_layer hU _)

/-- The cutoff of (6.41) is nonnegative. -/
theorem boundaryLayerCutoff_nonneg (hR : 0 < R) (x : Vec d) : 0 ≤ boundaryLayerCutoff U R x := by
  unfold boundaryLayerCutoff mollifierConv
  exact integral_nonneg fun y => mul_nonneg (scaledMollifier_nonneg hR _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) y)

/-- The cutoff of (6.41) is at most `1`. -/
theorem boundaryLayerCutoff_le_one (hU : MeasurableSet U) (hR : 0 < R) (x : Vec d) :
    boundaryLayerCutoff U R x ≤ 1 := by
  have hA := measurableSet_compl_innerParallelSet hU (2 * R)
  unfold boundaryLayerCutoff mollifierConv
  calc ∫ y, scaledMollifier R (x - y) * ((innerParallelSet U (2 * R))ᶜ.indicator fun _ => (1 : ℝ)) y
      ≤ ∫ y, scaledMollifier R (x - y) :=
        integral_mono (integrable_mul_indicator_one (integrable_scaledMollifier_sub hR x) hA)
          (integrable_scaledMollifier_sub hR x) fun y => by
          refine mul_le_of_le_one_right (scaledMollifier_nonneg hR _) ?_
          by_cases h : y ∈ (innerParallelSet U (2 * R))ᶜ
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h]
            exact zero_le_one
    _ = 1 := integral_scaledMollifier_sub hR x

/-- **The cutoff of (6.41) equals `1` where `dist(x, Uᶜ) < R`** (for every set `U`). -/
theorem boundaryLayerCutoff_eq_one_of_infDist_lt (hR : 0 < R) {x : Vec d}
    (hx : Metric.infDist x Uᶜ < R) : boundaryLayerCutoff U R x = 1 := by
  have key : ∀ y ∈ ball x R,
      ((innerParallelSet U (2 * R))ᶜ.indicator fun _ => (1 : ℝ)) y = (fun _ => (1 : ℝ)) y := by
    intro y hy
    have hy2 : euclideanNorm (y - x) < R := hy
    have hd : dist y x < R := lt_of_le_of_lt (dist_le_euclideanNorm_sub x y) hy2
    have h1 : Metric.infDist y Uᶜ < 2 * R := by
      have := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Uᶜ)
      linarith
    have hy' : y ∈ (innerParallelSet U (2 * R))ᶜ := fun h => absurd h.2 (not_lt.2 h1.le)
    simp only [Set.indicator_of_mem hy']
  unfold boundaryLayerCutoff
  rw [mollifierConv_congr_of_eqOn hR key, mollifierConv_const hR]

/-- **The cutoff of (6.41) vanishes where `dist(x, Uᶜ) ≥ 3R`.** -/
theorem boundaryLayerCutoff_eq_zero_of_le_infDist (hR : 0 < R) {x : Vec d}
    (hx : 3 * R ≤ Metric.infDist x Uᶜ) : boundaryLayerCutoff U R x = 0 := by
  have key : ∀ y ∈ ball x R,
      ((innerParallelSet U (2 * R))ᶜ.indicator fun _ => (1 : ℝ)) y = (fun _ => (0 : ℝ)) y := by
    intro y hy
    have hy2 : euclideanNorm (y - x) < R := hy
    have hd : dist y x < R := lt_of_le_of_lt (dist_le_euclideanNorm_sub x y) hy2
    have h1 : 2 * R < Metric.infDist y Uᶜ := by
      have := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Uᶜ)
      rw [dist_comm] at this
      linarith
    have hyU : y ∈ U := by
      by_contra h
      have := Metric.infDist_zero_of_mem (show y ∈ Uᶜ from h)
      linarith
    have hy' : y ∉ (innerParallelSet U (2 * R))ᶜ := fun h => h ⟨hyU, h1⟩
    simp only [Set.indicator_of_notMem hy']
  unfold boundaryLayerCutoff
  rw [mollifierConv_congr_of_eqOn hR key, mollifierConv_const hR]

/-- **The gradient bound of the cutoff of (6.41):** `|∂_k η| ≤ C(d)/R`. -/
theorem exists_abs_coordinateDerivative_boundaryLayerCutoff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), MeasurableSet U → ∀ R : ℝ, 0 < R →
      ∀ (k : Fin d) (x : Vec d), |coordinateDerivative k (boundaryLayerCutoff U R) x| ≤ C / R := by
  obtain ⟨C, hC, hCb⟩ := exists_integral_abs_coordinateDerivative_scaledMollifier_le (d := d)
  refine ⟨C, hC, fun U hU R hR k x => ?_⟩
  have hA := measurableSet_compl_innerParallelSet hU (2 * R)
  have hi := (integrable_coordinateDerivative_scaledMollifier hR k).comp_sub_left x
  unfold boundaryLayerCutoff
  rw [coordinateDerivative_mollifierConv hR (locallyIntegrable_indicator_layer hU _) k x]
  calc |∫ y, coordinateDerivative k (scaledMollifier R) (x - y) *
          ((innerParallelSet U (2 * R))ᶜ.indicator fun _ => (1 : ℝ)) y|
      ≤ ∫ y, |coordinateDerivative k (scaledMollifier R) (x - y) *
          ((innerParallelSet U (2 * R))ᶜ.indicator fun _ => (1 : ℝ)) y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, |coordinateDerivative k (scaledMollifier R) (x - y)| :=
        integral_mono (integrable_mul_indicator_one hi hA).abs hi.abs fun y => by
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          by_cases h : y ∈ (innerParallelSet U (2 * R))ᶜ
          · rw [Set.indicator_of_mem h, abs_one]
          · rw [Set.indicator_of_notMem h, abs_zero]
            exact zero_le_one
    _ = ∫ y, |coordinateDerivative k (scaledMollifier R) y| :=
        integral_sub_left_eq_self (fun y => |coordinateDerivative k (scaledMollifier R) y|) volume x
    _ ≤ C * R⁻¹ := hCb R hR k
    _ = C / R := by rw [div_eq_mul_inv]

/-! ## Support of `1 - η` -/

private theorem isClosed_le_infDist : IsClosed {x : Vec d | R ≤ Metric.infDist x Uᶜ} :=
  isClosed_le continuous_const (Metric.continuous_infDist_pt _)

private theorem mem_of_le_infDist (hR : 0 < R) {x : Vec d} (hx : R ≤ Metric.infDist x Uᶜ) :
    x ∈ U := by
  by_contra h
  have := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from h)
  linarith

private theorem tsupport_subset_layer {f : Vec d → ℝ}
    (hf : ∀ x, Metric.infDist x Uᶜ < R → f x = 0) :
    tsupport f ⊆ {x | R ≤ Metric.infDist x Uᶜ} := by
  show closure (Function.support f) ⊆ _
  refine closure_minimal (fun x hx => ?_) isClosed_le_infDist
  by_contra h
  exact hx (hf x (not_le.1 h))

private theorem hasCompactSupport_layer (hb : Bornology.IsBounded U) (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ∀ x, Metric.infDist x Uᶜ < R → f x = 0) : HasCompactSupport f := by
  have hS : IsCompact {x : Vec d | R ≤ Metric.infDist x Uᶜ} :=
    Metric.isCompact_of_isClosed_isBounded isClosed_le_infDist
      (hb.subset fun x hx => mem_of_le_infDist hR hx)
  exact hS.of_isClosed_subset (isClosed_tsupport f) (tsupport_subset_layer hf)

/-- For a bounded `U`, `1 - η` has compact support. -/
theorem hasCompactSupport_one_sub_boundaryLayerCutoff (hb : Bornology.IsBounded U) (hR : 0 < R) :
    HasCompactSupport (fun x => 1 - boundaryLayerCutoff U R x) :=
  hasCompactSupport_layer hb hR fun x hx => by
    rw [boundaryLayerCutoff_eq_one_of_infDist_lt hR hx, sub_self]

/-- The support of `1 - η` is contained in `{dist(x, Uᶜ) ≥ R}`, hence in `U`. -/
theorem tsupport_one_sub_boundaryLayerCutoff_subset (hR : 0 < R) :
    tsupport (fun x => 1 - boundaryLayerCutoff U R x) ⊆ U :=
  (tsupport_subset_layer fun x hx => by
    rw [boundaryLayerCutoff_eq_one_of_infDist_lt hR hx, sub_self]).trans fun _ hx =>
    mem_of_le_infDist hR hx

/-! ## Weak gradients: uniqueness on an open set, and `H01` -/

/-- **Uniqueness of weak gradients on an open set.** -/
theorem hasWeakGradient_ae_eq_of_isOpen {f : Vec d → ℝ} {g g' : Vec d → Vec d}
    (hU : IsOpen U) (h : HasWeakGradient U f g) (h' : HasWeakGradient U f g') :
    g =ᵐ[volume.restrict U] g' := by
  have hcomp : ∀ i : Fin d, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → g x i = g' x i := by
    intro i
    have hloc : LocallyIntegrableOn (fun x => g x i - g' x i) U volume :=
      (h i).2.1.sub (h' i).2.1
    have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc hψU => by
      have htest : IsSpatialTest U ψ := ⟨hψ, hψc, hψU⟩
      have e1 := (h i).2.2 ψ htest
      have e2 := (h' i).2.2 ψ htest
      have i1 : IntegrableOn (fun x => g x i * ψ x) U := integrableOn_mul_spatialTest (h i).2.1 htest
      have i2 : IntegrableOn (fun x => g' x i * ψ x) U :=
        integrableOn_mul_spatialTest (h' i).2.1 htest
      have hsplit : ∫ x in U, g x i * ψ x = ∫ x in U, g' x i * ψ x := by linarith
      have e0 : ∫ x, ψ x • (g x i - g' x i) = ∫ x in U, (g x i - g' x i) * ψ x := by
        rw [setIntegral_eq_integral_of_tsupport_subset hψU]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [smul_eq_mul]
        ring
      have e : ∫ x in U, (g x i - g' x i) * ψ x =
          (∫ x in U, g x i * ψ x) - ∫ x in U, g' x i * ψ x := by
        rw [← integral_sub i1 i2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        ring
      rw [e0, e, hsplit, sub_self]
    filter_upwards [h0] with x hx hxU
    linarith [hx hxU]
  refine (ae_restrict_iff' hU.measurableSet).2 ?_
  filter_upwards [ae_all_iff.2 hcomp] with x hx hxU
  exact funext fun i => hx i hxU

/-- `H01` only depends on the gradient up to a null set. -/
theorem H01.congr_gradient_ae {u : Vec d → ℝ} {g g' : Vec d → Vec d} (hU : IsOpen U)
    (h : H01 U u g) (hg : g =ᵐ[volume.restrict U] g') : H01 U u g' := by
  obtain ⟨hu2, hg2, hw, v, hv, hvu, hvg⟩ := h
  refine ⟨hu2, hg2.ae_eq hg, hasWeakGradient_congr_ae hU hw Filter.EventuallyEq.rfl hg, v, hv,
    hvu, hvg.congr fun n => ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  simp only [hx]

/-! ## The test function `T_ε` -/

/-- `W^{1,p}(ℝ^d) ⊆ H¹_loc(ℝ^d)` for `p ≥ 2`. -/
theorem IsW1p.isH1Loc {p : ℝ≥0∞} (hp : 2 ≤ p) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1p Set.univ p u Du) : IsH1Loc u Du := by
  refine ⟨fun R _ => ?_, h.2.2⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_zero_lt_top R).ne
  have hu := h.1
  have hD := h.2.1
  rw [Measure.restrict_univ] at hu hD
  exact ⟨(hu.mono_measure Measure.restrict_le_self).mono_exponent hp,
    (hD.mono_measure Measure.restrict_le_self).mono_exponent hp⟩

/-- **The explicit weak gradient of `T_ε`** (6.41): the product rule for `η (w^ε - u)`,
`∇T_ε = η (∇w^ε - Du) + (w^ε - u) ∇η`, with the weak gradient of `w^ε` of
`twoScaleExpansionGradient`. -/
def boundaryLayerTestGradient (U : Set (Vec d)) (ε : ℝ) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (x : Vec d) : Vec d :=
  boundaryLayerCutoff U (boundaryLayerWidth d ε) x •
      (twoScaleExpansionGradient ε Du φ Dφ x - Du x) +
    (twoScaleExpansion ε u Du φ x - u x) •
      gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x

/-- **`T_ε` has a weak gradient on `ℝ^d`** (6.41), namely `boundaryLayerTestGradient`, for
`u ∈ H¹_loc(ℝ^d)`, correctors `D` and `ε ∈ (0, 1/2]`. -/
theorem hasWeakGradient_boundaryLayerTest {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (hU : MeasurableSet U) (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsH1Loc u Du) :
    HasWeakGradient Set.univ (boundaryLayerTest U ε u Du D.φ)
      (boundaryLayerTestGradient U ε u Du D.φ D.Dφ) := by
  have hR : 0 < boundaryLayerWidth d ε := boundaryLayerWidth_pos hε hε2
  have hw := hasWeakGradient_twoScaleExpansion D hε hu
  have hsub : HasWeakGradient Set.univ (fun x => twoScaleExpansion ε u Du D.φ x - u x)
      (fun x => twoScaleExpansionGradient ε Du D.φ D.Dφ x - Du x) :=
    hasWeakGradient_sub hw hu.2
  have hm := hsub.mul_smooth (contDiff_boundaryLayerCutoff hU hR)
  have e : boundaryLayerTest U ε u Du D.φ = fun x =>
      (twoScaleExpansion ε u Du D.φ x - u x) *
        boundaryLayerCutoff U (boundaryLayerWidth d ε) x :=
    funext fun x => mul_comm _ _
  rw [e]
  exact hm

/-- `hasWeakGradient_boundaryLayerTest` for `u ∈ W^{1,p}(ℝ^d)`, `p ≥ 2`. -/
theorem hasWeakGradient_boundaryLayerTest_of_isW1p {Λ : ℝ} {a : CoefficientField d Λ}
    {aBar : Mat d} (hU : MeasurableSet U) (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {p : ℝ≥0∞} (hp : 2 ≤ p) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsW1p Set.univ p u Du) :
    HasWeakGradient Set.univ (boundaryLayerTest U ε u Du D.φ)
      (boundaryLayerTestGradient U ε u Du D.φ D.Dφ) :=
  hasWeakGradient_boundaryLayerTest hU D hε hε2 (hu.isH1Loc hp)

/-! ## `T_ε - (w^ε - u) ∈ H¹₀(U)` -/

/-- **`T_ε - (w^ε - u) ∈ H¹₀(U)`, with its explicit gradient.** For a bounded open `U`,
`ε ∈ (0, 1/2]`, `w^ε - u ∈ H¹(U)` with weak gradient `Dw - Du`, the function
`T_ε - (w^ε - u) = -(1 - η)(w^ε - u)` lies in `H¹₀(U)`, with gradient
`(η - 1)(Dw - Du) + (w^ε - u) ∇η`. -/
theorem h01_boundaryLayerTest_sub_explicit (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {φ : Vec d → Vec d → ℝ} {Dw : Vec d → Vec d} (hu : HasWeakGradient U u Du)
    (hw : HasWeakGradient U (twoScaleExpansion ε u Du φ) Dw)
    (hwu2 : MemLp (fun x => twoScaleExpansion ε u Du φ x - u x) 2 (volume.restrict U))
    (hDw2 : ∀ i, MemLp (fun x => (Dw x - Du x) i) 2 (volume.restrict U)) :
    H01 U (fun x => boundaryLayerTest U ε u Du φ x - (twoScaleExpansion ε u Du φ x - u x))
      (fun x => (boundaryLayerCutoff U (boundaryLayerWidth d ε) x - 1) • (Dw x - Du x) +
        (twoScaleExpansion ε u Du φ x - u x) •
          gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x) := by
  have hR : 0 < boundaryLayerWidth d ε := boundaryLayerWidth_pos hε hε2
  have hwu : HasWeakGradient U (fun x => twoScaleExpansion ε u Du φ x - u x)
      (fun x => Dw x - Du x) := hasWeakGradient_sub hw hu
  have hη : ContDiff ℝ (⊤ : ℕ∞)
      (fun x => boundaryLayerCutoff U (boundaryLayerWidth d ε) x - 1) :=
    (contDiff_boundaryLayerCutoff hU.measurableSet hR).sub contDiff_const
  have hz : ∀ x, Metric.infDist x Uᶜ < boundaryLayerWidth d ε →
      boundaryLayerCutoff U (boundaryLayerWidth d ε) x - 1 = 0 := fun x hx => by
    rw [boundaryLayerCutoff_eq_one_of_infDist_lt hR hx, sub_self]
  have hηc := hasCompactSupport_layer hb hR hz
  have hηU : tsupport (fun x => boundaryLayerCutoff U (boundaryLayerWidth d ε) x - 1) ⊆ U :=
    (tsupport_subset_layer hz).trans fun _ hx => mem_of_le_infDist hR hx
  have h := h01_cutoff_mul_of_isOpen hU hwu2 hDw2 hwu hη hηc hηU
  have hgrad : ∀ x, gradient (fun y => boundaryLayerCutoff U (boundaryLayerWidth d ε) y - 1) x =
      gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x := fun x => by
    funext i
    simp [gradient, coordinateDerivative, fderiv_sub_const]
  refine h.congr (fun x => ?_) (fun x => ?_)
  · simp only [boundaryLayerTest]
    ring
  · simp only [hgrad]

/-- **`T_ε - (w^ε - u) ∈ H¹₀(U)`** (the proof of Theorem 6.11, Step 1, used for (6.52)). Let `U`
be bounded and open, `ε ∈ (0, 1/2]`, `w^ε - u ∈ H¹(U)`, `Dw` a weak gradient of `w^ε` and `DT` a
weak gradient of `T_ε` in `U`. Then `T_ε - (w^ε - u) = -(1 - η)(w^ε - u)`, which has compact
support in `U`, lies in `H¹₀(U)` with weak gradient `DT - (Dw - Du)`. -/
theorem h01_boundaryLayerTest_sub (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {φ : Vec d → Vec d → ℝ} {Dw DT : Vec d → Vec d} (hu : HasWeakGradient U u Du)
    (hw : HasWeakGradient U (twoScaleExpansion ε u Du φ) Dw)
    (hwu2 : MemLp (fun x => twoScaleExpansion ε u Du φ x - u x) 2 (volume.restrict U))
    (hDw2 : ∀ i, MemLp (fun x => (Dw x - Du x) i) 2 (volume.restrict U))
    (hT : HasWeakGradient U (boundaryLayerTest U ε u Du φ) DT) :
    H01 U (fun x => boundaryLayerTest U ε u Du φ x - (twoScaleExpansion ε u Du φ x - u x))
      (fun x => DT x - (Dw x - Du x)) := by
  have h := h01_boundaryLayerTest_sub_explicit hU hb hε hε2 hu hw hwu2 hDw2
  have hwu : HasWeakGradient U (fun x => twoScaleExpansion ε u Du φ x - u x)
      (fun x => Dw x - Du x) := hasWeakGradient_sub hw hu
  have hT' : HasWeakGradient U
      (fun x => boundaryLayerTest U ε u Du φ x - (twoScaleExpansion ε u Du φ x - u x))
      (fun x => DT x - (Dw x - Du x)) := hasWeakGradient_sub hT hwu
  exact h.congr_gradient_ae hU (hasWeakGradient_ae_eq_of_isOpen hU h.2.2.1 hT')

end QSH
