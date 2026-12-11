import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Moment
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityGradient
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalCoefficientRepresentative
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient

/-!
# Lemma 9.14, the estimate (9.64) on `∂ₜm`

AKM.txt 23166–23256. By (9.67), `∂ₜm(t, y)·e_k = Λ u_k(t, y)` with `u_k` the solution (9.2) of
(9.68) with the datum `Λ⁻¹ a(·)e_k` (`Lemma914.hasDerivAt_greenMoment`). Theorem 9.1 applied to
these `d` data gives (9.64).

Two data of Theorem 9.1 are not part of the hypotheses of Section 9.2 as printed and are
**filled** here (batch c64, lc-team-c ruling):

* Filled gap: the datum `a(·)e_k` is taken at the Lebesgue points of `a`
  (`momentDatum`, the limit superior of smooth averages of the entries over shrinking balls).
  It is a version of `a(·)e_k` for every coefficient field, `ℤ^d`-stationary, jointly measurable,
  and `g(x)` is `F(B₁(x))`-measurable for every `x`, which point values of `a` are not.
* Filled gap: `∇_yP` is replaced by its measurable version `gradYVersion` (file
  `GreenGradientVersion`), jointly measurable in `(a, t, x, y)` (`measurable_gradYVersion_family`).

| book step | Lean | status |
|---|---|---|
| (9.67) `∂ₜm·e_k = Λ u_k(t, y)` | `deriv_greenMoment_eq` | proved from Proposition E.1 |
| data of Theorem 9.1 for `a e_k` | `isSemigroupDecayData_moment` | proved (filled gaps above) |
| (9.64) | `estimate_9_64_of` | printed step proved; inputs open (E.1, Theorem 9.1) |
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma914

open SemigroupRegularity GreenGradientVersion

variable {d : ℕ} {Λ : ℝ}

/-! ## The measurable version of `∇_yP`, jointly in the coefficient field -/

section Family

variable {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}

theorem measurable_greenPos_family
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      greenPos (G p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  classical
  unfold greenPos
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst) hG measurable_const

theorem measurable_mollifiedPartial_family
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) (n : ℕ) (i : Fin d) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      GreenGradientVersion.mollifiedPartial (G p.1) n i (p.2.1, p.2.2.1, p.2.2.2)) := by
  have hm : Measurable (fun q : (CoefficientField d Λ × ℝ × Vec d × Vec d) × Vec d =>
      greenPos (G q.1.1) q.1.2.1 q.1.2.2.1 q.2 *
        fderiv ℝ (mollifier n) (q.1.2.2.2 - q.2) (unitVector i)) :=
    ((measurable_greenPos_family hG).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk measurable_snd)))).mul
      ((continuous_fderiv_mollifier_apply n _).measurable.comp
        (measurable_fst.snd.snd.snd.sub measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

/-- Filled gap: `(a, t, x, y) ↦ ∇_yP` (measurable version) is measurable. -/
theorem measurable_gradYVersion_family
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      gradYVersion (G p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : CoefficientField d Λ × ℝ × Vec d × Vec d) =>
      GreenGradientVersion.mollifiedPartial (G p.1) n i (p.2.1, p.2.2.1, p.2.2.2))
    fun n => (measurable_mollifiedPartial_family hG n i).stronglyMeasurable).measurable

end Family

/-! ## The datum `a(·)e_k` at the Lebesgue points of `a` -/

/-- The entry `a_{jk}(x)`, as the limit superior of smooth averages of `a_{jk}` over the balls of
radius `1/(n+1)` around `x`. -/
def coeffEntry (j k : Fin d) (a : CoefficientField d Λ) (x : Vec d) : ℝ :=
  limsup (fun n => testIntegral a (averagingTest x n) j k) atTop

/-- Filled gap: the datum `Λ⁻¹ a(·)e_k` of (9.68), taken at the Lebesgue points of `a`. -/
def momentDatum (k : Fin d) (a : CoefficientField d Λ) (x : Vec d) : Vec d :=
  fun j => Λ⁻¹ * coeffEntry j k a x

attribute [local irreducible] averagingTest testIntegral

theorem measurable_averagingObservation_joint (n : ℕ) (i j : Fin d) :
    Measurable (fun p : CoefficientField d Λ × Vec d =>
      testIntegral p.1 (averagingTest p.2 n) i j) := by
  have hm : Measurable (fun p : Vec d × CoefficientField d Λ =>
      testIntegral p.2 (averagingTest p.1 n) i j) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (x : Vec d) (a : CoefficientField d Λ) => testIntegral a (averagingTest x n) i j)
      (fun a => continuous_averagingObservation n i j a)
      (fun x => measurable_testIntegral (averagingTest x n) i j)
  exact hm.comp measurable_swap

theorem measurable_momentDatum (k : Fin d) :
    Measurable (fun p : CoefficientField d Λ × Vec d => momentDatum k p.1 p.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  exact (Measurable.limsup fun n =>
    measurable_averagingObservation_joint (Λ := Λ) n j k).const_mul _

theorem colField_apply (a : CoefficientField d Λ) (k j : Fin d) (x : Vec d) :
    colField a k x j = Λ⁻¹ * a x j k := by
  simp [colField, unitVector]

theorem momentDatum_ae_eq (a : CoefficientField d Λ) (k : Fin d) :
    momentDatum k a =ᵐ[volume] colField a k := by
  have h := ae_all_iff.2 fun j => ae_tendsto_averagingObservation a j k
  filter_upwards [h] with x hx
  funext j
  rw [colField_apply]
  show Λ⁻¹ * limsup (fun n => testIntegral a (averagingTest x n) j k) atTop = _
  rw [(hx j).limsup_eq]

theorem momentDatum_le (hΛ : 0 < Λ) (a : CoefficientField d Λ) (k : Fin d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), euclideanNorm (momentDatum k a x) ≤ 1 := by
  filter_upwards [momentDatum_ae_eq a k] with x hx
  rw [hx]
  exact euclideanNorm_colField_le hΛ a k x

theorem colField_translate (a : CoefficientField d Λ) (k : Fin d) (s x : Vec d) :
    colField a k (x + s) = colField (translate s a) k x := by
  funext j
  rw [colField_apply, colField_apply]
  show Λ⁻¹ * a.field (x + s) j k = Λ⁻¹ * a.field (s + x) j k
  rw [add_comm]

theorem isStationaryRandomField_momentDatum (P : Measure (CoefficientField d Λ)) (k : Fin d) :
    IsStationaryRandomField P (momentDatum k) := by
  refine ⟨measurable_momentDatum k, fun z => Eventually.of_forall fun a => ?_⟩
  set s := latticeShift z
  have h1 : (fun x => momentDatum k a (x + s)) =ᵐ[volume] fun x => colField a k (x + s) :=
    (measurePreserving_add_right (volume : Measure (Vec d)) s).quasiMeasurePreserving.ae_eq_comp
      (momentDatum_ae_eq a k)
  filter_upwards [h1, momentDatum_ae_eq (translate s a) k] with x hx1 hx2
  rw [hx1, hx2, colField_translate]

theorem closedBall_subset_ball_one (x : Vec d) (n : ℕ) :
    Metric.closedBall x (1 / ((↑(n + d) : ℝ) + 1)) ⊆ ball x 1 := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  show euclideanNorm (y - x) < 1
  refine (euclideanNorm_le_mul_norm (y - x)).trans_lt ?_
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpos : (0 : ℝ) < (↑(n + d) : ℝ) + 1 := by positivity
  calc (d : ℝ) * ‖y - x‖ ≤ d * (1 / ((↑(n + d) : ℝ) + 1)) := mul_le_mul_of_nonneg_left hy hd
    _ < 1 := by
      rw [mul_one_div, div_lt_one hpos]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem measurable_coeffEntry_local (j k : Fin d) (x : Vec d) :
    Measurable[localSigma (ball x 1)] (fun a : CoefficientField d Λ => coeffEntry j k a x) := by
  have e : (fun a : CoefficientField d Λ => coeffEntry j k a x) = fun a =>
      limsup (fun n => testIntegral a (averagingTest x (n + d)) j k) atTop := by
    funext a
    exact (Filter.limsup_nat_add (fun n => testIntegral a (averagingTest x n) j k) d).symm
  rw [e]
  exact Measurable.limsup (mδ := localSigma (ball x 1)) fun n =>
    measurable_testIntegral_localSigma (averagingTest x (n + d))
      ((tsupport_averagingTest_subset x (n + d)).trans (closedBall_subset_ball_one x n)) j k

theorem measurable_momentDatum_local (k : Fin d) (x : Vec d) :
    Measurable[localSigma (ball x 1)] (fun a : CoefficientField d Λ => momentDatum k a x) := by
  let _ : MeasurableSpace (CoefficientField d Λ) := localSigma (ball x 1)
  exact Measurable.of_eval fun j => (measurable_coeffEntry_local j k x).const_mul _

/-- **The data of Theorem 9.1 for the datum `Λ⁻¹ a(·)e_k`** (with the filled gaps). -/
theorem isSemigroupDecayData_moment (hΛ : 0 < Λ) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsGreenFunctionData P G DxG DyG) (k : Fin d) :
    IsSemigroupDecayData P (momentDatum k) G DxG (fun a => gradYVersion (G a)) where
  law := hD.law
  stationary := isStationaryRandomField_momentDatum P k
  bounded := fun a => momentDatum_le hΛ a k
  localDependence := fun x => measurable_momentDatum_local k x
  green := fun a =>
    isParabolicGreenFunction_gradYVersion (hD.family.green a) (hD.family.sliceGradY a)
  sliceGradY := fun a t ht x =>
    GreenGradientVersion.hasWeakGradient_congr_ae (hD.family.sliceGradY a t ht x)
    (gradYVersion_ae_eq (hD.family.sliceGradY a) ht x).symm
  sliceGradX := hD.family.sliceGradX
  measurable_gradY := measurable_gradYVersion_family hD.family.measurable_green
  measurable_green := hD.family.measurable_green

/-! ## (9.67): `∂ₜm·e_k` is the solution with the datum `a e_k` -/

theorem kernelSolution_colFieldMeas_eq (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (a : CoefficientField d Λ) (k : Fin d) (t : ℝ) (y : Vec d) :
    kernelSolution (colFieldMeas a k) (gradYVersion (G a)) t y =
      semigroupSolution (momentDatum k) (fun a => gradYVersion (G a)) a t y := by
  unfold kernelSolution semigroupSolution
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [colField_ae_eq a k, momentDatum_ae_eq a k] with x h1 h2
  rw [← h1, h2]

/-- The constants of Proposition E.1 at `α = (2Λ)⁻¹`, for the measurable version of `∇_yP`. -/
theorem exists_bounds_gradYVersion (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C α : ℝ, 0 < α ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      0 ≤ C ∧ HasGaussianBound G C α ∧ HasGradYCylinderBound (gradYVersion G) C α := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by
    rw [hαdef]; exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  refine ⟨Cf α, α, hα.1, fun a G DxG DyG hG hY => ?_⟩
  have hb := hCf a G DxG (gradYVersion G) (isParabolicGreenFunction_gradYVersion hG hY) α hα
  have hGa : HasGaussianBound G (Cf α) α := fun t ht x y => (hb t ht x y).1
  have hB : HasGradYCylinderBound (gradYVersion G) (Cf α) α := fun t ht x y r hr =>
    le_trans (by gcongr; exact le_add_self) ((hb t ht x y).2 r hr)
  have hC : 0 ≤ Cf α := by
    have h := hGa 1 one_pos 0 0
    simp only [sub_self, Real.one_rpow, mul_one] at h
    have e : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [e, mul_zero, zero_div, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  exact ⟨hC, hGa, hB⟩

/-- **(9.67)**: `∂ₜm(t, y) = (Λ u_k(t, y))_k`, `u_k` the solution (9.2) with the datum
`momentDatum k`. -/
theorem deriv_greenMoment_eq (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hF : IsGreenFamily G DxG DyG) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t)
    (y : Vec d) :
    deriv (fun τ => greenFirstMoment (G a) τ y) t =
      fun k => Λ * semigroupSolution (momentDatum k) (fun a => gradYVersion (G a)) a t y := by
  obtain ⟨C, α, hα, hb⟩ := exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨hC, hGa, hB⟩ := hb a (G a) (DxG a) (DyG a) (hF.green a) (hF.sliceGradY a)
  have hG' := isParabolicGreenFunction_gradYVersion (hF.green a) (hF.sliceGradY a)
  have hY' : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x)
      (gradYVersion (G a) t x) := fun t ht x =>
    GreenGradientVersion.hasWeakGradient_congr_ae (hF.sliceGradY a t ht x)
      (gradYVersion_ae_eq (hF.sliceGradY a) ht x).symm
  have hm := measurable_gradYVersion (hF.green a).continuousOn
  rw [(hasDerivAt_greenMoment hG' hY' hm hGa hB hC hα (by linarith) ht y).deriv]
  funext k
  rw [kernelSolution_colFieldMeas_eq]

/-- The solutions with the data `momentDatum k`. -/
def momentSolution (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (k : Fin d)
    (a : CoefficientField d Λ) (t : ℝ) (y : Vec d) : ℝ :=
  semigroupSolution (momentDatum k) (fun a => gradYVersion (G a)) a t y

theorem measurable_momentSolution (hΛ : 0 < Λ) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsGreenFunctionData P G DxG DyG) (k : Fin d) :
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d => momentSolution G k p.1 p.2.1 p.2.2) :=
  measurable_semigroupSolution_joint (isSemigroupDecayData_moment hΛ hD k)

theorem measurable_momentSolution_apply (hΛ : 0 < Λ) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsGreenFunctionData P G DxG DyG) (k : Fin d) (t : ℝ) (y : Vec d) :
    Measurable (fun a => momentSolution G k a t y) := by
  have h := (measurable_momentSolution hΛ hD k).comp
    (measurable_id.prodMk (measurable_const (a := (t, y))))
  exact h

/-- Theorem 9.1 for the data `momentDatum k`. -/
theorem aeOsBound_momentSolution (h91 : theorem_9_1_statement) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ y : Vec d, ∀ k : Fin d,
        AEOsBound P (fun a => |momentSolution G k a t y|) σ
          (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
  obtain ⟨C1, hC1⟩ := h91 d hd Λ hΛ σ hσ
  exact ⟨C1, fun P G DxG DyG hD t ht y k => hC1 P (momentDatum k) G DxG
    (fun a => gradYVersion (G a)) (isSemigroupDecayData_moment (by linarith) hD k) t ht y⟩

theorem norm_deriv_greenMoment_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hF : IsGreenFamily G DxG DyG) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t)
    (y : Vec d) :
    euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) ≤
      ∑ k : Fin d, Λ * |momentSolution G k a t y| := by
  rw [deriv_greenMoment_eq hE1 hΛ hF a ht y]
  refine (PDE.vecEuclideanNorm_le_sum_abs _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Λ)]
  rfl

theorem measurable_norm_deriv_greenMoment (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsGreenFunctionData P G DxG DyG) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    Measurable (fun a => euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t)) := by
  have hmu : ∀ k : Fin d, Measurable (fun a => Λ * momentSolution G k a t y) := fun k =>
    (measurable_momentSolution_apply (by linarith) hD k t y).const_mul Λ
  have h : Measurable (fun a => euclideanNorm (fun k : Fin d => Λ * momentSolution G k a t y)) :=
    continuous_euclideanNorm_vec.measurable.comp (Measurable.of_eval hmu)
  have e : (fun a => euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t)) =
      fun a => euclideanNorm (fun k : Fin d => Λ * momentSolution G k a t y) := by
    funext a
    rw [deriv_greenMoment_eq hE1 hΛ hD.family a ht y]
    rfl
  rw [e]
  exact h

/-- **(9.64) from Proposition E.1 and Theorem 9.1**: for `t ≥ 1`,
`|∂ₜm(t, y)| ≤ O_σ(C t^{-1/2-d/4})`. Printed step proved; inputs (Proposition E.1, Theorem 9.1)
open. -/
theorem estimate_9_64_of (hE1 : propositionE1_statement d Λ) (h91 : theorem_9_1_statement)
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ y : Vec d,
        AEOsBound P (fun a => euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t)) σ
          (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
  obtain ⟨C1, hC1⟩ := aeOsBound_momentSolution h91 hd hΛ hσ
  refine ⟨(2 * (2 : ℝ) ^ σ⁻¹) ^ d * (Λ * C1), fun P G DxG DyG hD t ht y => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have hΛ0 : 0 < Λ := by linarith
  have ht0 : 0 < t := by linarith
  have hk := hC1 P G DxG DyG hD t ht y
  have hθ : 0 < Λ * (C1 * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) :=
    mul_pos hΛ0 (hk ⟨0, by omega⟩).2.2.1
  have hs := aeOsBound_finset_sum_of_pos Finset.univ hσ.1 hθ fun k _ => (hk k).const_mul hΛ0
  have h2 := hs.of_le_ae (measurable_norm_deriv_greenMoment hE1 hΛ hD ht0 y).aemeasurable
    (Eventually.of_forall fun a => norm_deriv_greenMoment_le hE1 hΛ hD.family a ht0 y)
  refine h2.mono_scale (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  ring

end Lemma914

end QSH
