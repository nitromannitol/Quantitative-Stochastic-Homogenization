import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch09.Sec02.HeatKernelGreen
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Proved
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallIteration
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.Remark319Stationary
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare

/-!
# Exact Green function identities at unit ellipticity

At the endpoint on p. xxxv the heat kernel is the Green function by
uniqueness. Its time integral gives the elliptic kernel up to the additive
constant in (8.50). The identities hold off the elliptic pole. Uniqueness
of weak gradients then gives the identities for arbitrary representatives.
-/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace QSH.UnitGreen
open Lemma918Bridges
variable {d : ℕ} {Pr : Measure (CoefficientField d 1)}
  {a : CoefficientField d 1} {P : ℝ → Vec d → Vec d → ℝ}
  {Dx Dy : ℝ → Vec d → Vec d → Vec d}

theorem kernel (hPr : LawHypotheses Pr) (hP : IsParabolicGreenFunction a P Dx Dy)
    {t : ℝ} (ht : 0 < t) (x y : Vec d) :
    P t x y = homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) := by
  obtain ⟨D₁, D₂, h⟩ := heatKernelIsGreen a
  rw [parabolicGreenFunction_unique d 1 a P _ Dx Dy D₁ D₂ hP h t ht x y,
    homogenizedMatrix_eq_one hPr, homogenizedHeatKernel_one]

theorem kernel_gradient (hPr : LawHypotheses Pr) (hP : IsParabolicGreenFunction a P Dx Dy)
    {t : ℝ} (ht : 0 < t) (y : Vec d)
    (hw : HasWeakGradient univ (fun x => P t x y) (fun x => Dx t x y)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      Dx t x y = gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y) := by
  have he : (fun x => P t x y) =
      fun x => homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) :=
    funext fun x => kernel hPr hP ht x y
  rw [he] at hw
  have hg := hasWeakGradient_gradient_of_contDiffOn isOpen_univ
    (((contDiff_homogenizedHeatKernel (homogenizedMatrix Pr) t).of_le (show (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤ from le_top)).comp
      (contDiff_id.sub (contDiff_const (c := y)))).contDiffOn
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ hw hg] with x hx
  exact (hx (mem_univ x)).trans (IsSpatialTest.gradient_comp_sub _ y x)

theorem bounds (hPr : LawHypotheses Pr) :
    (homogenizedMatrix Pr).transpose = homogenizedMatrix Pr ∧
    HomogenizedMatrixBounds (homogenizedMatrix Pr) 1 := by
  rw [homogenizedMatrix_eq_one hPr]
  exact ⟨Matrix.transpose_one, fun ξ => by simp [euclideanSq]⟩

/-- The constant from (8.50) is independent of the observation point. -/
theorem elliptic (hd : 2 ≤ d) (hPr : LawHypotheses Pr)
    (hP : IsParabolicGreenFunction a P Dx Dy) {CA : ℝ → ℝ}
    (hNA : IsNashAronsonBounded 1 P CA) (y : Vec d) :
    ∃ c : ℝ, (2 < d → c = 0) ∧ ∀ x, 0 < euclideanNorm (x - y) →
      HasEllipticGreenOf P x y ∧ HasHomogenizedEllipticGreen (homogenizedMatrix Pr) (x - y) ∧
      ellipticGreenOf P x y - c = homogenizedEllipticGreen (homogenizedMatrix Pr) (x - y) := by
  have hα : (1/2 : ℝ) ∈ Ioo (0 : ℝ) (1 : ℝ)⁻¹ := by norm_num
  obtain ⟨hs, hb⟩ := bounds hPr
  rcases hd.lt_or_eq with h | h
  · refine ⟨0, fun _ => rfl, fun x hx => ?_⟩
    have hc : ContinuousOn (fun t => P t x y) (Ioi 0) :=
      hP.continuousOn.comp (f := fun t : ℝ => (t, x, y)) (by fun_prop)
        (fun t ht => ⟨ht, mem_univ _⟩)
    have hA : ∀ t : ℝ, 0 < t → |P t x y| ≤
        |CA (1/2)| * gaussianDecay (1/2) t (x - y) :=
      fun t ht => (hNA _ hα.1 hα.2 t ht x y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (gaussianDecay_nonneg ht _))
    obtain ⟨h1,h2,-⟩ := ellipticGreen_sub_homogenizedEllipticGreen_le
      (aBar := homogenizedMatrix Pr) h hc hα.1 hx one_pos one_pos
      (abs_nonneg _) (abs_nonneg (CA (1/2))) (le_refl (0 : ℝ)) hA
      (fun t ht => by rw [← kernel hPr hP ht]; exact hA t ht)
      (fun t ht _ => by simp [kernel hPr hP ht])
    refine ⟨h1,h2,?_⟩
    simp only [homogenizedEllipticGreen, ellipticGreenOf, ite_eq_left h, sub_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => kernel hPr hP ht x y
  have hn : ¬ 2 < d := by omega
  have hc := integrableOn_heatAverage_homogenized_sub_green hd hP hs hb hα
    (y := y) one_pos one_pos (le_refl (0 : ℝ)) (fun t ht _ z => by simp [kernel hPr hP ht])
  let F := fun t => (∫ z, homogenizedHeatKernel (homogenizedMatrix Pr) t z *
    euclideanHeatKernel 1 (0 - z)) - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)
  change IntegrableOn F (Ioi 0) at hc
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hc tendsto_id
  refine ⟨∫ t in Ioi (0 : ℝ), F t, fun h' => (hn h').elim, fun x hx => ?_⟩
  have hg := hasHomogenizedEllipticGreen_of_two h.symm hs hb hα hx
  have hb' := hg
  simp only [HasHomogenizedEllipticGreen, HasEllipticGreenOf, ite_eq_right hn, sub_zero] at hb'
  obtain ⟨-, hi, L, hL⟩ := hb'
  have hiF : ∀ T : ℝ, 0 < T → IntervalIntegrable F volume 0 T :=
    fun T hT => (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (hc.mono_set Ioc_subset_Ioi_self)
  let G := fun t => P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)
  have he (T : ℝ) (hT : 0 < T) : EqOn
      (fun t => homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y) -
        (∫ z, homogenizedHeatKernel (homogenizedMatrix Pr) t z * euclideanHeatKernel 1 (0 - z)) + F t)
      G (uIoc 0 T) := by
    rw [uIoc_of_le hT.le]
    intro t ht
    dsimp [F, G]
    rw [kernel hPr hP ht.1]
    ring
  have hlim : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, G t) atTop
      (𝓝 (L + ∫ t in Ioi (0 : ℝ), F t)) := by
    refine (hL.add hl).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [id_eq]
    rw [← intervalIntegral.integral_add (hi T hT) (hiF T hT)]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => he T hT ht)
  refine ⟨?_, hg, ?_⟩
  · rw [HasEllipticGreenOf, ite_eq_right hn]
    refine ⟨fun t ht => (green_heatAverage_le hP ht y).1, fun T hT => ?_, _, hlim⟩
    exact ((hi T hT).add (hiF T hT)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc (he T hT))
  simp only [homogenizedEllipticGreen, ellipticGreenOf, ite_eq_right hn, sub_zero]
  exact (congrArg (fun l => l - ∫ t in Ioi (0 : ℝ), F t) hlim.limUnder_eq).trans
    ((add_sub_cancel_right _ _).trans hL.limUnder_eq.symm)

/-- Subtracting the constant in (8.50) leaves the gradient unchanged. -/
theorem elliptic_gradient (hd : 2 ≤ d) (hPr : LawHypotheses Pr) {y : Vec d}
    {f : Vec d → ℝ} {g : Vec d → Vec d} {c : ℝ}
    (hw : HasWeakGradient ({y}ᶜ) f g)
    (he : ∀ x, 0 < euclideanNorm (x - y) →
      f x - c = homogenizedEllipticGreen (homogenizedMatrix Pr) (x - y)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      g x = gradient (homogenizedEllipticGreen (homogenizedMatrix Pr)) (x - y) := by
  have ho : IsOpen ({y}ᶜ : Set (Vec d)) := isClosed_singleton.isOpen_compl
  have hpos : ∀ x ∈ ({y}ᶜ : Set (Vec d)), 0 < euclideanNorm (x - y) :=
    fun _ hx => PDE.vecEuclideanNorm_pos_iff.mpr
      (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx))
  have hw' : HasWeakGradient ({y}ᶜ)
      (fun x => homogenizedEllipticGreen (homogenizedMatrix Pr) (x - y)) g :=
    hasWeakGradient_congr_ae ho (hasWeakGradient_sub_const_on hw c)
      (ae_restrict_of_forall_mem ho.measurableSet fun x hx => he x (hpos x hx)) (ae_eq_refl _)
  obtain ⟨hs,hb⟩ := bounds hPr
  have hg := hasWeakGradient_gradient_of_contDiffOn ho
    ((regL_contDiffOn_homogenizedEllipticGreen hd hs hb).comp
      (f := fun x => x - y) (contDiff_id.sub contDiff_const).contDiffOn
      (fun x hx => hpos x hx))
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  filter_upwards [HasWeakGradient.ae_eq ho hw' hg, Measure.ae_ne volume y] with x hx hxy
  exact (hx (mem_compl_singleton_iff.mpr hxy)).trans (IsSpatialTest.gradient_comp_sub _ y x)

end QSH.UnitGreen
