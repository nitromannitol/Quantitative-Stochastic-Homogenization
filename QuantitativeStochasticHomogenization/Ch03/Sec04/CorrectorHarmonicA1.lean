import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoordinateNormBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.UncenteredSublinearity
import QuantitativeStochasticHomogenization.Ch04.Sec01.EuclideanLipschitz
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Sublinear correctors give entire solutions of linear growth

This deterministic step uses the weak equation and the centered sublinearity
of the potential. It does not require a flux corrector or a random scale.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Corrected affine functions in `A₁` -/

theorem abs_dot_le_mul_of_mem_ball (e : Vec d) {x : Vec d} {R : ℝ}
    (hx : x ∈ ball (0 : Vec d) R) : |dot e x| ≤ (∑ i, |e i|) * R := by
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  calc |dot e x| = |∑ i, e i * x i| := rfl
    _ ≤ ∑ i, |e i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |e i| * R := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((coordinate_abs_le_euclideanNorm x i).trans hx'.le)
          (abs_nonneg _)
    _ = (∑ i, |e i|) * R := by rw [Finset.sum_mul]

/-- The growth condition of `A₁` for `e·x + u` with `u` sublinear. -/
theorem tendsto_growth_dot_add (e : Vec d) {u : Vec d → ℝ}
    (hu : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R, u x ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |dot e x + u x| ^ 2))
      atTop (𝓝 0) := by
  set A := ∑ i, |e i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h0 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun R : ℝ => Real.sqrt 2 * A * R⁻¹ +
      Real.sqrt 2 * (R⁻¹ * (R⁻¹ * Real.sqrt (⨍ x in ball 0 R, u x ^ 2)))) atTop (𝓝 0) := by
    have := (h0.const_mul (Real.sqrt 2 * A)).add ((h0.mul hsub).const_mul (Real.sqrt 2))
    simpa using this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (zpow_nonneg hR.le _) (Real.sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
  have hV : 0 < volume.real (ball (0 : Vec d) R) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)
  have hint : Integrable (fun x => u x ^ 2) (volume.restrict (ball 0 R)) :=
    (hu R hR).integrable_sq
  have hpt : ∀ x ∈ ball (0 : Vec d) R, |dot e x + u x| ^ 2 ≤ 2 * (A * R) ^ 2 + 2 * u x ^ 2 := by
    intro x hx
    have h1 := abs_dot_le_mul_of_mem_ball e hx
    have h2 : (dot e x) ^ 2 ≤ (A * R) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs]
    nlinarith [sq_nonneg (dot e x - u x)]
  have hmono : ⨍ x in ball 0 R, |dot e x + u x| ^ 2 ≤
      2 * (A * R) ^ 2 + 2 * ⨍ x in ball 0 R, u x ^ 2 := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    have hI : ∫ x in ball (0 : Vec d) R, |dot e x + u x| ^ 2 ≤
        ∫ x in ball (0 : Vec d) R, (2 * (A * R) ^ 2 + 2 * u x ^ 2) :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        ((integrable_const _).add (hint.const_mul 2))
        ((ae_restrict_iff' (measurableSet_ball 0 R)).mpr (Eventually.of_forall hpt))
    rw [integral_add (integrable_const _) (hint.const_mul 2), integral_const, integral_const_mul,
      smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hI
    have hV' : (volume (ball (0 : Vec d) R)).toReal = volume.real (ball (0 : Vec d) R) := rfl
    rw [hV'] at hI
    calc (volume.real (ball (0 : Vec d) R))⁻¹ * ∫ x in ball (0 : Vec d) R, |dot e x + u x| ^ 2
        ≤ (volume.real (ball (0 : Vec d) R))⁻¹ * (volume.real (ball (0 : Vec d) R) *
            (2 * (A * R) ^ 2) + 2 * ∫ x in ball (0 : Vec d) R, u x ^ 2) :=
          mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hV.le)
      _ = 2 * (A * R) ^ 2 + 2 * ((volume.real (ball (0 : Vec d) R))⁻¹ *
            ∫ x in ball (0 : Vec d) R, u x ^ 2) := by
          field_simp
  have hm0 : 0 ≤ ⨍ x in ball 0 R, u x ^ 2 :=
    setAverage_nonneg_of_nonneg fun x => sq_nonneg _
  have hsqrt : Real.sqrt (⨍ x in ball 0 R, |dot e x + u x| ^ 2) ≤
      Real.sqrt 2 * (A * R) + Real.sqrt 2 * Real.sqrt (⨍ x in ball 0 R, u x ^ 2) := by
    refine (Real.sqrt_le_sqrt hmono).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt (⨍ x in ball 0 R, u x ^ 2) ^ 2 = ⨍ x in ball 0 R, u x ^ 2 :=
      Real.sq_sqrt hm0
    have hp : 0 ≤ Real.sqrt 2 * (A * R) *
        (Real.sqrt 2 * Real.sqrt (⨍ x in ball 0 R, u x ^ 2)) := by
      positivity
    nlinarith
  have hR2 : R ^ (-2 : ℤ) = R⁻¹ * R⁻¹ := by
    rw [zpow_neg, zpow_two, mul_inv]
  calc R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |dot e x + u x| ^ 2)
      ≤ R ^ (-2 : ℤ) * (Real.sqrt 2 * (A * R) + Real.sqrt 2 *
          Real.sqrt (⨍ x in ball 0 R, u x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt (zpow_nonneg hR.le _)
    _ = Real.sqrt 2 * A * R⁻¹ +
          Real.sqrt 2 * (R⁻¹ * (R⁻¹ * Real.sqrt (⨍ x in ball 0 R, u x ^ 2))) := by
        rw [hR2]
        field_simp

/-- **A sublinear corrector of slope `e` gives an element `e·x + φ` of `A₁`.** -/
theorem exists_harmonicA1_of_corrector {Λ : ℝ} (a : CoefficientField d Λ) (e : Vec d)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient Set.univ u g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hharm : HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
      (u x - ⨍ y in ball 0 R, u y ∂volume) ^ 2 ∂volume)) atTop (𝓝 0)) :
    ∃ w : HarmonicA1 a, w.potential = (fun x => dot e x + u x) ∧ w.grad = fun x => e + g x := by
  have hwg : HasWeakGradient Set.univ (fun x => dot e x + u x) (fun x => e + g x) :=
    hasWeakGradient_add (hasWeakGradient_dot e) hw
  have hpot : ∀ R : ℝ, 0 < R →
      MemLp (fun x => dot e x + u x) 2 (volume.restrict (ball 0 R)) := by
    intro R hR
    have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    have hcont : Continuous fun x : Vec d => dot e x := by unfold dot; fun_prop
    have hlin : MemLp (fun x : Vec d => dot e x) 2 (volume.restrict (ball 0 R)) := by
      refine MemLp.of_bound hcont.aestronglyMeasurable ((∑ i, |e i|) * R) ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball 0 R)] with x hx
      rw [Real.norm_eq_abs]
      exact abs_dot_le_mul_of_mem_ball e hx
    exact hlin.add (hloc R hR).1
  have hgrad : ∀ R : ℝ, 0 < R →
      MemLp (fun x => euclideanNorm (e + g x)) 2 (volume.restrict (ball 0 R)) := by
    intro R hR
    have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
    have hG : MemLp (fun x => e + g x) 2 (volume.restrict (ball 0 R)) :=
      (memLp_const e).add (hloc R hR).2
    have hcont : Continuous fun v : Vec d => euclideanNorm v := by
      unfold euclideanNorm euclideanSq dot
      fun_prop
    refine hG.norm.of_le_mul (c := (d : ℝ) + 1)
      (hcont.comp_aestronglyMeasurable hG.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have h0 : 0 ≤ euclideanNorm (e + g x) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h0, norm_norm]
    exact euclideanNorm_le_dimension_mul_norm _
  have hgrowth := tendsto_growth_dot_add e (fun R hR => (hloc R hR).1)
    (sublinear_uncentered_of_centered u (fun R hR => (hloc R hR).1) hsub)
  exact ⟨{ potential := fun x => dot e x + u x
           grad := fun x => e + g x
           weak_gradient := hwg
           local_energy := fun R hR => ⟨hpot R hR, hgrad R hR⟩
           harmonic := hharm
           growth := hgrowth }, rfl, rfl⟩

end QSH
