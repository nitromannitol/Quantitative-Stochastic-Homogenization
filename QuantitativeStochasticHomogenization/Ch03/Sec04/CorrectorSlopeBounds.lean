import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedSpanEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# Bounds for linear combinations of coordinate correctors

Coordinate oscillation and energy bounds imply corresponding bounds for every unit slope.
-/

open MeasureTheory

namespace QSH

/-- Simultaneous coordinate bounds control the linearized corrector at every unit slope. -/
theorem HomogenizationData.linearize_oscillation_gradient_le {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} (S : HomogenizationData P)
    (a : CoefficientField d K) (e : Vec d) (r B G : ℝ)
    (he : euclideanNorm e = 1) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hpot : ∀ i : Fin d, MemLp ((S.corrector (unitVector i)).potential a) 2
      (volume.restrict (ball 0 r)))
    (hgrad : ∀ i : Fin d, MemLp ((S.corrector (unitVector i)).grad a) 2
      (volume.restrict (ball 0 r)))
    (hO : ∀ i : Fin d, Real.sqrt (ballOscillation
      ((S.corrector (unitVector i)).potential a) r) ≤ B)
    (hE : ∀ i : Fin d, Real.sqrt (⨍ x in ball 0 r,
      euclideanSq ((S.corrector (unitVector i)).grad a x)) ≤ G) :
    Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r) ≤ Real.sqrt d * B ∧
    Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤
      Real.sqrt d * G := by
  have he2 : euclideanSq e = 1 := by
    have h : Real.sqrt (euclideanSq e) = 1 := he
    rwa [Real.sqrt_eq_one] at h
  have hsum : ∑ i : Fin d, e i ^ 2 = 1 := by
    rw [← he2]
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun i _ => sq _
  have hO2 : ∀ i : Fin d, ballOscillation ((S.corrector (unitVector i)).potential a) r ≤ B ^ 2 :=
    fun i => (Real.sqrt_le_left hB).mp (hO i)
  have hE2 : ∀ i : Fin d, (⨍ x in ball 0 r,
      euclideanSq ((S.corrector (unitVector i)).grad a x)) ≤ G ^ 2 :=
    fun i => (Real.sqrt_le_left hG).mp (hE i)
  have hObound : ballOscillation ((S.linearize.corrector e).potential a) r ≤ (d : ℝ) * B ^ 2 := by
    change ballOscillation (fun x => ∑ i, e i * (S.corrector (unitVector i)).potential a x) r ≤ _
    refine (ballOscillation_finsetSum_le e hpot).trans ?_
    simp only [Fintype.card_fin]
    calc (d : ℝ) * ∑ i, e i ^ 2 * ballOscillation ((S.corrector (unitVector i)).potential a) r
        ≤ d * ∑ i, e i ^ 2 * B ^ 2 := by
          gcongr with i
          exact hO2 i
      _ = d * B ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hgradlin : MemLp (fun x => ∑ i, e i • (S.corrector (unitVector i)).grad a x) 2
      (volume.restrict (ball 0 r)) :=
    memLp_finsetSum _ fun i _ => (hgrad i).const_smul (e i)
  have hint : ∀ i : Fin d, Integrable (fun x => euclideanSq
      ((S.corrector (unitVector i)).grad a x)) (volume.restrict (ball 0 r)) :=
    fun i => integrable_euclideanSq_of_memLp (hgrad i)
  have hEb : (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤
      (d : ℝ) * ∑ i, e i ^ 2 * (⨍ x in ball 0 r,
        euclideanSq ((S.corrector (unitVector i)).grad a x)) := by
    have hmono : (⨍ x in ball 0 r, euclideanSq
        (∑ i, e i • (S.corrector (unitVector i)).grad a x)) ≤
        ⨍ x in ball 0 r, (d : ℝ) * ∑ i, e i ^ 2 *
          euclideanSq ((S.corrector (unitVector i)).grad a x) := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono (integrable_euclideanSq_of_memLp hgradlin)
          ((integrable_finsetSum _ fun i _ => (hint i).const_mul (e i ^ 2)).const_mul (d : ℝ))
          (fun x => euclideanSq_sum_smul_le e (fun i => (S.corrector (unitVector i)).grad a x)))
        (inv_nonneg.mpr measureReal_nonneg)
    simp only [HomogenizationData.linearize_grad]
    refine hmono.trans_eq ?_
    rw [setAverage_eq, integral_const_mul, integral_finsetSum _ fun i _ =>
      (hint i).const_mul (e i ^ 2), smul_eq_mul]
    simp only [integral_const_mul, setAverage_eq, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hEbound : (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤
      (d : ℝ) * G ^ 2 := by
    refine hEb.trans ?_
    calc (d : ℝ) * ∑ i, e i ^ 2 * (⨍ x in ball 0 r,
          euclideanSq ((S.corrector (unitVector i)).grad a x))
        ≤ d * ∑ i, e i ^ 2 * G ^ 2 := by
          gcongr with i
          exact hE2 i
      _ = d * G ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  constructor
  · exact (Real.sqrt_le_sqrt hObound).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB])
  · exact (Real.sqrt_le_sqrt hEbound).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hG])

end QSH
