import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification

/-!
# Oscillation bounds for matrix-valued linear combinations

Simultaneous Frobenius oscillation bounds for coordinate matrices control their linear combination
at every unit slope.
-/

open MeasureTheory

namespace QSH

/-- A linear combination of matrices at a unit slope has at most `√d` times their common
normalized Frobenius oscillation bound. -/
theorem sqrt_setAverage_frobeniusNorm_sum_smul_oscillation_le {d : ℕ}
    (U : Fin d → Vec d → Mat d) (e : Vec d) {r B : ℝ}
    (_hr : 0 < r) (he : euclideanNorm e = 1) (hB : 0 ≤ B)
    (hU : ∀ i j k, MemLp (fun x => U i x j k) 2 (volume.restrict (ball 0 r)))
    (hO : ∀ i, Real.sqrt (⨍ x in ball 0 r, frobeniusNorm (U i x -
      Matrix.of fun j k => ⨍ y in ball 0 r, U i y j k) ^ 2) ≤ B) :
    Real.sqrt (⨍ x in ball 0 r, frobeniusNorm ((∑ i, e i • U i x) -
      Matrix.of fun j k => ⨍ y in ball 0 r, (∑ i, e i • U i y) j k) ^ 2) ≤
      Real.sqrt d * B := by
  have hsum : ∀ (V : Vec d → Mat d),
      (∀ j k, MemLp (fun x => V x j k) 2 (volume.restrict (ball 0 r))) →
      (⨍ x in ball 0 r, frobeniusNorm (V x -
        Matrix.of fun j k => ⨍ y in ball 0 r, V y j k) ^ 2) =
          ∑ j, ∑ k, ballOscillation (fun x => V x j k) r := by
    intro V hV
    have hint : ∀ j k, Integrable (fun x => (V x j k - ⨍ y in ball 0 r, V y j k) ^ 2)
        (volume.restrict (ball 0 r)) := fun j k =>
      ((hV j k).sub (memLp_const _)).integrable_sq
    have hpt : ∀ x, frobeniusNorm (V x -
        Matrix.of fun j k => ⨍ y in ball 0 r, V y j k) ^ 2 =
        ∑ j, ∑ k, (V x j k - ⨍ y in ball 0 r, V y j k) ^ 2 := by
      intro x
      rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _), frobeniusSq]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.sub_apply, Matrix.of_apply]
      ring
    simp_rw [hpt]
    rw [setAverage_eq volume _ (ball 0 r),
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (setAverage_eq volume _ (ball 0 r)).symm
  have hV : ∀ j k, MemLp (fun x => (∑ i, e i • U i x) j k) 2
      (volume.restrict (ball 0 r)) := by
    intro j k
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      (memLp_finsetSum Finset.univ fun i _ => (hU i j k).const_mul (e i))
  have he2 : ∑ i : Fin d, e i ^ 2 = 1 := by
    have h : euclideanSq e = 1 := by
      have h' : Real.sqrt (euclideanSq e) = 1 := he
      rwa [Real.sqrt_eq_one] at h'
    rw [← h]
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun i _ => sq _
  have hO2 : ∀ i, (∑ j, ∑ k, ballOscillation (fun x => U i x j k) r) ≤ B ^ 2 := by
    intro i
    rw [← hsum (U i) (hU i)]
    exact (Real.sqrt_le_left hB).mp (hO i)
  have hentry : ∀ j k, ballOscillation (fun x => (∑ i, e i • U i x) j k) r ≤
      d * ∑ i, e i ^ 2 * ballOscillation (fun x => U i x j k) r := by
    intro j k
    have h := ballOscillation_finsetSum_le e (f := fun i x => U i x j k)
      (fun i => hU i j k)
    simpa only [Fintype.card_fin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hbound : (⨍ x in ball 0 r, frobeniusNorm ((∑ i, e i • U i x) -
      Matrix.of fun j k => ⨍ y in ball 0 r, (∑ i, e i • U i y) j k) ^ 2) ≤
      (d : ℝ) * B ^ 2 := by
    rw [hsum _ hV]
    calc ∑ j, ∑ k, ballOscillation (fun x => (∑ i, e i • U i x) j k) r
        ≤ ∑ j, ∑ k, ((d : ℝ) * ∑ i, e i ^ 2 *
            ballOscillation (fun x => U i x j k) r) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hentry j k
      _ = (d : ℝ) * ∑ i, e i ^ 2 * ∑ j, ∑ k,
          ballOscillation (fun x => U i x j k) r := by
        simp only [Finset.mul_sum]
        calc _ = ∑ j, ∑ i, ∑ k, (d : ℝ) * (e i ^ 2 *
              ballOscillation (fun x => U i x j k) r) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ (d : ℝ) * ∑ i, e i ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hO2 i) (sq_nonneg _)) (Nat.cast_nonneg d)
      _ = (d : ℝ) * B ^ 2 := by rw [← Finset.sum_mul, he2, one_mul]
  exact (Real.sqrt_le_sqrt hbound).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB])

end QSH
