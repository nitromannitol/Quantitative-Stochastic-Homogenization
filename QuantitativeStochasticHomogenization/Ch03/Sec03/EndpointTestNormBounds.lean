import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointTestValues

/-!
# Second-order norms of smoothed endpoint tests

Uniform estimates of the value and derivatives bound the normalized second-order test norm.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A uniform bound controls the normalized essential supremum. -/
theorem toReal_eLpMeanNormOn_top_le_of_abs_le (U : Set (Vec d)) {g : Vec d → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ x, |g x| ≤ C) :
    (PDE.eLpMeanNormOn U ⊤ g).toReal ≤ C := by
  have hb : PDE.eLpMeanNormOn U ⊤ g ≤ ENNReal.ofReal C := by
    rw [PDE.eLpMeanNormOn, eLpNorm_exponent_top hg.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hgC x
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [ENNReal.toReal_ofReal hC] using hh

/-- The normalized second-order norm is bounded by uniform bounds for all derivatives. -/
theorem IsSpatialTest.sobolevTwoTestNorm_top_le_of_abs_le {U : Set (Vec d)}
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) {M N H : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hv : ∀ x, |ψ x| ≤ M)
    (hg : ∀ i x, |coordinateDerivative i ψ x| ≤ N)
    (hh : ∀ i j x, |coordinateDerivative j (coordinateDerivative i ψ) x| ≤ H) :
    sobolevTwoTestNorm ⊤ U ψ ≤
      (volume U).toReal ^ (-(2 : ℝ) / d) * M +
        (volume U).toReal ^ (-(1 : ℝ) / d) * (d * N) + d * (d * H) := by
  have hv' := toReal_eLpMeanNormOn_top_le_of_abs_le U hψ.1.continuous hM hv
  have hg' (i : Fin d) := toReal_eLpMeanNormOn_top_le_of_abs_le U
    (continuous_coordinateDerivative (hψ.1.of_le (by norm_num)) i) hN (hg i)
  have hh' (i j : Fin d) := toReal_eLpMeanNormOn_top_le_of_abs_le U
    (PDE.contDiff_euclideanCoordDeriv (PDE.contDiff_euclideanCoordDeriv hψ.1 i) j).continuous
    hH (hh i j)
  have hsumg : (∑ i : Fin d, (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative i ψ)).toReal) ≤
      d * N := by
    calc
      _ ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => hg' i
      _ = d * N := by simp
  have hsumh : (∑ i : Fin d, ∑ j ∈ Finset.Ici i,
      (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative j (coordinateDerivative i ψ))).toReal) ≤
      d * (d * H) := by
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, H := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ j ∈ Finset.Ici i, H := Finset.sum_le_sum fun j _ => hh' i j
          _ ≤ ∑ _j : Fin d, H := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => hH)
      _ = d * (d * H) := by simp
  unfold sobolevTwoTestNorm
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hv' (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (mul_le_mul_of_nonneg_left hsumg (Real.rpow_nonneg ENNReal.toReal_nonneg _))) hsumh

end QSH
