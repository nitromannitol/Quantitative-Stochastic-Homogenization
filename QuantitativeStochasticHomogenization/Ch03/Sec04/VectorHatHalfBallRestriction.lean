import QuantitativeStochasticHomogenization.Ch03.Sec04.HatHalfBallPhysicalRestriction

/-!
# Vector hatted restriction on a half ball

The scalar physical restriction estimate applies componentwise to vector fields and to
arbitrary affine gradient and flux deviations.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- The physical half-ball restriction estimate for a vector field, with the sum of
normalized component `Lp` norms in the error term. -/
theorem vectorHatNegativeSobolevNorm_half_ball_le_dimension {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ}, 0 < r → 0 < t → t < 1 →
      ∀ {p : ℝ≥0∞} {F : Vec d → Vec d}, 2 ≤ p →
      (∀ i, MemLp (fun x => F x i) p (volume.restrict (ball 0 (r / 2)))) →
      vectorHatNegativeSobolevNorm (ball 0 (r / 2)) F ≤
        vectorHatNegativeSobolevNorm (ball 0 r) F * ENNReal.ofReal (C / t) +
        ENNReal.ofReal (C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal)) *
          ∑ i : Fin d, ENNReal.ofReal
            (PDE.eLpMeanNormOn (ball 0 (r / 2)) p (fun x => F x i)).toReal := by
  obtain ⟨C, hC, hscalar⟩ := hatNegativeSobolevNorm_half_ball_le_dimension hd
  refine ⟨C, hC, ?_⟩
  intro r t hr ht ht1 p F hp hF
  unfold vectorHatNegativeSobolevNorm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := hscalar hr ht ht1 hp (hF i)
  rw [← ENNReal.ofReal_mul (by positivity :
    0 ≤ C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal))]
  simpa only [mul_assoc] using h

/-- The componentwise estimate for affine gradient and flux deviations. -/
theorem affine_deviations_vectorHatNegativeSobolevNorm_half_ball_le_dimension
    {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ}, 0 < r → 0 < t → t < 1 →
      ∀ {p : ℝ≥0∞} (g : Vec d → Vec d) (a : Vec d → Mat d) (A : Mat d) (e : Vec d),
      2 ≤ p →
      (∀ i, MemLp (fun x => (g x - e) i) p (volume.restrict (ball 0 (r / 2)))) →
      (∀ i, MemLp (fun x => ((a x).mulVec (g x) - A.mulVec e) i) p
        (volume.restrict (ball 0 (r / 2)))) →
      (vectorHatNegativeSobolevNorm (ball 0 (r / 2)) (fun x => g x - e) ≤
        vectorHatNegativeSobolevNorm (ball 0 r) (fun x => g x - e) * ENNReal.ofReal (C / t) +
        ENNReal.ofReal (C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal)) *
          ∑ i : Fin d, ENNReal.ofReal
            (PDE.eLpMeanNormOn (ball 0 (r / 2)) p (fun x => (g x - e) i)).toReal) ∧
      (vectorHatNegativeSobolevNorm (ball 0 (r / 2))
          (fun x => (a x).mulVec (g x) - A.mulVec e) ≤
        vectorHatNegativeSobolevNorm (ball 0 r)
          (fun x => (a x).mulVec (g x) - A.mulVec e) * ENNReal.ofReal (C / t) +
        ENNReal.ofReal (C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal)) *
          ∑ i : Fin d, ENNReal.ofReal
            (PDE.eLpMeanNormOn (ball 0 (r / 2)) p
              (fun x => ((a x).mulVec (g x) - A.mulVec e) i)).toReal) := by
  obtain ⟨C, hC, hvec⟩ := vectorHatNegativeSobolevNorm_half_ball_le_dimension hd
  refine ⟨C, hC, ?_⟩
  intro r t hr ht ht1 p g a A e hp hg ha
  exact ⟨hvec hr ht ht1 hp hg, hvec hr ht ht1 hp ha⟩

end QSH
