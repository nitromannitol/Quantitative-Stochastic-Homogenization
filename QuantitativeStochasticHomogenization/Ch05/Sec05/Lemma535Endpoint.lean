import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Endpoint
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientUnitEllipticity
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma535

/-!
# Lemma 5.35 at unit ellipticity

All centered energies are zero, and the coarsened coefficient is exactly zero
at a positive scale. The covariance of every permitted quadratic limit is
zero, so the joint vector of white-noise observations is zero as well.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace QSH
universe u
variable {d : ℕ}

/-- Lemma 5.35 including the unit coefficient law. -/
theorem lemma_5_35_of_one_le (hd : 2 ≤ d) :
    ∃ η' : ℝ, 1 / 2 < η' ∧ η' < 1 ∧
      ∀ (Λ : ℝ), 1 ≤ Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∀ (η₁ : ℝ), η₁ < 1 → ∀ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ → IsJ1QuadraticLimit P η₁ μ →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (Pw : Measure Ω) [IsProbabilityMeasure Pw]
          (W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) →
            Ω → ℝ),
          WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) Pw (quadFormCovariance μ) W →
        ∀ η : ℝ, η' < η → η < 1 →
        ∀ (m n k : ℕ) (f : Fin m → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ i, Integrable (f i : Vec d → ℝ) ∧ MemLp (f i : Vec d → ℝ) ⊤ volume) →
        ∀ (pf qf : Fin m → Vec d) (z pz qz : Fin n → Vec d)
          (φ : Fin n → Lp ℝ 2 (volume : Measure (Vec d))),
          (∀ l, (φ l : Vec d → ℝ) =ᵐ[volume] heatKernel (z l) 1) →
        ∀ (F : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
          (e : Fin k → Vec d),
          (∀ j, Integrable (F j : Vec d → EuclideanSpace ℝ (Fin d)) ∧
            MemLp (F j : Vec d → EuclideanSpace ℝ (Fin d)) ⊤ volume) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
                (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
              (fun j => coarsenedFluctuation S.homogenized η r (fun x => (F j x).ofLp) (e j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => W ((correctorNoiseMap S.homogenized (e j)).compLp (F j)) o))
          (fun _ => P) Pw := by
  obtain ⟨η', hη₀, hη₁, hstrict⟩ := lemma_5_35.{u} (d := d) hd
  refine ⟨η', hη₀, hη₁, fun Λ hΛ P hP S => ?_⟩
  have := hP.1
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    intro η₁ hη₁ μ hμG hμ Ω _ Pw _ W hW η hη' hη1 m n k f hf pf qf z pz qz φ hφ F e hF
    rw [quadFormCovariance_eq_zero_of_unit_ellipticity hη₁ hμG hμ] at hW
    have hhom := S.homogenized_eq_one_of_unit_ellipticity
    refine tendstoInDistribution_of_eventually_zero (fun r => ?_) ?_ ?_
    · let X (a : CoefficientField d 1) :=
        Sum.elim
          (Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
            (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
          (fun j => coarsenedFluctuation S.homogenized η r (fun x => (F j x).ofLp) (e j) a)
      let a₀ : CoefficientField d 1 := constantCoefficientField 1 Matrix.transpose_one
        (fun e => by simp [euclideanSq]) (fun e => by simp [euclideanSq])
      have hX : X = fun _ => X a₀ := by
        funext a
        rw [a.eq_of_unit_ellipticity a₀]
      change AEMeasurable X P
      rw [hX]
      exact aemeasurable_const
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr a
      funext j
      rcases j with (i | l) | j
      · exact j1WeightedFluctuation_eq_zero_of_unit_ellipticity P η r (f i) (pf i) (qf i) a
      · exact j1PointFluctuation_eq_zero_of_unit_ellipticity P r (z l) (pz l) (qz l) a
      · simp only [Sum.elim_inr, coarsenedFluctuation, hhom,
          coarsenedCoefficient_eq_zero_of_unit_ellipticity hd hP a _ (Real.rpow_pos_of_pos hr _),
          Matrix.zero_mulVec, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]
    · filter_upwards [ae_all_iff.2 fun i => hW.ae_eq_zero_of_covariance_zero (quadNoiseTest (f i) (pf i) (qf i)),
        ae_all_iff.2 fun l => hW.ae_eq_zero_of_covariance_zero (quadNoiseTest (φ l) (pz l) (qz l)),
        ae_all_iff.2 fun j => hW.ae_eq_zero_of_covariance_zero
          ((correctorNoiseMap S.homogenized (e j)).compLp (F j))] with o ho₁ ho₂ ho₃
      funext j
      rcases j with (i | l) | j
      · exact ho₁ i
      · exact ho₂ l
      · exact ho₃ j
  · exact hstrict Λ hΛ P hP S

end QSH
