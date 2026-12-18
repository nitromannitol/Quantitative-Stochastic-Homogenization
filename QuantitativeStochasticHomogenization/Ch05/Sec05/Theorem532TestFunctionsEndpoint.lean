import QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorFluctuationEndpoint
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma535
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526Endpoint

/-!
# The joint finite test statement of Theorem 5.32 at unit ellipticity
The weighted, point, and corrector tests all vanish simultaneously under
the degenerate law, and their limiting white noise has zero covariance.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace QSH
universe u
variable {d : ℕ}

theorem theorem_5_32_testFunctions_of_one_le (hd : 2 ≤ d) :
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
        ∀ (F : Fin k → Vec d → Vec d) (e : Fin k → Vec d)
          (G : Fin k → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
          (∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) ∧ HasCompactSupport (F j)) →
          (∀ j, WhiteNoise.IsHelmholtzProjection S.homogenized (F j) (fun x => (G j x).ofLp)) →
        TendstoInDistribution
          (fun (r : ℝ) (a : CoefficientField d Λ) =>
            Sum.elim
              (Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
                (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
              (fun j => correctorFluctuation S (e j) r (F j) a))
          atTop
          (fun o => Sum.elim
            (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
              (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
            (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o))
          (fun _ => P) Pw := by
  obtain ⟨η', hη'0, hη'1, H⟩ := theorem_5_32_testFunctions.{u} (d := d) hd
  refine ⟨η', hη'0, hη'1, fun Λ hΛ P hP S => ?_⟩
  have := hP.1
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    intro η₁ hη₁ μ hμG hμ Ω _ Pw _ W hW η hη hη1 m n k f hf pf qf z pz qz φ hφ F e G hF hG
    rw [quadFormCovariance_eq_zero_of_unit_ellipticity hη₁ hμG hμ] at hW
    let X (r : ℝ) (a : CoefficientField d 1) : (Fin m ⊕ Fin n) ⊕ Fin k → ℝ :=
      Sum.elim (Sum.elim (fun i => j1WeightedFluctuation P η r (f i) (pf i) (qf i) a)
        (fun l => j1PointFluctuation P r (z l) (pz l) (qz l) a))
        (fun j => correctorFluctuation S (e j) r (F j) a)
    let Z (o : Ω) : (Fin m ⊕ Fin n) ⊕ Fin k → ℝ :=
      Sum.elim (Sum.elim (fun i => W (quadNoiseTest (f i) (pf i) (qf i)) o)
        (fun l => W (quadNoiseTest (φ l) (pz l) (qz l)) o))
        (fun j => -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o)
    have hX (r : ℝ) (a : CoefficientField d 1) : X r a = 0 := by
      funext i
      rcases i with (i|l)|j
      · exact j1WeightedFluctuation_eq_zero_of_unit_ellipticity P η r (f i) (pf i) (qf i) a
      · exact j1PointFluctuation_eq_zero_of_unit_ellipticity P r (z l) (pz l) (qz l) a
      · exact correctorFluctuation_eq_zero_of_unit_ellipticity hd S (e j) r (F j) a
    have hXm (r : ℝ) : AEMeasurable (X r) P :=
      aemeasurable_const.congr (Eventually.of_forall (fun a => (hX r a).symm))
    have hZ : Z =ᵐ[Pw] fun _ => 0 := by
      filter_upwards [ae_all_iff.2 fun i => hW.ae_eq_zero_of_covariance_zero (quadNoiseTest (f i) (pf i) (qf i)),
        ae_all_iff.2 fun l => hW.ae_eq_zero_of_covariance_zero (quadNoiseTest (φ l) (pz l) (qz l)),
        ae_all_iff.2 fun j => hW.ae_eq_zero_of_covariance_zero ((correctorNoiseMap S.homogenized (e j)).compLp (G j))]
        with o hf0 hz0 hj0
      funext i
      rcases i with (i|l)|j
      · exact hf0 i
      · exact hz0 l
      · change -W ((correctorNoiseMap S.homogenized (e j)).compLp (G j)) o = 0
        rw [hj0 j, neg_zero]
    exact tendstoInDistribution_of_eventually_zero hXm (Eventually.of_forall hX) hZ
  · exact H Λ hΛ P hP S

end QSH
