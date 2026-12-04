import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientBallTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientStationarity

/-!
# Transport of flux-corrector gradient bounds on balls

Lattice stationarity transfers the normalized gradient averages to balls centered at lattice
points, and lattice invariance preserves the law of the stochastic majorant.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The normalized gradient averages on lattice-centered balls are stationary. -/
theorem FluxCorrector.vectorRms_grad_ball_stationary {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P) {e : Vec d}
    {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (ρ : ℝ) (i j : Fin d),
      vectorRms volume (ball (latticeShift z) ρ) (S.grad a i j) =
        vectorRms volume (ball 0 ρ) (S.grad (translate (latticeShift z) a) i j) := by
  filter_upwards [ae_all_iff.mpr (fun z => S.grad_stationary hP z)] with a ha
  intro z ρ i j
  have havg :
      (⨍ x in ball 0 ρ, euclideanSq (S.grad a i j (latticeShift z + x))) =
        ⨍ x in ball 0 ρ, euclideanSq (S.grad (translate (latticeShift z) a) i j x) := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ha z)] with x hx
    rw [add_comm, hx i j]
  have hshift := setAverage_ball_add (c := latticeShift z) (z := latticeShift z)
    (z' := 0) (by simp) ρ (fun x => euclideanSq (S.grad a i j x))
  unfold vectorRms
  rw [← hshift, havg]

/-- A single majorant controls all lattice-centered balls with unchanged tail constants. -/
theorem exists_fluxCorrector_gradient_lattice_ball_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ W : CoefficientField d K → ℝ,
          (∀ a, 0 ≤ W a) ∧
          (∀ z : LatticeIndex d,
            OsBound P (fun a => W (translate (latticeShift z) a)) (2 + δ) C) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (i j : Fin d),
              IntegrableOn (fun x => euclideanSq (S.grad a i j x))
                (ball (latticeShift z) ((n : ℝ) + 1)) volume ∧
              vectorRms volume (ball (latticeShift z) ((n : ℝ) + 1))
                (S.grad a i j) ≤ W (translate (latticeShift z) a) := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_ball_tail d hd K hK n
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro P hP
  obtain ⟨W, hW0, hW, hbound⟩ := htail P hP
  have hT (z : LatticeIndex d) :
      MeasurePreserving (translate (latticeShift z)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  refine ⟨W, hW0, fun z => hW.comp_measurePreserving (hT z), ?_⟩
  intro e he φ S
  have hshifted : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ i j : Fin d,
      vectorRms volume (ball 0 ((n : ℝ) + 1))
        (S.grad (translate (latticeShift z) a) i j) ≤
          W (translate (latticeShift z) a) :=
    ae_all_iff.mpr fun z => (hT z).quasiMeasurePreserving.ae (hbound e he φ S)
  filter_upwards [S.vectorRms_grad_ball_stationary hP, hshifted,
    S.locally_square_integrable] with a hstationary hbound' hlocal
  intro z i j
  let ρ : ℝ := (n : ℝ) + 1
  let R : ℝ := euclideanNorm (latticeShift z) + ρ + 1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR : 0 < R := by
    dsimp [R]
    have := euclideanNorm_nonneg (latticeShift z)
    linarith
  have hsub : ball (latticeShift z) ρ ⊆ ball 0 R := by
    apply ball_subset_ball_of_add_le
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hint : IntegrableOn (fun x => euclideanSq (S.grad a i j x))
      (ball (latticeShift z) ρ) volume :=
    integrable_euclideanSq_of_memLp
      ((hlocal R hR i j).2.mono_measure
        ((volume : Measure (Vec d)).restrict_mono_set hsub))
  refine ⟨hint, ?_⟩
  rw [hstationary z ρ i j]
  exact hbound' z i j

end QSH
