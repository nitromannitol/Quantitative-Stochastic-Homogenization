import QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorCenteredMean

/-!
# Matrix cell norm of the stationary flux potential

This is the unsquared cell-norm estimate in the erratum to (6.14).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

private theorem sqrt_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have ha := Real.sq_sqrt (hf i)
    have hb : Real.sqrt (∑ j ∈ s, f j) ^ 2 = ∑ j ∈ s, f j :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => hf j)
    have hab := mul_nonneg (Real.sqrt_nonneg (f i))
      (Real.sqrt_nonneg (∑ j ∈ s, f j))
    have hsum : 0 ≤ Real.sqrt (f i) + Real.sqrt (∑ j ∈ s, f j) := by positivity
    calc
      Real.sqrt (f i + ∑ j ∈ s, f j) ≤ Real.sqrt (f i) + Real.sqrt (∑ j ∈ s, f j) := by
        apply (Real.sqrt_le_iff).2
        exact ⟨hsum, by nlinarith⟩
      _ ≤ _ := add_le_add_right ih _

/-- The unsquared Frobenius cell norm of the centered stationary representative
keeps the above-two exponent of its entrywise cell estimates. The unit cell has
volume one, so the displayed integral is also its normalized cell average. -/
theorem exists_centered_fullHeatRepresentative_matrix_cell_tail (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)) (hP : LawHypotheses P)
      (e : Vec d) (he : euclideanNorm e = 1) (φ : Corrector P e) (S : FluxCorrector φ),
        let T := (S.fullHeatRepresentative hd hK hP he).subConstant φ.fluxHeatCellMean
        T.grad = S.grad ∧
        (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
          T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x) ∧
        (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T.potential a x i j) P ∧
          (∫ a, ∫ x in unitCell d, T.potential a x i j ∂volume ∂P) = 0) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => frobeniusSq (T.potential a x)) (unitCell d) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x))) s C := by
  obtain ⟨s, C, hs, hC, htail⟩ := exists_centered_fullHeatRepresentative_cell_tail d hd K hK
  have hdpos : 0 < d := by omega
  have : NeZero d := ⟨hdpos.ne'⟩
  refine ⟨s, (d : ℝ) * ((d : ℝ) * C), hs, by positivity, ?_⟩
  intro P hP e he φ S
  let T := (S.fullHeatRepresentative hd hK hP he).subConstant φ.fluxHeatCellMean
  obtain ⟨hg, hstat, hzero, hentries⟩ := htail P hP e he φ S
  let A (a : CoefficientField d K) (i j : Fin d) :=
    ∫ x in unitCell d, (T.potential a x i j) ^ 2
  have hI : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
  have hs1 : 1 ≤ s := by linarith
  have hRows (i : Fin d) :
      OsBound P (fun a => ∑ j : Fin d, Real.sqrt (A a i j)) s ((d : ℝ) * C) := by
    simpa [nsmul_eq_mul] using
      (osBound_finset_sum Finset.univ hI (X := fun j a => Real.sqrt (A a i j))
        (θ := fun _ => C) hs1 (fun j _ => (hentries i j).2))
  have hsum : OsBound P (fun a => ∑ i : Fin d, ∑ j : Fin d, Real.sqrt (A a i j)) s
      ((d : ℝ) * ((d : ℝ) * C)) := by
    simpa [nsmul_eq_mul] using
      (osBound_finset_sum Finset.univ hI (θ := fun _ => (d : ℝ) * C)
        hs1 (fun i _ => hRows i))
  have hentriesInt : ∀ᵐ a ∂P, ∀ i j : Fin d,
      IntegrableOn (fun x => (T.potential a x i j) ^ 2) (unitCell d) volume := by
    simp only [ae_all_iff]
    exact fun i j => (hentries i j).1
  refine ⟨hg, hstat, hzero, ?_, ?_⟩
  · filter_upwards [hentriesInt] with a ha
    simp only [IntegrableOn, frobeniusSq, ← pow_two]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ha i j
  · have hm : Measurable (fun p : CoefficientField d K × Vec d => frobeniusSq (T.potential p.1 p.2)) := by
      have hcontinuous (i j : Fin d) : Continuous (fun M : Mat d => M i j) := by
        change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
        exact (continuous_apply j).comp (continuous_apply i)
      have hentry (i j : Fin d) : Measurable (fun p : CoefficientField d K × Vec d =>
          T.potential p.1 p.2 i j) :=
        (hcontinuous i j).measurable.comp T.measurable_potential
      exact Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => (hentry i j).mul (hentry i j)
    refine hsum.of_le_ae
      ((hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (unitCell d))).measurable.sqrt)
      ?_
    filter_upwards [hentriesInt] with a ha
    have hnonneg (i j : Fin d) : 0 ≤ A a i j :=
      integral_nonneg fun _ => sq_nonneg _
    have heq : (∫ x in unitCell d, frobeniusSq (T.potential a x)) = ∑ i, ∑ j, A a i j := by
      simp only [frobeniusSq, ← pow_two, A]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ha i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => ha i j
    rw [heq]
    refine (sqrt_finsetSum_le _ _ fun i => Finset.sum_nonneg fun j _ => hnonneg i j).trans ?_
    exact Finset.sum_le_sum fun i _ => sqrt_finsetSum_le _ _ (hnonneg i)

end QSH
