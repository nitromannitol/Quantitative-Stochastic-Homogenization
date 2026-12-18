import QuantitativeStochasticHomogenization.Ch04.Sec01.Definition45
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorEndpoint
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenFromSlope
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Sup

/-!
# The uniform base fluctuation and the minimal scale including Λ = 1

In the endpoint case every version is constant in the field variable.
For Definition 4.5 use the common spatial scale for the same equation with
upper bound two, then take the zero correctors for the last two clauses.
-/
open MeasureTheory Filter
namespace QSH
open Theorem815RandomScale

variable {d : ℕ} {Λ : ℝ}

/-- Proposition 4.3 with constants chosen before the law. -/
theorem uniformBaseFluctuation_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    UniformBaseFluctuation d Λ := by
  rcases hΛ.lt_or_eq with h | rfl
  · exact uniformBaseFluctuation_holds hd h
  intro s hs _
  refine ⟨1,1,one_pos,one_pos,fun P hP J _ z r hr p q _ _ => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hs0 := one_pos.trans hs
  have hr0 := one_pos.trans_le hr
  have he : (fun a => J a z r p q) = fun _ => ∫ b, J b z r p q ∂P :=
    funext fun a => (integral_eq_apply_of_unit_ellipticity (fun b => J b z r p q) a).symm
  have hz : (fun a => |J a z r p q - ∫ b, J b z r p q ∂P|) = fun _ => 0 := by
    funext a
    rw [integral_eq_apply_of_unit_ellipticity (fun b => J b z r p q) a, sub_self, abs_zero]
  refine ⟨he.symm ▸ integrable_const _, ?_⟩
  rw [hz]
  refine ⟨measurable_const, hs0, by positivity, ?_⟩
  simp [Real.zero_rpow hs0.ne']

/-- Existence for Definition 4.5 on the full ellipticity range. -/
theorem exists_isMinimalScale_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs : 0 < s) (hsd : s < d) :
    ∃ δ μ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < μ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ (S : HomogenizationData P) (Y : CoefficientField d Λ → Vec d → ℝ),
          IsMinimalScale P S s δ μ C Y := by
  rcases hΛ.lt_or_eq with h | rfl
  · exact exists_isMinimalScale hd h hs hsd
  have h : (1 : ℝ) ≤ 2 := one_le_two
  obtain ⟨δ,μ,C,hδ,hδ2,hμ,hC,H⟩ :=
    exists_isMinimalScale hd (Λ := 2) one_lt_two hs hsd
  refine ⟨δ,μ,C,hδ,hδ2,hμ,hC,fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨_,Y,hY⟩ := H _ (lawHypotheses_map_widen h hP)
  have hm := measurable_coefficientFieldWiden (d := d) h
  let S := unitHomogenizationData P hP
  refine ⟨S,fun a => Y (coefficientFieldWiden h a),
    hY.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd),
    fun a => hY.one_le _, fun x => osBound_comp_of_map hm (hY.osBound x),
    S.homogenized_eq_homogenizedMatrix hP zero_le_one,?_,?_,?_,?_,?_⟩
  · have hi := hY.thm38_i
    rw [homogenizedMatrix_map_widen h (by norm_num) P] at hi
    exact (ae_of_ae_map hm.aemeasurable hi).mono fun _ ha => ha
  · have hi := hY.thm38_ii
    rw [homogenizedMatrix_map_widen h (by norm_num) P] at hi
    exact (ae_of_ae_map hm.aemeasurable hi).mono fun _ ha => ha
  · exact (ae_of_ae_map hm.aemeasurable hY.thm38_iii).mono fun _ ha => ha
  · intro z
    refine Eventually.of_forall fun a r hr e => ?_
    have hr0 := one_pos.trans_le ((hY.one_le (coefficientFieldWiden h a) z).trans hr)
    have hi := integrable_heatKernel z hr0
    dsimp only [S]
    simp only [correctedField_unitHomogenizationData]
    simp only [a.eq_one_of_unit_ellipticity, unitHomogenizationData, Matrix.one_mulVec,
      integral_smul_const, integral_mul_const, integral_heatKernel z hr0,
      one_smul, one_mul, sub_self, abs_zero]
    refine ⟨hi.smul_const e, hi.smul_const e, hi.mul_const (dot e e), ?_, ?_, by positivity⟩
    all_goals
      rw [show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · intro z
    refine Eventually.of_forall fun a r hr p q => ?_
    have hr0 := one_pos.trans_le ((hY.one_le (coefficientFieldWiden h a) z).trans hr)
    rw [J1Heat_eq_homogenized_of_unit_ellipticity hd hP a z hr0 p q,
      show S.homogenized = 1 by rfl, sub_self, abs_zero]
    positivity

end QSH
