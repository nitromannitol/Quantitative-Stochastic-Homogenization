import QuantitativeStochasticHomogenization.Ch04.Sec03.Estimate558Heat

/-!
# Measurability of the gradient averages

The gradient averages `∫ Φ_{y,ρ} G ξ` of the corrected fields are jointly measurable in the
center, the radius and the coefficient field (`measurable_gradientAverage_uncurry`), since the
corrector gradients are jointly measurable. The flux averages involve the evaluation `a(x)` of the
coefficient field, which is not measurable for the σ-algebra of the coefficient fields; their
measurability remains a hypothesis.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

section Measurability

variable {P : Measure (CoefficientField d Λ)}

theorem measurable_heatKernel_center_radius :
    Measurable fun w : (Vec d × ℝ) × Vec d => heatKernel w.1.1 w.1.2 w.2 := by
  unfold heatKernel euclideanHeatKernel euclideanSq dot
  fun_prop

theorem measurable_correctedField (S : HomogenizationData P) (ξ : Vec d) :
    Measurable fun p : CoefficientField d Λ × Vec d => correctedField S p.1 ξ p.2 := by
  unfold correctedField correctedCoordinate
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.add (S.corrector (unitVector i)).measurable_grad).const_smul (ξ i)

theorem measurable_gradientAverage_uncurry (S : HomogenizationData P) (ξ : Vec d) :
    Measurable fun w : (Vec d × ℝ) × CoefficientField d Λ => gradientAverage S w.2 w.1.1 w.1.2 ξ := by
  have hg1 : Measurable fun q : ((Vec d × ℝ) × CoefficientField d Λ) × Vec d => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hg2 : Measurable fun q : ((Vec d × ℝ) × CoefficientField d Λ) × Vec d => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 := (measurable_heatKernel_center_radius (d := d)).comp hg1
  have h2 := (measurable_correctedField S ξ).comp hg2
  have hF := h1.smul h2
  have hI := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))
  exact hI.measurable

theorem measurable_gradientAverage (S : HomogenizationData P) (z : Vec d) (r : ℝ) (ξ : Vec d) :
    Measurable fun a => gradientAverage S a z r ξ := by
  have hg : Measurable fun a : CoefficientField d Λ => ((z, r), a) :=
    measurable_const.prodMk measurable_id
  have h := (measurable_gradientAverage_uncurry S ξ).comp hg
  exact h

theorem measurable_fluxAverage_of (S : HomogenizationData P)
    (hF : ∀ ξ : Vec d, Measurable fun w : (Vec d × ℝ) × CoefficientField d Λ =>
      fluxAverage S w.2 w.1.1 w.1.2 ξ) (z : Vec d) (r : ℝ) (ξ : Vec d) :
    Measurable fun a => fluxAverage S a z r ξ := by
  have hg : Measurable fun a : CoefficientField d Λ => ((z, r), a) :=
    measurable_const.prodMk measurable_id
  have h := (hF ξ).comp hg
  exact h

theorem measurable_commutatorNorm (S : HomogenizationData P)
    (hF : ∀ ξ : Vec d, Measurable fun w : (Vec d × ℝ) × CoefficientField d Λ =>
      fluxAverage S w.2 w.1.1 w.1.2 ξ) (i : Fin d) :
    Measurable fun w : (Vec d × ℝ) × CoefficientField d Λ => commutatorNorm S w.2 w.1.1 w.1.2 i := by
  have hP := measurable_gradientAverage_uncurry S (unitVector i)
  have hFi := hF (unitVector i)
  have h := measurable_commutator S.homogenized hP hFi
  exact h

end Measurability
end QSH
