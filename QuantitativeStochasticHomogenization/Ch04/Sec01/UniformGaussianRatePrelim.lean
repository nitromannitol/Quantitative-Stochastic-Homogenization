import QuantitativeStochasticHomogenization.Ch04.Sec01.GaussianCorrectorRealization
import QuantitativeStochasticHomogenization.Ch03.Sec03.LatticeRound
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec03.CellMeanTools

/-!
# Proposition 3.21: monotonicity, translation and the nearest lattice point

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 3.21: the tools used to pass from the bounds (3.101)–(3.103) at the masks
`Φ_{c,r}`, `|c| ≤ r`, to every centre `z` (Definition 4.5).

* `GaussianAverageBounds.mono`: the bounds with a larger error.
* `gaussianAverageBounds_of_translate`: the bounds transported along a translation.
* `latticeRound`, `euclideanNorm_sub_latticeRound_le` (Ch03/Sec03/LatticeRound.lean): the lattice
  point nearest to `z`, at distance at most `√d`.
* `ae_correctedField_add_latticeShift_all`: the stationarity of the corrected fields.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Monotonicity and translation of the bounds (3.101)–(3.103) -/

theorem GaussianAverageBounds.mono {a : CoefficientField d Λ} {A : Mat d}
    {G : Vec d → Vec d → Vec d} {z : Vec d} {r ε ε' : ℝ} (h : GaussianAverageBounds a A G z r ε)
    (hε : ε ≤ ε') : GaussianAverageBounds a A G z r ε' := by
  intro ξ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h ξ
  have hξ : 0 ≤ euclideanNorm ξ := Real.sqrt_nonneg _
  refine ⟨h1, h2, h3, h4.trans (by gcongr), h5.trans (by gcongr), h6.trans ?_⟩
  have : 0 ≤ euclideanNorm ξ ^ 2 := sq_nonneg _
  nlinarith

theorem heatKernel_add_eq (z k : Vec d) (r : ℝ) (x : Vec d) :
    heatKernel z r (x + k) = heatKernel (z - k) r x := by
  unfold heatKernel
  congr 1
  abel

/-- **Translating a Gaussian average.** -/
theorem integrable_and_integral_heatKernel_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F' : Vec d → E} (k : Vec d) (hF : ∀ᵐ x, F (x + k) = F' x)
    {z : Vec d} {r : ℝ} (hi : Integrable fun x => heatKernel (z - k) r x • F' x) :
    Integrable (fun x => heatKernel z r x • F x) ∧
      ∫ x, heatKernel z r x • F x = ∫ x, heatKernel (z - k) r x • F' x := by
  have hi' : Integrable fun x => heatKernel (z - k) r x • F (x + k) := by
    refine hi.congr ?_
    filter_upwards [hF] with x hx
    rw [hx]
  have hfun : (fun x => heatKernel z r x • F x) =
      fun x => heatKernel (z - k) r (x - k) • F (x - k + k) := by
    funext x
    rw [← heatKernel_add_eq, sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hi'.comp_sub_right k
  · rw [hfun, integral_sub_right_eq_self (fun x => heatKernel (z - k) r x • F (x + k)) k]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx]

theorem translate_field_apply (k : Vec d) (a : CoefficientField d Λ) (x : Vec d) :
    (translate k a) x = a (x + k) := by
  show a.field (k + x) = a.field (x + k)
  rw [add_comm]

/-- **The bounds (3.101)–(3.103) transported along a translation.** -/
theorem gaussianAverageBounds_of_translate {a : CoefficientField d Λ} {A : Mat d}
    {G G' : Vec d → Vec d → Vec d} (k : Vec d) (hG : ∀ ξ, ∀ᵐ x, G ξ (x + k) = G' ξ x)
    {z : Vec d} {r ε : ℝ} (h : GaussianAverageBounds (translate k a) A G' (z - k) r ε) :
    GaussianAverageBounds a A G z r ε := by
  intro ξ
  obtain ⟨i1, i2, i3, b1, b2, b3⟩ := h ξ
  have t1 := integrable_and_integral_heatKernel_translate k (hG ξ) i1
  have hq : ∀ᵐ x, (a (x + k)).mulVec (G ξ (x + k)) = ((translate k a) x).mulVec (G' ξ x) := by
    filter_upwards [hG ξ] with x hx
    rw [hx, translate_field_apply]
  have t2 := integrable_and_integral_heatKernel_translate (F := fun x => (a x).mulVec (G ξ x)) k
    hq i2
  have hE : ∀ᵐ x, dot (G ξ (x + k)) ((a (x + k)).mulVec (G ξ (x + k))) =
      dot (G' ξ x) (((translate k a) x).mulVec (G' ξ x)) := by
    filter_upwards [hG ξ] with x hx
    rw [hx, translate_field_apply]
  have i3' : Integrable fun x => heatKernel (z - k) r x •
      dot (G' ξ x) (((translate k a) x).mulVec (G' ξ x)) := by
    simpa only [smul_eq_mul] using i3
  have t3 := integrable_and_integral_heatKernel_translate
    (F := fun x => dot (G ξ x) ((a x).mulVec (G ξ x))) k hE i3'
  simp only [smul_eq_mul] at t3
  refine ⟨t1.1, t2.1, t3.1, ?_, ?_, ?_⟩
  · rw [t1.2]; exact b1
  · rw [t2.2]; exact b2
  · rw [t3.2]; exact b3

/-- The corrected fields are stationary in the sense of `gaussianAverageBounds_of_translate`. -/
theorem ae_correctedField_add_latticeShift_all {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (n : LatticeIndex d) :
    ∀ᵐ a ∂P, ∀ ξ : Vec d, ∀ᵐ x, correctedField S a ξ (x + latticeShift n) =
      correctedField S (translate (latticeShift n) a) ξ x := by
  have h : ∀ᵐ a ∂P, ∀ i : Fin d, ∀ᵐ x,
      (S.corrector (unitVector i)).grad a (x + latticeShift n) =
        (S.corrector (unitVector i)).grad (translate (latticeShift n) a) x :=
    ae_all_iff.mpr fun i => (S.corrector (unitVector i)).stationary n
  filter_upwards [h] with a ha ξ
  filter_upwards [ae_all_iff.mpr ha] with x hx
  unfold correctedField correctedCoordinate
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end QSH
