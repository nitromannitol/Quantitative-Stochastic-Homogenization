import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Kernel
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma95Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Theorem91Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularity
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataExistence

/-!
# Lemma 9.7 from Lemmas 9.2, 9.3 and the regularity of the solution (9.2): library pieces

Armstrong–Kuusi–Mourrat, Section 9.1, proof of Lemma 9.7 (AKM.txt 22172-22366).

* **Stationarity of `u`** (AKM.txt 22207, 22214: "the function y ↦ u(t, y) is ℤ^d-stationary"),
  `semigroupSolution_translate`: for `z ∈ ℤ^d` and `P`-almost every `a`,
  `u(T_z a, t, x) = u(a, t, x + z)`. It comes from the translation covariance of the Green
  function (`parabolicGreenFunction_translate`), the stationarity of `g`, uniqueness of weak
  gradients and the translation invariance of the Lebesgue measure in (9.2).
* **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207), `integral_semigroupSolution_add_latticeShift`,
  from the stationarity of `u` and of the law.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Stationarity

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **The `y`-gradient of the Green function of a translated field**: for `t > 0`,
`∇_y P(T_w a)(t, x, y) = ∇_y P(a)(t, w + x, y + w)` for almost every `y`. -/
theorem ae_gradY_translate (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ)
    (w : Vec d) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      DyG (translate w a) t x y = DyG a t (w + x) (y + w) := by
  have hG : G (translate w a) t x = fun y => G a t (w + x) (y + w) := by
    funext y
    rw [parabolicGreenFunction_translate a w (hD.green a) (hD.green (translate w a)) ht x y,
      add_comm w y]
  have h1 := hD.sliceGradY (translate w a) t ht x
  rw [hG] at h1
  have h2 := hasWeakGradient_comp_add (hD.sliceGradY a t ht (w + x)) w
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ h1 h2] with y hy
  exact hy (mem_univ y)

/-- **`u` is `ℤ^d`-stationary** (AKM.txt 22207, 22214): for `z ∈ ℤ^d` and `P`-almost every `a`,
`u(T_z a, t, x) = u(a, t, x + z)` for every `t > 0` and `x`. -/
theorem semigroupSolution_translate (hD : IsSemigroupDecayData P g G DxG DyG)
    (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      semigroupSolution g DyG (translate (latticeShift z) a) t x =
        semigroupSolution g DyG a t (x + latticeShift z) := by
  filter_upwards [hD.stationary.2 z] with a ha t ht x
  set w := latticeShift z
  unfold semigroupSolution
  congr 1
  calc ∫ y, dot (g (translate w a) y) (DyG (translate w a) t x y)
      = ∫ y, dot (g a (y + w)) (DyG a t (w + x) (y + w)) := by
        refine integral_congr_ae ?_
        filter_upwards [ha, ae_gradY_translate hD a w ht x] with y hy1 hy2
        rw [hy1, hy2]
    _ = ∫ y, dot (g a y) (DyG a t (w + x) y) :=
        integral_add_right_eq_self (fun y => dot (g a y) (DyG a t (w + x) y)) w
    _ = ∫ y, dot (g a y) (DyG a t (x + w) y) := by rw [add_comm w x]

/-- **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207). -/
theorem integral_semigroupSolution_add_latticeShift (hD : IsSemigroupDecayData P g G DxG DyG)
    (z : LatticeIndex d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫ a, semigroupSolution g DyG a t (y + latticeShift z) ∂P =
      ∫ a, semigroupSolution g DyG a t y ∂P := by
  have hmap : Measure.map (translate (latticeShift z)) P = P := hD.law.2.1 z
  calc ∫ a, semigroupSolution g DyG a t (y + latticeShift z) ∂P
      = ∫ a, semigroupSolution g DyG (translate (latticeShift z) a) t y ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [semigroupSolution_translate hD z] with a ha
        exact (ha t ht y).symm
    _ = ∫ a, semigroupSolution g DyG a t y ∂(Measure.map (translate (latticeShift z)) P) :=
        (integral_map (measurable_translateCoefficient _).aemeasurable
          (measurable_semigroupSolution_coefficient hD t y).aestronglyMeasurable).symm
    _ = ∫ a, semigroupSolution g DyG a t y ∂P := by rw [hmap]

end Stationarity

end QSH
