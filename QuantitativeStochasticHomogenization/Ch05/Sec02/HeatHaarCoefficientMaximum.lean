import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarInitialBound

/-!
# Gaussian bound for the unit-cube Haar coefficient maximum

The maximum of the actual Gaussian coefficients has a sub-Gaussian upper tail
around an explicit dimensional multiple of the square root of the level.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace QSH.WhiteNoise

private def extendedUnitCubeHaarCoordinate (d n : ℕ) (i : DyadicHaarLevelIndex d n) :
    DyadicHaarGlobalIndex d :=
  if h : i.2 ≠ 0 then unitCubeHaarCoordinate d n (unitCubeHaarPosition d n i.1, ⟨i.2, h⟩)
  else Sum.inl (fun _ => 0)

/-- The finite maximum of the actual unit-cube coefficients is measurable. -/
theorem measurable_unitCubeHaarCoefficientMax (d n : ℕ) :
    Measurable (fun ω => (unitCubeHaarCoefficientMax d n ω : ℝ)) := by
  classical
  let s := (unitCubeHaarPositions d n).product (Finset.univ :
    Finset {m : Fin d → Fin 2 // m ≠ 0})
  have h (s : Finset ((Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0})) :
      Measurable (fun ω : DyadicHaarGlobalIndex d → ℝ =>
        s.sup (fun p => (⟨|ω (unitCubeHaarCoordinate d n p)|, abs_nonneg _⟩ : ℝ≥0))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact measurable_const
    | @insert p s hp ih =>
      simp only [Finset.sup_insert]
      exact ((measurable_pi_apply (unitCubeHaarCoordinate d n p)).nnnorm).sup ih
  exact (h s).coe_nnreal_real

/-- The centered coefficient maximum satisfies a universal quadratic exponential bound. -/
theorem osBound_unitCubeHaarCoefficientMax (d n : ℕ) :
    OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ω => (unitCubeHaarCoefficientMax d n ω : ℝ) -
        Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2) * Real.sqrt ((n : ℝ) + 1))
      2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2) := by
  classical
  let X : DyadicHaarLevelIndex d n → (DyadicHaarGlobalIndex d → ℝ) → ℝ :=
    fun i ω => ω (extendedUnitCubeHaarCoordinate d n i)
  have hX (i : DyadicHaarLevelIndex d n) : Measurable (X i) :=
    measurable_pi_apply _
  have hlaw (i : DyadicHaarLevelIndex d n) :
      HasLaw (X i) (gaussianReal 0 1) (gaussSeq (DyadicHaarGlobalIndex d)) :=
    ⟨(hX i).aemeasurable, map_dyadicHaarGaussian_coord d _⟩
  have h := osBound_dyadic_gaussian_maximum d n X hX hlaw
  apply h.of_le ((measurable_unitCubeHaarCoefficientMax d n).sub measurable_const)
  intro ω
  apply sub_le_sub_right
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|)
  have hM : 0 ≤ M := by
    let i : DyadicHaarLevelIndex d n := (fun _ => 0, fun _ => 0)
    exact le_trans (abs_nonneg (X i ω)) (Finset.le_sup' (fun i => |X i ω|) (Finset.mem_univ i))
  change (unitCubeHaarCoefficientMax d n ω : ℝ) ≤ M
  have hs : ((unitCubeHaarPositions d n).product (Finset.univ :
      Finset {m : Fin d → Fin 2 // m ≠ 0})).sup
      (fun p => (⟨|ω (unitCubeHaarCoordinate d n p)|, abs_nonneg _⟩ : ℝ≥0)) ≤ ⟨M, hM⟩ := by
    apply Finset.sup_le
    rintro ⟨x, m⟩ hp
    obtain ⟨hz, _⟩ := Finset.mem_product.mp hp
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hz
    change unitCubeHaarPosition d n z = x at hz
    have hi := Finset.le_sup' (fun i => |X i ω|) (Finset.mem_univ (z, m.1))
    change |ω (extendedUnitCubeHaarCoordinate d n (z, m.1))| ≤ M at hi
    have hcoord : extendedUnitCubeHaarCoordinate d n (z, m.1) =
        unitCubeHaarCoordinate d n (unitCubeHaarPosition d n z, m) := by
      change (if h : m.1 ≠ 0 then
        (Sum.inr (n, unitCubeHaarPosition d n z, ⟨m.1, h⟩) :
          (Fin d → ℤ) ⊕ (ℕ × (Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}))
        else Sum.inl (fun _ => 0)) = Sum.inr (n, unitCubeHaarPosition d n z, m)
      rw [dite_eq_left m.2]
    rw [hcoord] at hi
    change |ω (unitCubeHaarCoordinate d n (x, m))| ≤ M
    rw [← hz]
    exact hi
  exact_mod_cast hs

end QSH.WhiteNoise
