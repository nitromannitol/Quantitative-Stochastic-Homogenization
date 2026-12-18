import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525

/-!
# Proposition 5.25 at unit ellipticity

At unit ellipticity every coefficient argument gives the same energy.
Consequently the centered cube fluctuation vanishes at all radii. Its joint
quadratic limit is the centered Gaussian law concentrated at the zero
matrix, with the same choice of scale exponent as the strict case.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace QSH
variable {d : ℕ}

/-- The cube energy fluctuation vanishes even at nonpositive radii. -/
theorem j1CubeFluctuation_eq_zero_of_unit_ellipticity
    (P : Measure (CoefficientField d 1)) [IsProbabilityMeasure P]
    (η r : ℝ) (z p q : Vec d) (a : CoefficientField d 1) :
    j1CubeFluctuation P η r z p q a = 0 := by
  unfold j1CubeFluctuation
  have he : ∀ x, J1Heat a x (r ^ η) p q - ∫ a', J1Heat a' x (r ^ η) p q ∂P = 0 :=
    fun x => by rw [integral_eq_apply_of_unit_ellipticity _ a, sub_self]
  simp [he]

/-- Proposition 5.25, including the Gaussian point mass at unit ellipticity. -/
theorem proposition_5_25_of_one_le (hd : 2 ≤ d) :
    ∃ η₁ : ℝ, 1 / 2 < η₁ ∧ η₁ < 1 ∧
      ∀ (Λ : ℝ), 1 ≤ Λ → ∀ (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P)
        (S : HomogenizationData P), haveI := hP.1;
        ∃ μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ),
          IsGaussianQuadraticForm μ ∧
          (∀ p : Vec d, ∀ᵐ M ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)),
            quadFormValue M p (S.homogenized.mulVec p) = 0) ∧
          IsJ1QuadraticLimit P η₁ μ := by
  obtain ⟨η₁, hη₀, hη₁, hstrict⟩ := proposition_5_25 (d := d) hd
  refine ⟨η₁, hη₀, hη₁, fun Λ hΛ P hP S => ?_⟩
  have := hP.1
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    let μ : ProbabilityMeasure (Fin (d+d) → Fin (d+d) → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
    have hμ : (μ : Measure (Fin (d+d) → Fin (d+d) → ℝ)) = Measure.dirac 0 := rfl
    refine ⟨μ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hμ]; infer_instance
    · intro i j
      rw [hμ, integral_dirac]
      rfl
    · rw [hμ, ae_dirac_eq]
      simp
    · intro p
      rw [hμ, ae_dirac_eq]
      simp [quadFormValue]
    · intro η _ _ z n p q
      let X (r : ℝ) (a : CoefficientField d 1) : Fin n → ℝ :=
        fun k => j1CubeFluctuation P η r z (p k) (q k) a
      let Y (M : Fin (d+d) → Fin (d+d) → ℝ) : Fin n → ℝ :=
        fun k => quadFormValue M (p k) (q k)
      have hX (r : ℝ) : X r = fun _ => 0 := by
        funext a k
        exact j1CubeFluctuation_eq_zero_of_unit_ellipticity P η r z (p k) (q k) a
      have hXm r : AEMeasurable (X r) P := by rw [hX]; exact aemeasurable_const
      have hYm : Measurable Y := by dsimp [Y, quadFormValue]; fun_prop
      have hY0 : Y 0 = 0 := by funext k; simp [Y, quadFormValue]
      have hmap (r : ℝ) : P.map (X r) = Measure.dirac (0 : Fin n → ℝ) := by
        rw [hX, Measure.map_const, measure_univ, one_smul]
      have hmapY : (μ : Measure _).map Y = Measure.dirac (0 : Fin n → ℝ) := by
        rw [hμ, Measure.map_dirac' hYm, hY0]
      exact tendstoInDistribution_of_identDistrib (X := X) (Z := Y) (l := atTop) 0
        (fun r => ⟨hXm 0, hXm r, (hmap 0).trans (hmap r).symm⟩)
        ⟨hXm 0, hYm.aemeasurable, (hmap 0).trans hmapY.symm⟩
  · exact hstrict Λ hΛ P hP S

end QSH
