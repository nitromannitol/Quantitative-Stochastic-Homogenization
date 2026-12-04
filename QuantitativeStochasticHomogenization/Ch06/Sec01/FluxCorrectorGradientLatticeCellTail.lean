import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientBallTransport
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatKernelThirdDerivative

/-!
# Flux-corrector gradient bounds on lattice cells

A lattice-centered ball contains the corresponding unit cell. Its normalized
stochastic gradient bound therefore controls the unnormalized cell norm.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

private theorem lattice_unitCell_subset_ball {d : ℕ} (hd : 2 ≤ d)
    (z : LatticeIndex d) :
    {x : Vec d | x - latticeShift z ∈ unitCell d} ⊆
      ball (latticeShift z) ((d : ℝ) + 1) := by
  intro x hx
  have hcoord (i : Fin d) : |(x - latticeShift z) i| ≤ 1 := by
    have hi : (x - latticeShift z) i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) :=
      hx i (Set.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith [hi.1, hi.2]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsqrt : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.mpr (Or.inr hd1)
  change euclideanNorm (x - latticeShift z) < (d : ℝ) + 1
  calc
    euclideanNorm (x - latticeShift z) ≤ Real.sqrt (d : ℝ) * 1 :=
      euclideanNorm_le_sqrt_mul_of_abs_le hcoord
    _ < (d : ℝ) + 1 := by linarith

/-- A common above-quadratic stochastic majorant controls the unnormalized
`L²` norm of every flux-corrector gradient entry on each lattice unit cell. -/
theorem exists_fluxCorrector_gradient_lattice_cell_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ W : CoefficientField d K → ℝ,
          (∀ a, 0 ≤ W a) ∧
          (∀ z : LatticeIndex d,
            OsBound P (fun a => W (translate (latticeShift z) a)) (2 + δ) C) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (i j : Fin d),
              IntegrableOn (fun x => euclideanSq (S.grad a i j x))
                {x | x - latticeShift z ∈ unitCell d} volume ∧
              Real.sqrt (∫ x in {x | x - latticeShift z ∈ unitCell d},
                euclideanSq (S.grad a i j x)) ≤ W (translate (latticeShift z) a) := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_lattice_ball_tail d hd K hK d
  let ρ : ℝ := (d : ℝ) + 1
  let V : ℝ := Real.sqrt (volume (ball (0 : Vec d) ρ)).toReal
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hV : 0 < V := by
    dsimp [V]
    exact Real.sqrt_pos.mpr
      (ENNReal.toReal_pos (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ))
  refine ⟨δ, V * C, hδ, mul_pos hV hC, ?_⟩
  intro P hP
  obtain ⟨W, hW0, hW, hbound⟩ := htail P hP
  refine ⟨fun a => V * W a, fun a => mul_nonneg hV.le (hW0 a), ?_, ?_⟩
  · intro z
    exact (hW z).const_mul hV
  intro e he φ S
  filter_upwards [hbound e he φ S] with a ha
  intro z i j
  have hsub := lattice_unitCell_subset_ball hd z
  have hball := ha z i j
  have hcell : IntegrableOn (fun x => euclideanSq (S.grad a i j x))
      {x | x - latticeShift z ∈ unitCell d} volume :=
    hball.1.mono_set hsub
  refine ⟨hcell, ?_⟩
  have hint : (∫ x in {x | x - latticeShift z ∈ unitCell d},
      euclideanSq (S.grad a i j x)) ≤
      ∫ x in ball (latticeShift z) ρ, euclideanSq (S.grad a i j x) :=
    setIntegral_mono_set hball.1 (Eventually.of_forall fun x => euclideanSq_nonneg _)
      hsub.eventuallyLE
  have hvol : (volume (ball (latticeShift z) ρ)).toReal =
      (volume (ball (0 : Vec d) ρ)).toReal := by
    rw [volume_ball_add (c := latticeShift z) (z := latticeShift z) (z' := 0)
      (by simp) ρ]
  have hvpos : 0 < (volume (ball (latticeShift z) ρ)).toReal := by
    rw [hvol]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ)
  have heq : Real.sqrt (∫ x in ball (latticeShift z) ρ,
      euclideanSq (S.grad a i j x)) =
      V * vectorRms volume (ball (latticeShift z) ρ) (S.grad a i j) := by
    dsimp [V]
    rw [← hvol, vectorRms, setAverage_eq, smul_eq_mul, measureReal_def,
      ← Real.sqrt_mul hvpos.le, ← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul]
  calc
    Real.sqrt (∫ x in {x | x - latticeShift z ∈ unitCell d},
        euclideanSq (S.grad a i j x)) ≤
        Real.sqrt (∫ x in ball (latticeShift z) ρ,
          euclideanSq (S.grad a i j x)) := Real.sqrt_le_sqrt hint
    _ = V * vectorRms volume (ball (latticeShift z) ρ) (S.grad a i j) := heq
    _ ≤ V * W (translate (latticeShift z) a) :=
      mul_le_mul_of_nonneg_left hball.2 hV.le

end QSH
