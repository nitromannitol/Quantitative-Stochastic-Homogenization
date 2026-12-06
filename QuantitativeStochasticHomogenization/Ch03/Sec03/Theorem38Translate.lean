import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation

/-!
# Translation invariance of the solutions on balls and of the growth space

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 for `k = 1`, at a centre `x`.

The translation `T_x a = a(x + ·)` of (0.9) acts on functions by `u ↦ u(x + ·)`. A function `u`
solves `-∇·(a∇u) = 0` in the ball `B_R(x)` if and only if `u(x + ·)` solves the equation for
`T_x a` in `B_R(0)` (`isSolutionBall_translate_iff`), and the normalized `L²` norms on the balls
correspond (`scalarRms_translate_ball`). The statements of Theorem 3.8 at the origin applied to
`T_x a` therefore give the statements at the centre `x`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `u` is a weak solution of `-∇·(a∇u) = 0` in the ball `B_R(z)`, with `u` and the gradient in
`L²(B_R(z))`. At `z = 0` this is `IsSolutionBall`. -/
def IsSolutionBallAt (a : CoefficientField d Λ) (z : Vec d) (R : ℝ) (u : Vec d → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (ball z R)) ∧ ∃ g : Vec d → Vec d,
    (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball z R))) ∧
    HasWeakGradient (ball z R) u g ∧
    HasWeakDivergence (ball z R) (fun x => (a x).mulVec (g x)) (fun _ => 0)

theorem isSolutionBallAt_zero_iff (a : CoefficientField d Λ) (R : ℝ) (u : Vec d → ℝ) :
    IsSolutionBallAt a 0 R u ↔ IsSolutionBall a R u := Iff.rfl

/-- The normalized `L²` norm of `u(x + ·)` on `B_R(0)` is that of `u` on `B_R(x)`. -/
theorem scalarRms_translate_ball (x : Vec d) (R : ℝ) (u : Vec d → ℝ) :
    scalarRms volume (ball 0 R) (fun y => u (x + y)) = scalarRms volume (ball x R) u := by
  unfold scalarRms
  congr 1
  exact setAverage_ball_add (c := x) (z := x) (z' := 0) (by simp) R (fun y => u y ^ 2)

private theorem hasWeakGradient_ball_shift_iff {x : Vec d} {R : ℝ} {u : Vec d → ℝ}
    {g : Vec d → Vec d} :
    HasWeakGradient (ball x R) u g ↔
      HasWeakGradient (ball 0 R) (fun y => u (x + y)) (fun y => g (x + y)) := by
  constructor
  · intro h
    have h' := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali x R)
      (isOpen_ball_vitali 0 R) (w := x) (fun y hy => by
        have : euclideanNorm (y - 0) < R := hy
        show euclideanNorm (y + x - x) < R
        rwa [add_sub_cancel_right, ← sub_zero y]) h
    simpa only [add_comm _ x] using h'
  · intro h
    have h' := hasWeakGradient_comp_add_of_subset (isOpen_ball_vitali 0 R)
      (isOpen_ball_vitali x R) (w := -x) (fun y hy => by
        have : euclideanNorm (y - x) < R := hy
        show euclideanNorm (y + -x - 0) < R
        rwa [sub_zero, ← sub_eq_add_neg]) h
    simpa using h'

private theorem hasWeakDivergence_ball_shift_iff {x : Vec d} {R : ℝ} {F : Vec d → Vec d} :
    HasWeakDivergence (ball x R) F (fun _ => 0) ↔
      HasWeakDivergence (ball 0 R) (fun y => F (x + y)) (fun _ => 0) := by
  constructor
  · intro h
    have h' := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali x R)
      (isOpen_ball_vitali 0 R) (w := x) (fun y hy => by
        have : euclideanNorm (y - 0) < R := hy
        show euclideanNorm (y + x - x) < R
        rwa [add_sub_cancel_right, ← sub_zero y]) h
    simpa only [add_comm _ x] using h'
  · intro h
    have h' := hasWeakDivergence_comp_add_of_subset (isOpen_ball_vitali 0 R)
      (isOpen_ball_vitali x R) (w := -x) (fun y hy => by
        have : euclideanNorm (y - x) < R := hy
        show euclideanNorm (y + -x - 0) < R
        rwa [sub_zero, ← sub_eq_add_neg]) h
    simpa using h'

private theorem memLp_ball_shift_iff {x : Vec d} {R : ℝ} {f : Vec d → ℝ} :
    MemLp f 2 (volume.restrict (ball x R)) ↔
      MemLp (fun y => f (x + y)) 2 (volume.restrict (ball 0 R)) := by
  constructor
  · intro h
    exact MemLp.ball_add (c := x) (z := x) (z' := 0) (by simp) h
  · intro h
    have h' := MemLp.ball_add (c := -x) (z := 0) (z' := x) (by simp) h
    simpa using h'

/-- **Translation of the solutions on balls**: `u` solves `-∇·(a∇u) = 0` in `B_R(x)` if and only
if `u(x + ·)` solves the equation for `T_x a` in `B_R(0)`. -/
theorem isSolutionBall_translate_iff (a : CoefficientField d Λ) (x : Vec d) (R : ℝ)
    (u : Vec d → ℝ) :
    IsSolutionBall (translate x a) R (fun y => u (x + y)) ↔ IsSolutionBallAt a x R u := by
  constructor
  · rintro ⟨hu, g', hg', hgrad, hdiv⟩
    set G : Vec d → Vec d := fun y => g' (-x + y) with hG
    have e : (fun y => G (x + y)) = g' := funext fun y => by simp [hG]
    refine ⟨memLp_ball_shift_iff.2 hu, G, fun i => ?_, ?_, ?_⟩
    · refine memLp_ball_shift_iff.2 ?_
      have := hg' i
      rwa [← e] at this
    · refine hasWeakGradient_ball_shift_iff.2 ?_
      rwa [e]
    · refine hasWeakDivergence_ball_shift_iff.2 ?_
      have h2 : (fun y => (a (x + y)).mulVec (G (x + y))) =
          fun y => ((translate x a) y).mulVec (g' y) := funext fun y => by
          have h3 : G (x + y) = g' y := congrFun e y
          rw [h3]
          rfl
      exact h2 ▸ hdiv
  · rintro ⟨hu, g, hg, hgrad, hdiv⟩
    refine ⟨memLp_ball_shift_iff.1 hu, fun y => g (x + y), fun i => memLp_ball_shift_iff.1 (hg i),
      hasWeakGradient_ball_shift_iff.1 hgrad, ?_⟩
    exact hasWeakDivergence_ball_shift_iff.1 hdiv

end QSH
