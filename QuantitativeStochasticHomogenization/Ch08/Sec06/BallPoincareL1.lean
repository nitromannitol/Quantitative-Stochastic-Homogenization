import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity

/-!
# The `L¹` Poincaré inequality on balls

Filled gap: L¹ Poincaré on balls, cited as standard by the print. The proof of Lemma 8.22
(AKM 20776-20777) uses "Poincaré's inequality" in the form
`⨍_{B_R(y)} |f - (f)_{B_R(y)}| ≤ C R ⨍_{B_R(y)} |∇f|`. It is the case `p = 1` of the mean-zero
Poincaré inequality on bounded convex domains of the elliptic regularity library
(`PDE.meanZeroPoincare_on_euclideanBall_unnormalized`, constant `2^d · diam`), stated here for
`QSH.ball` and a weak gradient in the sense of `HasWeakGradient`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The `L¹` Poincaré inequality on a ball**, unnormalized: for `u` integrable on `B_R(y)` with an
integrable weak gradient `g`,
`∫_{B_R(y)} |u - (u)_{B_R(y)}| ≤ 2^d (2R) ∫_{B_R(y)} |g|`. -/
theorem setIntegral_abs_sub_setAverage_le_ball (y : Vec d) {R : ℝ} (hR : 0 < R)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : IntegrableOn u (ball y R))
    (hg : ∀ i : Fin d, IntegrableOn (fun x => g x i) (ball y R))
    (hgn : IntegrableOn (fun x => euclideanNorm (g x)) (ball y R))
    (hug : HasWeakGradient (ball y R) u g) :
    ∫ x in ball y R, |u x - ⨍ z in ball y R, u z| ≤
      2 ^ d * (2 * R) * ∫ x in ball y R, euclideanNorm (g x) := by
  set U := PDE.euclideanBall y R
  have hU : ball y R = U := ball_eq_euclideanBall y hR
  have h1 : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
  have : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by rw [h1]⟩
  have : IsFiniteMeasure (PDE.volumeOn U) := by
    rw [PDE.volumeOn, ← hU]; infer_instance
  let w : PDE.W1pFunction U (ENNReal.ofReal 1) :=
    { toFun := u
      grad := g
      memLp := by
        show MemLp _ _ (volume.restrict U)
        rw [← hU, h1, memLp_one_iff_integrable]; exact hu
      gradMemLp := fun i => by
        show MemLp _ _ (volume.restrict U)
        rw [← hU, h1, memLp_one_iff_integrable]; exact hg i
      hasWeakGradient := fun i φ hφ hcs hsupp => by
        have h := (hug i).2.2 φ ⟨hφ, hcs, hU ▸ hsupp⟩
        rw [← hU]
        exact h }
  have hUpos : 0 < volume U := hU ▸ volume_ball_pos y hR
  have hUtop : volume U < ⊤ := hU ▸ volume_ball_lt_top y R
  have hmean := w.meanZeroOn_subAverage hUpos hUtop
  have hP := PDE.meanZeroPoincare_on_euclideanBall_unnormalized (p := 1) le_rfl y hR
    w.subAverage hmean
  simp only [PDE.eLpNormOn, PDE.euclideanFieldELpNormOn, PDE.volumeOn, h1] at hP
  set c := ⨍ z in ball y R, u z
  have hc : PDE.integralAverage U w.toFun = c := by
    simp only [PDE.integralAverage, c, setAverage_eq, smul_eq_mul, Measure.real, ← hU]
    rfl
  have hfun : w.subAverage.toFun = fun x => u x - c := by
    funext x
    rw [← hc]
    exact PDE.W1pFunction.subAverage_apply w x
  have hgradfun : w.subAverage.grad = g := by
    funext x
    exact PDE.W1pFunction.subAverage_grad w x
  rw [hfun, hgradfun, show PDE.euclideanBall y R = ball y R from hU.symm] at hP
  -- the two sides as integrals
  have hA : Integrable (fun x => u x - c) (volume.restrict (ball y R)) :=
    hu.sub (integrableOn_const (volume_ball_lt_top y R).ne)
  have hgn' : Integrable (fun x => PDE.vecEuclideanNorm (g x)) (volume.restrict (ball y R)) := hgn
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hA, ← ofReal_integral_norm_eq_lintegral_enorm hgn',
    ← ENNReal.ofReal_mul (by positivity)] at hP
  have hR0 : 0 ≤ 2 ^ d * (2 * R) * ∫ x in ball y R, ‖PDE.vecEuclideanNorm (g x)‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun x => norm_nonneg _)
  have h := (ENNReal.ofReal_le_ofReal_iff hR0).mp hP
  have e1 : ∀ x, ‖PDE.vecEuclideanNorm (g x)‖ = euclideanNorm (g x) := fun x => by
    rw [Real.norm_of_nonneg (by unfold PDE.vecEuclideanNorm; exact Real.sqrt_nonneg _)]
    rfl
  simp only [e1, Real.norm_eq_abs] at h
  exact h
  all_goals first | exact hgn'.aestronglyMeasurable | exact hA.aestronglyMeasurable

/-- **The `L¹` Poincaré inequality on a ball**, normalized:
`⨍_{B_R(y)} |u - (u)_{B_R(y)}| ≤ 2^d (2R) ⨍_{B_R(y)} |g|`. -/
theorem setAverage_abs_sub_setAverage_le_ball (y : Vec d) {R : ℝ} (hR : 0 < R)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : IntegrableOn u (ball y R))
    (hg : ∀ i : Fin d, IntegrableOn (fun x => g x i) (ball y R))
    (hgn : IntegrableOn (fun x => euclideanNorm (g x)) (ball y R))
    (hug : HasWeakGradient (ball y R) u g) :
    ⨍ x in ball y R, |u x - ⨍ z in ball y R, u z| ≤
      2 ^ d * (2 * R) * ⨍ x in ball y R, euclideanNorm (g x) := by
  have h := setIntegral_abs_sub_setAverage_le_ball y hR hu hg hgn hug
  have hV := inv_pos.mpr (volume_real_ball_pos y hR)
  set c := ⨍ z in ball y R, u z with hc
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real (ball y R))⁻¹ * ∫ x in ball y R, |u x - c|
      ≤ (volume.real (ball y R))⁻¹ * (2 ^ d * (2 * R) * ∫ x in ball y R, euclideanNorm (g x)) :=
        mul_le_mul_of_nonneg_left h hV.le
    _ = _ := by ring

end QSH
