import QuantitativeStochasticHomogenization.AppB.PropositionB11
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Remark B.12 for `α = 1`: one constant for every ball and every cube

Armstrong–Kuusi–Mourrat, Appendix B, Remark B.12 (AKM 28465-28469): "In the case when U is either
a ball or a cube, for which the above inequality is mainly applied in this book, the constant C
above has the form C = C(d, p)/(d − αp)^{1−1/p}. See [96, Sect. 10.2.3]."

This file proves the case `α = 1` (the only case of Proposition B.11 on balls): for `1 ≤ p < d`
there is `C₀ = C(d, p)` such that for every ball `B_r(x)` and every cube `z + s□₀`, `U` one of
them, and every `u ∈ W^{1,p}(U)`,
`‖u − (u)_U‖_{L^{dp/(d−p)}(U)} ≤ C₀/(d − p)^{1−1/p} ‖∇u‖_{L^p(U)}` (`remark_B_12_one`).

The route is the one of `proposition_B_11_convex`: the Sobolev–Poincaré inequality on bounded
convex domains of the elliptic regularity library, `PDE.exists_convexSobolevPoincare_constant`,
whose constant is `C(d) γ_p D` in normalized norms, `γ_p = p(d − 1)/(d − p)`, `D` the diameter.
In unnormalized norms it becomes `C(d) γ_p D |U|^{−1/d}` (`exists_convexSobolevPoincare_explicit`),
and `D |U|^{−1/d}` is `2 |B_1|^{−1/d}` on every ball and at most `√d` on every cube. For a fixed
`p < d` the factor `(d − p)^{1−1/p}` is a positive number and goes into `C₀`.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Proposition B.11 on bounded convex domains with the constant of the library**: for `d ≥ 2`
there is `C₁(d)` such that for `1 ≤ p < d`, a bounded open convex nonempty `U` of Euclidean
diameter at most `D` and `u ∈ W^{1,p}(U)`,
`‖u − (u)_U‖_{L^{dp/(d−p)}(U)} ≤ C₁ γ_p D |U|^{−1/d} ‖∇u‖_{L^p(U)}`, `γ_p = p(d − 1)/(d − p)`. -/
theorem exists_convexSobolevPoincare_explicit (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℝ), 1 ≤ p → p < d →
      ∀ (U : Set (Vec d)) (D : ℝ), IsOpen U → Bornology.IsBounded U → Convex ℝ U →
      U.Nonempty → PDE.HasEuclideanDiameterLE U D → 0 ≤ D →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), IsW1p U (ENNReal.ofReal p) u g →
        eLpNorm (fun x => u x - ⨍ y in U, u y) (ENNReal.ofReal (d * p / (d - p)))
            (volume.restrict U) ≤
          ENNReal.ofReal (C₁ * (p * ((d : ℝ) - 1) / ((d : ℝ) - p)) * D *
              (volume U).toReal ^ (-(1 / (d : ℝ)))) *
            eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict U) := by
  obtain ⟨C₁, hC₁, hP⟩ := PDE.exists_convexSobolevPoincare_constant d hd
  refine ⟨C₁, hC₁, fun p hp hpd U D hUo hUb hUc hUne hDU hD u g hu => ?_⟩
  have hp0 : 0 < p := by linarith
  have hγ : 0 ≤ p * ((d : ℝ) - 1) / ((d : ℝ) - p) :=
    div_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hUne).ne'
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hv : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hs := hP p hp hpd U D (isOpenBoundedConvexDomain_of_isBounded hUo hUb hUc) hUne hDU
    hu.toW1pFunction
  have havg : PDE.integralAverage U u = ⨍ y in U, u y ∂volume := by
    rw [PDE.integralAverage, setAverage_eq, smul_eq_mul, measureReal_def]
  change PDE.eLpMeanNormOn U (ENNReal.ofReal (PDE.sobolevConjugate d p))
      (fun x => u x - PDE.integralAverage U u) ≤
    ENNReal.ofReal (C₁ * (p * ((d : ℝ) - 1) / ((d : ℝ) - p)) * D) *
      PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => euclideanNorm (g x)) at hs
  rw [havg] at hs
  have h1 := eLpNorm_le_of_eLpMeanNormOn_le hU0 hUt hp0 (PDE.sobolevConjugate_pos hp0 hpd)
    (one_div_sobolevConjugate hp0 hpd) hs
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (p := C₁ * (p * ((d : ℝ) - 1) / ((d : ℝ) - p)) * D) (by positivity),
    ← ENNReal.ofReal_rpow_of_pos hv,
    ENNReal.ofReal_toReal hUt]

/-- `D |U|^{−1/d}` on a ball: `2 r (r^d |B_1|)^{−1/d} = 2 |B_1|^{−1/d}`. -/
theorem two_mul_mul_volume_ball_rpow (hd : 0 < d) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    2 * r * (volume (ball x r)).toReal ^ (-(1 / (d : ℝ))) =
      2 * (volume (ball (0 : Vec d) 1)).toReal ^ (-(1 / (d : ℝ))) := by
  rw [ball_eq_euclideanBall x hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos x hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (d : ℝ) * -(1 / (d : ℝ)) = -1 by field_simp, Real.rpow_neg_one]
  field_simp

/-- `D |U|^{−1/d}` on a cube: `√d s (s^d)^{−1/d} = √d`. -/
theorem sqrt_mul_mul_volume_cube_rpow (hd : 0 < d) (z : Vec d) {s : ℝ} (hs : 0 < s) :
    Real.sqrt d * s * (volume (cube z s)).toReal ^ (-(1 / (d : ℝ))) = Real.sqrt d := by
  rw [toReal_volume_cube z hs.le, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (d : ℝ) * -(1 / (d : ℝ)) = -1 by field_simp, Real.rpow_neg_one]
  field_simp

/-- **Remark B.12 for `α = 1`**: for `1 ≤ p < d` there is `C₀ = C(d, p)` such that, for `U` a
ball or a cube (any centre, any size) and `u ∈ W^{1,p}(U)`,
`‖u − (u)_U‖_{L^{dp/(d−p)}(U)} ≤ C₀/(d − p)^{1−1/p} ‖∇u‖_{L^p(U)}`. -/
theorem remark_B_12_one {p : ℝ} (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ U : Set (Vec d), ((∃ x r, 0 < r ∧ U = ball x r) ∨ (∃ z s, 0 < s ∧ U = cube z s)) →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p U (ENNReal.ofReal p) u Du →
      eLpNorm (fun x => u x - ⨍ y in U, u y) (ENNReal.ofReal (d * p / (d - p)))
          (volume.restrict U) ≤
        ENNReal.ofReal (C₀ / (d - p) ^ (1 - 1 / p)) *
          eLpNorm (fun x => euclideanNorm (Du x)) (ENNReal.ofReal p) (volume.restrict U) := by
  have hd : 2 ≤ d := by
    have : 1 < d := by exact_mod_cast (show (1 : ℝ) < d by linarith)
    omega
  have hd0 : 0 < d := by omega
  obtain ⟨C₁, hC₁, hP⟩ := exists_convexSobolevPoincare_explicit hd
  set γ : ℝ := p * ((d : ℝ) - 1) / ((d : ℝ) - p) with hγdef
  have hγ : 0 < γ := div_pos (mul_pos (by linarith) (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)) (by linarith)
  set K : ℝ := max (2 * (volume (ball (0 : Vec d) 1)).toReal ^ (-(1 / (d : ℝ)))) (Real.sqrt d)
  have hK : 0 < K := lt_max_of_lt_right (Real.sqrt_pos.2 (by exact_mod_cast hd0))
  have hdp : 0 < ((d : ℝ) - p) ^ (1 - 1 / p) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨C₁ * γ * K * ((d : ℝ) - p) ^ (1 - 1 / p), by positivity, fun U hU u Du hu => ?_⟩
  rw [mul_div_assoc (C₁ * γ * K), div_self hdp.ne', mul_one]
  -- the ball or cube: open, bounded, convex, nonempty, with `D |U|^{−1/d} ≤ K`
  obtain ⟨D, hUo, hUb, hUc, hUne, hDU, hD, hDK⟩ : ∃ D : ℝ, IsOpen U ∧ Bornology.IsBounded U ∧
      Convex ℝ U ∧ U.Nonempty ∧ PDE.HasEuclideanDiameterLE U D ∧ 0 ≤ D ∧
      D * (volume U).toReal ^ (-(1 / (d : ℝ))) ≤ K := by
    rcases hU with ⟨x, r, hr, rfl⟩ | ⟨z, s, hs, rfl⟩
    · have hB := PDE.isOpenBoundedConvexDomain_euclideanBall x hr
      rw [← ball_eq_euclideanBall x hr] at hB
      refine ⟨2 * r, hB.1, isBounded_ball x r, hB.2.2, ?_, ?_, by positivity, ?_⟩
      · rw [ball_eq_euclideanBall x hr]
        exact PDE.euclideanBall_nonempty x hr
      · rw [ball_eq_euclideanBall x hr]
        exact PDE.hasEuclideanDiameterLE_euclideanBall x hr
      · rw [two_mul_mul_volume_ball_rpow hd0 x hr]
        exact le_max_left _ _
    · refine ⟨Real.sqrt d * s, isOpen_cube_eq z s, ?_, convex_cube_eq z s, ⟨z, fun i => by
        simp [hs]⟩, fun x hx y hy => euclideanNorm_sub_le_of_mem_cube hs hx hy, by positivity, ?_⟩
      · refine (Metric.isBounded_closedBall (x := z) (r := s)).subset fun y hy => ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg hs.le).2 fun i => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact (hy i).le.trans (by linarith)
      · rw [sqrt_mul_mul_volume_cube_rpow hd0 z hs]
        exact le_max_right _ _
  refine (hP p hp hpd U D hUo hUb hUc hUne hDU hD u Du hu).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (zero_le))
  rw [mul_assoc (C₁ * γ)]
  exact mul_le_mul_of_nonneg_left hDK (by positivity)

end QSH
