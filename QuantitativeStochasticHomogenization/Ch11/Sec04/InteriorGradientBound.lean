import QuantitativeStochasticHomogenization.Ch11.Sec04.LocalGradientHolder
import QuantitativeStochasticHomogenization.Ch11.Sec04.HolderGluing
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation

/-!
# The interior estimate for the gradient of an `L̄`-minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Theorem 11.10, the estimate (11.80).

The local Hölder estimate on balls (`exists_ball_gradient_holder`) is applied on the balls
`B_{r/4}(x)` with `B_r(x) ⊆ U`, the volume-normalized `L²` norm on `B_r(x)` is bounded by
`C r^{-d/2} ‖∇u‖_{L²(U)}`, and the resulting local representatives are glued
(`exists_holder_of_local`) to a single representative on `U_r = {x : dist(x, Uᶜ) > r}`.

## Main result

* `QSH.exists_interior_gradient_bound`: the gradient of an `L̄`-minimizer in `U` has a
  representative on `U_r` bounded by `C r^{-d/2} ‖∇u‖_{L²(U)}` and Hölder continuous with
  exponent `β` and seminorm `C r^{-d/2} ‖∇u‖_{L²(U)} r^{-β}`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The volume of the Euclidean ball `B_r(z)` is `r ^ d` times the volume of the unit ball. -/
private theorem volume_ball_eq_pow_mul (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball z r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall z hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos z hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

private theorem measureReal_ball_eq (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) = r ^ d * volume.real (ball (0 : Vec d) 1) := by
  rw [Measure.real, volume_ball_eq_pow_mul z hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  rfl

private theorem measureReal_unitBall_pos : 0 < volume.real (ball (0 : Vec d) 1) :=
  ENNReal.toReal_pos (volume_ball_pos _ one_pos).ne' (volume_ball_lt_top _ _).ne

private theorem integrable_euclideanSq_restrict_of_memLp {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => euclideanSq (g x)) (volume.restrict U) := by
  have h : ∀ x, euclideanSq (g x) = ∑ i, (g x i) ^ 2 := fun x => by
    simp [euclideanSq, dot, sq]
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ => ((memLp_pi_iff.mp hg) i).integrable_sq

private theorem sqrt_inv_pow_mul_eq (V r : ℝ) (hr : 0 < r) :
    Real.sqrt ((r ^ d * V)⁻¹) = Real.sqrt V⁻¹ * r ^ (-(d : ℝ) / 2) := by
  rw [mul_inv, Real.sqrt_mul (inv_nonneg.2 (pow_nonneg hr.le d)), mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, Real.inv_rpow (Real.rpow_nonneg hr.le _),
    ← Real.rpow_neg (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- The volume-normalized `L²` norm of a vector field on a ball inside `U` is at most a
dimensional constant times `r ^ (-d / 2)` times its `L²(U)` norm. -/
private theorem vectorRms_ball_le {U : Set (Vec d)} {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : ball x r ⊆ U) {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict U)) :
    vectorRms volume (ball x r) g ≤ Real.sqrt (volume.real (ball (0 : Vec d) 1))⁻¹ *
      r ^ (-(d : ℝ) / 2) * Real.sqrt (∫ y in U, euclideanSq (g y)) := by
  have hV := measureReal_unitBall_pos (d := d)
  have hint := integrable_euclideanSq_restrict_of_memLp hg
  have hle : ∫ y in ball x r, euclideanSq (g y) ≤ ∫ y in U, euclideanSq (g y) :=
    setIntegral_mono_set hint (Eventually.of_forall fun y => euclideanSq_nonneg _)
      (Eventually.of_forall hsub)
  have hpos : 0 ≤ (r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ := by positivity
  unfold vectorRms
  rw [setAverage_eq, measureReal_ball_eq x hr, smul_eq_mul]
  calc Real.sqrt ((r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
        ∫ y in ball x r, euclideanSq (g y))
      ≤ Real.sqrt ((r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
        ∫ y in U, euclideanSq (g y)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hpos)
    _ = _ := by rw [Real.sqrt_mul hpos, sqrt_inv_pow_mul_eq _ _ hr]

private theorem ball_subset_of_lt_infDist {U : Set (Vec d)} {x : Vec d} {r : ℝ}
    (hx : r < Metric.infDist x Uᶜ) : ball x r ⊆ U := by
  intro y hy
  by_contra hyU
  have h1 : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
  have h2 : dist x y ≤ euclideanNorm (y - x) := by
    rw [dist_comm, dist_eq_norm]
    exact norm_le_euclideanNorm _
  have h3 : euclideanNorm (y - x) < r := hy
  linarith

/-- **The interior estimate (11.80)**: the gradient of an `L̄`-minimizer in `U` has a
representative on `U_r = {x : dist(x, Uᶜ) > r}` with `|∇u| ≤ C r^{-d/2} ‖∇u‖_{L²(U)}` and
`|∇u(x) - ∇u(y)| ≤ C r^{-d/2} ‖∇u‖_{L²(U)} (|x - y| / r)^β`. -/
theorem exists_interior_gradient_bound (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ β C : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (U : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g →
        HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
        ∀ r : ℝ, 0 < r → ∃ G : Vec d → Vec d,
          (∀ᵐ x ∂volume, r < Metric.infDist x Uᶜ → G x = g x) ∧
          (∀ x, r < Metric.infDist x Uᶜ → euclideanNorm (G x) ≤
            C * r ^ (-(d : ℝ) / 2) * Real.sqrt (∫ y in U, euclideanSq (g y))) ∧
          ∀ x y, r < Metric.infDist x Uᶜ → r < Metric.infDist y Uᶜ →
            euclideanNorm (G x - G y) ≤ C * r ^ (-(d : ℝ) / 2) *
              Real.sqrt (∫ y in U, euclideanSq (g y)) * (euclideanNorm (x - y) / r) ^ β := by
  obtain ⟨β, C₀, hβ, hβ1, hC₀, hloc⟩ := exists_ball_gradient_holder hd Λ
  have hV := measureReal_unitBall_pos (d := d)
  set c : ℝ := Real.sqrt (volume.real (ball (0 : Vec d) 1))⁻¹ with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (inv_pos.2 hV)
  refine ⟨β, 16 * C₀ * c, hβ, hβ1, by positivity, ?_⟩
  intro K hK P hP U u g hu hdiv r hr
  set N : ℝ := Real.sqrt (∫ y in U, euclideanSq (g y)) with hN
  set A : ℝ := c * r ^ (-(d : ℝ) / 2) * N with hA
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  set S : Set (Vec d) := {x | r < Metric.infDist x Uᶜ} with hS
  have h4 : 4 * (r / 4) = r := by ring
  have hr4 : 0 < r / 4 := by positivity
  have hlocal : ∀ x ∈ S, ∃ G : Vec d → Vec d,
      (∀ᵐ y ∂volume, y ∈ ball x (r / 4) → G y = g y) ∧
      (∀ y ∈ ball x (r / 4), euclideanNorm (G y - 0) ≤ C₀ * A) ∧
      ∀ y ∈ ball x (r / 4), ∀ z ∈ ball x (r / 4),
        euclideanNorm (G y - G z) ≤ C₀ * (r / 4) ^ (-β) * A * euclideanNorm (y - z) ^ β := by
    intro x hx
    have hsub : ball x (4 * (r / 4)) ⊆ U := by
      rw [h4]
      exact ball_subset_of_lt_infDist hx
    have hrms : vectorRms volume (ball x (4 * (r / 4))) (fun y => g y - 0) ≤ A := by
      simp only [sub_zero]
      rw [h4]
      exact vectorRms_ball_le hr (by rw [← h4]; exact hsub) hu.2.1
    obtain ⟨G, hG1, hG2, hG3⟩ := hloc K hK P hP x (r / 4) hr4 u g (hu.mono hsub)
      (hasWeakDivergence_mono_set hsub hdiv) 0
    refine ⟨G, hG1, fun y hy => (hG2 y hy).trans ?_, fun y hy z hz => (hG3 y hy z hz).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left hrms hC₀.le
    · have hp : 0 ≤ (r / 4) ^ (-β) := Real.rpow_nonneg hr4.le _
      have hq : 0 ≤ euclideanNorm (y - z) ^ β := Real.rpow_nonneg (euclideanNorm_nonneg _) _
      have := mul_le_mul_of_nonneg_left hrms (mul_nonneg hC₀.le hp)
      exact mul_le_mul_of_nonneg_right this hq
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_holder_of_local (U := S) (δ := r / 4) hr4 hβ
    (g := g) (0 : Vec d) hlocal
  refine ⟨G, ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · filter_upwards [hG1] with x hx hxS using hx hxS
  · have := hG2 x hx
    rw [sub_zero] at this
    calc euclideanNorm (G x) ≤ C₀ * A := this
      _ ≤ 16 * C₀ * c * r ^ (-(d : ℝ) / 2) * N := by
        rw [hA] at *
        nlinarith [mul_nonneg hC₀.le hA0]
  · have hxy := hG3 x hx y hy
    have hp : 0 < r ^ (-β) := Real.rpow_pos_of_pos hr _
    have hq : 0 ≤ euclideanNorm (x - y) ^ β := Real.rpow_nonneg (euclideanNorm_nonneg _) _
    have h4β : (4 : ℝ) ^ β ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hβ1
    have h8β : (8 : ℝ) ^ β ≤ 8 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hβ1
    have e1 : (r / 4) ^ (-β) = r ^ (-β) * 4 ^ β := by
      rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul]
    have e2 : (2 / (r / 4)) ^ β = 8 ^ β * r ^ (-β) := by
      have : 2 / (r / 4) = 8 / r := by field_simp; norm_num
      rw [this, Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
    have hX : 0 ≤ C₀ * A * r ^ (-β) := by positivity
    have hmax : max (C₀ * (r / 4) ^ (-β) * A) (2 * (C₀ * A) * (2 / (r / 4)) ^ β) ≤
        16 * (C₀ * A * r ^ (-β)) := by
      refine max_le ?_ ?_
      · rw [e1]
        nlinarith [mul_le_mul_of_nonneg_left h4β hX]
      · rw [e2]
        nlinarith [mul_le_mul_of_nonneg_left h8β hX]
    have hT := mul_le_mul_of_nonneg_right hmax hq
    refine hxy.trans (hT.trans (le_of_eq ?_))
    rw [Real.div_rpow (euclideanNorm_nonneg _) hr.le, Real.rpow_neg hr.le, hA]
    field_simp
