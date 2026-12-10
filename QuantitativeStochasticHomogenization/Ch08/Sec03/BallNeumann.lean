import QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
import Homogenization.Sobolev.Foundations.PoincareMeanZero
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2
import PDEFoundation.Measure.BallVolume

/-!
# The Neumann problem on a ball

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Section 8.3, proof of (8.26) (AKM 19563-19583): "let `ψ` be the solution of the
Neumann problem `−Δψ = |B_R|⁻¹ − ϕ` in `B_R`, `n · ∇ψ = 0` on `∂B_R`, which is solvable since
`∫_{B_R} (|B_R|⁻¹ − ϕ) = 0`. The solution `ψ` satisfies the estimate
`‖∇ψ‖²_{L²(B_R)} ≤ C R^{2−d}`."

The print asserts the solvability and the estimate; both are filled here.

* `exists_ball_neumann_solution`: for `g ∈ L²(B_R)` with `∫_{B_R} g = 0` there is `ψ ∈ H¹(B_R)`
  with `∫_{B_R} ∇ψ · ∇v = ∫_{B_R} g v` for every `v ∈ H¹(B_R)`, the weak form of
  `−Δψ = g`, `n · ∇ψ = 0`. It is the Riesz representative of `v ↦ ∫ g v` on the mean-zero
  functions of `H¹(B_R)` with the inner product `∫ ∇u · ∇v`, which is coercive by the Poincaré
  inequality on the ball (`Homogenization.H1MeanZeroFunction.scalarRhsProblemSolution`).
* `integral_euclideanSq_le_of_ball_neumann`: every such solution has
  `‖∇ψ‖²_{L²(B_R)} ≤ (2^d · 2R)² ‖g‖²_{L²(B_R)}`, by testing with `ψ` and the Poincaré
  inequality on the ball.
* `integral_sq_inv_volume_sub_le`: for `|ϕ| ≤ K R^{−d}` on `B_R`,
  `‖|B_R|⁻¹ − ϕ‖²_{L²(B_R)} ≤ (ω_d⁻¹ + 2K + K²ω_d) R^{−d}`, with `ω_d = |B_1|`.
* `exists_ball_neumann_solution_inv_volume_sub`: the Neumann problem with
  `g = |B_R|⁻¹ − ϕ`, `∫_{B_R} ϕ = 1`, and the estimate `‖∇ψ‖²_{L²(B_R)} ≤ C R^{2−d}`.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ}

private theorem ball_eq_pdeEuclideanBall_neumann (y : Vec d) {R : ℝ} (hR : 0 < R) :
    ball y R = PDE.euclideanBall y R := by
  ext x
  simp only [ball, PDE.euclideanBall, PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot,
    euclideanNorm, euclideanSq, dot, Set.mem_ofPred_eq]
  exact Real.sqrt_lt' hR

/-- A Euclidean ball is a bounded open convex domain of the coarse-graining library. -/
theorem isOpenBoundedConvexDomain_ball_neumann (y : Vec d) {R : ℝ} (hR : 0 < R) :
    _root_.Homogenization.IsOpenBoundedConvexDomain (ball y R) := by
  have h := PDE.isOpenBoundedConvexDomain_euclideanBall y hR
  rw [← ball_eq_pdeEuclideanBall_neumann y hR] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem volume_ball_ne_top_neumann (y : Vec d) {R : ℝ} (hR : 0 < R) : volume (ball y R) ≠ ⊤ := by
  rw [ball_eq_pdeEuclideanBall_neumann y hR]
  exact PDE.volume_euclideanBall_ne_top y hR.le

/-- **The Neumann problem on a ball** (filled gap; AKM 19563-19566: "which is solvable since
`∫_{B_R} (|B_R|⁻¹ − ϕ) = 0`"). For `g ∈ L²(B_R)` with `∫_{B_R} g = 0` there is `ψ ∈ H¹(B_R)`
with `∫_{B_R} ∇ψ · ∇v = ∫_{B_R} g v` for every `v ∈ H¹(B_R)`: the weak form of `−Δψ = g` in
`B_R`, `n · ∇ψ = 0` on `∂B_R`. It is the Riesz representative of `v ↦ ∫ g v` on the mean-zero
functions of `H¹(B_R)`, coercive by the Poincaré inequality on the ball. -/
theorem exists_ball_neumann_solution {y : Vec d} {R : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (ball y R))) (hg0 : ∫ x in ball y R, g x = 0) :
    ∃ ψ : Vec d → ℝ, ∃ G : Vec d → Vec d, H1 (ball y R) ψ G ∧
      ∀ v w, H1 (ball y R) v w →
        Integrable (fun x => dot (G x) (w x)) (volume.restrict (ball y R)) ∧
        Integrable (fun x => g x * v x) (volume.restrict (ball y R)) ∧
        ∫ x in ball y R, dot (G x) (w x) = ∫ x in ball y R, g x * v x := by
  set U := ball y R with hUdef
  have hUc := isOpenBoundedConvexDomain_ball_neumann y hR
  have hfin : volume U ≠ ⊤ := volume_ball_ne_top_neumann y hR
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_restrict.mpr hfin
  let hC := _root_.Homogenization.h1CoerciveEstimate_of_isOpenBoundedConvexDomain hUc
  let s := _root_.Homogenization.H1MeanZeroFunction.scalarRhsProblemSolution (U := U) hg hC
  have hs : H1 U s.toH1Function.toFun s.toH1Function.grad := H1.ofH1Function hfin _
  refine ⟨s.toH1Function.toFun, s.toH1Function.grad, hs, fun v w hv => ?_⟩
  have hint1 := integrable_dot_of_memLp_two hs.2.1 hv.2.1
  have hint2 : Integrable (fun x => g x * v x) (volume.restrict U) :=
    MemLp.integrable_mul (p := 2) (q := 2) hg hv.1
  refine ⟨hint1, hint2, ?_⟩
  let u := H1.toH1Function' hv
  have h :=
    _root_.Homogenization.H1MeanZeroFunction.scalarRhsProblemSolution_firstVariation_eq_integral
      (U := U) hg hC u.toMeanZero
  simp only [_root_.Homogenization.H1Function.toMeanZero_grad] at h
  have hgrad : ∀ x, u.grad x = w x := fun x => rfl
  have hval : ∀ x, u.toMeanZero.toH1Function x =
      v x - _root_.Homogenization.integralAverage U v := fun x =>
    _root_.Homogenization.H1Function.toMeanZero_apply u x
  simp only [hgrad, hval] at h
  refine (Eq.trans (by rfl) h).trans ?_
  have hgi : Integrable g (volume.restrict U) := hg.integrable one_le_two
  simp only [mul_sub]
  rw [integral_sub hint2 (hgi.mul_const _), integral_mul_const, hg0, zero_mul, sub_zero]

/-- **The energy estimate of the Neumann solution** (filled gap; AKM 19566-19567: "The solution
`ψ` satisfies the estimate `‖∇ψ‖²_{L²(B_R)} ≤ C R^{2−d}`"), first for a general right side `g`:
testing the weak form with `ψ` itself, `∫ |∇ψ|² = ∫ g (ψ − c)` with `c` the mean of `ψ`, and the
Poincaré inequality on the ball give `‖∇ψ‖²_{L²(B_R)} ≤ (2^d · 2R)² ‖g‖²_{L²(B_R)}`. -/
theorem integral_euclideanSq_le_of_ball_neumann {y : Vec d} {R : ℝ} (hR : 0 < R)
    {g ψ : Vec d → ℝ} {G : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict (ball y R))) (hg0 : ∫ x in ball y R, g x = 0)
    (hψ : H1 (ball y R) ψ G)
    (hweak : ∀ v w, H1 (ball y R) v w →
      ∫ x in ball y R, dot (G x) (w x) = ∫ x in ball y R, g x * v x) :
    Integrable (fun x => euclideanSq (G x)) (volume.restrict (ball y R)) ∧
      Integrable (fun x => g x ^ 2) (volume.restrict (ball y R)) ∧
      ∫ x in ball y R, euclideanSq (G x) ≤
        (2 ^ d * (2 * R)) ^ 2 * ∫ x in ball y R, g x ^ 2 := by
  set U := ball y R with hUdef
  have hfin : volume U ≠ ⊤ := volume_ball_ne_top_neumann y hR
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin
  have hGG : Integrable (fun x => euclideanSq (G x)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hψ.2.1 hψ.2.1
  have hg2 : Integrable (fun x => g x ^ 2) (volume.restrict U) := hg.integrable_sq
  refine ⟨hGG, hg2, ?_⟩
  set c := PDE.integralAverage U ψ with hc
  set K : ℝ := 2 ^ d * (2 * R) with hKdef
  have hK : 0 < K := by positivity
  have hP : ∫ x in U, (ψ x - c) ^ 2 ≤ K ^ 2 * ∫ x in U, euclideanSq (G x) := by
    have hV := PDE.isOpenBoundedConvexDomain_euclideanBall y hR
    have hD := PDE.hasEuclideanDiameterLE_euclideanBall y hR
    have hne : (PDE.euclideanBall y R).Nonempty := ⟨y, PDE.center_mem_euclideanBall y hR⟩
    rw [← ball_eq_pdeEuclideanBall_neumann y hR] at hV hD hne
    exact PDE.centeredPoincare_sq_on_boundedConvexDomain hV hD (by positivity) hne
      hψ.toPDEH1Function
  have hgi : Integrable g (volume.restrict U) := hg.integrable one_le_two
  have hψc : MemLp (fun x => ψ x - c) 2 (volume.restrict U) := hψ.1.sub (memLp_const c)
  have hgψc : Integrable (fun x => g x * (ψ x - c)) (volume.restrict U) :=
    MemLp.integrable_mul (p := 2) (q := 2) hg hψc
  have hE : ∫ x in U, euclideanSq (G x) = ∫ x in U, g x * (ψ x - c) := by
    have hint : Integrable (fun x => g x * ψ x) (volume.restrict U) :=
      MemLp.integrable_mul (p := 2) (q := 2) hg hψ.1
    simp only [mul_sub]
    rw [integral_sub hint (hgi.mul_const _), integral_mul_const, hg0, zero_mul, sub_zero,
      ← hweak ψ G hψ]
    rfl
  have hpt : ∀ x, g x * (ψ x - c) ≤ K ^ 2 / 2 * g x ^ 2 + 1 / (2 * K ^ 2) * (ψ x - c) ^ 2 := by
    intro x
    have h := sq_nonneg (K * g x - (ψ x - c) / K)
    have hid : (K * g x - (ψ x - c) / K) ^ 2 =
        K ^ 2 * g x ^ 2 - 2 * (g x * (ψ x - c)) + (ψ x - c) ^ 2 / K ^ 2 := by
      field_simp
      ring
    have hid2 : 1 / (2 * K ^ 2) * (ψ x - c) ^ 2 = (ψ x - c) ^ 2 / K ^ 2 / 2 := by
      field_simp
    rw [hid] at h
    rw [hid2]
    linarith
  have hrhs : Integrable (fun x => K ^ 2 / 2 * g x ^ 2 + 1 / (2 * K ^ 2) * (ψ x - c) ^ 2)
      (volume.restrict U) := (hg2.const_mul _).add (hψc.integrable_sq.const_mul _)
  have h1 : ∫ x in U, g x * (ψ x - c) ≤
      K ^ 2 / 2 * (∫ x in U, g x ^ 2) + 1 / (2 * K ^ 2) * ∫ x in U, (ψ x - c) ^ 2 := by
    have h := integral_mono hgψc hrhs hpt
    rw [integral_add (hg2.const_mul _) (hψc.integrable_sq.const_mul _), integral_const_mul,
      integral_const_mul] at h
    exact h
  have h2 : 1 / (2 * K ^ 2) * ∫ x in U, (ψ x - c) ^ 2 ≤
      1 / (2 * K ^ 2) * (K ^ 2 * ∫ x in U, euclideanSq (G x)) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have h3 : 1 / (2 * K ^ 2) * (K ^ 2 * ∫ x in U, euclideanSq (G x)) =
      (∫ x in U, euclideanSq (G x)) / 2 := by
    field_simp
  rw [← hE] at h1
  linarith

/-- The right side `|B_R|⁻¹ − ϕ` of the Neumann problem of (8.26) (AKM 19563): for
`|ϕ| ≤ K R^{−d}` on `B_R` it lies in `L²(B_R)` and
`‖|B_R|⁻¹ − ϕ‖²_{L²(B_R)} ≤ (ω_d⁻¹ + 2K + K²ω_d) R^{−d}`, with `ω_d = |B_1|`. -/
theorem integral_sq_inv_volume_sub_le {y : Vec d} {R : ℝ} (hR : 0 < R) {ϕ : Vec d → ℝ}
    (hϕm : AEStronglyMeasurable ϕ (volume.restrict (ball y R))) {K : ℝ}
    (hϕ : ∀ x ∈ ball y R, |ϕ x| ≤ K / R ^ d) :
    MemLp ϕ 2 (volume.restrict (ball y R)) ∧
      MemLp (fun x => (volume.real (ball y R))⁻¹ - ϕ x) 2 (volume.restrict (ball y R)) ∧
      Integrable (fun x => ((volume.real (ball y R))⁻¹ - ϕ x) ^ 2)
        (volume.restrict (ball y R)) ∧
      ∫ x in ball y R, ((volume.real (ball y R))⁻¹ - ϕ x) ^ 2 ≤
        ((volume.real (ball (0 : Vec d) 1))⁻¹ + 2 * K +
          K ^ 2 * volume.real (ball (0 : Vec d) 1)) / R ^ d := by
  set U := ball y R with hUdef
  have hfin : volume U ≠ ⊤ := volume_ball_ne_top_neumann y hR
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin
  have hUm : MeasurableSet U :=
    (isOpenBoundedConvexDomain_ball_neumann y hR).isOpen.measurableSet
  have hRd : 0 < R ^ d := pow_pos hR d
  set ω := volume.real (ball (0 : Vec d) 1) with hω
  have hωpos : 0 < ω := by
    rw [hω, measureReal_def, ball_eq_pdeEuclideanBall_neumann (0 : Vec d) one_pos]
    exact PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hV : volume.real U = R ^ d * ω := by
    rw [measureReal_def, hω, measureReal_def, hUdef, ball_eq_pdeEuclideanBall_neumann y hR,
      ball_eq_pdeEuclideanBall_neumann (0 : Vec d) one_pos]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos y hR
  have hae : ∀ᵐ x ∂(volume.restrict U), ‖ϕ x‖ ≤ K / R ^ d := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [Real.norm_eq_abs]
    exact hϕ x hx
  have hϕ2 : MemLp ϕ 2 (volume.restrict U) := MemLp.of_bound hϕm (K / R ^ d) hae
  have hg2 : MemLp (fun x => (volume.real U)⁻¹ - ϕ x) 2 (volume.restrict U) :=
    (memLp_const _).sub hϕ2
  refine ⟨hϕ2, hg2, hg2.integrable_sq, ?_⟩
  set M := (volume.real U)⁻¹ + K / R ^ d with hM
  have hpt : ∀ᵐ x ∂(volume.restrict U), ((volume.real U)⁻¹ - ϕ x) ^ 2 ≤ M ^ 2 := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    have h := hϕ x hx
    have hinv : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |(volume.real U)⁻¹ - ϕ x| ≤ |(volume.real U)⁻¹| + |ϕ x| := abs_sub _ _
      _ ≤ M := by rw [abs_of_nonneg hinv]; linarith
  calc ∫ x in U, ((volume.real U)⁻¹ - ϕ x) ^ 2 ≤ ∫ _ in U, M ^ 2 :=
        integral_mono_ae hg2.integrable_sq (integrable_const _) hpt
    _ = volume.real U * M ^ 2 := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ = (ω⁻¹ + 2 * K + K ^ 2 * ω) / R ^ d := by
        rw [hM, hV]
        field_simp
        ring

/-- **The Neumann problem of (8.26)** (AKM 19563-19567). For `K ≥ 0` there is `C(d, K)` such
that, for every ball `B_R = B_R(y)` and every `ϕ` with `|ϕ| ≤ K R^{−d}` on `B_R` and
`∫_{B_R} ϕ = 1`, the Neumann problem `−Δψ = |B_R|⁻¹ − ϕ` in `B_R`, `n · ∇ψ = 0` on `∂B_R` has a
weak solution `ψ ∈ H¹(B_R)` (solvable since `∫_{B_R} (|B_R|⁻¹ − ϕ) = 0`), and
`‖∇ψ‖²_{L²(B_R)} ≤ C R^{2−d}`. -/
theorem exists_ball_neumann_solution_inv_volume_sub {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (R : ℝ), 0 < R → ∀ ϕ : Vec d → ℝ,
      AEStronglyMeasurable ϕ (volume.restrict (ball y R)) →
      (∀ x ∈ ball y R, |ϕ x| ≤ K / R ^ d) → ∫ x in ball y R, ϕ x = 1 →
      ∃ ψ : Vec d → ℝ, ∃ G : Vec d → Vec d, H1 (ball y R) ψ G ∧
        (∀ v w, H1 (ball y R) v w →
          Integrable (fun x => dot (G x) (w x)) (volume.restrict (ball y R)) ∧
          Integrable (fun x => ((volume.real (ball y R))⁻¹ - ϕ x) * v x)
            (volume.restrict (ball y R)) ∧
          ∫ x in ball y R, dot (G x) (w x) =
            ∫ x in ball y R, ((volume.real (ball y R))⁻¹ - ϕ x) * v x) ∧
        Integrable (fun x => euclideanSq (G x)) (volume.restrict (ball y R)) ∧
        ∫ x in ball y R, euclideanSq (G x) ≤ C * R ^ 2 / R ^ d := by
  set ω := volume.real (ball (0 : Vec d) 1) with hω
  have hωpos : 0 < ω := by
    rw [hω, measureReal_def, ball_eq_pdeEuclideanBall_neumann (0 : Vec d) one_pos]
    exact PDE.volume_euclideanBall_toReal_pos 0 one_pos
  refine ⟨(2 ^ d * 2) ^ 2 * (ω⁻¹ + 2 * K + K ^ 2 * ω), by positivity, ?_⟩
  intro y R hR ϕ hϕm hϕ hϕ1
  obtain ⟨hϕ2, hg2, -, hgle⟩ := integral_sq_inv_volume_sub_le hR hϕm hϕ
  have hfin : volume (ball y R) ≠ ⊤ := volume_ball_ne_top_neumann y hR
  have : IsFiniteMeasure (volume.restrict (ball y R)) := isFiniteMeasure_restrict.mpr hfin
  have hVpos : 0 < volume.real (ball y R) := by
    rw [measureReal_def, ball_eq_pdeEuclideanBall_neumann y hR]
    exact PDE.volume_euclideanBall_toReal_pos y hR
  have hg0 : ∫ x in ball y R, ((volume.real (ball y R))⁻¹ - ϕ x) = 0 := by
    rw [integral_sub (integrable_const _) (hϕ2.integrable one_le_two), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, hϕ1, mul_inv_cancel₀ hVpos.ne', sub_self]
  obtain ⟨ψ, G, hψ, hweak⟩ := exists_ball_neumann_solution hR hg2 hg0
  obtain ⟨hGG, -, hE⟩ := integral_euclideanSq_le_of_ball_neumann hR hg2 hg0 hψ
    fun v w hv => (hweak v w hv).2.2
  refine ⟨ψ, G, hψ, hweak, hGG, ?_⟩
  have hRd : 0 < R ^ d := pow_pos hR d
  calc ∫ x in ball y R, euclideanSq (G x)
      ≤ (2 ^ d * (2 * R)) ^ 2 * ∫ x in ball y R, ((volume.real (ball y R))⁻¹ - ϕ x) ^ 2 := hE
    _ ≤ (2 ^ d * (2 * R)) ^ 2 * ((ω⁻¹ + 2 * K + K ^ 2 * ω) / R ^ d) :=
        mul_le_mul_of_nonneg_left hgle (by positivity)
    _ = (2 ^ d * 2) ^ 2 * (ω⁻¹ + 2 * K + K ^ 2 * ω) * R ^ 2 / R ^ d := by
        ring

end QSH
