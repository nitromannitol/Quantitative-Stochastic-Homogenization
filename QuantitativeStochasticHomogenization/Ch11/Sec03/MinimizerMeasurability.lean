import QuantitativeStochasticHomogenization.Ch11.Sec03.MuMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerPoincare

/-!
# Measurability of the mean square of the minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Lemma 11.6, (11.50): the expectation in (11.50) is that of
`⨍_{□ₙ} (v - p·x)²` for the minimizers `v = v(·, □ₙ, p)` of `μ(□ₙ, p)`, chosen arbitrarily for each
Lagrangian; this file proves that it is a measurable function of the Lagrangian for every choice of
the minimizers (`measurable_setAverage_sq_sub_dot_of_isMinimizer`), which the book does not
discuss.

As for the minimizers in Proposition 1.8 (`measurable_setIntegral_sq_minimizer`), the minimizer is
approximated by tests chosen measurably from a countable family: a test `φⱼ` of the family is
chosen with `⨍ L(p + ∇φⱼ)` within `1/(k + 1)` of `μ(□ₙ, p)`, which is measurable in `L`
(`measurable_mu`, `measurable_setIntegral_toFun_comp`). The quadratic response (11.25) shows that
`∇φⱼ` is within `2/(k + 1)` of `g - p` in the mean square, and the Poincaré inequality in `H¹₀`
turns this into the convergence of the mean squares.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ K : ℝ}

/-- The elementary estimate `|a - c|² ≤ 2 |a - b|² + 2 |b - c|²`. -/
private theorem euclideanSq_sub_le_two_add (a b c : Vec d) :
    euclideanSq (a - c) ≤ 2 * euclideanSq (a - b) + 2 * euclideanSq (b - c) := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - 2 * b i + c i)]

/-- **Density of a countable family of tests in the gradients of `H¹₀(U)`**: if the gradients of
the tests `t j` are dense among those of the tests of `U` in `L²(U)`, then they are dense among
the weak gradients of `H¹₀(U)`. -/
private theorem exists_test_gradient_close {U : Set (Vec d)} {t : ℕ → Vec d → ℝ}
    (ht : ∀ j, IsSpatialTest U (t j))
    (hdense : ∀ v, IsSpatialTest U v → ∀ ε > 0,
      ∃ j, ∫ x in U, euclideanSq (gradient (t j) x - gradient v x) < ε)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H01 U u g) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∫ x in U, euclideanSq (gradient (t j) x - g x) < ε := by
  obtain ⟨-, hg, -, v, hv, -, hconv⟩ := hu
  obtain ⟨m, hm⟩ := (hconv.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  obtain ⟨j, hj⟩ := hdense (v m) (hv m) (ε / 4) (by positivity)
  refine ⟨j, ?_⟩
  have hi1 : Integrable (fun x => euclideanSq (gradient (t j) x - gradient (v m) x))
      (volume.restrict U) := integrable_euclideanSq_of_memLp
    (((ht j).memLp_gradient (volume.restrict U)).sub ((hv m).memLp_gradient (volume.restrict U)))
  have hi2 : Integrable (fun x => euclideanSq (gradient (v m) x - g x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (((hv m).memLp_gradient (volume.restrict U)).sub hg)
  have hi3 : Integrable (fun x => euclideanSq (gradient (t j) x - g x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (((ht j).memLp_gradient (volume.restrict U)).sub hg)
  have hmono : ∫ x in U, euclideanSq (gradient (t j) x - g x) ≤
      ∫ x in U, (2 * euclideanSq (gradient (t j) x - gradient (v m) x) +
        2 * euclideanSq (gradient (v m) x - g x)) :=
    integral_mono hi3 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun x =>
      euclideanSq_sub_le_two_add _ _ _
  rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  linarith

/-- The energy `L ↦ ⨍_U L(p + ∇φ)` of a test `φ` of a bounded open `U` is measurable. -/
private theorem measurable_setAverage_toFun_test {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (p : Vec d) {φ : Vec d → ℝ} (hφ : IsSpatialTest U φ) :
    Measurable (fun L : Lagrangian d Λ K => ⨍ x in U, L.toFun (p + gradient φ x) x) := by
  have hcont : Continuous (fun q : Vec d => euclideanNorm q) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hG : Continuous (fun x => p + gradient φ x) := continuous_const.add hφ.continuous_gradient
  obtain ⟨R, hR⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (hcont.comp hG).continuousOn
  have hfun : (fun L : Lagrangian d Λ K => ⨍ x in U, L.toFun (p + gradient φ x) x) =
      fun L => (volume.real U)⁻¹ * ∫ x in U, L.toFun (p + gradient φ x) x := by
    funext L
    rw [setAverage_eq, smul_eq_mul]
  rw [hfun]
  exact (measurable_const.mul (measurable_setIntegral_toFun_comp hUo hUb hG.measurable
    ⟨R, fun x hx => (Real.le_norm_self _).trans (hR x (subset_closure hx))⟩)).mono
    (lagrangianLocalSigma_le U) le_rfl

/-- **The quadratic response (11.25) for a test**: for the minimizer `(v, g)` of `μ(U, p)` and a
test `φ` of `U`, `⨍_U L(p + ∇φ) - μ(U, p)` is between `½ ⨍_U |∇φ - (g - p)|²` and
`(Λ/2) ⨍_U |∇φ - (g - p)|²`. -/
private theorem setAverage_toFun_test_sub_mu_bounds {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) {φ : Vec d → ℝ} (hφ : IsSpatialTest U φ) :
    (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (gradient φ x - (g x - p)) ≤
        (⨍ x in U, L.toFun (p + gradient φ x) x) - L.mu U p ∧
      (⨍ x in U, L.toFun (p + gradient φ x) x) - L.mu U p ≤
        Λ / 2 * ⨍ x in U, euclideanSq (gradient φ x - (g x - p)) := by
  have hw : H01 U (fun x => (dot p x + φ x) - dot p x) (fun x => (p + gradient φ x) - p) :=
    hφ.h01.congr (fun x => by ring) (fun x => by abel)
  have h := hv.quadraticResponse hUb hU0 (w := fun x => dot p x + φ x)
    (h := fun x => p + gradient φ x) hw
  have e : ∀ x, euclideanSq (p + gradient φ x - g x) = euclideanSq (gradient φ x - (g x - p)) :=
    fun x => by rw [show p + gradient φ x - g x = gradient φ x - (g x - p) by abel]
  simpa only [e] using h

/-- **Measurability of the mean square of the minimizer**: for every choice of minimizers
`v(·, □ₙ, p)` of `μ(□ₙ, p)`, the map `L ↦ ⨍_{□ₙ} (v - p·x)²` is measurable. -/
theorem measurable_setAverage_sq_sub_dot_of_isMinimizer [NeZero d] (n : ℕ) (p : Vec d)
    {v : Lagrangian d Λ K → Vec d → ℝ} {g : Lagrangian d Λ K → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, L.IsMinimizer (triadicCube d n) p (v L) (g L)) :
    Measurable (fun L => ⨍ x in triadicCube d n, (v L x - dot p x) ^ 2) := by
  set U := triadicCube d n with hUdef
  have hUo : IsOpen U := isOpen_triadicCube n
  have hUb : Bornology.IsBounded U := isBounded_triadicCube n
  have hU0 : volume U ≠ 0 := volume_triadicCube_ne_zero d n
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hUt
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  obtain ⟨R, hR, hUR⟩ := exists_subset_cube_of_isBounded hUb
  obtain ⟨t, ht, hdense⟩ := exists_dense_tests U
  have hex : ∀ (L : Lagrangian d Λ K) (k : ℕ), ∃ j, ⨍ x in U, L.toFun (p + gradient (t j) x) x <
      L.mu U p + 1 / ((k : ℝ) + 1) := by
    intro L k
    have hc : (0 : ℝ) < |Λ| / 2 + 1 := by positivity
    obtain ⟨j, hj⟩ := exists_test_gradient_close ht hdense (hv L).1
      (show 0 < volume.real U / (((k : ℝ) + 1) * (|Λ| / 2 + 1)) by positivity)
    refine ⟨j, ?_⟩
    have h2 := (setAverage_toFun_test_sub_mu_bounds hUb hU0 (hv L) (ht j)).2
    set A := ⨍ x in U, euclideanSq (gradient (t j) x - (g L x - p)) with hA
    have hA0 : 0 ≤ A := average_nonneg (fun x => euclideanSq_nonneg _)
    have hA1 : A < (volume.real U)⁻¹ *
        (volume.real U / (((k : ℝ) + 1) * (|Λ| / 2 + 1))) := by
      rw [hA, setAverage_eq, smul_eq_mul]
      exact mul_lt_mul_of_pos_left hj (inv_pos.mpr hV)
    have h3 : Λ / 2 * A ≤ (|Λ| / 2 + 1) * A :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self Λ]) hA0
    have h4 : (|Λ| / 2 + 1) * A < 1 / ((k : ℝ) + 1) := by
      calc (|Λ| / 2 + 1) * A < (|Λ| / 2 + 1) * ((volume.real U)⁻¹ *
            (volume.real U / (((k : ℝ) + 1) * (|Λ| / 2 + 1)))) :=
            mul_lt_mul_of_pos_left hA1 hc
        _ = 1 / ((k : ℝ) + 1) := by field_simp
    linarith
  classical
  have hEm := fun j => measurable_setAverage_toFun_test (Λ := Λ) (K := K) hUo hUb p (ht j)
  have hμm : Measurable (fun L : Lagrangian d Λ K => L.mu U p) :=
    (measurable_mu hUo hUb p).mono (lagrangianLocalSigma_le U) le_rfl
  have hPm : ∀ k j, MeasurableSet {L : Lagrangian d Λ K |
      ⨍ x in U, L.toFun (p + gradient (t j) x) x < L.mu U p + 1 / ((k : ℝ) + 1)} :=
    fun k j => measurableSet_lt (hEm j) (hμm.add_const _)
  set N : ℕ → Lagrangian d Λ K → ℕ := fun k L => Nat.find (hex L k) with hN
  have hNm : ∀ k, Measurable (N k) := by
    intro k
    refine measurable_to_countable' fun j => ?_
    have hset : N k ⁻¹' {j} = {L | ⨍ x in U, L.toFun (p + gradient (t j) x) x <
        L.mu U p + 1 / ((k : ℝ) + 1)} ∩
        ⋂ i ∈ Finset.range j, {L | ¬ (⨍ x in U, L.toFun (p + gradient (t i) x) x <
          L.mu U p + 1 / ((k : ℝ) + 1))} := by
      ext L
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq, N]
      rw [Nat.find_eq_iff]
    rw [hset]
    exact (hPm k j).inter (Finset.measurableSet_biInter _ fun i _ => (hPm k i).compl)
  have hΦm : ∀ k, Measurable fun L : Lagrangian d Λ K => ⨍ x in U, t (N k L) x ^ 2 := fun k =>
    (measurable_from_nat (f := fun j => ⨍ x in U, t j x ^ 2)).comp (hNm k)
  refine measurable_of_tendsto_metrizable hΦm (tendsto_pi_nhds.mpr fun L => ?_)
  have hclose : ∀ k, ∫ x in U, euclideanSq (gradient (t (N k L)) x - (g L x - p)) ≤
      2 * volume.real U * (1 / ((k : ℝ) + 1)) := by
    intro k
    have h1 := (setAverage_toFun_test_sub_mu_bounds hUb hU0 (hv L) (ht (N k L))).1
    have h2 := Nat.find_spec (hex L k)
    rw [setAverage_eq, smul_eq_mul] at h1
    have h3 : (volume.real U)⁻¹ * ∫ x in U, euclideanSq (gradient (t (N k L)) x - (g L x - p)) ≤
        2 * (1 / ((k : ℝ) + 1)) := by linarith
    calc ∫ x in U, euclideanSq (gradient (t (N k L)) x - (g L x - p))
        = volume.real U * ((volume.real U)⁻¹ *
          ∫ x in U, euclideanSq (gradient (t (N k L)) x - (g L x - p))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
      _ ≤ volume.real U * (2 * (1 / ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left h3 hV.le
      _ = 2 * volume.real U * (1 / ((k : ℝ) + 1)) := by ring
  have hsq : ∀ k, ∫ x in U, (t (N k L) x - (v L x - dot p x)) ^ 2 ≤
      testPoincareConstant d * R ^ 2 * (2 * volume.real U * (1 / ((k : ℝ) + 1))) := by
    intro k
    have hP := setIntegral_sq_le_of_H01 0 hR hUR ((ht (N k L)).h01.sub (hv L).1)
    exact hP.trans (mul_le_mul_of_nonneg_left (hclose k)
      (mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)))
  have hlim : Tendsto (fun k => ∫ x in U, (t (N k L) x - (v L x - dot p x)) ^ 2) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) hsq ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
      (testPoincareConstant d * R ^ 2 * (2 * volume.real U))
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  have hT := (tendsto_integral_sq_of_tendsto_integral_sq_sub (hv L).1.1
    (fun k => (ht (N k L)).memLp_two _) hlim).const_mul (volume.real U)⁻¹
  simpa only [setAverage_eq, smul_eq_mul] using hT

end QSH
