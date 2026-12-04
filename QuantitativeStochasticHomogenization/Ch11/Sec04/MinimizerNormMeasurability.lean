import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec04.NegativeNormCountable
import QuantitativeStochasticHomogenization.Ch11.Sec04.FluxMeasurability

/-!
# Measurability of the negative norms of the minimizer and of its flux

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.11. For every choice of the minimizers `v(·, □ₘ, p)` of
`μ(□ₘ, p)`, made arbitrarily for each Lagrangian `L`, the `Ĥ⁻¹(□ₘ)` norms of
`∇v(·, □ₘ, p) - p` and of `D_pL(∇v(·, □ₘ, p), ·) - c` are measurable functions of `L`. The book
uses this tacitly.

The proof approximates the minimizer by tests chosen measurably from a countable family. For each
`k`, a test `φⱼ` of a countable dense family is chosen, with `j = j(L, k)` the least index such that
`⨍ L(p + ∇φⱼ) < μ(U, p) + 1/(k + 1)`; the index is a measurable function of `L`. The quadratic
response (11.25) shows that `⨍ |∇φⱼ - (g - p)|² ≤ 2/(k + 1)`, where `g = ∇v`. Hence, for every
`ψ ∈ H¹(U)`, the pairings `∫ (g - p)ᵢ ψ` and `∫ (D_pL(g, ·) - c)ᵢ ψ` are limits, by the
Cauchy–Schwarz inequality and the Lipschitz bound (11.7) of the flux, of the pairings
`∫ (∇φ_{j(L,k)})ᵢ ψ` and `∫ (D_pL(p + ∇φ_{j(L,k)}, ·) - c)ᵢ ψ`, which are measurable (the second
one by the measurability of the flux pairings with a fixed test). Since the `Ĥ⁻¹(U)` norm is a
supremum over a countable family of such pairings, it is measurable.

* `measurable_vectorHatNegativeSobolevNorm_sub_of_isMinimizer`: the case of a bounded open set `U`
  of positive measure;
* `measurable_vectorHatNegativeSobolevNorm_flux_sub_of_isMinimizer`: the same for the flux;
* `measurable_vectorHatNegativeSobolevNorm_triadicCube_sub_of_isMinimizer` and
  `measurable_vectorHatNegativeSobolevNorm_triadicCube_flux_sub_of_isMinimizer`: the case
  `U = □ₘ`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The elementary estimate `|a - c|² ≤ 2 |a - b|² + 2 |b - c|²`. -/
private theorem euclideanSq_sub_le_two_add_norm (a b c : Vec d) :
    euclideanSq (a - c) ≤ 2 * euclideanSq (a - b) + 2 * euclideanSq (b - c) := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - 2 * b i + c i)]

/-- The square of a coordinate is at most the squared Euclidean norm. -/
private theorem apply_sq_le_euclideanSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  unfold euclideanSq dot
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
          (Finset.mem_univ i)

/-- The squared Euclidean norm is the square of the Euclidean norm. -/
private theorem euclideanNorm_sq_eq (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

/-- **Cauchy–Schwarz**: `|∫ f g| ≤ (∫ f²)^{1/2} (∫ g²)^{1/2}` for `L²` functions. -/
private theorem abs_integral_mul_le_sqrt_mul_sqrt_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hnorm : ∀ {h : X → ℝ} (hh : MemLp h 2 μ),
      ‖hh.toLp h‖ = Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
    intro h hh
    have h1 : ‖hh.toLp h‖ ^ 2 = ∫ x, h x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x h1
      rw [h1]
      simp [pow_two]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hinner : ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  rw [hinner, ← hnorm hf, ← hnorm hg]
  exact abs_real_inner_le_norm _ _

/-- If `aₖ → f` in the mean square in `L²`, then the pairings with a fixed `ψ ∈ L²` converge. -/
private theorem tendsto_integral_mul_of_tendsto_sq {μ : Measure (Vec d)} {a : ℕ → Vec d → ℝ}
    {f ψ : Vec d → ℝ} (ha : ∀ k, MemLp (a k) 2 μ) (hf : MemLp f 2 μ) (hψ : MemLp ψ 2 μ)
    (h : Tendsto (fun k => ∫ x, (a k x - f x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, a k x * ψ x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) := by
  refine tendsto_sub_nhds_zero_iff.1 ?_
  have hs : Tendsto (fun k => Real.sqrt (∫ x, (a k x - f x) ^ 2 ∂μ) *
      Real.sqrt (∫ x, ψ x ^ 2 ∂μ)) atTop (𝓝 0) := by
    have := (((Real.continuous_sqrt.tendsto 0).comp h).mul_const
      (Real.sqrt (∫ x, ψ x ^ 2 ∂μ)))
    simpa using this
  refine squeeze_zero_norm (fun k => ?_) hs
  have hsub : ∫ x, a k x * ψ x ∂μ - ∫ x, f x * ψ x ∂μ = ∫ x, (a k x - f x) * ψ x ∂μ := by
    have h1 : Integrable (fun x => a k x * ψ x) μ := (ha k).integrable_mul hψ
    have h2 : Integrable (fun x => f x * ψ x) μ := hf.integrable_mul hψ
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [sub_mul]
  rw [Real.norm_eq_abs, hsub]
  exact abs_integral_mul_le_sqrt_mul_sqrt_aux ((ha k).sub hf) hψ

/-- A nonnegative sequence bounded by `C / (k + 1)` tends to `0`. -/
private theorem tendsto_zero_of_le_const_mul_inv {u : ℕ → ℝ} {C : ℝ} (h0 : ∀ k, 0 ≤ u k)
    (h : ∀ k, u k ≤ C * (1 / ((k : ℝ) + 1))) : Tendsto u atTop (𝓝 0) := by
  refine squeeze_zero h0 h ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C
  rwa [mul_zero] at this

/-- **Density of a countable family of tests in the gradients of `H¹₀(U)`**: if the gradients of
the tests `t j` are dense among those of the tests of `U` in `L²(U)`, then they are dense among
the weak gradients of `H¹₀(U)`. -/
private theorem exists_test_gradient_close_norm {U : Set (Vec d)} {t : ℕ → Vec d → ℝ}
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
      euclideanSq_sub_le_two_add_norm _ _ _
  rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  linarith

/-- The energy `L ↦ ⨍_U L(p + ∇φ)` of a test `φ` of a bounded open `U` is measurable. -/
private theorem measurable_setAverage_toFun_test_norm {U : Set (Vec d)} (hUo : IsOpen U)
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
private theorem setAverage_toFun_test_sub_mu_bounds_norm {L : Lagrangian d Λ K} {U : Set (Vec d)}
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

/-- The gradient of a minimizer lies in `L²(U)` when `U` has finite measure. -/
private theorem memLp_gradient_of_isMinimizer {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer U p v g) : MemLp g 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  convert hv.1.2.1.add (memLp_const p) using 1
  ext x
  simp

/-- **Measurable choice of approximating tests.** For minimizers `(v L, g L)` of `μ(U, p)`, chosen
arbitrarily for each `L`, there are tests `t j` of `U` and measurable indices `N k : L ↦ ℕ` such
that `∫_U |∇t_{N k L} - (g L - p)|² ≤ 2 |U| / (k + 1)`. -/
private theorem exists_measurable_test_index {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p : Vec d)
    {v : Lagrangian d Λ K → Vec d → ℝ} {g : Lagrangian d Λ K → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, L.IsMinimizer U p (v L) (g L)) :
    ∃ (t : ℕ → Vec d → ℝ) (N : ℕ → Lagrangian d Λ K → ℕ), (∀ j, IsSpatialTest U (t j)) ∧
      (∀ k, Measurable (N k)) ∧ ∀ (L : Lagrangian d Λ K) (k : ℕ),
        ∫ x in U, euclideanSq (gradient (t (N k L)) x - (g L x - p)) ≤
          2 * volume.real U * (1 / ((k : ℝ) + 1)) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  obtain ⟨t, ht, hdense⟩ := exists_dense_tests U
  have hex : ∀ (L : Lagrangian d Λ K) (k : ℕ), ∃ j, ⨍ x in U, L.toFun (p + gradient (t j) x) x <
      L.mu U p + 1 / ((k : ℝ) + 1) := by
    intro L k
    have hc : (0 : ℝ) < |Λ| / 2 + 1 := by positivity
    obtain ⟨j, hj⟩ := exists_test_gradient_close_norm ht hdense (hv L).1
      (show 0 < volume.real U / (((k : ℝ) + 1) * (|Λ| / 2 + 1)) by positivity)
    refine ⟨j, ?_⟩
    have h2 := (setAverage_toFun_test_sub_mu_bounds_norm hUb hU0 (hv L) (ht j)).2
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
  have hEm := fun j => measurable_setAverage_toFun_test_norm (Λ := Λ) (K := K) hUo hUb p (ht j)
  have hμm : Measurable (fun L : Lagrangian d Λ K => L.mu U p) :=
    (measurable_mu hUo hUb p).mono (lagrangianLocalSigma_le U) le_rfl
  have hPm : ∀ k j, MeasurableSet {L : Lagrangian d Λ K |
      ⨍ x in U, L.toFun (p + gradient (t j) x) x < L.mu U p + 1 / ((k : ℝ) + 1)} :=
    fun k j => measurableSet_lt (hEm j) (hμm.add_const _)
  refine ⟨t, fun k L => Nat.find (hex L k), ht, fun k => ?_, fun L k => ?_⟩
  · refine measurable_to_countable' fun j => ?_
    have hset : (fun L : Lagrangian d Λ K => Nat.find (hex L k)) ⁻¹' {j} =
        {L | ⨍ x in U, L.toFun (p + gradient (t j) x) x <
          L.mu U p + 1 / ((k : ℝ) + 1)} ∩
        ⋂ i ∈ Finset.range j, {L | ¬ (⨍ x in U, L.toFun (p + gradient (t i) x) x <
          L.mu U p + 1 / ((k : ℝ) + 1))} := by
      ext L
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq]
      rw [Nat.find_eq_iff]
    rw [hset]
    exact (hPm k j).inter (Finset.measurableSet_biInter _ fun i _ => (hPm k i).compl)
  · have h1 := (setAverage_toFun_test_sub_mu_bounds_norm hUb hU0 (hv L)
      (ht (Nat.find (hex L k)))).1
    have h2 := Nat.find_spec (hex L k)
    rw [setAverage_eq, smul_eq_mul] at h1
    have h3 : (volume.real U)⁻¹ *
        ∫ x in U, euclideanSq (gradient (t (Nat.find (hex L k))) x - (g L x - p)) ≤
        2 * (1 / ((k : ℝ) + 1)) := by linarith
    calc ∫ x in U, euclideanSq (gradient (t (Nat.find (hex L k))) x - (g L x - p))
        = volume.real U * ((volume.real U)⁻¹ *
          ∫ x in U, euclideanSq (gradient (t (Nat.find (hex L k))) x - (g L x - p))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
      _ ≤ volume.real U * (2 * (1 / ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left h3 hV.le
      _ = 2 * volume.real U * (1 / ((k : ℝ) + 1)) := by ring

/-- **Measurability of the `Ĥ⁻¹(U)` norm of the gradient of the minimizer.** Let `U` be a bounded
open set of positive measure. For every choice of minimizers `v L` of `μ(U, p)` with weak gradients
`g L`, the map `L ↦ ‖g L - p‖_{Ĥ⁻¹(U)}` is measurable. -/
theorem measurable_vectorHatNegativeSobolevNorm_sub_of_isMinimizer {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p : Vec d)
    {v : Lagrangian d Λ K → Vec d → ℝ} {g : Lagrangian d Λ K → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, L.IsMinimizer U p (v L) (g L)) :
    Measurable (fun L : Lagrangian d Λ K =>
      vectorHatNegativeSobolevNorm U (fun x => g L x - p)) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨t, N, ht, hNm, hclose⟩ := exists_measurable_test_index hUo hUb hU0 p hv
  refine measurable_vectorHatNegativeSobolevNorm U (fun L => (hv L).1.2.1) ?_
  rintro ψ ⟨W, hψ, -, -⟩ i
  have hΦm : ∀ k, Measurable fun L : Lagrangian d Λ K =>
      ∫ x in U, gradient (t (N k L)) x i * ψ x := fun k =>
    (measurable_from_nat (f := fun j => ∫ x in U, gradient (t j) x i * ψ x)).comp (hNm k)
  refine measurable_of_tendsto_metrizable hΦm (tendsto_pi_nhds.mpr fun L => ?_)
  refine tendsto_integral_mul_of_tendsto_sq (fun k => ((ht _).memLp_gradient _).eval i)
    ((hv L).1.2.1.eval i) hψ ?_
  refine tendsto_zero_of_le_const_mul_inv (C := 2 * volume.real U)
    (fun k => integral_nonneg fun x => sq_nonneg _) fun k => ?_
  refine le_trans (integral_mono ?_ ?_ fun x => ?_) (hclose L k)
  · exact (((((ht _).memLp_gradient _).eval i).sub ((hv L).1.2.1.eval i))).integrable_sq
  · exact integrable_euclideanSq_of_memLp (((ht _).memLp_gradient _).sub (hv L).1.2.1)
  · exact apply_sq_le_euclideanSq (gradient (t (N k L)) x - (g L x - p)) i

/-- **Measurability of the `Ĥ⁻¹(U)` norm of the flux of the minimizer.** Let `U` be a bounded open
set of positive measure. For every choice of minimizers `v L` of `μ(U, p)` with weak gradients
`g L`, and every vector `c`, the map `L ↦ ‖D_pL(g L, ·) - c‖_{Ĥ⁻¹(U)}` is measurable. -/
theorem measurable_vectorHatNegativeSobolevNorm_flux_sub_of_isMinimizer {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p c : Vec d)
    {v : Lagrangian d Λ K → Vec d → ℝ} {g : Lagrangian d Λ K → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, L.IsMinimizer U p (v L) (g L)) :
    Measurable (fun L : Lagrangian d Λ K =>
      vectorHatNegativeSobolevNorm U (fun x => L.flux (g L x) x - c)) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨t, N, ht, hNm, hclose⟩ := exists_measurable_test_index hUo hUb hU0 p hv
  have hgL : ∀ L : Lagrangian d Λ K, MemLp (g L) 2 (volume.restrict U) := fun L =>
    memLp_gradient_of_isMinimizer hUt (hv L)
  have hGt : ∀ j, MemLp (fun x => p + gradient (t j) x) 2 (volume.restrict U) := fun j =>
    (memLp_const p).add ((ht j).memLp_gradient _)
  have hF : ∀ L : Lagrangian d Λ K,
      MemLp (fun x => L.flux (g L x) x - c) 2 (volume.restrict U) := fun L =>
    (L.memLp_flux_comp hUt (hgL L)).sub (memLp_const c)
  have hFt : ∀ (L : Lagrangian d Λ K) j,
      MemLp (fun x => L.flux (p + gradient (t j) x) x - c) 2 (volume.restrict U) := fun L j =>
    (L.memLp_flux_comp hUt (hGt j)).sub (memLp_const c)
  refine measurable_vectorHatNegativeSobolevNorm U hF ?_
  rintro ψ ⟨W, hψ, -, -⟩ i
  have hcont : Continuous (fun q : Vec d => euclideanNorm q) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hpair : ∀ j, Measurable fun L : Lagrangian d Λ K =>
      ∫ x in U, (L.flux (p + gradient (t j) x) x - c) i * ψ x := by
    intro j
    have hG : Continuous (fun x => p + gradient (t j) x) :=
      continuous_const.add (ht j).continuous_gradient
    obtain ⟨R, hR⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
      (hcont.comp hG).continuousOn
    exact measurable_setIntegral_flux_sub_const_mul' hUo hUb hG.measurable
      ⟨R, fun x hx => (Real.le_norm_self _).trans (hR x (subset_closure hx))⟩ c i hψ
  have hΦm : ∀ k, Measurable fun L : Lagrangian d Λ K =>
      ∫ x in U, (L.flux (p + gradient (t (N k L)) x) x - c) i * ψ x := by
    intro k
    have h : Measurable fun q : ℕ × Lagrangian d Λ K =>
        ∫ x in U, (q.2.flux (p + gradient (t q.1) x) x - c) i * ψ x :=
      measurable_from_prod_countable_right fun j => hpair j
    exact h.comp ((hNm k).prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hΦm (tendsto_pi_nhds.mpr fun L => ?_)
  refine tendsto_integral_mul_of_tendsto_sq (fun k => (hFt L _).eval i) ((hF L).eval i) hψ ?_
  refine tendsto_zero_of_le_const_mul_inv (C := Λ ^ 2 * (2 * volume.real U))
    (fun k => integral_nonneg fun x => sq_nonneg _) fun k => ?_
  have hpt : ∀ x, ((L.flux (p + gradient (t (N k L)) x) x - c) i -
      (L.flux (g L x) x - c) i) ^ 2 ≤
      Λ ^ 2 * euclideanSq (gradient (t (N k L)) x - (g L x - p)) := by
    intro x
    have h1 := L.euclideanNorm_flux_sub_le (p + gradient (t (N k L)) x) (g L x) x
    have h2 : p + gradient (t (N k L)) x - g L x = gradient (t (N k L)) x - (g L x - p) := by
      abel
    rw [h2] at h1
    have h3 : euclideanSq (L.flux (p + gradient (t (N k L)) x) x - L.flux (g L x) x) ≤
        Λ ^ 2 * euclideanSq (gradient (t (N k L)) x - (g L x - p)) := by
      rw [← euclideanNorm_sq_eq, ← euclideanNorm_sq_eq, ← mul_pow]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    refine le_trans (le_of_eq ?_) ((apply_sq_le_euclideanSq _ i).trans h3)
    simp
  calc ∫ x in U, ((L.flux (p + gradient (t (N k L)) x) x - c) i -
        (L.flux (g L x) x - c) i) ^ 2
      ≤ ∫ x in U, Λ ^ 2 * euclideanSq (gradient (t (N k L)) x - (g L x - p)) :=
        integral_mono (((hFt L _).eval i).sub ((hF L).eval i)).integrable_sq
          ((integrable_euclideanSq_of_memLp (((ht _).memLp_gradient _).sub
            (hv L).1.2.1)).const_mul _) hpt
    _ = Λ ^ 2 * ∫ x in U, euclideanSq (gradient (t (N k L)) x - (g L x - p)) :=
        integral_const_mul _ _
    _ ≤ Λ ^ 2 * (2 * volume.real U * (1 / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (hclose L k) (sq_nonneg _)
    _ = Λ ^ 2 * (2 * volume.real U) * (1 / ((k : ℝ) + 1)) := by ring

/-- **Lemma 11.11, measurability for the minimizer.** For every choice of the minimizers
`v(·, □ₘ, p)` of `μ(□ₘ, p)`, the map `L ↦ ‖∇v(·, □ₘ, p) - p‖_{Ĥ⁻¹(□ₘ)}` is measurable. -/
theorem measurable_vectorHatNegativeSobolevNorm_triadicCube_sub_of_isMinimizer [NeZero d]
    (m : ℕ) (p : Vec d) {v : Lagrangian d Λ K → Vec d → ℝ}
    {g : Lagrangian d Λ K → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, L.IsMinimizer (triadicCube d m) p (v L) (g L)) :
    Measurable (fun L : Lagrangian d Λ K =>
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L x - p)) :=
  measurable_vectorHatNegativeSobolevNorm_sub_of_isMinimizer (isOpen_triadicCube m)
    (isBounded_triadicCube m) (volume_triadicCube_ne_zero d m) p hv

/-- **Lemma 11.11, measurability for the flux of the minimizer.** For every choice of the
minimizers `v(·, □ₘ, p)` of `μ(□ₘ, p)` and every vector `c`, the map
`L ↦ ‖D_pL(∇v(·, □ₘ, p), ·) - c‖_{Ĥ⁻¹(□ₘ)}` is measurable. -/
theorem measurable_vectorHatNegativeSobolevNorm_triadicCube_flux_sub_of_isMinimizer [NeZero d]
    (m : ℕ) (p c : Vec d) {v : Lagrangian d Λ K → Vec d → ℝ}
    {g : Lagrangian d Λ K → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, L.IsMinimizer (triadicCube d m) p (v L) (g L)) :
    Measurable (fun L : Lagrangian d Λ K =>
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => L.flux (g L x) x - c)) :=
  measurable_vectorHatNegativeSobolevNorm_flux_sub_of_isMinimizer (isOpen_triadicCube m)
    (isBounded_triadicCube m) (volume_triadicCube_ne_zero d m) p c hv

end QSH
