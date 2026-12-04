import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuStarMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec02.MuStarDerivative

/-!
# The expectations `E[μ*(□ₙ, q)]` and their derivative (11.33)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, for a law `P` of Lagrangians satisfying `LagrangianLawHypotheses`:

* `integrable_muStar_triadicCube`: `L ↦ μ*(□ₙ, q)` is integrable, being measurable and bounded;
* `integral_muStar_partitionCube`: by stationarity, every subcube `z + □ₙ ⊆ □_{n+r}` has the
  same expected `μ*(·, q)` as `□ₙ`;
* `tauStar_nonneg`: `τₙ*(q) ≥ 0`, (11.42), from the subadditivity (11.21) and stationarity;
* `integrable_gradient_muStar_triadicCube`: the mean gradient
  `⨍_{□ₙ} ∇u(·, □ₙ, q) = D_q μ*(□ₙ, q)` is measurable and bounded in `L`;
* `integral_muStar_quadratic_bounds`: the expansion (11.29) of `q ↦ E[μ*(□ₙ, q)]`;
* `gradient_integral_muStar`: (11.33), `q ↦ E[μ*(□ₙ, q)]` is differentiable with
  `D E[μ*(□ₙ, q)] = E[⨍_{□ₙ} ∇u(·, □ₙ, q)]`.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private theorem convex_triadicCube_aux (m : ℕ) : Convex ℝ (triadicCube d m) :=
  convex_pi fun _ _ => convex_Ioo _ _

private theorem triadicCube_nonempty_aux (m : ℕ) : (triadicCube d m).Nonempty :=
  ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩

private theorem measurable_muStar_triadicCube (n : ℕ) (q : Vec d) :
    Measurable (fun L : Lagrangian d Λ K => L.muStar (triadicCube d n) q) :=
  (measurable_muStar (Λ := Λ) (K := K) (isOpen_triadicCube n) (isBounded_triadicCube n)
    (convex_triadicCube_aux n) q).mono (lagrangianLocalSigma_le _) le_rfl

/-- `L ↦ μ*(□ₙ, q)` is integrable for a law of Lagrangians. -/
theorem integrable_muStar_triadicCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.muStar (triadicCube d n) q) P := by
  have := hP.1
  refine Integrable.of_bound (measurable_muStar_triadicCube n q).aestronglyMeasurable
    ((|K| + euclideanNorm q) ^ 2 / 2) (Eventually.of_forall fun L => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (L.muStar_nonneg (isBounded_triadicCube n) q)]
  exact L.muStar_le_sq_div_two (isBounded_triadicCube n).measure_lt_top.ne q

/-- The translate identity: the subcube average is the unit-cube one at a translated
Lagrangian. -/
private theorem muStar_partitionCube_eq (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r)) (q : Vec d)
    (L : Lagrangian d Λ K) :
    L.muStar (partitionCube n r k) q =
      (L.translate (latticeShift (partitionCenter n r k))).muStar (triadicCube d n) q :=
  (L.muStar_translate _ _ q).symm

/-- Stationarity: the subcubes `z + □ₙ ⊆ □_{n+r}` have the same expected `μ*` as `□ₙ`. -/
theorem integral_muStar_partitionCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) {r : ℕ} (k : Fin d → Fin (3 ^ r)) (q : Vec d) :
    ∫ L, L.muStar (partitionCube n r k) q ∂P = ∫ L, L.muStar (triadicCube d n) q ∂P := by
  simp_rw [muStar_partitionCube_eq]
  rw [← integral_map (Lagrangian.measurable_translate _).aemeasurable
    (measurable_muStar_triadicCube n q).aestronglyMeasurable,
    hP.2.1 (partitionCenter n r k)]

private theorem integrable_muStar_partitionCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (k : Fin d → Fin (3 ^ 1)) (q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => L.muStar (partitionCube n 1 k) q) P := by
  simp_rw [muStar_partitionCube_eq]
  have h := integrable_muStar_triadicCube hP n q
  rw [← hP.2.1 (partitionCenter n 1 k)] at h
  exact (integrable_map_measure h.aestronglyMeasurable
    (Lagrangian.measurable_translate _).aemeasurable).mp h

/-- `τₙ*(q) ≥ 0`, (11.42). -/
theorem tauStar_nonneg {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P)
    (n : ℕ) (q : Vec d) : 0 ≤ tauStar P n q := by
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin d → Fin (3 ^ 1)))
    fun k _ => integrable_muStar_partitionCube hP n k q
  have hle := integral_mono (integrable_muStar_triadicCube hP (n + 1) q)
    (hsum.const_mul ((3 : ℝ) ^ d)⁻¹) fun L => L.muStar_triadicCube_succ_le n q
  rw [integral_const_mul,
    integral_finsetSum _ fun k _ => integrable_muStar_partitionCube hP n k q] at hle
  simp only [integral_muStar_partitionCube hP n _ q, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hle
  have h3 : ((3 : ℝ) ^ d)⁻¹ * ((3 ^ d : ℕ) * ∫ L, L.muStar (triadicCube d n) q ∂P) =
      ∫ L, L.muStar (triadicCube d n) q ∂P := by
    rw [← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_mul]
  unfold tauStar
  linarith

/-! ## The mean gradient -/

/-- The mean gradient is bounded in terms of `μ*` at the neighbouring points `q ± eᵢ`. -/
private theorem abs_gradient_muStar_le (L : Lagrangian d Λ K) (n : ℕ) (q : Vec d) (i : Fin d) :
    |gradient (L.muStar (triadicCube d n)) q i| ≤
      max ((|K| + euclideanNorm (q + unitVector i)) ^ 2 / 2)
        ((|K| + euclideanNorm (q - unitVector i)) ^ 2 / 2) := by
  obtain ⟨u, g, hu⟩ := L.exists_isMaximizer (isOpen_triadicCube n) (isBounded_triadicCube n)
    (convex_triadicCube_aux n) (triadicCube_nonempty_aux n) q
  have hg := hu.gradient_muStar (isOpen_triadicCube n) (isBounded_triadicCube n)
    (convex_triadicCube_aux n) (triadicCube_nonempty_aux n)
  have hb := fun q' => hu.muStar_sub_sub_dot_bounds (isOpen_triadicCube n)
    (isBounded_triadicCube n) (convex_triadicCube_aux n) (triadicCube_nonempty_aux n) q'
  rw [hg]
  set G : Vec d := fun j => ⨍ x in triadicCube d n, g x j ∂volume with hG
  have hnn : ∀ q' : Vec d, 0 ≤ 1 / (2 * Λ ^ 2) * euclideanSq (q' - q) := fun q' => by
    have := euclideanSq_nonneg (q' - q)
    positivity
  have h1 := (hnn (q + unitVector i)).trans (hb (q + unitVector i)).1
  have h2 := (hnn (q - unitVector i)).trans (hb (q - unitVector i)).1
  have e1 : q + unitVector i - q = unitVector i := add_sub_cancel_left _ _
  have e2 : q - unitVector i - q = -unitVector i := by abel
  have d2 : dot (-unitVector i) G = -G i := by
    rw [← dot_unitVector_left_eq_apply i G]
    simp [dot]
  rw [e1, dot_unitVector_left_eq_apply] at h1
  rw [e2, d2] at h2
  have m1 := L.muStar_nonneg (isBounded_triadicCube n) q
  have m2 := L.muStar_nonneg (isBounded_triadicCube n) (q + unitVector i)
  have m3 := L.muStar_nonneg (isBounded_triadicCube n) (q - unitVector i)
  have u1 := L.muStar_le_sq_div_two (isBounded_triadicCube n).measure_lt_top.ne
    (q + unitVector i)
  have u2 := L.muStar_le_sq_div_two (isBounded_triadicCube n).measure_lt_top.ne
    (q - unitVector i)
  have := le_max_left ((|K| + euclideanNorm (q + unitVector i)) ^ 2 / 2)
    ((|K| + euclideanNorm (q - unitVector i)) ^ 2 / 2)
  have := le_max_right ((|K| + euclideanNorm (q + unitVector i)) ^ 2 / 2)
    ((|K| + euclideanNorm (q - unitVector i)) ^ 2 / 2)
  rw [abs_le]
  constructor <;> linarith

private theorem measurable_gradient_muStar_triadicCube (n : ℕ) (q : Vec d) (i : Fin d) :
    Measurable (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q i) := by
  have hdiff := fun L : Lagrangian d Λ K => L.differentiable_muStar (isOpen_triadicCube n)
    (isBounded_triadicCube n) (convex_triadicCube_aux n) (triadicCube_nonempty_aux n)
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (L : Lagrangian d Λ K) => (1 / ((k : ℝ) + 1))⁻¹ *
      (L.muStar (triadicCube d n) (q + (1 / ((k : ℝ) + 1)) • unitVector i) -
        L.muStar (triadicCube d n) q)) (fun k => ?_) (tendsto_pi_nhds.2 fun L => ?_)
  · exact ((measurable_muStar_triadicCube n _).sub (measurable_muStar_triadicCube n q)).const_mul _
  · have hd : HasDerivAt (fun t : ℝ => L.muStar (triadicCube d n) (q + t • unitVector i))
        (gradient (L.muStar (triadicCube d n)) q i) 0 := by
      have h1 : HasFDerivAt (L.muStar (triadicCube d n)) (fderiv ℝ (L.muStar (triadicCube d n)) q)
          (q + (0 : ℝ) • unitVector i) := by
        rw [zero_smul, add_zero]
        exact (hdiff L q).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => q + t • unitVector i) (unitVector i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add q
      exact h1.comp_hasDerivAt (0 : ℝ) h2
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
    have hg : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => by simp; positivity⟩
    refine (hs.comp hg).congr fun k => ?_
    simp [zero_add, smul_eq_mul]

/-- The mean gradient `⨍_{□ₙ} ∇u(·, □ₙ, q) = D_q μ*(□ₙ, q)` is integrable in `L`. -/
theorem integrable_gradient_muStar_triadicCube {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) (i : Fin d) :
    Integrable (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d n)) q i) P := by
  have := hP.1
  refine Integrable.of_bound (measurable_gradient_muStar_triadicCube n q i).aestronglyMeasurable
    (max ((|K| + euclideanNorm (q + unitVector i)) ^ 2 / 2)
      ((|K| + euclideanNorm (q - unitVector i)) ^ 2 / 2)) (Eventually.of_forall fun L => ?_)
  rw [Real.norm_eq_abs]
  exact abs_gradient_muStar_le L n q i

/-- The expectation of the dot product with the mean gradient is the dot product with the
expected mean gradient. -/
private theorem integral_dot_gradient_muStar {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q v : Vec d) :
    ∫ L, dot v (gradient (L.muStar (triadicCube d n)) q) ∂P =
      dot v (fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) := by
  unfold dot
  rw [integral_finsetSum _ fun i _ =>
    (integrable_gradient_muStar_triadicCube hP n q i).const_mul (v i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private theorem integrable_dot_gradient_muStar {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q v : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => dot v (gradient (L.muStar (triadicCube d n)) q)) P :=
  integrable_finsetSum _ fun i _ => (integrable_gradient_muStar_triadicCube hP n q i).const_mul _

/-- (11.29) in expectation: second-order expansion of `q ↦ E μ*(□ₙ, q)`. -/
theorem integral_muStar_quadratic_bounds {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q q' : Vec d) :
    1 / (2 * Λ ^ 2) * euclideanSq (q' - q) ≤
        ∫ L, L.muStar (triadicCube d n) q' ∂P - ∫ L, L.muStar (triadicCube d n) q ∂P -
          dot (q' - q) (fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) ∧
      ∫ L, L.muStar (triadicCube d n) q' ∂P - ∫ L, L.muStar (triadicCube d n) q ∂P -
          dot (q' - q) (fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) ≤
        (1 / 2 : ℝ) * euclideanSq (q' - q) := by
  have := hP.1
  have hint : Integrable (fun L : Lagrangian d Λ K => L.muStar (triadicCube d n) q' -
      L.muStar (triadicCube d n) q - dot (q' - q) (gradient (L.muStar (triadicCube d n)) q)) P :=
    ((integrable_muStar_triadicCube hP n q').sub (integrable_muStar_triadicCube hP n q)).sub
      (integrable_dot_gradient_muStar hP n q (q' - q))
  have hdiff : Integrable (fun L : Lagrangian d Λ K => L.muStar (triadicCube d n) q' -
      L.muStar (triadicCube d n) q) P :=
    (integrable_muStar_triadicCube hP n q').sub (integrable_muStar_triadicCube hP n q)
  have hmid : ∫ L, (L.muStar (triadicCube d n) q' - L.muStar (triadicCube d n) q -
      dot (q' - q) (gradient (L.muStar (triadicCube d n)) q)) ∂P =
      ∫ L, L.muStar (triadicCube d n) q' ∂P - ∫ L, L.muStar (triadicCube d n) q ∂P -
        dot (q' - q) (fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) := by
    rw [integral_sub hdiff (integrable_dot_gradient_muStar hP n q (q' - q)),
      integral_sub (integrable_muStar_triadicCube hP n q')
        (integrable_muStar_triadicCube hP n q), integral_dot_gradient_muStar hP n q]
  have hpt : ∀ L : Lagrangian d Λ K,
      1 / (2 * Λ ^ 2) * euclideanSq (q' - q) ≤ L.muStar (triadicCube d n) q' -
        L.muStar (triadicCube d n) q - dot (q' - q) (gradient (L.muStar (triadicCube d n)) q) ∧
      L.muStar (triadicCube d n) q' - L.muStar (triadicCube d n) q -
        dot (q' - q) (gradient (L.muStar (triadicCube d n)) q) ≤
        (1 / 2 : ℝ) * euclideanSq (q' - q) := fun L => by
    obtain ⟨u, g, hu⟩ := L.exists_isMaximizer (isOpen_triadicCube n) (isBounded_triadicCube n)
      (convex_triadicCube_aux n) (triadicCube_nonempty_aux n) q
    rw [hu.gradient_muStar (isOpen_triadicCube n) (isBounded_triadicCube n)
      (convex_triadicCube_aux n) (triadicCube_nonempty_aux n)]
    exact hu.muStar_sub_sub_dot_bounds (isOpen_triadicCube n) (isBounded_triadicCube n)
      (convex_triadicCube_aux n) (triadicCube_nonempty_aux n) q'
  rw [← hmid]
  constructor
  · have := integral_mono (integrable_const _) hint fun L => (hpt L).1
    simpa using this
  · have := integral_mono hint (integrable_const _) fun L => (hpt L).2
    simpa using this

/-- A function with the two-sided quadratic expansion (11.29) at `q` is differentiable there. -/
private theorem hasFDerivAt_of_quadratic_bounds {f : Vec d → ℝ} {q G : Vec d}
    (h : ∀ q' : Vec d, 0 ≤ f q' - f q - dot (q' - q) G ∧
      f q' - f q - dot (q' - q) G ≤ (1 / 2 : ℝ) * euclideanSq (q' - q)) :
    HasFDerivAt f (∑ i, G i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set C : ℝ := d / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hM : 0 < C + 1 := by linarith
  have hball : Metric.ball (0 : Vec d) (c / (C + 1)) ∈ 𝓝 (0 : Vec d) :=
    Metric.ball_mem_nhds _ (div_pos hc hM)
  filter_upwards [hball] with x hx
  rw [mem_ball_zero_iff] at hx
  obtain ⟨b1, b2⟩ := h (q + x)
  rw [add_sub_cancel_left] at b1 b2
  have hl : (∑ i, G i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x = dot x G := by
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hl, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hs : euclideanSq x ≤ d * ‖x‖ ^ 2 := by
    calc euclideanSq x = ∑ i, x i * x i := rfl
      _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
      _ = d * ‖x‖ ^ 2 := by simp
  have hn := norm_nonneg x
  have hq : (1 / 2 : ℝ) * euclideanSq x ≤ C * ‖x‖ ^ 2 := by
    calc (1 / 2 : ℝ) * euclideanSq x ≤ 1 / 2 * (d * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = C * ‖x‖ ^ 2 := by rw [hC]; ring
  have hlt : ‖x‖ * (C + 1) ≤ c := by
    have := mul_lt_mul_of_pos_right hx hM
    rw [div_mul_cancel₀ _ hM.ne'] at this
    exact this.le
  have : C * ‖x‖ ^ 2 ≤ c * ‖x‖ := by
    nlinarith [mul_nonneg hn hn, mul_nonneg hC0 hn, mul_nonneg hn (mul_nonneg hn hn)]
  linarith

/-- (11.33): `D E μ*(□ₙ, q) = E ⨍ ∇u(·, □ₙ, q)`. -/
theorem gradient_integral_muStar {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    Differentiable ℝ (fun q' : Vec d => ∫ L, L.muStar (triadicCube d n) q' ∂P) ∧
      gradient (fun q' : Vec d => ∫ L, L.muStar (triadicCube d n) q' ∂P) q =
        fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P := by
  have hF : ∀ q₀ : Vec d, HasFDerivAt (fun q' : Vec d => ∫ L, L.muStar (triadicCube d n) q' ∂P)
      (∑ i, (∫ L, gradient (L.muStar (triadicCube d n)) q₀ i ∂P) •
        (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) q₀ := fun q₀ =>
    hasFDerivAt_of_quadratic_bounds fun q' =>
      ⟨le_trans (by have := euclideanSq_nonneg (q' - q₀); positivity)
        (integral_muStar_quadratic_bounds hP n q₀ q').1,
        (integral_muStar_quadratic_bounds hP n q₀ q').2⟩
  refine ⟨fun q₀ => (hF q₀).differentiableAt, ?_⟩
  funext i
  show fderiv ℝ (fun q' : Vec d => ∫ L, L.muStar (triadicCube d n) q' ∂P) q (unitVector i) = _
  rw [(hF q).fderiv]
  simp [unitVector, Pi.single_apply]

end QSH
