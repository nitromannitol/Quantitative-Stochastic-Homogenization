import QuantitativeStochasticHomogenization.Ch11.Sec03.SubadditiveConcentration
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuStarMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.Stationarity
import QuantitativeStochasticHomogenization.Ch11.Sec03.LocalMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangian
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare

/-!
# Concentration of `μ(□ₙ, p)` and `μ*(□ₙ, q)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Theorem 11.4, Step 2: the `(1 + δ)` form of Lemma A.7
(`osBound_triadicCube_sub_one_add_mul_integral`) applied to
`ρ(U) = μ(U, p) + K²/2` and to `ρ(U) = μ*(U, q)`. For `δ ∈ (0, 1]` and `m, n ∈ ℕ`,

* `osBound_mu_triadicCube_sub_le`:
  `μ(□_{n+m+1}, p) ≤ (1 + δ) E[μ(□ₙ, p)] + δ K²/2 + O_1(C δ⁻¹ 3^{-md})`;
* `osBound_muStar_triadicCube_sub_le`:
  `μ*(□_{n+m+1}, q) ≤ (1 + δ) E[μ*(□ₙ, q)] + O_1((K + |q|)² δ⁻¹ 3^{-md} / 2)`.

The hypotheses of the lemma hold because `μ` and `μ*` are `F_U`-measurable (Section 11.3),
bounded on cubes, covariant under translations, and subadditive along the triadic subdivision.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-! ## Cubes -/

private theorem isOpen_cube_aux (c : Vec d) (R : ℝ) : IsOpen (cube c R) := by
  have e : cube c R = ⋂ i, {x : Vec d | |x i - c i| < R / 2} := by
    ext x
    simp [cube]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

private theorem isBounded_cube_aux (c : Vec d) (R : ℝ) : Bornology.IsBounded (cube c R) := by
  refine (Metric.isBounded_closedBall (x := c) (r := max (R / 2) 0)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [Real.norm_eq_abs]
  exact (show |x i - c i| < R / 2 from hx i).le.trans (le_max_left _ _)

private theorem convex_cube_aux (c : Vec d) (R : ℝ) : Convex ℝ (cube c R) := by
  have e : cube c R =
      ⋂ i, (LinearMap.proj i : (Vec d) →ₗ[ℝ] ℝ) ⁻¹' Metric.ball (c i) (R / 2) := by
    ext x
    simp [cube, Real.dist_eq]
  rw [e]
  exact convex_iInter fun i => (convex_ball _ _).linear_preimage _

private theorem preimage_sub_cube_aux (c y : Vec d) (R : ℝ) :
    {x | x - y ∈ cube c R} = cube (c + y) R := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply]
  refine forall_congr' fun i => ?_
  rw [show x i - y i - c i = x i - (c i + y i) by ring]

private theorem latticeShift_partitionCenter_eq (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    latticeShift (partitionCenter N k j) = (3 : ℝ) ^ N • triadicOffset k j := by
  funext i
  rw [latticeShift_partitionCenter_apply]
  simp [triadicOffset]

private theorem partitionCube_eq_cube_offset (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    partitionCube N k j = cube ((3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N) := by
  rw [partitionCube_eq_cube, latticeShift_partitionCenter_eq]

private theorem euclideanSq_nonneg_aux (p : Vec d) : 0 ≤ euclideanSq p := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

private theorem monotone_lagrangianLocalSigma :
    Monotone (lagrangianLocalSigma (d := d) (Λ := Λ) (K := K)) := by
  intro U W hUW
  refine iSup_le fun φ => ?_
  exact le_iSup_of_le (⟨φ.1, φ.2.trans hUW⟩ :
    {φ : SmoothCompactTest d // tsupport φ.toFun ⊆ W}) le_rfl

/-! ## Stationarity -/

private theorem identDistrib_comp_translate {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) {g : Lagrangian d Λ K → ℝ} (hg : Measurable g)
    (z : LatticeIndex d) :
    IdentDistrib (fun L => g (L.translate (latticeShift z))) g P P :=
  ⟨(hg.comp (Lagrangian.measurable_translate _)).aemeasurable, hg.aemeasurable, by
    change Measure.map (g ∘ Lagrangian.translate (latticeShift z)) P = Measure.map g P
    rw [← Measure.map_map hg (Lagrangian.measurable_translate _), hP.2.1 z]⟩

/-! ## Subadditivity on cubes -/

private theorem mu_cube_le_sum (L : Lagrangian d Λ K) (c : Vec d) (N k : ℕ) (p : Vec d) :
    L.mu (cube c ((3 : ℝ) ^ (N + k))) p ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
      ∑ j : Fin d → Fin (3 ^ k), L.mu (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) p
    := by
  have e0 : L.mu (cube c ((3 : ℝ) ^ (N + k))) p =
      (L.translate c).mu (triadicCube d (N + k)) p := by
    rw [Lagrangian.mu_translate, triadicCube_eq_cube, preimage_sub_cube_aux, zero_add]
  have ej : ∀ j : Fin d → Fin (3 ^ k),
      L.mu (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) p =
        (L.translate c).mu (partitionCube N k j) p := fun j => by
    rw [Lagrangian.mu_translate, partitionCube_eq_cube_offset, preimage_sub_cube_aux, add_comm]
  have hne : (triadicCube d (N + k)).Nonempty :=
    ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩
  have h := (L.translate c).mu_le_sum_of_partition (isOpen_triadicCube (N + k))
    (by rw [triadicCube_eq_cube]; exact isBounded_cube_aux _ _) hne (partitionCube N k)
    (isOpen_partitionCube N k) (pairwise_disjoint_partitionCube N k) (partitionCube_subset N k)
    (volume_triadicCube_diff_partitionCube N k) p
  rw [e0, Finset.mul_sum]
  simp_rw [ej]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [volumeReal_partitionCube_div, one_div, ← pow_mul]

private theorem muStar_cube_le_sum (L : Lagrangian d Λ K) (c : Vec d) (N k : ℕ) (q : Vec d) :
    L.muStar (cube c ((3 : ℝ) ^ (N + k))) q ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
      ∑ j : Fin d → Fin (3 ^ k),
        L.muStar (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) q := by
  have e0 : L.muStar (cube c ((3 : ℝ) ^ (N + k))) q =
      (L.translate c).muStar (triadicCube d (N + k)) q := by
    rw [Lagrangian.muStar_translate, triadicCube_eq_cube, preimage_sub_cube_aux, zero_add]
  have ej : ∀ j : Fin d → Fin (3 ^ k),
      L.muStar (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) q =
        (L.translate c).muStar (partitionCube N k j) q := fun j => by
    rw [Lagrangian.muStar_translate, partitionCube_eq_cube_offset, preimage_sub_cube_aux,
      add_comm]
  have hne : (triadicCube d (N + k)).Nonempty :=
    ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩
  have h := (L.translate c).muStar_le_sum_of_partition (isOpen_triadicCube (N + k))
    (by rw [triadicCube_eq_cube]; exact isBounded_cube_aux _ _) hne (partitionCube N k)
    (isOpen_partitionCube N k) (pairwise_disjoint_partitionCube N k) (partitionCube_subset N k)
    (volume_triadicCube_diff_partitionCube N k) q
  rw [e0, Finset.mul_sum]
  simp_rw [ej]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [volumeReal_partitionCube_div, one_div, ← pow_mul]

/-! ## Bounds on cubes -/

private theorem mu_cube_le (L : Lagrangian d Λ K) [NeZero d] (hK : 1 ≤ K) (c : Vec d) (R : ℝ)
    (p : Vec d) : L.mu (cube c R) p ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
  have hb := isBounded_cube_aux c R
  by_cases hv : volume (cube c R) = 0
  · have h := L.mu_le_of_H01 hb.measure_lt_top.ne (H01_zero (cube c R)) p
    rw [Measure.restrict_eq_zero.2 hv, average_zero_measure] at h
    have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
    refine h.trans ?_
    have : 0 ≤ Λ / 2 * euclideanSq p := mul_nonneg (by linarith) (euclideanSq_nonneg_aux p)
    have : 0 ≤ K * euclideanNorm p := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  · exact L.mu_le_growth hb hv p

/-! ## The `(1 + δ)` concentration for `μ` and `μ*` -/

/-- **Concentration of `μ(□ₙ, p)`** (Theorem 11.4, Step 2): for `δ ∈ (0, 1]` and `m, n ∈ ℕ`,
`μ(□_{n+m+1}, p) - (1 + δ) E[μ(□ₙ, p)] - δ K²/2` is `O_1` with the constant
`(Λ/2 |p|² + K |p| + K²/2) / (δ 3^{md})`. -/
theorem osBound_mu_triadicCube_sub_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (m n : ℕ) :
    OsBound P (fun L => L.mu (triadicCube d (n + m + 1)) p -
        (1 + δ) * ∫ L, L.mu (triadicCube d n) p ∂P - δ * (K ^ 2 / 2)) 1
      ((Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2) / (δ * 3 ^ (m * d))) := by
  have := hP.1
  obtain ⟨L₀⟩ := nonempty_of_isProbabilityMeasure P
  have hΛ := L₀.one_le_of_pos (Nat.pos_of_neZero d)
  have hmeas : ∀ (c : Vec d) (R : ℝ), Measurable[lagrangianLocalSigma (cube c R)]
      (fun L : Lagrangian d Λ K => L.mu (cube c R) p + K ^ 2 / 2) := fun c R =>
    (measurable_mu (Λ := Λ) (K := K) (isOpen_cube_aux c R) (isBounded_cube_aux c R) p).add_const _
  have hmeas' : ∀ (c : Vec d) (R : ℝ), Measurable
      (fun L : Lagrangian d Λ K => L.mu (cube c R) p + K ^ 2 / 2) := fun c R =>
    (hmeas c R).mono (lagrangianLocalSigma_le _) le_rfl
  have hB : 0 < Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2 := by
    have h1 : 0 ≤ Λ / 2 * euclideanSq p := mul_nonneg (by linarith) (euclideanSq_nonneg_aux p)
    have h2 : 0 ≤ K * euclideanNorm p := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h3 : 0 < K ^ 2 / 2 := by positivity
    linarith
  have hbd : ∀ (c : Vec d) (R : ℝ) (L : Lagrangian d Λ K),
      0 ≤ L.mu (cube c R) p + K ^ 2 / 2 ∧ L.mu (cube c R) p + K ^ 2 / 2 ≤
        Λ / 2 * euclideanSq p + K * euclideanNorm p + K ^ 2 / 2 := fun c R L => by
    have h1 := L.neg_sq_div_two_le_mu (isBounded_cube_aux c R).measure_lt_top.ne p
    have h2 := mu_cube_le L hK c R p
    constructor <;> linarith
  have hstat : ∀ (z : LatticeIndex d) (c : Vec d) (R : ℝ),
      IdentDistrib (fun L : Lagrangian d Λ K => L.mu (cube (c + latticeShift z) R) p + K ^ 2 / 2)
        (fun L : Lagrangian d Λ K => L.mu (cube c R) p + K ^ 2 / 2) P P := fun z c R => by
    have e : (fun L : Lagrangian d Λ K => L.mu (cube (c + latticeShift z) R) p + K ^ 2 / 2) =
        fun L => (fun L' : Lagrangian d Λ K => L'.mu (cube c R) p + K ^ 2 / 2)
          (L.translate (latticeShift z)) := by
      funext L
      simp only [Lagrangian.mu_translate, preimage_sub_cube_aux]
    rw [e]
    exact identDistrib_comp_translate hP (hmeas' c R) z
  have hsub : ∀ (c : Vec d) (N k : ℕ) (L : Lagrangian d Λ K),
      L.mu (cube c ((3 : ℝ) ^ (N + k))) p + K ^ 2 / 2 ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
        ∑ j : Fin d → Fin (3 ^ k),
          (L.mu (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) p + K ^ 2 / 2) :=
    fun c N k L => by
    have h := mu_cube_le_sum L c N k p
    have hw : ((3 : ℝ) ^ (k * d))⁻¹ * (3 : ℝ) ^ (k * d) = 1 := inv_mul_cancel₀ (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_add, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul, ← mul_assoc, hw, one_mul]
    linarith
  have h := osBound_triadicCube_sub_one_add_mul_integral (P := P)
    (F := lagrangianLocalSigma) hP.2.2 monotone_lagrangianLocalSigma
    (fun U => lagrangianLocalSigma_le U) (ρ := fun U L => L.mu U p + K ^ 2 / 2) hB hmeas
    (fun c R L => hbd c R L) hstat (fun c N k L => hsub c N k L) hδ hδ1 m n
  have e : (fun L : Lagrangian d Λ K => L.mu (triadicCube d (n + m + 1)) p -
        (1 + δ) * ∫ L, L.mu (triadicCube d n) p ∂P - δ * (K ^ 2 / 2)) =
      fun L => (L.mu (triadicCube d (n + m + 1)) p + K ^ 2 / 2) -
        (1 + δ) * ∫ L', (L'.mu (triadicCube d n) p + K ^ 2 / 2) ∂P := by
    funext L
    rw [integral_add (integrable_mu_triadicCube hP n p) (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [e]
  exact h

/-- **Concentration of `μ*(□ₙ, q)`** (Theorem 11.4, Step 2): for `δ ∈ (0, 1]` and `m, n ∈ ℕ`,
`μ*(□_{n+m+1}, q) - (1 + δ) E[μ*(□ₙ, q)]` is `O_1` with the constant
`(K + |q|)² / (2 δ 3^{md})`. -/
theorem osBound_muStar_triadicCube_sub_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (q : Vec d) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (m n : ℕ) :
    OsBound P (fun L => L.muStar (triadicCube d (n + m + 1)) q -
        (1 + δ) * ∫ L, L.muStar (triadicCube d n) q ∂P) 1
      ((K + euclideanNorm q) ^ 2 / 2 / (δ * 3 ^ (m * d))) := by
  have := hP.1
  have hmeas : ∀ (c : Vec d) (R : ℝ), Measurable[lagrangianLocalSigma (cube c R)]
      (fun L : Lagrangian d Λ K => L.muStar (cube c R) q) := fun c R =>
    measurable_muStar (Λ := Λ) (K := K) (isOpen_cube_aux c R) (isBounded_cube_aux c R)
      (convex_cube_aux c R) q
  have hmeas' : ∀ (c : Vec d) (R : ℝ), Measurable
      (fun L : Lagrangian d Λ K => L.muStar (cube c R) q) := fun c R =>
    (hmeas c R).mono (lagrangianLocalSigma_le _) le_rfl
  have hB : 0 < (K + euclideanNorm q) ^ 2 / 2 := by
    have hn : 0 ≤ euclideanNorm q := Real.sqrt_nonneg _
    have : 0 < K + euclideanNorm q := by linarith
    positivity
  have hbd : ∀ (c : Vec d) (R : ℝ) (L : Lagrangian d Λ K),
      0 ≤ L.muStar (cube c R) q ∧ L.muStar (cube c R) q ≤ (K + euclideanNorm q) ^ 2 / 2 :=
    fun c R L => by
    refine ⟨L.muStar_nonneg (isBounded_cube_aux c R) q, ?_⟩
    have h := L.muStar_le_sq_div_two (isBounded_cube_aux c R).measure_lt_top.ne q
    rwa [abs_of_pos (by linarith : 0 < K)] at h
  have hstat : ∀ (z : LatticeIndex d) (c : Vec d) (R : ℝ),
      IdentDistrib (fun L : Lagrangian d Λ K => L.muStar (cube (c + latticeShift z) R) q)
        (fun L : Lagrangian d Λ K => L.muStar (cube c R) q) P P := fun z c R => by
    have e : (fun L : Lagrangian d Λ K => L.muStar (cube (c + latticeShift z) R) q) =
        fun L => (fun L' : Lagrangian d Λ K => L'.muStar (cube c R) q)
          (L.translate (latticeShift z)) := by
      funext L
      simp only [Lagrangian.muStar_translate, preimage_sub_cube_aux]
    rw [e]
    exact identDistrib_comp_translate hP (hmeas' c R) z
  exact osBound_triadicCube_sub_one_add_mul_integral (P := P)
    (F := lagrangianLocalSigma) hP.2.2 monotone_lagrangianLocalSigma
    (fun U => lagrangianLocalSigma_le U) (ρ := fun U L => L.muStar U q) hB hmeas
    (fun c R L => hbd c R L) hstat (fun c N k L => muStar_cube_le_sum L c N k q) hδ hδ1 m n

end QSH
