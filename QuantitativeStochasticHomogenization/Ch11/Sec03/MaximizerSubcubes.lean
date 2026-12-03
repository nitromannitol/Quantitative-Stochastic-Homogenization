import QuantitativeStochasticHomogenization.Ch11.Sec02.MuStarDerivative
import QuantitativeStochasticHomogenization.Ch11.Sec03.Stationarity

/-!
# The mean gradient of the maximizer on the subcubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.5, Step 1, (11.44): for one scale and one Lagrangian `L`, the mean gradient
`D_q μ*(□ₙ₊₁, q) = ⨍_{□ₙ₊₁} ∇u(·, □ₙ₊₁, q)` is close to the average of the mean gradients
`D_q μ*(Qₖ, q)` on the `3^d` subcubes `Qₖ` of `□ₙ₊₁`
(`Lagrangian.euclideanSq_gradient_muStar_succ_sub_le`):
`|D_q μ*(□ₙ₊₁, q) - 3^{-d} Σₖ D_q μ*(Qₖ, q)|² ≤ 2 (3^{-d} Σₖ μ*(Qₖ, q) - μ*(□ₙ₊₁, q))`.

The restriction of the maximizer on `□ₙ₊₁` to `Qₖ` lies in `H¹(Qₖ)`, so the quadratic response
(11.24) bounds `⨍_{Qₖ} |∇u - ∇uₖ|²` by `2 (μ*(Qₖ, q) - ⨍_{Qₖ} (-L(∇u) + q·∇u))`; the average of
the right side over `k` is the subadditivity defect, and Jensen's inequality gives the claim.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace Lagrangian

/-! ## Elementary facts on the cubes -/

private theorem convex_of_forall_abs_lt {S : Set (Vec d)} (c : Vec d) (r : ℝ)
    (hS : ∀ x, x ∈ S ↔ ∀ i, |x i - c i| < r) : Convex ℝ S := by
  have h : S = Set.pi univ fun i => Ioo (c i - r) (c i + r) := by
    ext x
    simp only [hS, mem_univ_pi, mem_Ioo]
    exact forall_congr' fun i => by
      rw [abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h]
  exact convex_pi fun i _ => convex_Ioo _ _

private theorem convex_triadicCube_aux (m : ℕ) : Convex ℝ (triadicCube d m) :=
  convex_of_forall_abs_lt 0 ((3 : ℝ) ^ m / 2) fun _ => by simp [mem_triadicCube_iff]

private theorem convex_partitionCube_aux (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    Convex ℝ (partitionCube n 1 k) :=
  convex_of_forall_abs_lt (fun i => (3 : ℝ) ^ n * (((k i : ℕ) : ℝ) - ((3 : ℝ) ^ 1 - 1) / 2))
    ((3 : ℝ) ^ n / 2) fun _ => mem_partitionCube_iff

private theorem isBounded_triadicCube_aux (m : ℕ) : Bornology.IsBounded (triadicCube d m) := by
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := (3 : ℝ) ^ m)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have := mem_triadicCube_iff.mp hx i
  rw [Real.norm_eq_abs]
  have h0 : (0 : ℝ) < 3 ^ m := by positivity
  linarith

private theorem partitionCube_nonempty_aux (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    (partitionCube n 1 k).Nonempty :=
  ⟨fun i => (3 : ℝ) ^ n * (((k i : ℕ) : ℝ) - ((3 : ℝ) ^ 1 - 1) / 2),
    mem_partitionCube_iff.mpr fun i => by simp⟩

private theorem volumeReal_partitionCube_succ_div_aux (n : ℕ) (k : Fin d → Fin (3 ^ 1)) :
    volume.real (partitionCube n 1 k) / volume.real (triadicCube d (n + 1)) =
      ((3 : ℝ) ^ d)⁻¹ := by
  rw [volumeReal_partitionCube_div, pow_one, one_div]

/-- Jensen's inequality for the uniform average over `3^d` vectors. -/
private theorem euclideanSq_sum_smul_le (v : (Fin d → Fin (3 ^ 1)) → Vec d) :
    euclideanSq (∑ k, ((3 : ℝ) ^ d)⁻¹ • v k) ≤ ∑ k, ((3 : ℝ) ^ d)⁻¹ * euclideanSq (v k) := by
  have hN : ((Fintype.card (Fin d → Fin (3 ^ 1)) : ℕ) : ℝ) = (3 : ℝ) ^ d := by simp
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have hi : ∀ i, (∑ k, ((3 : ℝ) ^ d)⁻¹ * v k i) ^ 2 ≤ ∑ k, ((3 : ℝ) ^ d)⁻¹ * v k i ^ 2 := by
    intro i
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d → Fin (3 ^ 1))))
      (f := fun k => v k i)
    rw [Finset.card_univ, hN] at h
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow]
    calc (((3 : ℝ) ^ d)⁻¹) ^ 2 * (∑ k, v k i) ^ 2
        ≤ (((3 : ℝ) ^ d)⁻¹) ^ 2 * ((3 : ℝ) ^ d * ∑ k, v k i ^ 2) := by gcongr
      _ = ((3 : ℝ) ^ d)⁻¹ * ∑ k, v k i ^ 2 := by field_simp
  calc euclideanSq (∑ k, ((3 : ℝ) ^ d)⁻¹ • v k)
      = ∑ i, (∑ k, ((3 : ℝ) ^ d)⁻¹ * v k i) ^ 2 := by
        simp [euclideanSq, dot, Finset.sum_apply, pow_two]
    _ ≤ ∑ i, ∑ k, ((3 : ℝ) ^ d)⁻¹ * v k i ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = ∑ k, ((3 : ℝ) ^ d)⁻¹ * euclideanSq (v k) := by
        rw [Finset.sum_comm]
        simp [euclideanSq, dot, Finset.mul_sum, pow_two]

/-- The average over `U` is the weighted sum of the averages over a partition of `U`, up to a null
set, by pairwise disjoint open sets. -/
private theorem setAverage_eq_sum_of_partition_aux {ι : Type*} [Fintype ι] {U : Set (Vec d)}
    {Q : ι → Set (Vec d)} (hQo : ∀ k, IsOpen (Q k)) (hQd : Pairwise (Function.onFun Disjoint Q))
    (hU : volume U ≠ ⊤) (hQU : ∀ k, Q k ⊆ U) (hnull : volume (U \ ⋃ k, Q k) = 0)
    {f : Vec d → ℝ} (hf : IntegrableOn f U) :
    ⨍ x in U, f x = ∑ k, (volume.real (Q k) / volume.real U) * ⨍ x in Q k, f x := by
  have hae : U =ᵐ[volume] ⋃ k, Q k := by
    refine ae_eq_set.mpr ⟨hnull, ?_⟩
    rw [sdiff_eq_empty.mpr (iUnion_subset hQU), measure_empty]
  have hsplit : ∫ x in U, f x = ∑ k, ∫ x in Q k, f x := by
    rw [setIntegral_congr_set hae, integral_iUnion_fintype (fun k => (hQo k).measurableSet) hQd
      fun k => IntegrableOn.mono_set hf (hQU k)]
  rw [setAverage_eq, smul_eq_mul, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (volume (Q k)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    simp [Measure.real, h0]
  · have hpos : 0 < volume.real (Q k) :=
      ENNReal.toReal_pos h0 (ne_top_of_le_ne_top hU (measure_mono (hQU k)))
    field_simp

/-! ## One scale of (11.44) -/

/-- One scale of (11.44): the mean gradient `D_q μ*(□ₙ₊₁, q) = ⨍ ∇u(·, □ₙ₊₁, q)` is close to the
average of the mean gradients on the `3^d` subcubes, in terms of the subadditivity defect. -/
theorem euclideanSq_gradient_muStar_succ_sub_le (L : Lagrangian d Λ K) (n : ℕ) (q : Vec d) :
    euclideanSq (gradient (L.muStar (triadicCube d (n + 1))) q -
        ((3 : ℝ) ^ d)⁻¹ • ∑ k : Fin d → Fin (3 ^ 1), gradient (L.muStar (partitionCube n 1 k)) q) ≤
      2 * (((3 : ℝ) ^ d)⁻¹ * ∑ k : Fin d → Fin (3 ^ 1), L.muStar (partitionCube n 1 k) q -
        L.muStar (triadicCube d (n + 1)) q) := by
  have hUo := isOpen_triadicCube (d := d) (n + 1)
  have hUb := isBounded_triadicCube_aux (d := d) (n + 1)
  have hUc := convex_triadicCube_aux (d := d) (n + 1)
  have hne : (triadicCube d (n + 1)).Nonempty := ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩
  have hUt : volume (triadicCube d (n + 1)) ≠ ⊤ := hUb.measure_lt_top.ne
  have _ := isFiniteMeasure_restrict.mpr hUt
  have hQb : ∀ k : Fin d → Fin (3 ^ 1), Bornology.IsBounded (partitionCube n 1 k) :=
    fun k => hUb.subset (partitionCube_subset n 1 k)
  have hQ0 : ∀ k : Fin d → Fin (3 ^ 1), volume (partitionCube n 1 k) ≠ 0 :=
    fun k => ((isOpen_partitionCube n 1 k).measure_pos volume (partitionCube_nonempty_aux n k)).ne'
  have hQt : ∀ k : Fin d → Fin (3 ^ 1), volume (partitionCube n 1 k) ≠ ⊤ :=
    fun k => (hQb k).measure_lt_top.ne
  obtain ⟨u, g, hu⟩ := L.exists_isMaximizer hUo hUb hUc hne q
  choose uk gk huk using fun k : Fin d → Fin (3 ^ 1) => L.exists_isMaximizer
    (isOpen_partitionCube n 1 k) (hQb k) (convex_partitionCube_aux n k)
    (partitionCube_nonempty_aux n k) q
  have hgU := hu.gradient_muStar hUo hUb hUc hne
  have hgk : ∀ k : Fin d → Fin (3 ^ 1), gradient (L.muStar (partitionCube n 1 k)) q =
      fun i => ⨍ x in partitionCube n 1 k, gk k x i ∂volume := fun k =>
    (huk k).gradient_muStar (isOpen_partitionCube n 1 k) (hQb k) (convex_partitionCube_aux n k)
      (partitionCube_nonempty_aux n k)
  have hpart : ∀ {f : Vec d → ℝ}, IntegrableOn f (triadicCube d (n + 1)) →
      ⨍ x in triadicCube d (n + 1), f x ∂volume =
        ∑ k : Fin d → Fin (3 ^ 1), ((3 : ℝ) ^ d)⁻¹ * ⨍ x in partitionCube n 1 k, f x ∂volume :=
    fun hf => by
      rw [setAverage_eq_sum_of_partition_aux (isOpen_partitionCube n 1)
        (pairwise_disjoint_partitionCube n 1) hUt (partitionCube_subset n 1)
        (volume_triadicCube_diff_partitionCube n 1) hf]
      simp only [volumeReal_partitionCube_succ_div_aux]
  have hgi : ∀ i, IntegrableOn (fun x => g x i) (triadicCube d (n + 1)) := fun i =>
    (MemLp.eval hu.1.2.1 i).integrable one_le_two
  set c : (Fin d → Fin (3 ^ 1)) → Vec d :=
    fun k i => ⨍ x in partitionCube n 1 k, (g x i - gk k x i) ∂volume with hc
  have hck : ∀ k i, c k i = (⨍ x in partitionCube n 1 k, g x i ∂volume) -
      ⨍ x in partitionCube n 1 k, gk k x i ∂volume := fun k i => by
    have _ := isFiniteMeasure_restrict.mpr (hQt k)
    simp only [hc, setAverage_eq, smul_eq_mul]
    rw [integral_sub ((hgi i).mono_set (partitionCube_subset n 1 k))
      ((MemLp.eval (huk k).1.2.1 i).integrable one_le_two), mul_sub]
  have hvec : (fun i => ⨍ x in triadicCube d (n + 1), g x i ∂volume) -
      ((3 : ℝ) ^ d)⁻¹ • ∑ k : Fin d → Fin (3 ^ 1), (fun i => ⨍ x in partitionCube n 1 k,
        gk k x i ∂volume) = ∑ k : Fin d → Fin (3 ^ 1), ((3 : ℝ) ^ d)⁻¹ • c k := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hck, hpart (hgi i),
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hpiece : ∀ k : Fin d → Fin (3 ^ 1), euclideanSq (c k) ≤
      2 * (L.muStar (partitionCube n 1 k) q - ⨍ x in partitionCube n 1 k,
        (-L.toFun (g x) x + dot q (g x)) ∂volume) := fun k => by
    have _ := isFiniteMeasure_restrict.mpr (hQt k)
    have hmem : MemLp (fun x => g x - gk k x) 2 (volume.restrict (partitionCube n 1 k)) :=
      (hu.1.2.1.mono_measure (Measure.restrict_mono (partitionCube_subset n 1 k) le_rfl)).sub
        (huk k).1.2.1
    have hJ := euclideanSq_vectorAverage_le (hQ0 k) (hQt k) hmem
    have hR := ((huk k).quadraticResponse (hQb k) (hQ0 k)
      (hu.1.mono (partitionCube_subset n 1 k))).1
    exact hJ.trans (by linarith)
  have hF : IntegrableOn (fun x => -L.toFun (g x) x + dot q (g x)) (triadicCube d (n + 1)) :=
    (L.integrable_toFun_comp hUt hu.1.2.1).neg.add (integrable_dot_comp hUt q hu.1.2.1)
  have hmu := hpart hF
  rw [hu.2] at hmu
  rw [hgU]
  simp only [hgk]
  rw [hvec]
  refine (euclideanSq_sum_smul_le c).trans ?_
  calc ∑ k, ((3 : ℝ) ^ d)⁻¹ * euclideanSq (c k)
      ≤ ∑ k, ((3 : ℝ) ^ d)⁻¹ * (2 * (L.muStar (partitionCube n 1 k) q -
          ⨍ x in partitionCube n 1 k, (-L.toFun (g x) x + dot q (g x)) ∂volume)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpiece k) (by positivity)
    _ = 2 * (((3 : ℝ) ^ d)⁻¹ * ∑ k, L.muStar (partitionCube n 1 k) q -
          L.muStar (triadicCube d (n + 1)) q) := by
        rw [hmu, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

end Lagrangian

end QSH
