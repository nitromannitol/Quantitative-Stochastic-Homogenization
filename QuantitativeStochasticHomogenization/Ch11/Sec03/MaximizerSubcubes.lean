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
The multiscale form (`Lagrangian.IsMaximizer.sum_euclideanSq_vectorAverage_sub_le`) compares the
averages of the maximizer gradient `g` on `□ₙ₊ᵣ` over the `3^{dr}` subcubes `z + □ₙ` with their mean
gradients `D_q μ*(z + □ₙ, q)`:
`3^{-dr} Σ_z |⨍_{z+□ₙ} g - D_q μ*(z + □ₙ, q)|² ≤ 2 (3^{-dr} Σ_z μ*(z + □ₙ, q) - μ*(□ₙ₊ᵣ, q))`.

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

private theorem convex_partitionCube_aux (n r : ℕ) (k : Fin d → Fin (3 ^ r)) :
    Convex ℝ (partitionCube n r k) :=
  convex_of_forall_abs_lt (fun i => (3 : ℝ) ^ n * (((k i : ℕ) : ℝ) - ((3 : ℝ) ^ r - 1) / 2))
    ((3 : ℝ) ^ n / 2) fun _ => mem_partitionCube_iff

private theorem isBounded_triadicCube_aux (m : ℕ) : Bornology.IsBounded (triadicCube d m) := by
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := (3 : ℝ) ^ m)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have := mem_triadicCube_iff.mp hx i
  rw [Real.norm_eq_abs]
  have h0 : (0 : ℝ) < 3 ^ m := by positivity
  linarith

private theorem partitionCube_nonempty_aux (n r : ℕ) (k : Fin d → Fin (3 ^ r)) :
    (partitionCube n r k).Nonempty :=
  ⟨fun i => (3 : ℝ) ^ n * (((k i : ℕ) : ℝ) - ((3 : ℝ) ^ r - 1) / 2),
    mem_partitionCube_iff.mpr fun i => by simp⟩

/-- Jensen's inequality for the uniform average over `(3^r)^d` vectors. -/
private theorem euclideanSq_sum_smul_le (r : ℕ) (v : (Fin d → Fin (3 ^ r)) → Vec d) :
    euclideanSq (∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ • v k) ≤
      ∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ * euclideanSq (v k) := by
  have hN : ((Fintype.card (Fin d → Fin (3 ^ r)) : ℕ) : ℝ) = ((3 : ℝ) ^ r) ^ d := by simp
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ r) ^ d := by positivity
  have hi : ∀ i, (∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ * v k i) ^ 2 ≤
      ∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ * v k i ^ 2 := by
    intro i
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d → Fin (3 ^ r))))
      (f := fun k => v k i)
    rw [Finset.card_univ, hN] at h
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow]
    calc ((((3 : ℝ) ^ r) ^ d)⁻¹) ^ 2 * (∑ k, v k i) ^ 2
        ≤ ((((3 : ℝ) ^ r) ^ d)⁻¹) ^ 2 * ((((3 : ℝ) ^ r) ^ d) * ∑ k, v k i ^ 2) := by gcongr
      _ = (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ k, v k i ^ 2 := by field_simp
  calc euclideanSq (∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ • v k)
      = ∑ i, (∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ * v k i) ^ 2 := by
        simp [euclideanSq, dot, Finset.sum_apply, pow_two]
    _ ≤ ∑ i, ∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ * v k i ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = ∑ k, (((3 : ℝ) ^ r) ^ d)⁻¹ * euclideanSq (v k) := by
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

/-- The average over `□ₙ₊ᵣ` is the mean over the subcubes `z + □ₙ` of the averages over them. -/
theorem setAverage_triadicCube_eq_sum_partitionCube (n r : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (triadicCube d (n + r))) :
    ⨍ x in triadicCube d (n + r), f x ∂volume = ∑ k : Fin d → Fin (3 ^ r),
      (((3 : ℝ) ^ r) ^ d)⁻¹ * ⨍ x in partitionCube n r k, f x ∂volume := by
  rw [setAverage_eq_sum_of_partition_aux (isOpen_partitionCube n r)
    (pairwise_disjoint_partitionCube n r) (isBounded_triadicCube_aux (n + r)).measure_lt_top.ne
    (partitionCube_subset n r) (volume_triadicCube_diff_partitionCube n r) hf]
  simp only [volumeReal_partitionCube_div, one_div]

/-! ## The estimates on the subcubes -/

/-- The decomposition of `μ*(□ₙ₊ᵣ, q)` into the averages over the subcubes `z + □ₙ` of the
functional `-L(g) + q · g` of the maximizer `(u, g)` on `□ₙ₊ᵣ`. -/
theorem IsMaximizer.muStar_eq_sum_setAverage {L : Lagrangian d Λ K} (n r : ℕ) {q : Vec d}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : L.IsMaximizer (triadicCube d (n + r)) q u g) :
    L.muStar (triadicCube d (n + r)) q = ∑ z : Fin d → Fin (3 ^ r),
      (((3 : ℝ) ^ r) ^ d)⁻¹ * ⨍ x in partitionCube n r z,
        (-L.toFun (g x) x + dot q (g x)) ∂volume := by
  have hUt : volume (triadicCube d (n + r)) ≠ ⊤ :=
    (isBounded_triadicCube_aux (d := d) (n + r)).measure_lt_top.ne
  rw [← hu.2]
  exact setAverage_triadicCube_eq_sum_partitionCube n r
    ((L.integrable_toFun_comp hUt hu.1.2.1).neg.add (integrable_dot_comp hUt q hu.1.2.1))

/-- The estimates on the subcubes `z + □ₙ` of `□ₙ₊ᵣ` for the maximizer `(u, g)` on `□ₙ₊ᵣ`: the
quadratic response (11.24) with Jensen's inequality, the decomposition of `μ*(□ₙ₊ᵣ, q)`, and that of
the mean gradient `D_q μ*(□ₙ₊ᵣ, q)`. -/
private theorem maximizer_partition_aux {L : Lagrangian d Λ K} (n r : ℕ) {q : Vec d}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : L.IsMaximizer (triadicCube d (n + r)) q u g) :
    (∀ z : Fin d → Fin (3 ^ r), euclideanSq (vectorAverage (partitionCube n r z) g -
        gradient (L.muStar (partitionCube n r z)) q) ≤
      2 * (L.muStar (partitionCube n r z) q - ⨍ x in partitionCube n r z,
        (-L.toFun (g x) x + dot q (g x)) ∂volume)) ∧
    L.muStar (triadicCube d (n + r)) q = ∑ z : Fin d → Fin (3 ^ r),
      (((3 : ℝ) ^ r) ^ d)⁻¹ * ⨍ x in partitionCube n r z, (-L.toFun (g x) x + dot q (g x)) ∂volume ∧
    gradient (L.muStar (triadicCube d (n + r))) q =
      ∑ z : Fin d → Fin (3 ^ r), (((3 : ℝ) ^ r) ^ d)⁻¹ • vectorAverage (partitionCube n r z) g := by
  have hUo := isOpen_triadicCube (d := d) (n + r)
  have hUb := isBounded_triadicCube_aux (d := d) (n + r)
  have hUc := convex_triadicCube_aux (d := d) (n + r)
  have hne : (triadicCube d (n + r)).Nonempty := ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩
  have hUt : volume (triadicCube d (n + r)) ≠ ⊤ := hUb.measure_lt_top.ne
  have _ := isFiniteMeasure_restrict.mpr hUt
  have hQb : ∀ k : Fin d → Fin (3 ^ r), Bornology.IsBounded (partitionCube n r k) :=
    fun k => hUb.subset (partitionCube_subset n r k)
  have hQ0 : ∀ k : Fin d → Fin (3 ^ r), volume (partitionCube n r k) ≠ 0 := fun k =>
    ((isOpen_partitionCube n r k).measure_pos volume (partitionCube_nonempty_aux n r k)).ne'
  have hQt : ∀ k : Fin d → Fin (3 ^ r), volume (partitionCube n r k) ≠ ⊤ :=
    fun k => (hQb k).measure_lt_top.ne
  choose uk gk huk using fun k : Fin d → Fin (3 ^ r) => L.exists_isMaximizer
    (isOpen_partitionCube n r k) (hQb k) (convex_partitionCube_aux n r k)
    (partitionCube_nonempty_aux n r k) q
  have hgU := hu.gradient_muStar hUo hUb hUc hne
  have hgk : ∀ k : Fin d → Fin (3 ^ r), gradient (L.muStar (partitionCube n r k)) q =
      vectorAverage (partitionCube n r k) (gk k) := fun k =>
    (huk k).gradient_muStar (isOpen_partitionCube n r k) (hQb k) (convex_partitionCube_aux n r k)
      (partitionCube_nonempty_aux n r k)
  have hgi : ∀ i, IntegrableOn (fun x => g x i) (triadicCube d (n + r)) := fun i =>
    (MemLp.eval hu.1.2.1 i).integrable one_le_two
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have _ := isFiniteMeasure_restrict.mpr (hQt k)
    have hmem : MemLp (fun x => g x - gk k x) 2 (volume.restrict (partitionCube n r k)) :=
      (hu.1.2.1.mono_measure (Measure.restrict_mono (partitionCube_subset n r k) le_rfl)).sub
        (huk k).1.2.1
    have hJ := euclideanSq_vectorAverage_le (hQ0 k) (hQt k) hmem
    have hR := ((huk k).quadraticResponse (hQb k) (hQ0 k)
      (hu.1.mono (partitionCube_subset n r k))).1
    have hc : vectorAverage (partitionCube n r k) g - vectorAverage (partitionCube n r k) (gk k) =
        vectorAverage (partitionCube n r k) fun x => g x - gk k x := by
      funext i
      simp only [vectorAverage, Pi.sub_apply, setAverage_eq, smul_eq_mul, ← mul_sub]
      rw [integral_sub ((hgi i).mono_set (partitionCube_subset n r k))
        ((MemLp.eval (huk k).1.2.1 i).integrable one_le_two)]
    rw [hgk k, hc]
    exact hJ.trans (by linarith)
  · exact hu.muStar_eq_sum_setAverage n r
  · rw [hgU]
    funext i
    simp only [vectorAverage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact setAverage_triadicCube_eq_sum_partitionCube n r (hgi i)

/-! ## One scale of (11.44) -/

/-- One scale of (11.44): the mean gradient `D_q μ*(□ₙ₊₁, q) = ⨍ ∇u(·, □ₙ₊₁, q)` is close to the
average of the mean gradients on the `3^d` subcubes, in terms of the subadditivity defect. -/
theorem euclideanSq_gradient_muStar_succ_sub_le (L : Lagrangian d Λ K) (n : ℕ) (q : Vec d) :
    euclideanSq (gradient (L.muStar (triadicCube d (n + 1))) q -
        ((3 : ℝ) ^ d)⁻¹ • ∑ k : Fin d → Fin (3 ^ 1), gradient (L.muStar (partitionCube n 1 k)) q) ≤
      2 * (((3 : ℝ) ^ d)⁻¹ * ∑ k : Fin d → Fin (3 ^ 1), L.muStar (partitionCube n 1 k) q -
        L.muStar (triadicCube d (n + 1)) q) := by
  obtain ⟨u, g, hu⟩ := L.exists_isMaximizer (isOpen_triadicCube (d := d) (n + 1))
    (isBounded_triadicCube_aux _) (convex_triadicCube_aux _)
    ⟨0, mem_triadicCube_iff.mpr fun i => by simp⟩ q
  obtain ⟨hpiece, hmu, hgrad⟩ := maximizer_partition_aux n 1 hu
  have h3 : ((3 : ℝ) ^ 1) ^ d = 3 ^ d := by rw [pow_one]
  rw [h3] at hmu hgrad
  have hvec : gradient (L.muStar (triadicCube d (n + 1))) q -
      ((3 : ℝ) ^ d)⁻¹ • ∑ k : Fin d → Fin (3 ^ 1), gradient (L.muStar (partitionCube n 1 k)) q =
      ∑ k : Fin d → Fin (3 ^ 1), ((3 : ℝ) ^ d)⁻¹ •
        (vectorAverage (partitionCube n 1 k) g - gradient (L.muStar (partitionCube n 1 k)) q) := by
    rw [hgrad, Finset.smul_sum]
    simp only [smul_sub, Finset.sum_sub_distrib]
  have hJ := euclideanSq_sum_smul_le 1 fun k : Fin d → Fin (3 ^ 1) =>
    vectorAverage (partitionCube n 1 k) g - gradient (L.muStar (partitionCube n 1 k)) q
  rw [h3] at hJ
  rw [hvec]
  refine hJ.trans ?_
  calc ∑ k : Fin d → Fin (3 ^ 1), ((3 : ℝ) ^ d)⁻¹ * euclideanSq (vectorAverage
        (partitionCube n 1 k) g - gradient (L.muStar (partitionCube n 1 k)) q)
      ≤ ∑ k : Fin d → Fin (3 ^ 1), ((3 : ℝ) ^ d)⁻¹ * (2 * (L.muStar (partitionCube n 1 k) q -
          ⨍ x in partitionCube n 1 k, (-L.toFun (g x) x + dot q (g x)) ∂volume)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpiece k) (by positivity)
    _ = 2 * (((3 : ℝ) ^ d)⁻¹ * ∑ k, L.muStar (partitionCube n 1 k) q -
          L.muStar (triadicCube d (n + 1)) q) := by
        rw [hmu, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Several scales of (11.44) -/

/-- Multiscale form of (11.44): for the maximizer `(u, g)` of `μ*(□_{n+r}, q)`, the averages of `g`
on the subcubes `z + □ₙ` are close to the mean gradients `D_q μ*(z + □ₙ, q)` of the subcube
maximizers, in terms of the subadditivity defect. -/
theorem IsMaximizer.sum_euclideanSq_vectorAverage_sub_le {L : Lagrangian d Λ K} (n r : ℕ)
    {q : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : L.IsMaximizer (triadicCube d (n + r)) q u g) :
    (((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r),
        euclideanSq (vectorAverage (partitionCube n r z) g -
          gradient (L.muStar (partitionCube n r z)) q) ≤
      2 * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r), L.muStar (partitionCube n r z) q -
        L.muStar (triadicCube d (n + r)) q) := by
  obtain ⟨hpiece, hmu, -⟩ := maximizer_partition_aux n r hu
  rw [Finset.mul_sum]
  calc ∑ z : Fin d → Fin (3 ^ r), (((3 : ℝ) ^ r) ^ d)⁻¹ * euclideanSq (vectorAverage
        (partitionCube n r z) g - gradient (L.muStar (partitionCube n r z)) q)
      ≤ ∑ z : Fin d → Fin (3 ^ r), (((3 : ℝ) ^ r) ^ d)⁻¹ *
          (2 * (L.muStar (partitionCube n r z) q -
            ⨍ x in partitionCube n r z, (-L.toFun (g x) x + dot q (g x)) ∂volume)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpiece z) (by positivity)
    _ = 2 * ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z, L.muStar (partitionCube n r z) q -
          L.muStar (triadicCube d (n + r)) q) := by
        rw [hmu, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring

end Lagrangian

end QSH
