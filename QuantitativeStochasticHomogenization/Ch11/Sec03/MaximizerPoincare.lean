import QuantitativeStochasticHomogenization.Ch01.Sec04.Corollary114
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerSubcubes
import QuantitativeStochasticHomogenization.Ch02.Sec02.MaximizerMeasurability

/-!
# The multiscale Poincaré inequality for the maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.6, (11.49), "as Lemma 2.15".

* `exists_centeredMeanSq_sub_dot_le_of_isMaximizer`: the deterministic form of (11.49). For the
  maximizer `(u, g)` of `μ*(□ₙ₊₁, q)` and vectors `c`, `c'ₖ`, the flatness
  `⨍ |u - c·x - (u - c·x)_{□ₙ₊₁}|²` is controlled by the energy `⨍ |g - c|²`, the subadditivity
  defects of `μ*` at all scales `k ≤ n + 1`, the deviations of the mean gradients
  `D_q μ*(Qₖ, q)` of the subcubes from `c'ₖ`, and `|c'ₖ - c|²`.

The proof applies Corollary 1.14 to `u - c·x`, whose gradient is `g - c`. At each scale, the
averages of `g - c` on the subcubes are split into the deviation from the mean gradients, controlled
by `Lagrangian.IsMaximizer.sum_euclideanSq_vectorAverage_sub_le`, the deviation of the mean
gradients from `c'ₖ`, and `|c'ₖ - c|²`. The weighted sum over the scales is estimated by the
Cauchy–Schwarz inequality `(Σ_{k=0}^{n+1} 3^k √(Y_k))² ≤ 3^{n+2}/2 Σ_{k=0}^{n+1} 3^k Y_k`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

open BaseExponent

/-- The Cauchy–Schwarz estimate `(Σ_{k=0}^{n+1} 3^k √(Y_k))² ≤ 3^{n+2}/2 Σ_{k=0}^{n+1} 3^k Y_k`,
as in Lemma 2.15. -/
private theorem sq_sum_three_pow_mul_sqrt_le' (n : ℕ) (Y : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y k) :
    (∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Real.sqrt (Y k)) ^ 2 ≤
      (3 : ℝ) ^ (n + 2) / 2 * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Y k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 2))
    (fun k => Real.sqrt ((3 : ℝ) ^ k)) (fun k => Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (Y k))
  have e1 : ∀ k, Real.sqrt ((3 : ℝ) ^ k) * (Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (Y k)) =
      (3 : ℝ) ^ k * Real.sqrt (Y k) := fun k => by
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have e2 : ∀ k, Real.sqrt ((3 : ℝ) ^ k) ^ 2 = (3 : ℝ) ^ k := fun k => Real.sq_sqrt (by positivity)
  have e3 : ∀ k, (Real.sqrt ((3 : ℝ) ^ k) * Real.sqrt (Y k)) ^ 2 = (3 : ℝ) ^ k * Y k := fun k => by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hY k)]
  simp only [e1, e2, e3] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (hY k)))
  rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
  have : (0 : ℝ) ≤ 1 := zero_le_one
  linarith

/-- The average of `g - c` over a set of positive finite volume on which `g` is square integrable
is `(g)_U - c`. -/
private theorem vectorAverage_sub_const_aux {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict U)) (c : Vec d) :
    vectorAverage U (fun x => g x - c) = vectorAverage U g - c := by
  have := isFiniteMeasure_restrict.mpr hU
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  funext i
  simp only [vectorAverage, Pi.sub_apply]
  rw [setAverage_eq, setAverage_eq, integral_sub ((MemLp.eval hg i).integrable one_le_two)
    (integrable_const _), integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    measureReal_restrict_apply_univ]
  field_simp

/-- The triangle inequality for squares with three terms. -/
private theorem euclideanSq_add_add_le_three_mul (x y z : Vec d) :
    euclideanSq (x + y + z) ≤ 3 * (euclideanSq x + euclideanSq y + euclideanSq z) := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (x i - y i), sq_nonneg (x i - z i), sq_nonneg (y i - z i)]

/-- **Deterministic form of (11.49)**: for the maximizer `(u, g)` of `μ*(□ₙ₊₁, q)` and vectors `c`,
`c'ₖ`, the flatness of `u - c·x` is controlled by the energy of `g - c`, the subadditivity defects
of `μ*`, the deviations of the subcube mean gradients from `c'ₖ`, and `|c'ₖ - c|²`. -/
theorem exists_centeredMeanSq_sub_dot_le_of_isMaximizer [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ K : ℝ) (L : Lagrangian d Λ K) (n : ℕ) (q c : Vec d) (c' : ℕ → Vec d)
      (u : Vec d → ℝ) (g : Vec d → Vec d), L.IsMaximizer (triadicCube d (n + 1)) q u g →
      centeredMeanSq (triadicCube d (n + 1)) (fun x => u x - dot c x) ≤
        C * (⨍ x in triadicCube d (n + 1), euclideanSq (g x - c)) +
          C * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
            (((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
                L.muStar (partitionCube k (n + 1 - k) z) q - L.muStar (triadicCube d (n + 1)) q) +
              (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
                euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) +
              euclideanSq (c' k - c)) := by
  obtain ⟨C₁, hC₁, h⟩ := corollary_1_14 (d := d)
  refine ⟨54 * C₁ ^ 2 + 1, by positivity, fun Λ K L n q c c' u g hv => ?_⟩
  have hUb := isBounded_triadicCube (d := d) (n + 1)
  have hUt : volume (triadicCube d (n + 1)) ≠ ⊤ := volume_triadicCube_ne_top d (n + 1)
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr hUt
  have hgL : MemLp g 2 (volume.restrict (triadicCube d (n + 1))) := hv.1.2.1
  have hu : H1 (triadicCube d (n + 1)) (fun x => u x - dot c x) (fun x => g x - c) :=
    hv.1.sub (H1.linear hUb c)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ k, Y k = 1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) fun x => g x - c) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ k, W k =
      (((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
          L.muStar (partitionCube k (n + 1 - k) z) q - L.muStar (triadicCube d (n + 1)) q) +
        (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
          euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) +
        euclideanSq (c' k - c)) :=
    ⟨_, fun _ => rfl⟩
  have hY0 : ∀ k, 0 ≤ Y k := fun k => by
    rw [hY]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => euclideanSq_nonneg _)
  have hYW : ∀ k ∈ Finset.range (n + 2), Y k ≤ 6 * W k := by
    intro k hk
    have hk' : k ≤ n + 1 := by
      have := Finset.mem_range.mp hk
      omega
    set w : ℝ := (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ with hw
    have hw0 : 0 ≤ w := by positivity
    have hv' : L.IsMaximizer (triadicCube d (k + (n + 1 - k))) q u g := by
      rwa [Nat.add_sub_cancel' hk']
    have hb := hv'.sum_euclideanSq_vectorAverage_sub_le k (n + 1 - k)
    rw [Nat.add_sub_cancel' hk'] at hb
    have hpt : ∀ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) fun x => g x - c) ≤
          3 * (euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) g -
              gradient (L.muStar (partitionCube k (n + 1 - k) z)) q) +
            euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) +
            euclideanSq (c' k - c)) := by
      intro z
      have hsub := partitionCube_subset (d := d) k (n + 1 - k) z
      rw [Nat.add_sub_cancel' hk'] at hsub
      rw [vectorAverage_sub_const_aux (volume_partitionCube_ne_zero k (n + 1 - k) z)
        (volume_partitionCube_ne_top k (n + 1 - k) z)
        (hgL.mono_measure (Measure.restrict_mono hsub le_rfl))]
      have e : vectorAverage (partitionCube k (n + 1 - k) z) g - c =
          (vectorAverage (partitionCube k (n + 1 - k) z) g -
              gradient (L.muStar (partitionCube k (n + 1 - k) z)) q) +
            (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) + (c' k - c) := by
        abel
      rw [e]
      exact euclideanSq_add_add_le_three_mul _ _ _
    have hcard : ∑ _z : Fin d → Fin (3 ^ (n + 1 - k)), w * euclideanSq (c' k - c) =
        euclideanSq (c' k - c) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_comm (Fintype.card (Fin d → Fin (3 ^ (n + 1 - k))) : ℝ) w, hw]
      simp only [Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [inv_mul_cancel₀ (by positivity), one_mul]
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt z) hw0
    have e2 : ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w * (3 * (euclideanSq
          (vectorAverage (partitionCube k (n + 1 - k) z) g -
            gradient (L.muStar (partitionCube k (n + 1 - k) z)) q) +
        euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) +
        euclideanSq (c' k - c))) =
        3 * (∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w * euclideanSq
          (vectorAverage (partitionCube k (n + 1 - k) z) g -
            gradient (L.muStar (partitionCube k (n + 1 - k) z)) q) +
          ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w * euclideanSq
            (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) +
          ∑ _z : Fin d → Fin (3 ^ (n + 1 - k)), w * euclideanSq (c' k - c)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e2, hcard] at hsum
    have hB : 0 ≤ w * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) :=
      mul_nonneg hw0 (Finset.sum_nonneg fun _ _ => euclideanSq_nonneg _)
    have hD := euclideanSq_nonneg (c' k - c)
    rw [hY, one_div, Finset.mul_sum, hW]
    simp only [← Finset.mul_sum] at hsum ⊢
    linarith
  have hT : (∑ k ∈ Finset.range (n + 1 + 1), (3 : ℝ) ^ k *
      √(1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (vectorAverage (partitionCube k (n + 1 - k) z) fun x => g x - c))) =
      ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * √(Y k) :=
    Finset.sum_congr rfl fun k _ => by rw [hY]
  have hle := h (n + 1) _ _ hu
  rw [hT] at hle
  set T := ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * √(Y k) with hTdef
  set R := vectorRms volume (triadicCube d (n + 1)) fun x => g x - c with hR
  set S := ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * W k with hS
  have hT2 : T ^ 2 ≤ 27 * (3 : ℝ) ^ n * S := by
    have h1 := sq_sum_three_pow_mul_sqrt_le' n Y hY0
    have h2 : ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Y k ≤ 6 * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      calc (3 : ℝ) ^ k * Y k ≤ (3 : ℝ) ^ k * (6 * W k) :=
            mul_le_mul_of_nonneg_left (hYW k hk) (by positivity)
        _ = 6 * ((3 : ℝ) ^ k * W k) := by ring
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (n + 2) / 2)
    have : (3 : ℝ) ^ (n + 2) = 9 * (3 : ℝ) ^ n := by ring
    rw [this] at h1 h3
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k hk => mul_nonneg (by positivity)
    (by have := hYW k hk; have := hY0 k; linarith)
  obtain ⟨E, hE⟩ : ∃ E, E = ⨍ x in triadicCube d (n + 1), euclideanSq (g x - c) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun x => euclideanSq_nonneg _)
  have hRsq : R ^ 2 = E := Real.sq_sqrt (by rw [← hE]; exact hE0) |>.trans hE.symm
  have hsum : (∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      (((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
          L.muStar (partitionCube k (n + 1 - k) z) q - L.muStar (triadicCube d (n + 1)) q) +
        (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
          euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q - c' k) +
        euclideanSq (c' k - c))) = S :=
    Finset.sum_congr rfl fun k _ => by rw [hW]
  rw [hsum, ← hE, centeredMeanSq_eq_sq_scalarRms]
  clear_value T R S
  have h1 : scalarRms volume (triadicCube d (n + 1))
      (fun x => (u x - dot c x) - ⨍ y in triadicCube d (n + 1), (u y - dot c y)) ^ 2 ≤
      (C₁ * R + C₁ * T) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have h2 : (C₁ * R + C₁ * T) ^ 2 ≤ 2 * C₁ ^ 2 * R ^ 2 + 2 * C₁ ^ 2 * T ^ 2 := by
    nlinarith [sq_nonneg (C₁ * R - C₁ * T)]
  have h3 := mul_le_mul_of_nonneg_left hT2 (sq_nonneg C₁)
  have h5 : C₁ ^ 2 * R ^ 2 = C₁ ^ 2 * E := by rw [hRsq]
  have hM : 0 ≤ (3 : ℝ) ^ n * S := mul_nonneg (by positivity) hS0
  have h6 : 54 * C₁ ^ 2 * ((3 : ℝ) ^ n * S) ≤ (54 * C₁ ^ 2 + 1) * ((3 : ℝ) ^ n * S) :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  have h7 : 2 * C₁ ^ 2 * E ≤ (54 * C₁ ^ 2 + 1) * E :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C₁]) hE0
  nlinarith

end QSH
