import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerSubcubes
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes

/-!
# The gradients on the central subcube

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, proof of Lemma 11.7: on the central subcube `□ₙ` of `□ₙ₊₁`, the gradients of the
maximizers (minimizers) on `□ₙ₊₁` and on `□ₙ` are close in terms of the subadditivity defect
(`Lagrangian.IsMaximizer.setAverage_euclideanSq_sub_le`,
`Lagrangian.IsMinimizer.setAverage_euclideanSq_sub_le`):
`⨍_{□ₙ} |g - g'|² ≤ 2 · 3^d (3^{-d} Σ_z μ*(z + □ₙ, q) - μ*(□ₙ₊₁, q))`, and likewise for `μ`.

For the maximizer, the quadratic response (11.24) on the central subcube `□ₙ` bounds
`½ ⨍_{□ₙ} |g - g'|²` by `μ*(□ₙ, q) - ⨍_{□ₙ} (-L(g) + q·g)`, which is one of the nonnegative terms
whose sum over the subcubes is `3^d` times the subadditivity defect. For the minimizer, the
minimizers of the subcubes glue to a competitor on `□ₙ₊₁` which equals `g'` on `□ₙ`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The central subcube of the partition of `□ₙ₊₁` into the `3^d` translates of `□ₙ` is `□ₙ`. -/
theorem partitionCube_one_const_one (n : ℕ) :
    partitionCube n 1 (fun _ : Fin d => (1 : Fin (3 ^ 1))) = triadicCube d n := by
  ext x
  rw [mem_partitionCube_iff, mem_triadicCube_iff]
  norm_num

namespace Lagrangian

/-- **The gradients of the maximizers on `□ₙ₊₁` and on the central subcube `□ₙ`** (proof of
Lemma 11.7): `⨍_{□ₙ} |g - g'|²` is bounded by `2 · 3^d` times the subadditivity defect of `μ*`. -/
theorem IsMaximizer.setAverage_euclideanSq_sub_le {L : Lagrangian d Λ K} (n : ℕ) {q : Vec d}
    {u u' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (hu : L.IsMaximizer (triadicCube d (n + 1)) q u g)
    (hu' : L.IsMaximizer (triadicCube d n) q u' g') :
    ⨍ x in triadicCube d n, euclideanSq (g x - g' x) ≤
      2 * (3 : ℝ) ^ d * ((((3 : ℝ) ^ 1) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ 1),
        L.muStar (partitionCube n 1 z) q - L.muStar (triadicCube d (n + 1)) q) := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin d → Fin (3 ^ 1), partitionCube n 1 z₀ = triadicCube d n :=
    ⟨_, partitionCube_one_const_one n⟩
  rw [← hz₀] at hu' ⊢
  have hQb : ∀ z : Fin d → Fin (3 ^ 1), Bornology.IsBounded (partitionCube n 1 z) :=
    fun z => (isBounded_triadicCube (n + 1)).subset (partitionCube_subset n 1 z)
  have hnn : ∀ z : Fin d → Fin (3 ^ 1), 0 ≤ L.muStar (partitionCube n 1 z) q -
      ⨍ x in partitionCube n 1 z, (-L.toFun (g x) x + dot q (g x)) ∂volume := fun z =>
    sub_nonneg.mpr (L.le_muStar_of_H1 (volume_partitionCube_ne_top n 1 z)
      (hu.1.mono (partitionCube_subset n 1 z)) q)
  have hresp := (hu'.quadraticResponse (hQb z₀) (volume_partitionCube_ne_zero n 1 z₀)
    (hu.1.mono (partitionCube_subset n 1 z₀))).1
  have hmu := hu.muStar_eq_sum_setAverage n 1
  have h3 : ((3 : ℝ) ^ 1) ^ d = 3 ^ d := by rw [pow_one]
  rw [h3, ← Finset.mul_sum] at hmu
  rw [h3]
  have hP : (0 : ℝ) < 3 ^ d := by positivity
  have hF : ∑ z : Fin d → Fin (3 ^ 1), ⨍ x in partitionCube n 1 z,
      (-L.toFun (g x) x + dot q (g x)) ∂volume =
        3 ^ d * L.muStar (triadicCube d (n + 1)) q := by
    rw [hmu]
    field_simp
  have hsingle := Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ z₀)
  rw [Finset.sum_sub_distrib, hF] at hsingle
  calc ⨍ x in partitionCube n 1 z₀, euclideanSq (g x - g' x)
      ≤ 2 * (∑ z : Fin d → Fin (3 ^ 1), L.muStar (partitionCube n 1 z) q -
        3 ^ d * L.muStar (triadicCube d (n + 1)) q) := by linarith
    _ = _ := by field_simp

/-- **The gradients of the minimizers on `□ₙ₊₁` and on the central subcube `□ₙ`** (proof of
Lemma 11.7): `⨍_{□ₙ} |g - g'|²` is bounded by `2 · 3^d` times the subadditivity defect of `μ`. -/
theorem IsMinimizer.setAverage_euclideanSq_sub_le {L : Lagrangian d Λ K} (n : ℕ) {p : Vec d}
    {v v' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (hv : L.IsMinimizer (triadicCube d (n + 1)) p v g)
    (hv' : L.IsMinimizer (triadicCube d n) p v' g') :
    ⨍ x in triadicCube d n, euclideanSq (g x - g' x) ≤
      2 * (3 : ℝ) ^ d * ((((3 : ℝ) ^ 1) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ 1),
        L.mu (partitionCube n 1 z) p - L.mu (triadicCube d (n + 1)) p) := by
  classical
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin d → Fin (3 ^ 1), partitionCube n 1 z₀ = triadicCube d n :=
    ⟨_, partitionCube_one_const_one n⟩
  rw [← hz₀] at hv' ⊢
  choose vz gz hz using fun z : Fin d → Fin (3 ^ 1) => L.exists_isMinimizer
    ((isBounded_triadicCube (n + 1)).subset (partitionCube_subset n 1 z))
    (volume_partitionCube_ne_zero n 1 z) p
  have hm : ∀ z : Fin d → Fin (3 ^ 1), L.IsMinimizer (partitionCube n 1 z) p
      (if z = z₀ then v' else vz z) (if z = z₀ then g' else gz z) := fun z => by
    by_cases h : z = z₀
    · simp only [h, ↓reduceIte]
      exact hv'
    · simp only [h, ↓reduceIte]
      exact hz z
  obtain ⟨h, hhL, hh, hbound⟩ := hv.exists_gradient_glue n 1 hm
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d (n + 1))
  have hgL : MemLp g 2 (volume.restrict (triadicCube d (n + 1))) := by
    convert hv.1.2.1.add (memLp_const p) using 1
    funext x
    simp
  have hint : IntegrableOn (fun x => euclideanSq (h x - g x)) (triadicCube d (n + 1)) :=
    integrable_euclideanSq_of_memLp (hhL.sub hgL)
  have hcongr : ⨍ x in partitionCube n 1 z₀, euclideanSq (g x - g' x) =
      ⨍ x in partitionCube n 1 z₀, euclideanSq (h x - g x) := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun (isOpen_partitionCube n 1 z₀).measurableSet fun x hx => ?_
    have hx' := hh z₀ x hx
    simp only [↓reduceIte] at hx'
    rw [hx']
    exact euclideanSq_sub_comm _ _
  have hmono : ∫ x in partitionCube n 1 z₀, euclideanSq (h x - g x) ≤
      ∫ x in triadicCube d (n + 1), euclideanSq (h x - g x) :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _)
      (partitionCube_subset n 1 z₀).eventuallyLE
  have h3 : ((3 : ℝ) ^ 1) ^ d = 3 ^ d := by rw [pow_one]
  have hP : (0 : ℝ) < 3 ^ d := by positivity
  have hT : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  have hle : ⨍ x in partitionCube n 1 z₀, euclideanSq (h x - g x) ≤
      3 ^ d * ⨍ x in triadicCube d (n + 1), euclideanSq (h x - g x) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, volumeReal_partitionCube,
      volumeReal_triadicCube_add, h3]
    have : (3 : ℝ) ^ d * ((3 ^ d * ((3 : ℝ) ^ n) ^ d)⁻¹ *
        ∫ x in triadicCube d (n + 1), euclideanSq (h x - g x)) =
        (((3 : ℝ) ^ n) ^ d)⁻¹ * ∫ x in triadicCube d (n + 1), euclideanSq (h x - g x) := by
      field_simp
    rw [this]
    gcongr
  simp only [subcubeMean, one_div] at hbound
  rw [h3] at hbound ⊢
  calc ⨍ x in partitionCube n 1 z₀, euclideanSq (g x - g' x)
      ≤ 3 ^ d * ⨍ x in triadicCube d (n + 1), euclideanSq (h x - g x) := hcongr ▸ hle
    _ ≤ 3 ^ d * (2 * ((3 ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ 1), L.mu (partitionCube n 1 z) p -
          L.mu (triadicCube d (n + 1)) p)) := by gcongr
    _ = _ := by ring

end Lagrangian

end QSH
