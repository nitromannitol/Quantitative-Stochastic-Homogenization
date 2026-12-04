import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerPoincare
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerScaleBounds

/-!
# The expectation of the multiscale estimate for the maximizer, (11.49)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Lemma 11.6, (11.49): the expectation of the multiscale estimate for the
centered mean square of the maximizer, in terms of the defects `τⱼ*(q)`, the variances of the mean
gradients `∇μ*(□ₖ, q)` and the distance of their means to `c`.

* `exists_integral_centeredMeanSq_sub_dot_le_of_isMaximizer`: for every choice of maximizers
  `u(·, □ₙ₊₁, q)` of `μ*(□ₙ₊₁, q)`, the expectation of
  `⨍_{□ₙ₊₁} |u - c·x - (u - c·x)_{□ₙ₊₁}|²` is at most
  `C (K + |q| + |c|)² + C 3ⁿ Σₖ 3ᵏ (Σ_{j=k}^n τⱼ*(q) + var[∇μ*(□ₖ, q)] + |E ∇μ*(□ₖ, q) - c|²)`.
  The deterministic estimate `exists_centeredMeanSq_sub_dot_le_of_isMaximizer` is applied with
  `c'ₖ = E ∇μ*(□ₖ, q)`; the energy `⨍ |g - c|²` is bounded pointwise by `8 (K + |q| + |c|)²`, and
  the expectations of the defects and of the deviations of the subcube mean gradients are the
  sums of the `τⱼ*(q)` and the variances `var[∇μ*(□ₖ, q)]`, by stationarity.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- The energy bound for the maximizer: `⨍_{□ₘ} |g - c|² ≤ 8 (K + |q| + |c|)²`. -/
private theorem setAverage_euclideanSq_sub_le_of_isMaximizer {L : Lagrangian d Λ K} {m : ℕ}
    {q c : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d} (hK : 0 ≤ K)
    (hu : L.IsMaximizer (triadicCube d m) q u g) :
    ⨍ x in triadicCube d m, euclideanSq (g x - c) ≤
      8 * (K + euclideanNorm q + euclideanNorm c) ^ 2 := by
  have hU0 := volume_triadicCube_ne_zero d m
  have hUt := volume_triadicCube_ne_top d m
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d m)) :=
    isFiniteMeasure_restrict.mpr hUt
  have hpos : 0 < volume.real (triadicCube d m) := ENNReal.toReal_pos hU0 hUt
  have hg : MemLp g 2 (volume.restrict (triadicCube d m)) := hu.1.2.1
  have h1 : Integrable (fun x => euclideanSq (g x - c)) (volume.restrict (triadicCube d m)) := by
    simp only [euclideanSq, dot, ← sq, Pi.sub_apply]
    exact integrable_finsetSum _ fun i _ =>
      ((MemLp.eval hg i).sub (memLp_const _)).integrable_sq
  have h2 : Integrable (fun x => euclideanSq (g x)) (volume.restrict (triadicCube d m)) := by
    simp only [euclideanSq, dot, ← sq]
    exact integrable_finsetSum _ fun i _ => (MemLp.eval hg i).integrable_sq
  have hE := hu.setAverage_euclideanSq_le hU0 hUt
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos] at hE
  have hle := integral_mono h1 ((h2.const_mul 2).add (integrable_const (2 * euclideanSq c)))
    fun x => euclideanSq_sub_le_two (g x) c
  simp only [Pi.add_apply] at hle
  rw [integral_add (h2.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul, measureReal_restrict_apply_univ] at hle
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
  have hsq : euclideanNorm c ^ 2 = euclideanSq c := Real.sq_sqrt (euclideanSq_nonneg c)
  have hq := euclideanNorm_nonneg q
  have hn := euclideanNorm_nonneg c
  have hS : 0 ≤ K + euclideanNorm q := by linarith
  have hV := hpos.le
  nlinarith [mul_nonneg hV (mul_nonneg hS hn)]

/-- The defect of `μ*` at scale `k ≤ n + 1` on `□ₙ₊₁` is integrable, with expectation
`Σ_{j=k}^n τⱼ*(q)`. -/
private theorem integral_sum_muStar_partitionCube_sub_succ {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) (q : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), L.muStar (partitionCube k (n + 1 - k) z) q -
        L.muStar (triadicCube d (n + 1)) q) P ∧
    ∫ L, ((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), L.muStar (partitionCube k (n + 1 - k) z) q -
        L.muStar (triadicCube d (n + 1)) q) ∂P = ∑ j ∈ Finset.Ico k (n + 1), tauStar P j q := by
  have h := integral_sum_muStar_partitionCube_sub hP k (n + 1 - k) q
  rwa [Nat.add_sub_cancel' hk] at h

/-- **The expectation of the multiscale estimate for the maximizer, (11.49)**: for every choice
of maximizers `u(·, □ₙ₊₁, q)` of `μ*(□ₙ₊₁, q)`, the expectation of
`⨍_{□ₙ₊₁} |u - c·x - (u - c·x)_{□ₙ₊₁}|²` is at most
`C (K + |q| + |c|)² + C 3ⁿ Σₖ 3ᵏ (Σ_{j=k}^n τⱼ*(q) + var[∇μ*(□ₖ, q)] + |E ∇μ*(□ₖ, q) - c|²)`. -/
theorem exists_integral_centeredMeanSq_sub_dot_le_of_isMaximizer [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ K : ℝ), 0 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ (n : ℕ) (q c : Vec d)
      (u : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
      (∀ L : Lagrangian d Λ K, L.IsMaximizer (triadicCube d (n + 1)) q (u L) (g L)) →
      Integrable (fun L => centeredMeanSq (triadicCube d (n + 1)) fun x => u L x - dot c x) P ∧
      ∫ L, centeredMeanSq (triadicCube d (n + 1)) (fun x => u L x - dot c x) ∂P ≤
        C * (K + euclideanNorm q + euclideanNorm c) ^ 2 +
          C * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
            (∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
              vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
              euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - c)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_centeredMeanSq_sub_dot_le_of_isMaximizer (d := d)
  refine ⟨8 * C₀, by positivity, fun Λ K hK P hP n q c u g hu => ?_⟩
  have := hP.1
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Lagrangian d Λ K → ℝ, ∀ k L, Z k L =
      ((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        L.muStar (partitionCube k (n + 1 - k) z) q - L.muStar (triadicCube d (n + 1)) q) +
      (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q -
          fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P) +
      euclideanSq ((fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P) - c) :=
    ⟨fun k L => _, fun _ _ => rfl⟩
  have hZ : ∀ k ∈ Finset.range (n + 2), Integrable (Z k) P ∧
      ∫ L, Z k L ∂P = ∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
        vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - c) :=
    fun k hk => by
    have h1 := integral_sum_muStar_partitionCube_sub_succ hP n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) q
    have h2 := integral_sum_euclideanSq_gradient_muStar_partitionCube_sub hP k (n + 1 - k) q
    have hZe : Z k = fun L => ((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        L.muStar (partitionCube k (n + 1 - k) z) q - L.muStar (triadicCube d (n + 1)) q) +
      (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        euclideanSq (gradient (L.muStar (partitionCube k (n + 1 - k) z)) q -
          fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P) +
      euclideanSq ((fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P) - c) :=
      funext (hZdef k)
    refine ⟨by rw [hZe]; exact (h1.1.add h2.1).add (integrable_const _), ?_⟩
    simp only [hZdef]
    have e1 := integral_add (h1.1.add h2.1) (integrable_const
      (euclideanSq ((fun i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P) - c)))
    have e2 := integral_add h1.1 h2.1
    simp only [Pi.add_apply] at e1
    rw [e1, e2, h1.2, h2.2, integral_const, probReal_univ, one_smul]
  have hA0 : 0 ≤ (K + euclideanNorm q + euclideanNorm c) ^ 2 := sq_nonneg _
  set A := (K + euclideanNorm q + euclideanNorm c) ^ 2 with hA
  have hGint : Integrable (fun L : Lagrangian d Λ K =>
      C₀ * (8 * A) + C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Z k L) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun k hk =>
      (hZ k hk).1.const_mul _).const_mul _)
  have hbound : ∀ L : Lagrangian d Λ K,
      centeredMeanSq (triadicCube d (n + 1)) (fun x => u L x - dot c x) ≤
      C₀ * (8 * A) + C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Z k L :=
    fun L => by
    have h1 := h₀ Λ K L n q c (fun k i => ∫ L', gradient (L'.muStar (triadicCube d k)) q i ∂P)
      (u L) (g L) (hu L)
    simp only [hZdef]
    have h2 := mul_le_mul_of_nonneg_left
      (setAverage_euclideanSq_sub_le_of_isMaximizer (c := c) hK (hu L)) hC₀
    linarith
  have hF0 : ∀ L : Lagrangian d Λ K,
      0 ≤ centeredMeanSq (triadicCube d (n + 1)) (fun x => u L x - dot c x) := fun L => by
    unfold centeredMeanSq
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (isOpen_triadicCube _).measurableSet fun x _ => sq_nonneg _)
  have hFint := Integrable.mono' hGint
    (measurable_centeredMeanSq_sub_dot_of_isMaximizer (n + 1) q c hu).aestronglyMeasurable
    (ae_of_all _ fun L => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 L)]
      exact hbound L)
  refine ⟨hFint, (integral_mono hFint hGint hbound).trans ?_⟩
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k hk =>
      (hZ k hk).1.const_mul _).const_mul _), integral_const, integral_const_mul,
    integral_finsetSum _ fun k hk => (hZ k hk).1.const_mul _]
  simp only [probReal_univ, one_smul, integral_const_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [(hZ k hk).2]]
  have hR : 0 ≤ C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      (∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
        vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - c)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => tauStar_nonneg hP j q)
        (vecVariance_nonneg _)) (euclideanSq_nonneg _)))
  have e : 8 * C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      (∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
        vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - c)) =
      8 * (C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
      (∑ j ∈ Finset.Ico k (n + 1), tauStar P j q +
        vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) +
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) - c))) := by
    ring
  rw [e]
  nlinarith

end QSH
