import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1014
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition112
import QuantitativeStochasticHomogenization.Ch02.Sec02.Lemma215
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1016Pieces

/-!
# The `Ĥ⁻¹` estimate of the maximizer `S(·, □_{n+1}, X, X*)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, the analogue of Lemma 2.15 for the maximizer `S(·, □_{n+1}, X, X*)` of
(10.20): there are `κ(d) > 0` and `C(d, Λ) < ∞` such that, for every law satisfying (0.10)-(0.11),
every `n ∈ ℕ`, every `X, X* ∈ B₁` and every choice of the maximizers,
`E ‖S - (Ā_n⁻¹ X* - X)‖²_{Ĥ⁻¹(□_{n+1})} ≤ C 3^{2n} (3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ_m)`
(`hatNegativeEstimate_holds`).

The norm of an `ℝ^{2d}`-valued field is the sum of the `Ĥ⁻¹` norms of its two blocks
(`hatNegativeBlockNorm`), and the expectation is the lower integral `∫⁻` of the `[0, ∞]`-valued
square of the norm: the measurability of the `Ĥ⁻¹` norm of a maximizer is not available, and the
proof bounds the square pointwise by an integrable measurable function.

The proof follows Steps 2-3 of the proof of Lemma 2.15, transposed to Section 10.3. The
multiscale Poincaré inequality (Proposition 1.12) bounds the norm by the `L²` norm and the scale
deviations of the components. At the scale `k ≤ n`, the squared averages over the cells `z + □_k`
are bounded (`sum_euclideanSq_vectorAverage_pair_le`) by Lemma 10.13, coercivity of the
representative pairing and the averages of the cell maximizers
(`starMeanSide`). The expectation of the majorant is bounded by `τ_j` through the telescoping of
`E J`, Lemma 10.14 for the variance and the comparison of `Ā_k⁻¹` with `Ā_n⁻¹`
(`blockVecDot_meanVec_sub_le`). The sums over the scales are those of Lemma 2.15.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockMatEntry
  toFullBlockVec toFullBlockMat ofFullBlockMat IsSymmetricBlockMat BlockMatLoewnerLE
  blockVecDot_nonneg)
open _root_.Homogenization.Book.Ch02 (Domain blockMatInv)

variable {d : ℕ} {Λ : ℝ}

/-! ## The statement -/

/-- The `Ĥ⁻¹(U)` norm of the `ℝ^{2d}`-valued field `(S₁ - c₁, S₂ - c₂)`: the sum of the norms of the
two blocks. -/
def hatNegativeBlockNorm (U : Set (Vec d)) (S₁ S₂ : Vec d → Vec d) (c : BlockVec d) : ℝ≥0∞ :=
  vectorHatNegativeSobolevNorm U (fun x => S₁ x - c.1) +
    vectorHatNegativeSobolevNorm U (fun x => S₂ x - c.2)

/-- The vector `Ā_n⁻¹ X* - X`, with `Ā_n = averagedBlockMatrix P □_n`. -/
def averagedMeanVec (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) (X Xs : BlockVec d) :
    BlockVec d :=
  blockMatVecMul (blockMatInv (averagedBlockMatrix P (triadicCubeDomain d n))) Xs - X

/-- **The `Ĥ⁻¹` estimate of `S(·, □_{n+1}, X, X*)`**, the analogue of Lemma 2.15: there is
`κ(d) > 0` such that for every `Λ` there is `C(d, Λ) < ∞` with, for every law satisfying
(0.10)-(0.11), every `n ∈ ℕ`, every `X, X* ∈ B₁` and every choice of the maximizers
`S(·, □_{n+1}, X, X*) = (S₁, S₂)` of (10.20),
`E ‖S - (Ā_n⁻¹ X* - X)‖²_{Ĥ⁻¹(□_{n+1})} ≤ C 3^{2n} (3^{-κn} + Σ_{m=0}^n 3^{-κ(n-m)} τ_m)`, the
expectation being the lower integral of the `[0, ∞]`-valued square of the norm
(`hatNegativeBlockNorm`, the sum of the norms of the two blocks). -/
def hatNegativeEstimate_statement (d : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ n : ℕ, ∀ X ∈ blockUnitBall d, ∀ Xs ∈ blockUnitBall d,
      ∀ S₁ S₂ : GeneralCoefficientField d Λ → Vec d → Vec d,
        (∀ a : GeneralCoefficientField d Λ,
          a.IsResponseMaximizer (triadicCube d (n + 1)) X.1 X.2 Xs.1 Xs.2 (S₁ a) (S₂ a)) →
        ∫⁻ a, hatNegativeBlockNorm (triadicCube d (n + 1)) (S₁ a) (S₂ a)
            (averagedMeanVec P n X Xs) ^ 2 ∂P ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1),
              (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m))

/-! ## The cells of the partition as domains -/

/-- The cell `z_k + □_n` of the partition of `□_{n+r}` as a domain. -/
def partitionDomain (d n r : ℕ) (k : Fin d → Fin (3 ^ r)) : Domain d :=
  shiftDomain (triadicCubeDomain d n) (latticeShift (partitionCenter n r k))

theorem coe_partitionDomain (n r : ℕ) (k : Fin d → Fin (3 ^ r)) :
    ((partitionDomain d n r k : Domain d) : Set (Vec d)) = partitionCube n r k := by
  ext x
  exact _root_.Homogenization.mem_translateSet_iff_sub_mem
    (z := latticeShift (partitionCenter n r k)) (U := triadicCube d n)

theorem sum_weight_mul_const {r : ℕ} {w : ℝ} (hw : w = 1 / ((3 : ℝ) ^ r) ^ d) (q : ℝ) :
    ∑ _z : Fin d → Fin (3 ^ r), w * q = q := by
  subst hw
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_comm (Fintype.card (Fin d → Fin (3 ^ r)) : ℝ) (1 / ((3 : ℝ) ^ r) ^ d),
    partition_weight_mul_card, one_mul]

/-! ## Elementary inequalities -/

theorem sq_sum_three_pow_sqrt_le_range (m : ℕ) (Y : ℕ → ℝ) (hY : ∀ k, 0 ≤ Y k) :
    (∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (Y k)) ^ 2 ≤
      (3 : ℝ) ^ m / 2 * ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Y k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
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

theorem scalarRms_sq (Q : Set (Vec d)) (f : Vec d → ℝ) :
    scalarRms volume Q f ^ 2 = ⨍ x in Q, f x ^ 2 := by
  unfold scalarRms
  rw [Real.sq_sqrt]
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)

theorem setAverage_euclideanSq_eq_sum {Q : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict Q)) :
    ⨍ x in Q, euclideanSq (G x) = ∑ i, ⨍ x in Q, G x i ^ 2 := by
  have hint : ∀ i, Integrable (fun x => G x i ^ 2) (volume.restrict Q) := fun i =>
    (MemLp.eval hG i).integrable_sq
  rw [setAverage_eq, smul_eq_mul]
  simp only [euclideanSq, dot, ← sq]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [setAverage_eq, smul_eq_mul]

theorem setAverage_euclideanSq_sub_const_le {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict Q)) (c : Vec d) :
    ⨍ x in Q, euclideanSq (G x - c) ≤ 2 * (⨍ x in Q, euclideanSq (G x)) + 2 * euclideanSq c := by
  have := isFiniteMeasure_restrict.mpr hQ
  have hi1 : Integrable (fun x => euclideanSq (G x - c)) (volume.restrict Q) :=
    integrable_euclideanSq_of_memLp (hG.sub (memLp_const c))
  have hi2 : Integrable (fun x => 2 * euclideanSq (G x) + 2 * euclideanSq c)
      (volume.restrict Q) :=
    ((integrable_euclideanSq_of_memLp hG).const_mul 2).add (integrable_const _)
  have hmono : ⨍ x in Q, euclideanSq (G x - c) ≤
      ⨍ x in Q, (2 * euclideanSq (G x) + 2 * euclideanSq c) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono hi1 hi2 fun x =>
      euclideanSq_sub_le_two (G x) c) (inv_nonneg.mpr measureReal_nonneg)
  have hsplit : ⨍ x in Q, (2 * euclideanSq (G x) + 2 * euclideanSq c) =
      2 * (⨍ x in Q, euclideanSq (G x)) + 2 * euclideanSq c := by
    have hV : volume.real Q ≠ 0 := (ENNReal.toReal_pos hQ0 hQ).ne'
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      integral_add ((integrable_euclideanSq_of_memLp hG).const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    field_simp
  rw [hsplit] at hmono
  exact hmono

theorem abs_integral_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ} (hf : Integrable f P) (hb : ∀ a, |f a| ≤ B) :
    |∫ a, f a ∂P| ≤ B := by
  rw [abs_le]
  have h1 := integral_mono (integrable_const (μ := P) (-B)) hf fun a => (abs_le.mp (hb a)).1
  have h2 := integral_mono hf (integrable_const (μ := P) B) fun a => (abs_le.mp (hb a)).2
  rw [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

theorem integral_euclideanSq_sub_eq_vecVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Vec d} (hZ : ∀ i, MemLp (fun a => Z a i) 2 P) {m : Vec d}
    (hm : ∀ i, ∫ a, Z a i ∂P = m i) :
    ∫ a, euclideanSq (Z a - m) ∂P = vecVariance P Z := by
  unfold vecVariance
  simp only [hm]
  simp only [euclideanSq, dot, Pi.sub_apply, ← sq]
  exact integral_finsetSum _ fun i _ => ((hZ i).sub (memLp_const (m i))).integrable_sq

/-! ## Step 1: Proposition 1.12 for the components -/

/-- The scale term `3^{-d(n+1-k)} Σ_z ((G_j)_{z + □_k})²` of Proposition 1.12. -/
def hatScaleTerm (n k : ℕ) (G : Vec d → Vec d) (j : Fin d) : ℝ :=
  1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
    (⨍ x in partitionCube k (n + 1 - k) z, G x j) ^ 2

theorem hatScaleTerm_nonneg (n k : ℕ) (G : Vec d → Vec d) (j : Fin d) :
    0 ≤ hatScaleTerm n k G j :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The bound of Proposition 1.12 on `□_{n+1}` for the component `j` of `G`. -/
def hatTerm (C₁ : ℝ) (n : ℕ) (G : Vec d → Vec d) (j : Fin d) : ℝ :=
  C₁ * scalarRms volume (triadicCube d (n + 1)) (fun x => G x j) +
    C₁ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * Real.sqrt (hatScaleTerm n k G j)

/-- The bound of Proposition 1.12 for the vector field `G`: the sum over the components. -/
def hatBound (C₁ : ℝ) (n : ℕ) (G : Vec d → Vec d) : ℝ :=
  ∑ j : Fin d, hatTerm C₁ n G j

theorem hatTerm_nonneg {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (n : ℕ) (G : Vec d → Vec d) (j : Fin d) :
    0 ≤ hatTerm C₁ n G j :=
  add_nonneg (mul_nonneg hC₁ (scalarRms_nonneg _ _))
    (mul_nonneg hC₁ (Finset.sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)))

theorem hatBound_nonneg {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (n : ℕ) (G : Vec d → Vec d) :
    0 ≤ hatBound C₁ n G :=
  Finset.sum_nonneg fun j _ => hatTerm_nonneg hC₁ n G j

theorem vectorHatNegativeSobolevNorm_le_hatBound {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (h112 : ∀ (m : ℕ) (f : Vec d → ℝ), MemLp f 2 (volume.restrict (triadicCube d m)) →
      hatNegativeSobolevNorm (triadicCube d m) f ≤
        ENNReal.ofReal (C₁ * scalarRms volume (triadicCube d m) f +
          C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            Real.sqrt (1 / ((3 : ℝ) ^ (m - n)) ^ d *
              ∑ k : Fin d → Fin (3 ^ (m - n)), (⨍ x in partitionCube n (m - n) k, f x) ^ 2)))
    (n : ℕ) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict (triadicCube d (n + 1)))) :
    vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) G ≤
      ENNReal.ofReal (hatBound C₁ n G) := by
  unfold vectorHatNegativeSobolevNorm hatBound
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hatTerm_nonneg hC₁ n G j]
  exact Finset.sum_le_sum fun j _ => h112 (n + 1) (fun x => G x j) (MemLp.eval hG j)

theorem sum_hatScaleTerm_eq (n k : ℕ) (G : Vec d → Vec d) :
    ∑ j : Fin d, hatScaleTerm n k G j = scaleDeviation n k G := by
  unfold hatScaleTerm scaleDeviation
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [euclideanSq, dot, vectorAverage, ← sq]

theorem sq_add_le_aux {C r T s L Sg : ℝ} (hr : r ^ 2 = L) (hT : T ^ 2 ≤ s / 2 * Sg) :
    (C * r + C * T) ^ 2 ≤ 2 * C ^ 2 * L + C ^ 2 * s * Sg := by
  have h1 := mul_le_mul_of_nonneg_left hT (sq_nonneg C)
  rw [← hr]
  nlinarith [sq_nonneg (C * r - C * T), h1]

theorem hatBound_sq_le {C₁ : ℝ} (n : ℕ) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict (triadicCube d (n + 1)))) :
    hatBound C₁ n G ^ 2 ≤ (d : ℝ) * (2 * C₁ ^ 2 * (⨍ x in triadicCube d (n + 1), euclideanSq (G x)) +
      C₁ ^ 2 * (3 : ℝ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1),
        (3 : ℝ) ^ k * scaleDeviation n k G) := by
  have hterm : ∀ j : Fin d, hatTerm C₁ n G j ^ 2 ≤
      2 * C₁ ^ 2 * (⨍ x in triadicCube d (n + 1), G x j ^ 2) +
        C₁ ^ 2 * (3 : ℝ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1),
          (3 : ℝ) ^ k * hatScaleTerm n k G j := by
    intro j
    have hT := sq_sum_three_pow_sqrt_le_range (n + 1) (fun k => hatScaleTerm n k G j)
      fun k => hatScaleTerm_nonneg n k G j
    have hr := scalarRms_sq (triadicCube d (n + 1)) (fun x => G x j)
    have h := sq_add_le_aux (C := C₁) hr hT
    unfold hatTerm
    exact h
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => hatTerm C₁ n G j)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  unfold hatBound
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j)
    (Nat.cast_nonneg d)).trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum, setAverage_euclideanSq_eq_sum hG]
  · rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_hatScaleTerm_eq]

/-- **Step 1, pointwise**: the square of the `Ĥ⁻¹(□_{n+1})` norm of `(S₁ - c₁, S₂ - c₂)` is bounded
by the `L²` norms and the scale deviations of the two blocks. -/
theorem hatNegativeBlockNorm_sq_le {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (h112 : ∀ (m : ℕ) (f : Vec d → ℝ), MemLp f 2 (volume.restrict (triadicCube d m)) →
      hatNegativeSobolevNorm (triadicCube d m) f ≤
        ENNReal.ofReal (C₁ * scalarRms volume (triadicCube d m) f +
          C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
            Real.sqrt (1 / ((3 : ℝ) ^ (m - n)) ^ d *
              ∑ k : Fin d → Fin (3 ^ (m - n)), (⨍ x in partitionCube n (m - n) k, f x) ^ 2)))
    (n : ℕ) (c : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d (n + 1))))
    (hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d (n + 1)))) :
    hatNegativeBlockNorm (triadicCube d (n + 1)) S₁ S₂ c ^ 2 ≤
      ENNReal.ofReal (2 * (d : ℝ) * (2 * C₁ ^ 2 *
          ((⨍ x in triadicCube d (n + 1), euclideanSq (S₁ x - c.1)) +
            ⨍ x in triadicCube d (n + 1), euclideanSq (S₂ x - c.2)) +
        C₁ ^ 2 * (3 : ℝ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
          (scaleDeviation n k (fun x => S₁ x - c.1) +
            scaleDeviation n k (fun x => S₂ x - c.2)))) := by
  have : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d (n + 1))
  have hG₁ : MemLp (fun x => S₁ x - c.1) 2 (volume.restrict (triadicCube d (n + 1))) :=
    hS₁.sub (memLp_const c.1)
  have hG₂ : MemLp (fun x => S₂ x - c.2) 2 (volume.restrict (triadicCube d (n + 1))) :=
    hS₂.sub (memLp_const c.2)
  have hN : hatNegativeBlockNorm (triadicCube d (n + 1)) S₁ S₂ c ≤
      ENNReal.ofReal (hatBound C₁ n (fun x => S₁ x - c.1) + hatBound C₁ n (fun x => S₂ x - c.2)) := by
    rw [ENNReal.ofReal_add (hatBound_nonneg hC₁ n _) (hatBound_nonneg hC₁ n _)]
    exact add_le_add (vectorHatNegativeSobolevNorm_le_hatBound hC₁ h112 n hG₁)
      (vectorHatNegativeSobolevNorm_le_hatBound hC₁ h112 n hG₂)
  have hA0 := add_nonneg (hatBound_nonneg hC₁ n (fun x => S₁ x - c.1))
    (hatBound_nonneg hC₁ n (fun x => S₂ x - c.2))
  have hB₁ := hatBound_sq_le (C₁ := C₁) n hG₁
  have hB₂ := hatBound_sq_le (C₁ := C₁) n hG₂
  have hsplit : ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
      (scaleDeviation n k (fun x => S₁ x - c.1) + scaleDeviation n k (fun x => S₂ x - c.2)) =
      ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * scaleDeviation n k (fun x => S₁ x - c.1) +
        ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * scaleDeviation n k (fun x => S₂ x - c.2) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  calc hatNegativeBlockNorm (triadicCube d (n + 1)) S₁ S₂ c ^ 2
      ≤ (ENNReal.ofReal (hatBound C₁ n (fun x => S₁ x - c.1) +
          hatBound C₁ n (fun x => S₂ x - c.2))) ^ 2 := pow_le_pow_left' hN 2
    _ = ENNReal.ofReal ((hatBound C₁ n (fun x => S₁ x - c.1) +
          hatBound C₁ n (fun x => S₂ x - c.2)) ^ 2) := (ENNReal.ofReal_pow hA0 2).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        nlinarith [sq_nonneg (hatBound C₁ n (fun x => S₁ x - c.1) -
          hatBound C₁ n (fun x => S₂ x - c.2))])

/-! ## The averages of the maximizer and their expectations -/

/-- The vector `E[A*(D)⁻¹] X* - X`: the expectation of the average of the maximizer
`S(·, D, X, X*)`. -/
def meanVec (P : Measure (GeneralCoefficientField d Λ)) (D : Domain d) (X Xs : BlockVec d) :
    BlockVec d :=
  blockMatVecMul (expectedBlockMat P fun a => a.coarseStarInv D) Xs - X

theorem starMeanSide_true_apply (a : GeneralCoefficientField d Λ) (D : Domain d)
    (X Xs : BlockVec d) (i : Fin d) :
    starMeanSide a D X Xs true i = (blockMatVecMul (a.coarseStarInv D) Xs).1 i - X.1 i :=
  (congrArg (fun t => t - toFullBlockVec X (Sum.inl i))
    (toFullBlockVec_blockMatVecMul_apply (a.coarseStarInv D) Xs (Sum.inl i))).symm

theorem starMeanSide_false_apply (a : GeneralCoefficientField d Λ) (D : Domain d)
    (X Xs : BlockVec d) (i : Fin d) :
    starMeanSide a D X Xs false i = (blockMatVecMul (a.coarseStarInv D) Xs).2 i - X.2 i :=
  (congrArg (fun t => t - toFullBlockVec X (Sum.inr i))
    (toFullBlockVec_blockMatVecMul_apply (a.coarseStarInv D) Xs (Sum.inr i))).symm

theorem integral_starMeanSide_true {P : Measure (GeneralCoefficientField d Λ)}
    [IsProbabilityMeasure P] (D : Domain d) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) (i : Fin d) :
    ∫ a, starMeanSide a D X Xs true i ∂P = (meanVec P D X Xs).1 i := by
  have h := blockMatVecMul_expectedBlockMat (P := P) (M := fun a => a.coarseStarInv D)
    (integrable_blockMatEntry_coarseStarInv D) Xs
  have h1 : (meanVec P D X Xs).1 i =
      (∫ a, (blockMatVecMul (a.coarseStarInv D) Xs).1 i ∂P) - X.1 i := by
    simp only [meanVec, Prod.fst_sub, Pi.sub_apply, h]
  rw [h1]
  have hf : Integrable (fun a : GeneralCoefficientField d Λ =>
      (blockMatVecMul (a.coarseStarInv D) Xs).1 i) P := by
    have h2 := (memLp_starMeanSide (P := P) D hX hXs true i).integrable one_le_two
    have e : (fun a : GeneralCoefficientField d Λ => (blockMatVecMul (a.coarseStarInv D) Xs).1 i) =
        fun a => starMeanSide a D X Xs true i + X.1 i := funext fun a => by
      rw [starMeanSide_true_apply]
      ring
    rw [e]
    exact h2.add (integrable_const _)
  simp only [starMeanSide_true_apply]
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]

theorem integral_starMeanSide_false {P : Measure (GeneralCoefficientField d Λ)}
    [IsProbabilityMeasure P] (D : Domain d) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) (i : Fin d) :
    ∫ a, starMeanSide a D X Xs false i ∂P = (meanVec P D X Xs).2 i := by
  have h := blockMatVecMul_expectedBlockMat (P := P) (M := fun a => a.coarseStarInv D)
    (integrable_blockMatEntry_coarseStarInv D) Xs
  have h1 : (meanVec P D X Xs).2 i =
      (∫ a, (blockMatVecMul (a.coarseStarInv D) Xs).2 i ∂P) - X.2 i := by
    simp only [meanVec, Prod.snd_sub, Pi.sub_apply, h]
  rw [h1]
  have hf : Integrable (fun a : GeneralCoefficientField d Λ =>
      (blockMatVecMul (a.coarseStarInv D) Xs).2 i) P := by
    have h2 := (memLp_starMeanSide (P := P) D hX hXs false i).integrable one_le_two
    have e : (fun a : GeneralCoefficientField d Λ => (blockMatVecMul (a.coarseStarInv D) Xs).2 i) =
        fun a => starMeanSide a D X Xs false i + X.2 i := funext fun a => by
      rw [starMeanSide_false_apply]
      ring
    rw [e]
    exact h2.add (integrable_const _)
  simp only [starMeanSide_false_apply]
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]

/-- The coordinates of `E[A*(D)⁻¹] X* - X` are bounded by `starMeanBound`. -/
theorem abs_meanVec_le {P : Measure (GeneralCoefficientField d Λ)} [IsProbabilityMeasure P]
    (D : Domain d) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d)
    (i : Fin d) :
    |(meanVec P D X Xs).1 i| ≤ starMeanBound d Λ ∧ |(meanVec P D X Xs).2 i| ≤ starMeanBound d Λ := by
  constructor
  · rw [← integral_starMeanSide_true (P := P) D hX hXs i]
    exact abs_integral_le_of_abs_le
      ((memLp_starMeanSide (P := P) D hX hXs true i).integrable one_le_two)
      fun a => abs_meanCoord_le a D hX hXs (coordOf true i)
  · rw [← integral_starMeanSide_false (P := P) D hX hXs i]
    exact abs_integral_le_of_abs_le
      ((memLp_starMeanSide (P := P) D hX hXs false i).integrable one_le_two)
      fun a => abs_meanCoord_le a D hX hXs (coordOf false i)

/-- `Ā_n⁻¹ X* - X` is `E[A*(□_n)⁻¹] X* - X`. -/
theorem averagedMeanVec_eq {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (n : ℕ) (X Xs : BlockVec d) :
    averagedMeanVec P n X Xs = meanVec P (triadicCubeDomain d n) X Xs := by
  have : IsProbabilityMeasure P := hP.1
  have hsym : IsSymmetricBlockMat
      (expectedBlockMat P fun a => a.coarseStarInv (triadicCubeDomain d n)) :=
    isSymmetricBlockMat_expectedBlockMat fun a => a.isSymmetricBlockMat_coarseStarInv _
  obtain ⟨hdet, -, -⟩ := blockMatInv_quad_bounds_of_inv_le hsym (one_le_blockBoundConst Λ)
    (fun X => expectedBlockMat_coarseStarInv_quad_bounds (triadicCubeDomain d n) X)
  unfold averagedMeanVec meanVec averagedBlockMatrix
  rw [blockMatInv_blockMatInv hdet]

/-- `Var` of the two blocks of the averages of the maximizers is bounded by Lemma 10.14. -/
theorem pairVariance_le_of_holds {P : Measure (GeneralCoefficientField d Λ)} {κ₀ C₀ : ℝ}
    {X Xs : BlockVec d}
    (h : ∀ (m : ℕ) (S₁ S₂ : GeneralCoefficientField d Λ → Vec d → Vec d),
      (∀ a : GeneralCoefficientField d Λ,
        a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 (S₁ a) (S₂ a)) →
      (∀ i, Integrable (fun a => ⨍ x in triadicCube d m, S₁ a x i) P) ∧
      (∀ i, Integrable (fun a => ⨍ x in triadicCube d m, S₂ a x i) P) ∧
      vecVariance P (fun a i => ⨍ x in triadicCube d m, S₁ a x i) +
          vecVariance P (fun a i => ⨍ x in triadicCube d m, S₂ a x i) ≤
        C₀ * (3 : ℝ) ^ (-(κ₀ * m)) + C₀ * ∑ n ∈ Finset.range (m + 1),
          (3 : ℝ) ^ (-(κ₀ * ((m : ℝ) - n))) * blockSubadditivityDefect P n)
    (m : ℕ) :
    pairVariance P (triadicCubeDomain d m) X Xs ≤
      C₀ * (3 : ℝ) ^ (-(κ₀ * m)) + C₀ * ∑ n ∈ Finset.range (m + 1),
        (3 : ℝ) ^ (-(κ₀ * ((m : ℝ) - n))) * blockSubadditivityDefect P n := by
  choose T₁ T₂ hT using fun a : GeneralCoefficientField d Λ =>
    a.exists_isResponseMaximizer (triadicCubeDomain d m) X.1 X.2 Xs.1 Xs.2
  have h' := (h m T₁ T₂ hT).2.2
  have e1 : (fun a i => ⨍ x in triadicCube d m, T₁ a x i) =
      fun a => starMeanSide a (triadicCubeDomain d m) X Xs true := funext fun a => funext fun i =>
    setAverage_fst_eq a (triadicCubeDomain d m) (U := triadicCube d m) rfl X Xs (hT a) i
  have e2 : (fun a i => ⨍ x in triadicCube d m, T₂ a x i) =
      fun a => starMeanSide a (triadicCubeDomain d m) X Xs false := funext fun a => funext fun i =>
    setAverage_snd_eq a (triadicCubeDomain d m) (U := triadicCube d m) rfl X Xs (hT a) i
  rw [e1, e2] at h'
  exact h'

/-! ## Telescoping of `E J` and the comparison of `Ā_k⁻¹` with `Ā_n⁻¹` -/

/-- `E J(□_k, X, X*) - E J(□_{k+r}, X, X*) ≤ Σ_{j=k}^{k+r-1} τ_j` for `X, X* ∈ B₁`. -/
theorem integral_blockJ_sub_le_sum {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) (k r : ℕ) :
    ∫ a, a.blockJ (triadicCube d k) X Xs ∂P - ∫ a, a.blockJ (triadicCube d (k + r)) X Xs ∂P ≤
      ∑ j ∈ Finset.Ico k (k + r), blockSubadditivityDefect P j := by
  induction r with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hτ : ∫ a, a.blockJ (triadicCube d (k + j)) X Xs ∂P -
        ∫ a, a.blockJ (triadicCube d (k + j + 1)) X Xs ∂P ≤ blockSubadditivityDefect P (k + j) :=
      le_ciSup (bddAbove_blockSubadditivityDefect hP (k + j))
        ((⟨X, hX⟩, ⟨Xs, hXs⟩) : blockUnitBall d × blockUnitBall d)
    linarith

theorem expectedCoarseStarInv_loewner_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {k n : ℕ} (hkn : k ≤ n) :
    BlockMatLoewnerLE (expectedCoarseStarInv P n) (expectedCoarseStarInv P k) := by
  induction n, hkn using Nat.le_induction with
  | base => exact _root_.Homogenization.BlockMatLoewnerLE.refl _
  | succ m _ ih => exact (expectedCoarseStarInv_loewner_succ_le hP m).trans ih

/-- **Stationarity of the averages on the cells**: the expectation of the average of the
maximizer on a cell `z + □_k` of the partition of `□_{k+r}` is the expectation of its average on
`□_k`. -/
theorem integral_starMeanSide_partitionDomain {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (k r : ℕ) (z : Fin d → Fin (3 ^ r)) (X Xs : BlockVec d)
    (b : Bool) (i : Fin d) :
    ∫ a, starMeanSide a (partitionDomain d k r z) X Xs b i ∂P =
      ∫ a, starMeanSide a (triadicCubeDomain d k) X Xs b i ∂P := by
  have h := (identDistrib_comp_translate hP
    (measurable_starMeanSide_apply (triadicCubeDomain d k) X Xs b i)
    (partitionCenter k r z)).integral_eq
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact (congrFun (starMeanSide_translate a (latticeShift (partitionCenter k r z))
    (triadicCubeDomain d k) X Xs b) i).symm

/-- Jensen's inequality for the uniform average over the cells of the partition, for vectors:
if `v_i = Σ_z w Y_z,i` with `w = 3^{-dr}`, then `|v|² ≤ Σ_z w |Y_z|²`. -/
theorem euclideanSq_le_sum_weight_of_apply {r : ℕ} {w : ℝ} (hw : w = 1 / ((3 : ℝ) ^ r) ^ d)
    {v : Vec d} {Y : (Fin d → Fin (3 ^ r)) → Vec d} (hv : ∀ i, v i = ∑ z, w * Y z i) :
    euclideanSq v ≤ ∑ z, w * euclideanSq (Y z) := by
  unfold euclideanSq dot
  calc ∑ i, v i * v i = ∑ i, (∑ z, w * Y z i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hv i, sq]
    _ ≤ ∑ i, ∑ z, w * Y z i ^ 2 := Finset.sum_le_sum fun i _ => by
        subst hw
        exact sq_sum_partition_le r (fun z => Y z i)
    _ = ∑ z, w * ∑ i, Y z i * Y z i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        simp only [sq]

/-- **The second and third lines of (2.44) on the partition of `□_{k+r}`**, for blocks: with
`w = 3^{-dr}` and `M(D) = A*(D)⁻¹X* - X` the average of the maximizer `S(·, D, X, X*)` on `D`
(Lemma 10.10), `|M(□_{k+r}) - w Σ_z M(z + □_k)|² ≤ w Σ_z |⨍_{z+□_k} (S(·, □_{k+r}) - S(·, z + □_k))|²`
(Jensen's inequality over the cells) `≤ 2 C (w Σ_z J(z + □_k) - J(□_{k+r}))` (Jensen's inequality on
each cell, the coercivity of the representative pairing and Lemma 10.13), summed over the two
blocks. -/
theorem euclideanSq_starMeanSide_sub_le_partition (a : GeneralCoefficientField d Λ) (k r : ℕ)
    (X Xs : BlockVec d) :
    euclideanSq (starMeanSide a (triadicCubeDomain d (k + r)) X Xs true -
        ∑ z : Fin d → Fin (3 ^ r), (1 / ((3 : ℝ) ^ r) ^ d) •
          starMeanSide a (partitionDomain d k r z) X Xs true) +
      euclideanSq (starMeanSide a (triadicCubeDomain d (k + r)) X Xs false -
        ∑ z : Fin d → Fin (3 ^ r), (1 / ((3 : ℝ) ^ r) ^ d) •
          starMeanSide a (partitionDomain d k r z) X Xs false) ≤
      2 * blockBoundConst Λ * (∑ z : Fin d → Fin (3 ^ r), 1 / ((3 : ℝ) ^ r) ^ d *
          a.blockJ (partitionCube k r z) X Xs - a.blockJ (triadicCube d (k + r)) X Xs) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((3 : ℝ) ^ r) ^ d := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hUfin : volume (triadicCube d (k + r)) ≠ ⊤ := volume_triadicCube_ne_top d (k + r)
  have : IsFiniteMeasure (volume.restrict (triadicCube d (k + r))) :=
    isFiniteMeasure_restrict.mpr hUfin
  -- the maximizers on `□_{k+r}` and on the cells
  obtain ⟨S₁, S₂, hS⟩ :=
    a.exists_isResponseMaximizer (triadicCubeDomain d (k + r)) X.1 X.2 Xs.1 Xs.2
  have hSU : a.IsResponseMaximizer (triadicCube d (k + r)) X.1 X.2 Xs.1 Xs.2 S₁ S₂ := hS
  choose T₁ T₂ hT using fun z : Fin d → Fin (3 ^ r) =>
    a.exists_isResponseMaximizer (partitionDomain d k r z) X.1 X.2 Xs.1 Xs.2
  have hT' : ∀ z, a.IsResponseMaximizer (partitionCube k r z) X.1 X.2 Xs.1 Xs.2 (T₁ z) (T₂ z) :=
    fun z => by
      have h := hT z
      rwa [coe_partitionDomain] at h
  -- Lemma 10.13 on the partition
  have hdisj : Pairwise (Function.onFun Disjoint fun z : Fin d → Fin (3 ^ r) =>
      ((partitionDomain d k r z : Domain d) : Set (Vec d))) := by
    intro z z' hzz'
    have h := pairwise_disjoint_partitionCube (d := d) k r hzz'
    simpa only [Function.onFun, coe_partitionDomain] using h
  have hsub : ∀ z : Fin d → Fin (3 ^ r), ((partitionDomain d k r z : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d)) := fun z => by
    rw [coe_partitionDomain, coe_triadicCubeDomain]
    exact partitionCube_subset k r z
  have hcover : volume (((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d)) \
      ⋃ z : Fin d → Fin (3 ^ r), ((partitionDomain d k r z : Domain d) : Set (Vec d))) = 0 := by
    simp only [coe_partitionDomain, coe_triadicCubeDomain]
    exact volume_triadicCube_diff_partitionCube k r
  have h13 := a.lemma_10_13 (triadicCubeDomain d (k + r)) (partitionDomain d k r) hdisj hsub
    hcover hS hT
  simp only [coe_partitionDomain, coe_triadicCubeDomain, volumeReal_partitionCube_div] at h13
  rw [← hw] at h13
  have hJ13 : ∑ z : Fin d → Fin (3 ^ r), w * ⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
        (S₂ x - T₂ z x) =
      ∑ z : Fin d → Fin (3 ^ r), w * (a.blockJ (partitionCube k r z) X Xs -
        a.blockJ (triadicCube d (k + r)) X Xs) := h13
  -- integrability on the cells
  have hQfin : ∀ z : Fin d → Fin (3 ^ r), volume (partitionCube k r z) ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top hUfin (measure_mono (partitionCube_subset k r z))
  have hQ0 : ∀ z : Fin d → Fin (3 ^ r), volume (partitionCube k r z) ≠ 0 := fun z =>
    ((isOpen_partitionCube k r z).measure_pos volume (partitionCube_nonempty k r z)).ne'
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d (k + r))) := hSU.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d (k + r))) := hSU.1.2.1.1
  have hSk₁ : ∀ z : Fin d → Fin (3 ^ r), MemLp S₁ 2 (volume.restrict (partitionCube k r z)) :=
    fun z => hS₁.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)
  have hSk₂ : ∀ z : Fin d → Fin (3 ^ r), MemLp S₂ 2 (volume.restrict (partitionCube k r z)) :=
    fun z => hS₂.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)
  have hT₁ : ∀ z : Fin d → Fin (3 ^ r), MemLp (T₁ z) 2 (volume.restrict (partitionCube k r z)) :=
    fun z => (hT' z).1.1.1
  have hT₂ : ∀ z : Fin d → Fin (3 ^ r), MemLp (T₂ z) 2 (volume.restrict (partitionCube k r z)) :=
    fun z => (hT' z).1.2.1.1
  -- the average over `□_{k+r}` is the weighted sum of the averages over the cells
  have hcoord : ∀ (G : Vec d → Vec d) (K : (Fin d → Fin (3 ^ r)) → Vec d → Vec d)
      (b : Bool), MemLp G 2 (volume.restrict (triadicCube d (k + r))) →
      (∀ z, MemLp (K z) 2 (volume.restrict (partitionCube k r z))) →
      (∀ i, ⨍ x in triadicCube d (k + r), G x i =
        starMeanSide a (triadicCubeDomain d (k + r)) X Xs b i) →
      (∀ z i, ⨍ x in partitionCube k r z, K z x i =
        starMeanSide a (partitionDomain d k r z) X Xs b i) →
      ∀ i, (starMeanSide a (triadicCubeDomain d (k + r)) X Xs b -
          ∑ z : Fin d → Fin (3 ^ r), w • starMeanSide a (partitionDomain d k r z) X Xs b) i =
        ∑ z : Fin d → Fin (3 ^ r), w * (fun i => ⨍ x in partitionCube k r z, (G x i - K z x i)) i := by
    intro G K b hG hK hGa hKa i
    have hGi : IntegrableOn (fun x => G x i) (triadicCube d (k + r)) volume :=
      (hG.eval i).integrable one_le_two
    rw [Pi.sub_apply, Finset.sum_apply, ← hGa i,
      setAverage_eq_sum_of_partition hUfin (isOpen_partitionCube k r)
        (pairwise_disjoint_partitionCube k r) (partitionCube_subset k r)
        (volume_triadicCube_diff_partitionCube k r) hGi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : IsFiniteMeasure (volume.restrict (partitionCube k r z)) :=
      isFiniteMeasure_restrict.mpr (hQfin z)
    have hGz : Integrable (fun x => G x i) (volume.restrict (partitionCube k r z)) :=
      ((hG.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)).eval i).integrable
        one_le_two
    have hKz : Integrable (fun x => K z x i) (volume.restrict (partitionCube k r z)) :=
      ((hK z).eval i).integrable one_le_two
    rw [volumeReal_partitionCube_div, ← hw, Pi.smul_apply, smul_eq_mul, ← hKa z i, ← mul_sub]
    congr 1
    show (⨍ x in partitionCube k r z, G x i) - (⨍ x in partitionCube k r z, K z x i) =
      ⨍ x in partitionCube k r z, (G x i - K z x i)
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub hGz hKz, smul_sub]
  have h1 := euclideanSq_le_sum_weight_of_apply hw (hcoord S₁ T₁ true hS₁ hT₁
    (fun i => setAverage_fst_eq a (triadicCubeDomain d (k + r)) (U := triadicCube d (k + r)) rfl X Xs
      hSU i)
    (fun z i => setAverage_fst_eq a (partitionDomain d k r z) (U := partitionCube k r z)
      (coe_partitionDomain k r z) X Xs (hT' z) i))
  have h2 := euclideanSq_le_sum_weight_of_apply hw (hcoord S₂ T₂ false hS₂ hT₂
    (fun i => setAverage_snd_eq a (triadicCubeDomain d (k + r)) (U := triadicCube d (k + r)) rfl X Xs
      hSU i)
    (fun z i => setAverage_snd_eq a (partitionDomain d k r z) (U := partitionCube k r z)
      (coe_partitionDomain k r z) X Xs (hT' z) i))
  -- Jensen on each cell, coercivity and Lemma 10.13
  have hpair : ∀ z : Fin d → Fin (3 ^ r),
      euclideanSq (fun i => ⨍ x in partitionCube k r z, (S₁ x i - T₁ z x i)) +
        euclideanSq (fun i => ⨍ x in partitionCube k r z, (S₂ x i - T₂ z x i)) ≤
      2 * blockBoundConst Λ * ⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
          (S₂ x - T₂ z x) := fun z =>
    euclideanSq_setAverage_pair_le a (hQ0 z) (hQfin z) (hSk₁ z) (hSk₂ z) (hT₁ z) (hT₂ z)
  have hsum : ∑ z : Fin d → Fin (3 ^ r),
      w * euclideanSq (fun i => ⨍ x in partitionCube k r z, (S₁ x i - T₁ z x i)) +
      ∑ z : Fin d → Fin (3 ^ r),
        w * euclideanSq (fun i => ⨍ x in partitionCube k r z, (S₂ x i - T₂ z x i)) ≤
      2 * blockBoundConst Λ * ∑ z : Fin d → Fin (3 ^ r), w * (a.blockJ (partitionCube k r z) X Xs -
        a.blockJ (triadicCube d (k + r)) X Xs) := by
    rw [← Finset.sum_add_distrib, ← hJ13, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hpair z) hw0
  have hJw : ∑ z : Fin d → Fin (3 ^ r), w * (a.blockJ (partitionCube k r z) X Xs -
      a.blockJ (triadicCube d (k + r)) X Xs) =
      ∑ z : Fin d → Fin (3 ^ r), w * a.blockJ (partitionCube k r z) X Xs -
        a.blockJ (triadicCube d (k + r)) X Xs := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sum_weight_mul_const hw]
  rw [hJw] at hsum
  linarith [h1, h2, hsum]

/-- **The analogue of (2.44)** (AKM 4282-4300, carried over to Section 10.3): for `k ≤ n` and
`X* ∈ B₁`, `|(Ā_k⁻¹ - Ā_n⁻¹) X*|² ≤ 2 C Σ_{j=k}^{n-1} τ_j`, with `C = blockBoundConst Λ`. The printed
proof: by stationarity, `Ā_n⁻¹X* - Ā_k⁻¹X*` is the expectation of
`M(□_n) - 3^{-d(n-k)} Σ_z M(z + □_k)`, `M(D) = A*(D)⁻¹X*` the average of the maximizer
`S(·, D, 0, X*)` (Lemma 10.10); Jensen's inequality and Lemma 10.13
(`euclideanSq_starMeanSide_sub_le_partition`) bound its square by
`2 C (E[3^{-d(n-k)} Σ_z J(z + □_k)] - E[J(□_n)]) = 2 C (E[J(□_k)] - E[J(□_n)])` (stationarity), and
the telescoping in `τ_j` concludes. -/
theorem blockVecDot_meanVec_sub_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {k n : ℕ} (hkn : k ≤ n) (X : BlockVec d) {Xs : BlockVec d}
    (hXs : Xs ∈ blockUnitBall d) :
    blockVecDot (meanVec P (triadicCubeDomain d k) X Xs - meanVec P (triadicCubeDomain d n) X Xs)
        (meanVec P (triadicCubeDomain d k) X Xs - meanVec P (triadicCubeDomain d n) X Xs) ≤
      2 * blockBoundConst Λ * ∑ j ∈ Finset.Ico k n, blockSubadditivityDefect P j := by
  have : IsProbabilityMeasure P := hP.1
  have h0 : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((3 : ℝ) ^ r) ^ d := ⟨_, rfl⟩
  -- the difference does not depend on `X`; the print takes `X = 0`
  have hX0 : meanVec P (triadicCubeDomain d k) X Xs - meanVec P (triadicCubeDomain d (k + r)) X Xs =
      meanVec P (triadicCubeDomain d k) 0 Xs - meanVec P (triadicCubeDomain d (k + r)) 0 Xs := by
    unfold meanVec
    abel
  rw [hX0, blockVecDot_self_eq_euclideanSq, Prod.fst_sub, Prod.snd_sub]
  -- `V_b = M(□_{k+r}) - w Σ_z M(z + □_k)` in the block `b`
  set V : Bool → GeneralCoefficientField d Λ → Vec d := fun b a =>
    starMeanSide a (triadicCubeDomain d (k + r)) 0 Xs b -
      ∑ z : Fin d → Fin (3 ^ r), w • starMeanSide a (partitionDomain d k r z) 0 Xs b with hV
  have hVapp : ∀ b a i, V b a i = starMeanSide a (triadicCubeDomain d (k + r)) 0 Xs b i -
      ∑ z : Fin d → Fin (3 ^ r), w * starMeanSide a (partitionDomain d k r z) 0 Xs b i :=
    fun b a i => by simp only [hV, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hVi : ∀ b i, MemLp (fun a => V b a i) 2 P := fun b i => by
    simp only [hVapp]
    exact (memLp_starMeanSide (P := P) _ h0 hXs b i).sub
      (memLp_finsetSum _ fun z _ => (memLp_starMeanSide (P := P) _ h0 hXs b i).const_mul w)
  -- stationarity: `E V_b = M̄(□_{k+r}) - M̄(□_k)`
  have hEV : ∀ (b : Bool) (mk mn : Vec d),
      (∀ i, ∫ a, starMeanSide a (triadicCubeDomain d k) 0 Xs b i ∂P = mk i) →
      (∀ i, ∫ a, starMeanSide a (triadicCubeDomain d (k + r)) 0 Xs b i ∂P = mn i) →
      euclideanSq (mk - mn) ≤ ∫ a, euclideanSq (V b a) ∂P := by
    intro b mk mn hmk hmn
    have hint : ∀ (D : Domain d) i, Integrable (fun a => starMeanSide a D 0 Xs b i) P :=
      fun D i => (memLp_starMeanSide (P := P) D h0 hXs b i).integrable one_le_two
    have hE : ∀ i, ∫ a, V b a i ∂P = -(mk - mn) i := fun i => by
      simp only [hVapp]
      rw [integral_sub (hint _ i) (integrable_finsetSum _ fun z _ => (hint _ i).const_mul w),
        integral_finsetSum _ fun z _ => (hint _ i).const_mul w]
      simp only [integral_const_mul, integral_starMeanSide_partitionDomain hP k r _ 0 Xs b i, hmk i,
        hmn i]
      rw [sum_weight_mul_const hw, Pi.sub_apply]
      ring
    have e : ∫ a, euclideanSq (V b a) ∂P = ∑ i, ∫ a, V b a i ^ 2 ∂P := by
      simp only [euclideanSq, dot, ← sq]
      exact integral_finsetSum _ fun i _ => (hVi b i).integrable_sq
    rw [e]
    simp only [euclideanSq, dot, ← sq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq := sq_integral_le_integral_sq ((hVi b i).integrable one_le_two) (hVi b i).integrable_sq
    rw [hE i, neg_sq] at hsq
    exact hsq
  have hT := hEV true _ _ (integral_starMeanSide_true (P := P) (triadicCubeDomain d k) h0 hXs)
    (integral_starMeanSide_true (P := P) (triadicCubeDomain d (k + r)) h0 hXs)
  have hF := hEV false _ _ (integral_starMeanSide_false (P := P) (triadicCubeDomain d k) h0 hXs)
    (integral_starMeanSide_false (P := P) (triadicCubeDomain d (k + r)) h0 hXs)
  -- Jensen and Lemma 10.13, pointwise
  have hJQ : ∀ z : Fin d → Fin (3 ^ r), Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (partitionCube k r z) 0 Xs) P := fun z => by
    simpa only [coe_partitionDomain] using
      integrable_blockJ (P := P) (partitionDomain d k r z) 0 Xs
  have hJU : Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (triadicCube d (k + r)) 0 Xs) P :=
    integrable_blockJ (triadicCubeDomain d (k + r)) 0 Xs
  have hR : Integrable (fun a : GeneralCoefficientField d Λ => 2 * blockBoundConst Λ *
      (∑ z : Fin d → Fin (3 ^ r), w * a.blockJ (partitionCube k r z) 0 Xs -
        a.blockJ (triadicCube d (k + r)) 0 Xs)) P :=
    ((integrable_finsetSum _ fun z _ => (hJQ z).const_mul w).sub hJU).const_mul _
  have hVsq : ∀ b, Integrable (fun a => euclideanSq (V b a)) P := fun b => by
    simp only [euclideanSq, dot, ← sq]
    exact integrable_finsetSum _ fun i _ => (hVi b i).integrable_sq
  have hstep : ∫ a, euclideanSq (V true a) ∂P + ∫ a, euclideanSq (V false a) ∂P ≤
      ∫ a, 2 * blockBoundConst Λ * (∑ z : Fin d → Fin (3 ^ r), w *
        a.blockJ (partitionCube k r z) 0 Xs - a.blockJ (triadicCube d (k + r)) 0 Xs) ∂P := by
    rw [← integral_add (hVsq true) (hVsq false)]
    refine integral_mono ((hVsq true).add (hVsq false)) hR fun a => ?_
    have h := euclideanSq_starMeanSide_sub_le_partition a k r 0 Xs
    rw [← hw] at h
    exact h
  -- stationarity of `J` and the telescoping in `τ_j`
  have hJz : ∀ z : Fin d → Fin (3 ^ r), ∫ a, a.blockJ (partitionCube k r z) 0 Xs ∂P =
      ∫ a, a.blockJ (triadicCube d k) 0 Xs ∂P := fun z => by
    have h := integral_blockJ_shiftDomain (P := P) (triadicCubeDomain d k) hP
      (partitionCenter k r z) 0 Xs
    rw [← coe_partitionDomain k r z]
    exact h
  have hEJ : ∫ a, 2 * blockBoundConst Λ * (∑ z : Fin d → Fin (3 ^ r), w *
      a.blockJ (partitionCube k r z) 0 Xs - a.blockJ (triadicCube d (k + r)) 0 Xs) ∂P =
      2 * blockBoundConst Λ * (∫ a, a.blockJ (triadicCube d k) 0 Xs ∂P -
        ∫ a, a.blockJ (triadicCube d (k + r)) 0 Xs ∂P) := by
    rw [integral_const_mul, integral_sub (integrable_finsetSum _ fun z _ => (hJQ z).const_mul w) hJU,
      integral_finsetSum _ fun z _ => (hJQ z).const_mul w]
    simp only [integral_const_mul, hJz]
    rw [sum_weight_mul_const hw]
  have htel := integral_blockJ_sub_le_sum hP h0 hXs k r
  have hCb := blockBoundConst_pos Λ
  have h2 := mul_le_mul_of_nonneg_left htel (by positivity : (0 : ℝ) ≤ 2 * blockBoundConst Λ)
  linarith [hT, hF, hstep, hEJ]

theorem sum_weight_eq_one {r : ℕ} {w : ℝ} (hw : w = 1 / ((3 : ℝ) ^ r) ^ d) :
    ∑ _z : Fin d → Fin (3 ^ r), w = 1 := by
  subst hw
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card (Fin d → Fin (3 ^ r)) : ℝ) (1 / ((3 : ℝ) ^ r) ^ d),
    partition_weight_mul_card]

/-- The weighted sum of the pointwise bounds `E z ≤ 3 (2 C q z + M z + e)`, where the weights
`w` sum to one and `Σ_z w q z = Σ_z w (J z - J₀)`. -/
theorem weighted_sum_aux {ι : Type*} [Fintype ι] {w Cb e J0 : ℝ} (hw : ∑ _z : ι, w = 1)
    (hw0 : 0 ≤ w) {E q M Jz : ι → ℝ} (h : ∀ z, E z ≤ 3 * (2 * Cb * q z + M z + e))
    (hq : ∑ z, w * q z = ∑ z, w * (Jz z - J0)) :
    w * ∑ z, E z ≤ 3 * (2 * Cb * (∑ z, w * Jz z - J0) + ∑ z, w * M z + e) := by
  have h1 : ∑ z, w * (Jz z - J0) = ∑ z, w * Jz z - J0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hw, one_mul]
  have hC : ∑ _z : ι, w * e = e := by rw [← Finset.sum_mul, hw, one_mul]
  have s1 : ∑ z, 2 * Cb * (w * q z) = 2 * Cb * ∑ z, w * q z := (Finset.mul_sum _ _ _).symm
  calc w * ∑ z, E z = ∑ z, w * E z := by rw [Finset.mul_sum]
    _ ≤ ∑ z, w * (3 * (2 * Cb * q z + M z + e)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) hw0
    _ = ∑ z, 3 * (2 * Cb * (w * q z) + w * M z + w * e) :=
        Finset.sum_congr rfl fun z _ => by ring
    _ = 3 * ∑ z, (2 * Cb * (w * q z) + w * M z + w * e) := (Finset.mul_sum _ _ _).symm
    _ = 3 * (∑ z, 2 * Cb * (w * q z) + ∑ z, w * M z + ∑ z : ι, w * e) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 3 * (2 * Cb * ∑ z, w * q z + ∑ z, w * M z + ∑ z : ι, w * e) := by rw [s1]
    _ = 3 * (2 * Cb * (∑ z, w * Jz z - J0) + ∑ z, w * M z + e) := by rw [hq, h1, hC]

/-! ## Step 2: the squared averages over the cells, before expectations -/

/-- The measurable majorant `3 (2 C (3^{-dr} Σ_z J(z + □_k) - J(□_{n+1})) + 3^{-dr} Σ_z |M(z + □_k)
- c'|² + |c' - c|²)`, `r = n + 1 - k`, of the scale deviations of the two blocks. -/
def blockScaleMajorant (n k : ℕ) (X Xs c c' : BlockVec d) (a : GeneralCoefficientField d Λ) : ℝ :=
  3 * (2 * blockBoundConst Λ * (∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d * a.blockJ (partitionCube k (n + 1 - k) z) X Xs -
      a.blockJ (triadicCube d (n + 1)) X Xs) +
    ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), 1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d *
      (euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs true - c'.1) +
        euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs false - c'.2)) +
    (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2)))

/-- **Step 2, on the partition**: the squared averages of `S - c` over the cells `z + □_k` of
`□_{k+r}`, from Lemma 10.13, coercivity and the averages of the maximizers on the cells. -/
theorem sum_euclideanSq_vectorAverage_pair_le (a : GeneralCoefficientField d Λ) (k r : ℕ)
    (X Xs c c' : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d (k + r)) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    1 / ((3 : ℝ) ^ r) ^ d * ∑ z : Fin d → Fin (3 ^ r),
        (euclideanSq (vectorAverage (partitionCube k r z) (fun x => S₁ x - c.1)) +
          euclideanSq (vectorAverage (partitionCube k r z) (fun x => S₂ x - c.2))) ≤
      3 * (2 * blockBoundConst Λ * (∑ z : Fin d → Fin (3 ^ r), 1 / ((3 : ℝ) ^ r) ^ d *
          a.blockJ (partitionCube k r z) X Xs - a.blockJ (triadicCube d (k + r)) X Xs) +
        ∑ z : Fin d → Fin (3 ^ r), 1 / ((3 : ℝ) ^ r) ^ d *
          (euclideanSq (starMeanSide a (partitionDomain d k r z) X Xs true - c'.1) +
            euclideanSq (starMeanSide a (partitionDomain d k r z) X Xs false - c'.2)) +
        (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((3 : ℝ) ^ r) ^ d := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hUfin : volume (triadicCube d (k + r)) ≠ ⊤ := volume_triadicCube_ne_top d (k + r)
  choose T₁ T₂ hT using fun z : Fin d → Fin (3 ^ r) =>
    a.exists_isResponseMaximizer (partitionDomain d k r z) X.1 X.2 Xs.1 Xs.2
  have hT' : ∀ z, a.IsResponseMaximizer (partitionCube k r z) X.1 X.2 Xs.1 Xs.2 (T₁ z) (T₂ z) :=
    fun z => by
      have h := hT z
      rwa [coe_partitionDomain] at h
  have hS' : a.IsResponseMaximizer ((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d))
      X.1 X.2 Xs.1 Xs.2 S₁ S₂ := hS
  have hdisj : Pairwise (Function.onFun Disjoint fun z : Fin d → Fin (3 ^ r) =>
      ((partitionDomain d k r z : Domain d) : Set (Vec d))) := by
    intro z z' hzz'
    have h := pairwise_disjoint_partitionCube (d := d) k r hzz'
    simpa only [Function.onFun, coe_partitionDomain] using h
  have hsub : ∀ z : Fin d → Fin (3 ^ r), ((partitionDomain d k r z : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d)) := fun z => by
    rw [coe_partitionDomain, coe_triadicCubeDomain]
    exact partitionCube_subset k r z
  have hcover : volume (((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d)) \
      ⋃ z : Fin d → Fin (3 ^ r), ((partitionDomain d k r z : Domain d) : Set (Vec d))) = 0 := by
    simp only [coe_partitionDomain, coe_triadicCubeDomain]
    exact volume_triadicCube_diff_partitionCube k r
  have h13 := a.lemma_10_13 (triadicCubeDomain d (k + r)) (partitionDomain d k r) hdisj hsub
    hcover hS' hT
  simp only [coe_partitionDomain, coe_triadicCubeDomain, volumeReal_partitionCube_div] at h13
  rw [← hw] at h13
  have hJ13 : ∑ z : Fin d → Fin (3 ^ r), w * ⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
        (S₂ x - T₂ z x) =
      ∑ z : Fin d → Fin (3 ^ r), w * (a.blockJ (partitionCube k r z) X Xs -
        a.blockJ (triadicCube d (k + r)) X Xs) := h13
  have hQfin : ∀ z : Fin d → Fin (3 ^ r), volume (partitionCube k r z) ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top hUfin (measure_mono (partitionCube_subset k r z))
  have hQ0 : ∀ z : Fin d → Fin (3 ^ r), volume (partitionCube k r z) ≠ 0 := fun z =>
    ((isOpen_partitionCube k r z).measure_pos volume (partitionCube_nonempty k r z)).ne'
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d (k + r))) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d (k + r))) := hS.1.2.1.1
  have hSk₁ : ∀ z : Fin d → Fin (3 ^ r), MemLp S₁ 2 (volume.restrict (partitionCube k r z)) :=
    fun z => hS₁.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)
  have hSk₂ : ∀ z : Fin d → Fin (3 ^ r), MemLp S₂ 2 (volume.restrict (partitionCube k r z)) :=
    fun z => hS₂.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)
  have hT₁ : ∀ z : Fin d → Fin (3 ^ r), MemLp (T₁ z) 2 (volume.restrict (partitionCube k r z)) :=
    fun z => (hT' z).1.1.1
  have hT₂ : ∀ z : Fin d → Fin (3 ^ r), MemLp (T₂ z) 2 (volume.restrict (partitionCube k r z)) :=
    fun z => (hT' z).1.2.1.1
  have hpt : ∀ z : Fin d → Fin (3 ^ r),
      euclideanSq (vectorAverage (partitionCube k r z) (fun x => S₁ x - c.1)) +
        euclideanSq (vectorAverage (partitionCube k r z) (fun x => S₂ x - c.2)) ≤
      3 * (2 * blockBoundConst Λ * (⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
          representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
            (S₂ x - T₂ z x)) +
        (euclideanSq (starMeanSide a (partitionDomain d k r z) X Xs true - c'.1) +
          euclideanSq (starMeanSide a (partitionDomain d k r z) X Xs false - c'.2)) +
        (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := by
    intro z
    have hM₁ : starMeanSide a (partitionDomain d k r z) X Xs true =
        vectorAverage (partitionCube k r z) (T₁ z) := funext fun i =>
      (setAverage_fst_eq a (partitionDomain d k r z) (U := partitionCube k r z)
        (coe_partitionDomain k r z) X Xs (hT' z) i).symm
    have hM₂ : starMeanSide a (partitionDomain d k r z) X Xs false =
        vectorAverage (partitionCube k r z) (T₂ z) := funext fun i =>
      (setAverage_snd_eq a (partitionDomain d k r z) (U := partitionCube k r z)
        (coe_partitionDomain k r z) X Xs (hT' z) i).symm
    have e1 : vectorAverage (partitionCube k r z) (fun x => S₁ x - c.1) =
        vectorAverage (partitionCube k r z) (fun x => S₁ x - T₁ z x) +
          (starMeanSide a (partitionDomain d k r z) X Xs true - c'.1) + (c'.1 - c.1) := by
      rw [vectorAverage_sub_const (hQ0 z) (hQfin z) S₁ (hSk₁ z) c.1,
        vectorAverage_sub (hQfin z) (hSk₁ z) (hT₁ z), hM₁]
      abel
    have e2 : vectorAverage (partitionCube k r z) (fun x => S₂ x - c.2) =
        vectorAverage (partitionCube k r z) (fun x => S₂ x - T₂ z x) +
          (starMeanSide a (partitionDomain d k r z) X Xs false - c'.2) + (c'.2 - c.2) := by
      rw [vectorAverage_sub_const (hQ0 z) (hQfin z) S₂ (hSk₂ z) c.2,
        vectorAverage_sub (hQfin z) (hSk₂ z) (hT₂ z), hM₂]
      abel
    have h1 := euclideanSq_add_add_le_three
      (vectorAverage (partitionCube k r z) (fun x => S₁ x - T₁ z x))
      (starMeanSide a (partitionDomain d k r z) X Xs true - c'.1) (c'.1 - c.1)
    have h2 := euclideanSq_add_add_le_three
      (vectorAverage (partitionCube k r z) (fun x => S₂ x - T₂ z x))
      (starMeanSide a (partitionDomain d k r z) X Xs false - c'.2) (c'.2 - c.2)
    have hpair : euclideanSq (vectorAverage (partitionCube k r z) (fun x => S₁ x - T₁ z x)) +
        euclideanSq (vectorAverage (partitionCube k r z) (fun x => S₂ x - T₂ z x)) ≤
        2 * blockBoundConst Λ * ⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
          representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
            (S₂ x - T₂ z x) :=
      euclideanSq_setAverage_pair_le a (hQ0 z) (hQfin z) (hSk₁ z) (hSk₂ z) (hT₁ z) (hT₂ z)
    rw [e1, e2]
    linarith [h1, h2, hpair]
  exact weighted_sum_aux (sum_weight_eq_one hw) hw0 hpt hJ13

/-! ## The energy of the maximizer -/

/-- `⨍_{□_m} (|S₁|² + |S₂|²) ≤ 2 C J(□_m, X, X*)` for the maximizer `S = (S₁, S₂)`, from the
coercivity of the representative pairing and `J = ⨍ ½ S·AS`. -/
theorem setAverage_euclideanSq_pair_le_blockJ (a : GeneralCoefficientField d Λ) (m : ℕ)
    {X Xs : BlockVec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    ⨍ x in triadicCube d m, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤
      2 * blockBoundConst Λ * a.blockJ (triadicCube d m) X Xs := by
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  have hi1 := integrable_euclideanSq_of_memLp hS₁
  have hi2 := integrable_euclideanSq_of_memLp hS₂
  have hrp : Integrable (fun x => (1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x)
      (S₁ x) (S₂ x)) (volume.restrict (triadicCube d m)) :=
    (a.integrable_representativePairing hS₁ hS₂ hS₁ hS₂).const_mul _
  have hJ : a.blockJ (triadicCube d m) X Xs = ⨍ x in triadicCube d m, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) :=
    a.doubleJ_eq_half_setAverage_pairing (triadicCubeDomain d m) hS
  have hpt : ∀ x, euclideanSq (S₁ x) + euclideanSq (S₂ x) ≤ 2 * blockBoundConst Λ *
      ((1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) := fun x => by
    have h := a.euclideanSq_add_le_mul_representativePairing x (S₁ x) (S₂ x)
    unfold blockBoundConst
    linarith
  rw [hJ]
  calc ⨍ x in triadicCube d m, (euclideanSq (S₁ x) + euclideanSq (S₂ x))
      ≤ ⨍ x in triadicCube d m, 2 * blockBoundConst Λ * ((1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) :=
        setAverage_mono_of_integrableOn (hi1.add hi2) (hrp.const_mul _) hpt
    _ = 2 * blockBoundConst Λ * ⨍ x in triadicCube d m, (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
        ring

/-- The `L²` mean square of `S - c` over `□_m`, `c = (c₁, c₂)`, is bounded by `J(□_m, X, X*)` and
the size of `c`. -/
theorem setAverage_euclideanSq_sub_pair_le (a : GeneralCoefficientField d Λ) (m : ℕ)
    {X Xs : BlockVec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) (c : BlockVec d) :
    (⨍ x in triadicCube d m, euclideanSq (S₁ x - c.1)) +
        (⨍ x in triadicCube d m, euclideanSq (S₂ x - c.2)) ≤
      4 * blockBoundConst Λ * a.blockJ (triadicCube d m) X Xs +
        2 * (euclideanSq c.1 + euclideanSq c.2) := by
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  have hi1 := integrable_euclideanSq_of_memLp hS₁
  have hi2 := integrable_euclideanSq_of_memLp hS₂
  have h1 := setAverage_euclideanSq_sub_const_le (volume_triadicCube_ne_zero d m)
    (volume_triadicCube_ne_top d m) hS₁ c.1
  have h2 := setAverage_euclideanSq_sub_const_le (volume_triadicCube_ne_zero d m)
    (volume_triadicCube_ne_top d m) hS₂ c.2
  have hE := setAverage_euclideanSq_pair_le_blockJ a m hS
  have hsplit : (⨍ x in triadicCube d m, euclideanSq (S₁ x)) +
      (⨍ x in triadicCube d m, euclideanSq (S₂ x)) =
      ⨍ x in triadicCube d m, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hi1 hi2, smul_add]
  rw [← hsplit] at hE
  linarith [h1, h2, hE]

/-! ## Step 3: the expectations of the majorants -/

/-- The expectation of the translate of the average of the maximizer on a cell is the expectation
of the average on `□_k`, and its variance is that of the average on `□_k`. -/
theorem integral_euclideanSq_starMeanSide_partition {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (k r : ℕ) (z : Fin d → Fin (3 ^ r)) {X Xs : BlockVec d}
    (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) (b : Bool) {m : Vec d}
    (hm : ∀ i, ∫ a, starMeanSide a (triadicCubeDomain d k) X Xs b i ∂P = m i) :
    ∫ a, euclideanSq (starMeanSide a (partitionDomain d k r z) X Xs b - m) ∂P =
      vecVariance P (fun a => starMeanSide a (triadicCubeDomain d k) X Xs b) := by
  have : IsProbabilityMeasure P := hP.1
  have e : (fun a : GeneralCoefficientField d Λ => starMeanSide a (partitionDomain d k r z) X Xs b) =
      fun a => (fun a' : GeneralCoefficientField d Λ => starMeanSide a' (triadicCubeDomain d k) X Xs b)
        (a.translate (latticeShift (partitionCenter k r z))) :=
    funext fun a => (starMeanSide_translate a (latticeShift (partitionCenter k r z))
      (triadicCubeDomain d k) X Xs b).symm
  have hmean : ∀ i, ∫ a, starMeanSide a (partitionDomain d k r z) X Xs b i ∂P = m i := fun i => by
    have h := (identDistrib_comp_translate hP
      (measurable_starMeanSide_apply (triadicCubeDomain d k) X Xs b i)
      (partitionCenter k r z)).integral_eq
    rw [← hm i, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    exact (congrFun (starMeanSide_translate a (latticeShift (partitionCenter k r z))
      (triadicCubeDomain d k) X Xs b) i).symm
  rw [integral_euclideanSq_sub_eq_vecVariance
    (Z := fun a => starMeanSide a (partitionDomain d k r z) X Xs b)
    (fun i => memLp_starMeanSide (partitionDomain d k r z) hX hXs b i) hmean, e]
  exact vecVariance_comp_translate_general hP (partitionCenter k r z)
    (Y := fun a => starMeanSide a (triadicCubeDomain d k) X Xs b)
    fun i => measurable_starMeanSide_apply _ X Xs b i

/-- **The expectation of the majorant** of the scale deviations at the scale `k ≤ n + 1`:
`E[Z_k] ≤ 3 (2 C Σ_{j=k}^{n} τ_j + Var[M_k] + |c' - c|²)`, where `c'` is the expectation of the
average `M_k` of the maximizer on `□_k`. -/
theorem integral_blockScaleMajorant_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {n k : ℕ} (hk : k ≤ n + 1) {X Xs : BlockVec d}
    (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) (c c' : BlockVec d)
    (hc₁ : ∀ i, ∫ a, starMeanSide a (triadicCubeDomain d k) X Xs true i ∂P = c'.1 i)
    (hc₂ : ∀ i, ∫ a, starMeanSide a (triadicCubeDomain d k) X Xs false i ∂P = c'.2 i) :
    Integrable (blockScaleMajorant n k X Xs c c') P ∧
      ∫ a, blockScaleMajorant n k X Xs c c' a ∂P ≤
        3 * (2 * blockBoundConst Λ * ∑ j ∈ Finset.Ico k (n + 1), blockSubadditivityDefect P j +
          pairVariance P (triadicCubeDomain d k) X Xs +
          (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := by
  have : IsProbabilityMeasure P := hP.1
  have hCb := blockBoundConst_pos Λ
  have e : k + (n + 1 - k) = n + 1 := by omega
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((3 : ℝ) ^ (n + 1 - k)) ^ d := ⟨_, rfl⟩
  have hJQ : ∀ z : Fin d → Fin (3 ^ (n + 1 - k)), Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (partitionCube k (n + 1 - k) z) X Xs) P := fun z => by
    simpa only [coe_partitionDomain] using
      integrable_blockJ (P := P) (partitionDomain d k (n + 1 - k) z) X Xs
  have hJU : Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (triadicCube d (n + 1)) X Xs) P :=
    integrable_blockJ (triadicCubeDomain d (n + 1)) X Xs
  have hE : ∀ (z : Fin d → Fin (3 ^ (n + 1 - k))) (b : Bool) (m : Vec d),
      Integrable (fun a : GeneralCoefficientField d Λ =>
        euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs b - m)) P :=
    fun z b m => integrable_euclideanSq_sub_of_memLp
      (fun i => memLp_starMeanSide (P := P) (partitionDomain d k (n + 1 - k) z) hX hXs b i) m
  have hMz : ∀ z : Fin d → Fin (3 ^ (n + 1 - k)), Integrable (fun a : GeneralCoefficientField d Λ =>
      euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs true - c'.1) +
        euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs false - c'.2)) P :=
    fun z => (hE z true c'.1).add (hE z false c'.2)
  have hS1 : Integrable (fun a : GeneralCoefficientField d Λ =>
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        w * a.blockJ (partitionCube k (n + 1 - k) z) X Xs) P :=
    integrable_finsetSum _ fun z _ => (hJQ z).const_mul _
  have hS2 : Integrable (fun a : GeneralCoefficientField d Λ =>
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w *
        (euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs true - c'.1) +
          euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs false - c'.2))) P :=
    integrable_finsetSum _ fun z _ => (hMz z).const_mul _
  have hA : Integrable (fun a : GeneralCoefficientField d Λ => 2 * blockBoundConst Λ *
      (∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w * a.blockJ (partitionCube k (n + 1 - k) z) X Xs -
        a.blockJ (triadicCube d (n + 1)) X Xs)) P :=
    (hS1.sub hJU).const_mul _
  have hAB : Integrable (fun a : GeneralCoefficientField d Λ => 2 * blockBoundConst Λ *
      (∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w * a.blockJ (partitionCube k (n + 1 - k) z) X Xs -
        a.blockJ (triadicCube d (n + 1)) X Xs) +
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w *
        (euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs true - c'.1) +
          euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs false - c'.2))) P :=
    hA.add hS2
  have hint : Integrable (blockScaleMajorant n k X Xs c c') P := by
    unfold blockScaleMajorant
    rw [← hw]
    exact (hAB.add (integrable_const _)).const_mul 3
  refine ⟨hint, ?_⟩
  have hJz : ∀ z : Fin d → Fin (3 ^ (n + 1 - k)),
      ∫ a, a.blockJ (partitionCube k (n + 1 - k) z) X Xs ∂P =
        ∫ a, a.blockJ (triadicCube d k) X Xs ∂P := fun z => by
    have h := integral_blockJ_shiftDomain (P := P) (triadicCubeDomain d k) hP
      (partitionCenter k (n + 1 - k) z) X Xs
    rw [← coe_partitionDomain k (n + 1 - k) z]
    exact h
  have hJ : ∫ a, ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
      w * a.blockJ (partitionCube k (n + 1 - k) z) X Xs ∂P =
        ∫ a, a.blockJ (triadicCube d k) X Xs ∂P := by
    rw [integral_finsetSum _ fun z _ => (hJQ z).const_mul _]
    simp only [integral_const_mul, hJz]
    exact sum_weight_mul_const hw _
  have hvarz : ∀ z : Fin d → Fin (3 ^ (n + 1 - k)), ∫ a,
      (euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs true - c'.1) +
        euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs false - c'.2)) ∂P =
      pairVariance P (triadicCubeDomain d k) X Xs := fun z => by
    rw [integral_add (hE z true c'.1) (hE z false c'.2),
      integral_euclideanSq_starMeanSide_partition hP k (n + 1 - k) z hX hXs true hc₁,
      integral_euclideanSq_starMeanSide_partition hP k (n + 1 - k) z hX hXs false hc₂]
    rfl
  have hM : ∫ a, ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), w *
      (euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs true - c'.1) +
        euclideanSq (starMeanSide a (partitionDomain d k (n + 1 - k) z) X Xs false - c'.2)) ∂P =
      pairVariance P (triadicCubeDomain d k) X Xs := by
    rw [integral_finsetSum _ fun z _ => (hMz z).const_mul _]
    simp only [integral_const_mul, hvarz]
    exact sum_weight_mul_const hw _
  have htel := integral_blockJ_sub_le_sum hP hX hXs k (n + 1 - k)
  rw [e] at htel
  have hcalc : ∫ a, blockScaleMajorant n k X Xs c c' a ∂P =
      3 * (2 * blockBoundConst Λ * (∫ a, a.blockJ (triadicCube d k) X Xs ∂P -
        ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P) +
        pairVariance P (triadicCubeDomain d k) X Xs +
        (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := by
    unfold blockScaleMajorant
    rw [← hw, integral_const_mul, integral_add hAB (integrable_const _), integral_add hA hS2,
      integral_const_mul, integral_sub hS1 hJU, hJ, hM, integral_const, probReal_univ, one_smul]
  rw [hcalc]
  have h2 := mul_le_mul_of_nonneg_left htel (by positivity : (0 : ℝ) ≤ 2 * blockBoundConst Λ)
  linarith

/-! ## The `Ĥ⁻¹` estimate -/

/-- **The `Ĥ⁻¹` estimate of `S(·, □_{n+1}, X, X*)`**: `hatNegativeEstimate_statement`. -/
theorem hatNegativeEstimate_holds (d : ℕ) : hatNegativeEstimate_statement d := by
  unfold hatNegativeEstimate_statement
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun Λ => ⟨0, le_rfl, fun P _ n X _ Xs _ S₁ S₂ _ => ?_⟩⟩
    simp [hatNegativeBlockNorm, vectorHatNegativeSobolevNorm]
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨κ₀, hκ₀, h1014⟩ := lemma_10_14_holds d
  obtain ⟨C₁, hC₁, h112⟩ := proposition_1_12 (d := d)
  set κ := min κ₀ (1 / 2) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκ2 : κ ≤ 1 / 2 := min_le_right _ _
  have hκκ₀ : κ ≤ κ₀ := min_le_left _ _
  set θ : ℝ := (3 : ℝ) ^ (-κ) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h3θ : 1 < 3 * θ := by
    have e : 3 * θ = (3 : ℝ) ^ (1 - κ) := by
      rw [hθdef, Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num),
        div_eq_mul_inv]
    rw [e]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have h9θ : 1 ≤ 9 * θ := by linarith
  have hpow : ∀ k : ℕ, (3 : ℝ) ^ (-(κ * k)) = θ ^ k := fun k => by
    rw [hθdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hpow₀ : ∀ k : ℕ, (3 : ℝ) ^ (-(κ₀ * k)) ≤ θ ^ k := fun k => by
    rw [← hpow k]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = 3 * θ / (3 * θ - 1) := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := by
    rw [hc₃]
    exact div_nonneg (by positivity) (by linarith)
  refine ⟨κ, hκ, fun Λ => ?_⟩
  obtain ⟨C₀, hC₀, h1014Λ⟩ := h1014 Λ
  have hCb : 0 < blockBoundConst Λ := blockBoundConst_pos Λ
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 3 * C₀ * c₃ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 3 * (C₀ + 4 * blockBoundConst Λ) * c₃ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    positivity
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A : ℝ, A = 16 * d * C₁ ^ 2 * blockBoundConst Λ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℝ, A = 16 * d * d * C₁ ^ 2 * starMeanBound d Λ ^ 2 := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by
    rw [hA₀]
    positivity
  have hA₁0 : 0 ≤ A₁ := by
    rw [hA₁]
    positivity
  obtain ⟨Bc, hBc⟩ : ∃ B : ℝ, B = A₀ * (2 * blockBoundConst Λ) + A₁ := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by
    rw [hBc]
    positivity
  refine ⟨Bc + 6 * d * C₁ ^ 2 * (K₁ + K₂), by positivity,
    fun P hP n X hX Xs hXs S₁ S₂ hmax => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  rw [averagedMeanVec_eq hP n X Xs]
  obtain ⟨c, hc⟩ : ∃ c : BlockVec d, c = meanVec P (triadicCubeDomain d n) X Xs := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ, A = 2 * d * C₁ ^ 2 * (3 : ℝ) ^ (n + 1) := ⟨_, rfl⟩
  have hA₂0 : 0 ≤ A₂ := by
    rw [hA₂]
    positivity
  have hτ0 : ∀ j, 0 ≤ blockSubadditivityDefect P j := fun j =>
    blockSubadditivityDefect_nonneg hP j
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = ∑ j ∈ Finset.range (n + 1), θ ^ (n - j) * blockSubadditivityDefect P j := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hθ0.le _) (hτ0 j)
  -- the variance of the averages
  have hσ : ∀ k : ℕ, pairVariance P (triadicCubeDomain d k) X Xs ≤
      C₀ * θ ^ k + C₀ * ∑ j ∈ Finset.range (k + 1),
        θ ^ (k - j) * blockSubadditivityDefect P j := fun k => by
    refine (pairVariance_le_of_holds (h1014Λ P hP X hX Xs hXs) k).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (hpow₀ k) hC₀)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hC₀)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine mul_le_mul_of_nonneg_right ?_ (hτ0 j)
    have e : ((k : ℝ) - j) = ((k - j : ℕ) : ℝ) := by rw [Nat.cast_sub hjk]
    rw [e]
    exact hpow₀ (k - j)
  -- the expectations of the majorants
  have hZ := fun (k : ℕ) (hk : k ≤ n + 1) => integral_blockScaleMajorant_le (P := P) (n := n) hP hk
    hX hXs c (meanVec P (triadicCubeDomain d k) X Xs)
    (fun i => integral_starMeanSide_true (P := P) (triadicCubeDomain d k) hX hXs i)
    (fun i => integral_starMeanSide_false (P := P) (triadicCubeDomain d k) hX hXs i)
  have hZi : ∀ k ∈ Finset.range (n + 1), Integrable (blockScaleMajorant n k X Xs c
      (meanVec P (triadicCubeDomain d k) X Xs)) P := fun k hk =>
    (hZ k (by have := Finset.mem_range.mp hk; omega)).1
  have hJint : Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (triadicCube d (n + 1)) X Xs) P :=
    integrable_blockJ (triadicCubeDomain d (n + 1)) X Xs
  -- the majorant of the squared norm
  obtain ⟨R, hRa⟩ : ∃ R : GeneralCoefficientField d Λ → ℝ, ∀ a, R a =
      A₀ * a.blockJ (triadicCube d (n + 1)) X Xs + A₁ + A₂ * ∑ k ∈ Finset.range (n + 1),
        (3 : ℝ) ^ k * blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a :=
    ⟨_, fun _ => rfl⟩
  have hSD : ∀ (a : GeneralCoefficientField d Λ) (k : ℕ), k ≤ n →
      scaleDeviation n k (fun x => S₁ a x - c.1) + scaleDeviation n k (fun x => S₂ a x - c.2) ≤
        blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a := by
    intro a k hk
    have e : k + (n + 1 - k) = n + 1 := by omega
    have hv' : a.IsResponseMaximizer (triadicCube d (k + (n + 1 - k))) X.1 X.2 Xs.1 Xs.2
        (S₁ a) (S₂ a) := by
      rw [e]
      exact hmax a
    have h := sum_euclideanSq_vectorAverage_pair_le a k (n + 1 - k) X Xs c
      (meanVec P (triadicCubeDomain d k) X Xs) hv'
    rw [e] at h
    unfold scaleDeviation
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact h
  have hc1 : euclideanSq c.1 ≤ d * starMeanBound d Λ ^ 2 := by
    rw [hc]
    exact euclideanSq_le_card_mul_sq fun i =>
      (abs_meanVec_le (P := P) (triadicCubeDomain d n) hX hXs i).1
  have hc2 : euclideanSq c.2 ≤ d * starMeanBound d Λ ^ 2 := by
    rw [hc]
    exact euclideanSq_le_card_mul_sq fun i =>
      (abs_meanVec_le (P := P) (triadicCubeDomain d n) hX hXs i).2
  have hW0 : ∀ a : GeneralCoefficientField d Λ, 0 ≤ 2 * (d : ℝ) * (2 * C₁ ^ 2 *
      ((⨍ x in triadicCube d (n + 1), euclideanSq (S₁ a x - c.1)) +
        ⨍ x in triadicCube d (n + 1), euclideanSq (S₂ a x - c.2)) +
      C₁ ^ 2 * (3 : ℝ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        (scaleDeviation n k (fun x => S₁ a x - c.1) +
          scaleDeviation n k (fun x => S₂ a x - c.2))) := fun a => by
    have e1 : 0 ≤ ⨍ x in triadicCube d (n + 1), euclideanSq (S₁ a x - c.1) :=
      setAverage_euclideanSq_nonneg _ _
    have e2 : 0 ≤ ⨍ x in triadicCube d (n + 1), euclideanSq (S₂ a x - c.2) :=
      setAverage_euclideanSq_nonneg _ _
    have e3 : 0 ≤ ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        (scaleDeviation n k (fun x => S₁ a x - c.1) +
          scaleDeviation n k (fun x => S₂ a x - c.2)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
        (add_nonneg (scaleDeviation_nonneg n k _) (scaleDeviation_nonneg n k _))
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (add_nonneg e1 e2))
      (mul_nonneg (by positivity) e3))
  have hWR : ∀ a : GeneralCoefficientField d Λ, 2 * (d : ℝ) * (2 * C₁ ^ 2 *
      ((⨍ x in triadicCube d (n + 1), euclideanSq (S₁ a x - c.1)) +
        ⨍ x in triadicCube d (n + 1), euclideanSq (S₂ a x - c.2)) +
      C₁ ^ 2 * (3 : ℝ) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        (scaleDeviation n k (fun x => S₁ a x - c.1) +
          scaleDeviation n k (fun x => S₂ a x - c.2))) ≤ R a := fun a => by
    have hL := setAverage_euclideanSq_sub_pair_le a (n + 1) (hmax a) c
    have h1 : (⨍ x in triadicCube d (n + 1), euclideanSq (S₁ a x - c.1)) +
        (⨍ x in triadicCube d (n + 1), euclideanSq (S₂ a x - c.2)) ≤
        4 * blockBoundConst Λ * a.blockJ (triadicCube d (n + 1)) X Xs +
          4 * (d * starMeanBound d Λ ^ 2) := by linarith [hL, hc1, hc2]
    have h2 : ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        (scaleDeviation n k (fun x => S₁ a x - c.1) +
          scaleDeviation n k (fun x => S₂ a x - c.2)) ≤
        ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
          blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (hSD a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d * (2 * C₁ ^ 2))
    have h4 := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ 2 * d * (C₁ ^ 2 * (3 : ℝ) ^ (n + 1)))
    rw [hRa a, hA₀, hA₁, hA₂]
    nlinarith [h3, h4]
  have hR0 : ∀ a, 0 ≤ R a := fun a => (hW0 a).trans (hWR a)
  have hR2 : Integrable (fun a : GeneralCoefficientField d Λ => ∑ k ∈ Finset.range (n + 1),
      (3 : ℝ) ^ k * blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a) P :=
    integrable_finsetSum _ fun k hk => (hZi k hk).const_mul _
  have hI1 : Integrable (fun a : GeneralCoefficientField d Λ =>
      A₀ * a.blockJ (triadicCube d (n + 1)) X Xs) P := hJint.const_mul A₀
  have hI12 : Integrable (fun a : GeneralCoefficientField d Λ =>
      A₀ * a.blockJ (triadicCube d (n + 1)) X Xs + A₁) P := hI1.add (integrable_const A₁)
  have hI3 : Integrable (fun a : GeneralCoefficientField d Λ => A₂ * ∑ k ∈ Finset.range (n + 1),
      (3 : ℝ) ^ k * blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a) P :=
    hR2.const_mul A₂
  have hRi : Integrable R P := by
    have e : R = fun a => A₀ * a.blockJ (triadicCube d (n + 1)) X Xs + A₁ + A₂ *
        ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
          blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a :=
      funext hRa
    rw [e]
    exact hI12.add hI3
  have hERint : ∫ a, R a ∂P = A₀ * ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P + A₁ +
      A₂ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        ∫ a, blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a ∂P := by
    simp only [hRa]
    rw [integral_add hI12 hI3, integral_add hI1 (integrable_const A₁), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun k hk => (hZi k hk).const_mul ((3 : ℝ) ^ k)]
    simp only [integral_const_mul]
  -- the bound at each scale
  have hscale : ∀ k ∈ Finset.range (n + 1), θ ^ n * ((3 : ℝ) ^ k *
      ∫ a, blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a ∂P) ≤
        (3 * θ) ^ k * (3 * (C₀ * θ ^ n + (C₀ + 4 * blockBoundConst Λ) * T)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := (hZ k (by omega)).2
    have h44 := blockVecDot_meanVec_sub_le hP hkn X hXs
    have he : euclideanSq ((meanVec P (triadicCubeDomain d k) X Xs).1 - c.1) +
        euclideanSq ((meanVec P (triadicCubeDomain d k) X Xs).2 - c.2) ≤
        2 * blockBoundConst Λ * ∑ j ∈ Finset.Ico k n, blockSubadditivityDefect P j := by
      rw [hc]
      exact h44
    have hIco : ∑ j ∈ Finset.Ico k n, blockSubadditivityDefect P j ≤
        ∑ j ∈ Finset.Ico k (n + 1), blockSubadditivityDefect P j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun j _ _ => hτ0 j
    have h5 := mul_le_mul_of_nonneg_left hIco (by positivity : (0 : ℝ) ≤ 2 * blockBoundConst Λ)
    have hT1 : θ ^ (n - k) * ∑ j ∈ Finset.range (k + 1),
        θ ^ (k - j) * blockSubadditivityDefect P j ≤ T := by
      rw [hT]
      exact pow_mul_sum_le_sum hθ0.le hτ0 hkn
    have hT2 : θ ^ (n - k) * ∑ j ∈ Finset.Ico k (n + 1), blockSubadditivityDefect P j ≤ T := by
      rw [hT]
      exact pow_mul_sum_Ico_le_sum (θ := θ) hθ0.le hθ1 hτ0 (k := k) (n := n)
    have hσk := hσ k
    have hθn : θ ^ n = θ ^ (n - k) * θ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    have hE : ∫ a, blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a ∂P ≤
        3 * (C₀ * θ ^ k + C₀ * ∑ j ∈ Finset.range (k + 1),
          θ ^ (k - j) * blockSubadditivityDefect P j +
          4 * blockBoundConst Λ * ∑ j ∈ Finset.Ico k (n + 1), blockSubadditivityDefect P j) := by
      refine h1.trans ?_
      linarith
    have h3k : (0 : ℝ) ≤ 3 ^ k := by positivity
    have hθk : (0 : ℝ) ≤ θ ^ k := pow_nonneg hθ0.le k
    have hθnk : (0 : ℝ) ≤ θ ^ (n - k) := pow_nonneg hθ0.le _
    have hCb0 : 0 ≤ blockBoundConst Λ := hCb.le
    calc θ ^ n * ((3 : ℝ) ^ k *
          ∫ a, blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a ∂P)
        ≤ θ ^ n * ((3 : ℝ) ^ k * (3 * (C₀ * θ ^ k + C₀ * ∑ j ∈ Finset.range (k + 1),
            θ ^ (k - j) * blockSubadditivityDefect P j +
            4 * blockBoundConst Λ * ∑ j ∈ Finset.Ico k (n + 1),
              blockSubadditivityDefect P j))) := by
          gcongr
      _ = (3 * θ) ^ k * (3 * (C₀ * θ ^ n + (C₀ * (θ ^ (n - k) * ∑ j ∈ Finset.range (k + 1),
            θ ^ (k - j) * blockSubadditivityDefect P j) + 4 * blockBoundConst Λ *
              (θ ^ (n - k) * ∑ j ∈ Finset.Ico k (n + 1), blockSubadditivityDefect P j)))) := by
          rw [hθn, mul_pow]
          ring
      _ ≤ (3 * θ) ^ k * (3 * (C₀ * θ ^ n + (C₀ * T + 4 * blockBoundConst Λ * T))) := by
          gcongr
      _ = (3 * θ) ^ k * (3 * (C₀ * θ ^ n + (C₀ + 4 * blockBoundConst Λ) * T)) := by ring
  -- the sum over the scales
  have hsum : ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
      ∫ a, blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a ∂P ≤
        (3 : ℝ) ^ n * (K₁ * θ ^ n + K₂ * T) := by
    have hgeom := geom_sum_le_of_one_lt h3θ n
    have hlow : θ ^ n * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        ∫ a, blockScaleMajorant n k X Xs c (meanVec P (triadicCubeDomain d k) X Xs) a ∂P ≤
          θ ^ n * ((3 : ℝ) ^ n * (c₃ * (3 * (C₀ * θ ^ n +
            (C₀ + 4 * blockBoundConst Λ) * T)))) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hscale).trans ?_
      rw [← Finset.sum_mul]
      have hA0 : 0 ≤ 3 * (C₀ * θ ^ n + (C₀ + 4 * blockBoundConst Λ) * T) := by positivity
      calc (∑ k ∈ Finset.range (n + 1), (3 * θ) ^ k) *
            (3 * (C₀ * θ ^ n + (C₀ + 4 * blockBoundConst Λ) * T))
          ≤ (3 * θ / (3 * θ - 1) * (3 * θ) ^ n) *
            (3 * (C₀ * θ ^ n + (C₀ + 4 * blockBoundConst Λ) * T)) :=
            mul_le_mul_of_nonneg_right hgeom hA0
        _ = θ ^ n * ((3 : ℝ) ^ n * (c₃ * (3 * (C₀ * θ ^ n +
            (C₀ + 4 * blockBoundConst Λ) * T)))) := by
            rw [hc₃, mul_pow]
            ring
    have hlow' := le_of_mul_le_mul_left hlow (pow_pos hθ0 n)
    have e : (3 : ℝ) ^ n * (c₃ * (3 * (C₀ * θ ^ n + (C₀ + 4 * blockBoundConst Λ) * T))) =
        (3 : ℝ) ^ n * (K₁ * θ ^ n + K₂ * T) := by
      rw [hK₁, hK₂]
      ring
    linarith
  -- the conclusion
  have hJbound : ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P ≤ 2 * blockBoundConst Λ := by
    have h := integral_mono hJint (integrable_const (2 * blockBoundConst Λ)) fun a =>
      a.blockJ_triadicCube_le_of_mem_blockUnitBall (n + 1) hX hXs
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  have hTeq : ∑ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m = T := by
    rw [hT]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show ((n : ℝ) - m) = ((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn], hpow (n - m)]
  have hpow2 : (3 : ℝ) ^ (2 * n) = (3 : ℝ) ^ n * (3 : ℝ) ^ n := by rw [two_mul, pow_add]
  have h9n : 1 ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n := by
    rw [← mul_pow, ← mul_pow]
    exact one_le_pow₀ (by nlinarith)
  have hfinal : ∫ a, R a ∂P ≤ (Bc + 6 * d * C₁ ^ 2 * (K₁ + K₂)) * (3 : ℝ) ^ (2 * n) *
      ((3 : ℝ) ^ (-(κ * n)) + ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m) := by
    rw [hpow n, hTeq, hpow2, hERint]
    have hA₀J := mul_le_mul_of_nonneg_left hJbound hA₀0
    have hA₂sum := mul_le_mul_of_nonneg_left hsum hA₂0
    have h3n0 : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
    have hθn0 : 0 ≤ θ ^ n := pow_nonneg hθ0.le n
    have hX0 : 0 ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ n := mul_nonneg h3n0 h3n0
    have hXθ : 0 ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n := mul_nonneg hX0 hθn0
    have hXT : 0 ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ n * T := mul_nonneg hX0 hT0
    have e1 : A₂ * ((3 : ℝ) ^ n * (K₁ * θ ^ n + K₂ * T)) =
        6 * d * C₁ ^ 2 * K₁ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n) +
          6 * d * C₁ ^ 2 * K₂ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * T) := by
      rw [hA₂]
      ring
    have e2 : (Bc + 6 * d * C₁ ^ 2 * (K₁ + K₂)) * ((3 : ℝ) ^ n * (3 : ℝ) ^ n) * (θ ^ n + T) =
        Bc * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n) +
          6 * d * C₁ ^ 2 * K₁ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n) +
          6 * d * C₁ ^ 2 * K₂ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * T) +
          (Bc * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * T) +
            6 * d * C₁ ^ 2 * K₁ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * T) +
            6 * d * C₁ ^ 2 * K₂ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n)) := by ring
    have hrest : 0 ≤ Bc * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * T) +
        6 * d * C₁ ^ 2 * K₁ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * T) +
        6 * d * C₁ ^ 2 * K₂ * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n) := by positivity
    have hB9 : Bc ≤ Bc * ((3 : ℝ) ^ n * (3 : ℝ) ^ n * θ ^ n) := le_mul_of_one_le_right hBc0 h9n
    rw [e2]
    linarith
  calc _ ≤ ∫⁻ a, ENNReal.ofReal (R a) ∂P := lintegral_mono fun a =>
        (hatNegativeBlockNorm_sq_le hC₁ h112 n c (hmax a).1.1.1 (hmax a).1.2.1.1).trans
          (ENNReal.ofReal_le_ofReal (hWR a))
    _ = ENNReal.ofReal (∫ a, R a ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hRi (Filter.Eventually.of_forall hR0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end QSH
