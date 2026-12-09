import QuantitativeStochasticHomogenization.Ch10.Sec03.AveragedBlockMatrix
import QuantitativeStochasticHomogenization.Ch02.Sec02.Lemma213

/-!
# Lemma 10.14: the variance of the averages of the maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, Lemma 10.14: there are `κ(d) > 0` and `C(d, Λ) < ∞` such that, for every
law satisfying (0.10)-(0.11), every `X, X* ∈ B₁`, every `m ∈ ℕ` and every choice of the maximizers
`S(·, □_m, X, X*)`, the averages `⨍_{□_m} S` are integrable and
`var[⨍_{□_m} S] ≤ C 3^{-mκ} + C Σ_{n=0}^m 3^{-κ(m-n)} τ_n` (`lemma_10_14_holds`).

The proof is that of Lemma 2.13.

* (i) By Lemma 10.10 the average is `A*(D)⁻¹ X* - X` (`starMeanSide`, `setAverage_fst_eq`); its
  entries are bounded, `F(D)`-measurable, and translated with the field (`starMeanSide_translate`).
* (ii) The average over `□_{n+1}` is the mean of the averages of `S(·, □_{n+1})` over the `3^d`
  subcubes; by Jensen, the coercivity of the representative pairing and Lemma 10.13,
  `|M_{n+1} - 3^{-d} Σ_k M(z_k + □_n)|² ≤ 2 C (3^{-d} Σ_k J(z_k + □_n) - J(□_{n+1}))`
  (`euclideanSq_meanDiff_le`), whose expectation is at most `2 C τ_n` by stationarity
  (`integral_meanDiff_le`).
* (iii) The components of the averages over the two opposite corner subcubes of `□_{n+1}` are
  independent for `n ≥ 1` (`indepFun_meanCoord_corner`).
* (iv) The recursion `σ_{n+1} ≤ (1 - 9^{-d}) σ_n + K τ_n` (`variance_succ_le`) is iterated by
  `le_of_recursion`, with `3^{-κ} = 1 - 9^{-d}`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockMatEntry
  toFullBlockVec toFullBlockMat)
open _root_.Homogenization.Book.Ch02 (Domain)

variable {d : ℕ} {Λ : ℝ}

/-! ## The averages of the maximizer -/

/-- The coordinates of `A X*` as sums of entries. -/
theorem toFullBlockVec_blockMatVecMul_apply (A : BlockMat d) (Xs : BlockVec d) (α : BlockCoord d) :
    toFullBlockVec (blockMatVecMul A Xs) α = ∑ β, blockMatEntry A α β * toFullBlockVec Xs β := by
  rw [_root_.Homogenization.toFullBlockVec_blockMatVecMul]
  simp only [Matrix.mulVec, dotProduct, toFullBlockMat_apply]

/-- The coordinate `α` of `M X* - X`. -/
def meanCoord (M : BlockMat d) (X Xs : BlockVec d) (α : BlockCoord d) : ℝ :=
  ∑ β, blockMatEntry M α β * toFullBlockVec Xs β - toFullBlockVec X α

/-- The coordinate `i` of the first (`b = true`) or second block of `ℝ^{2d}`. -/
def coordOf (b : Bool) (i : Fin d) : BlockCoord d := cond b (Sum.inl i) (Sum.inr i)

/-- The first (`b = true`) or second block of `A*(D)⁻¹ X* - X`, the average of the maximizer
`S(·, D, X, X*)` (Lemma 10.10). -/
def starMeanSide (a : GeneralCoefficientField d Λ) (D : Domain d) (X Xs : BlockVec d) (b : Bool) :
    Vec d :=
  fun i => meanCoord (a.coarseStarInv D) X Xs (coordOf b i)

/-- The first block of the average of a maximizer is the first block of `A*(D)⁻¹ X* - X`. -/
theorem setAverage_fst_eq (a : GeneralCoefficientField d Λ) (D : Domain d) {U : Set (Vec d)}
    (hU : (D : Set (Vec d)) = U) (X Xs : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U X.1 X.2 Xs.1 Xs.2 S₁ S₂) (i : Fin d) :
    ⨍ x in U, S₁ x i = starMeanSide a D X Xs true i := by
  subst hU
  rw [a.lemma_10_10_average_fst_general D hS i]
  exact congrArg (fun t => t - toFullBlockVec X (Sum.inl i))
    (toFullBlockVec_blockMatVecMul_apply (a.coarseStarInv D) Xs (Sum.inl i))

/-- The second block of the average of a maximizer is the second block of `A*(D)⁻¹ X* - X`. -/
theorem setAverage_snd_eq (a : GeneralCoefficientField d Λ) (D : Domain d) {U : Set (Vec d)}
    (hU : (D : Set (Vec d)) = U) (X Xs : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U X.1 X.2 Xs.1 Xs.2 S₁ S₂) (i : Fin d) :
    ⨍ x in U, S₂ x i = starMeanSide a D X Xs false i := by
  subst hU
  rw [a.lemma_10_10_average_snd_general D hS i]
  exact congrArg (fun t => t - toFullBlockVec X (Sum.inr i))
    (toFullBlockVec_blockMatVecMul_apply (a.coarseStarInv D) Xs (Sum.inr i))

/-! ## Measurability, boundedness, translation -/

theorem measurable_meanCoord (D : Domain d) (X Xs : BlockVec d) (α : BlockCoord d) :
    Measurable fun a : GeneralCoefficientField d Λ => meanCoord (a.coarseStarInv D) X Xs α := by
  unfold meanCoord
  exact (Finset.measurable_sum _ fun β _ =>
    (measurable_blockMatEntry_coarseStarInv_general D α β).mul_const _).sub_const _

theorem measurable_meanCoord_localSigma (D : Domain d) (X Xs : BlockVec d) (α : BlockCoord d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (D : Set (Vec d))) _
      fun a => meanCoord (a.coarseStarInv D) X Xs α := by
  unfold meanCoord
  exact (Finset.measurable_sum _ fun β _ =>
    (measurable_blockMatEntry_coarseStarInv_domain D α β).mul_const _).sub_const _

theorem measurable_starMeanSide_apply (D : Domain d) (X Xs : BlockVec d) (b : Bool) (i : Fin d) :
    Measurable fun a : GeneralCoefficientField d Λ => starMeanSide a D X Xs b i :=
  measurable_meanCoord D X Xs (coordOf b i)

/-- The bound of the coordinates of `A*(D)⁻¹ X* - X` for `X, X* ∈ B₁`. -/
def starMeanBound (d : ℕ) (Λ : ℝ) : ℝ := (Fintype.card (BlockCoord d) : ℝ) * blockBoundConst Λ + 1

theorem abs_toFullBlockVec_le_one {X : BlockVec d} (hX : X ∈ blockUnitBall d) (β : BlockCoord d) :
    |toFullBlockVec X β| ≤ 1 := by
  have h1 : blockVecDot X X < 1 := mem_blockUnitBall_iff.mp hX
  rw [← _root_.Homogenization.dotProduct_toFullBlockVec] at h1
  simp only [dotProduct] at h1
  have h2 : toFullBlockVec X β * toFullBlockVec X β ≤
      ∑ γ, toFullBlockVec X γ * toFullBlockVec X γ :=
    Finset.single_le_sum (f := fun γ => toFullBlockVec X γ * toFullBlockVec X γ)
      (fun γ _ => mul_self_nonneg _) (Finset.mem_univ β)
  have h3 : toFullBlockVec X β ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, sq]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' h3 zero_le_one)

theorem abs_meanCoord_le (a : GeneralCoefficientField d Λ) (D : Domain d) {X Xs : BlockVec d}
    (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) (α : BlockCoord d) :
    |meanCoord (a.coarseStarInv D) X Xs α| ≤ starMeanBound d Λ := by
  have h1 : |∑ β, blockMatEntry (a.coarseStarInv D) α β * toFullBlockVec Xs β| ≤
      ∑ _β : BlockCoord d, blockBoundConst Λ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [abs_mul]
    calc |blockMatEntry (a.coarseStarInv D) α β| * |toFullBlockVec Xs β|
        ≤ blockBoundConst Λ * 1 :=
          mul_le_mul (a.abs_blockMatEntry_coarseStarInv_le D α β)
            (abs_toFullBlockVec_le_one hXs β) (abs_nonneg _) (blockBoundConst_pos Λ).le
      _ = blockBoundConst Λ := mul_one _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := abs_toFullBlockVec_le_one hX α
  unfold meanCoord starMeanBound
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem euclideanSq_le_card_mul_sq {v : Vec d} {B : ℝ} (hv : ∀ i, |v i| ≤ B) :
    euclideanSq v ≤ d * B ^ 2 := by
  have h : ∀ i, v i * v i ≤ B ^ 2 := fun i => by
    have h' := abs_le.mp (hv i)
    nlinarith [h'.1, h'.2]
  calc euclideanSq v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = d * B ^ 2 := by simp

theorem memLp_starMeanSide {P : Measure (GeneralCoefficientField d Λ)} [IsProbabilityMeasure P]
    (D : Domain d) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d)
    (b : Bool) (i : Fin d) : MemLp (fun a => starMeanSide a D X Xs b i) 2 P :=
  memLp_two_of_bound (measurable_starMeanSide_apply D X Xs b i) fun a =>
    sq_le_sq' (abs_le.mp (abs_meanCoord_le a D hX hXs (coordOf b i))).1
      (abs_le.mp (abs_meanCoord_le a D hX hXs (coordOf b i))).2

theorem vecVariance_starMeanSide_le {P : Measure (GeneralCoefficientField d Λ)}
    [IsProbabilityMeasure P] (D : Domain d) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) (b : Bool) :
    vecVariance P (fun a => starMeanSide a D X Xs b) ≤ d * starMeanBound d Λ ^ 2 := by
  refine (vecVariance_le_integral_euclideanSq fun i => memLp_starMeanSide D hX hXs b i).trans ?_
  have h := integral_mono_of_nonneg (μ := P)
    (f := fun a => euclideanSq (starMeanSide a D X Xs b))
    (Eventually.of_forall fun a => euclideanSq_nonneg _)
    (integrable_const (μ := P) ((d : ℝ) * starMeanBound d Λ ^ 2))
    (Eventually.of_forall fun a => euclideanSq_le_card_mul_sq fun i =>
      abs_meanCoord_le a D hX hXs (coordOf b i))
  rwa [integral_const, probReal_univ, one_smul] at h

/-- The variance of the `2d`-vector `A*(D)⁻¹ X* - X`: the sum of the variances of its two blocks. -/
def pairVariance (P : Measure (GeneralCoefficientField d Λ)) (D : Domain d) (X Xs : BlockVec d) :
    ℝ :=
  vecVariance P (fun a => starMeanSide a D X Xs true) +
    vecVariance P (fun a => starMeanSide a D X Xs false)

theorem pairVariance_le {P : Measure (GeneralCoefficientField d Λ)} [IsProbabilityMeasure P]
    (D : Domain d) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    pairVariance P D X Xs ≤ 2 * (d * starMeanBound d Λ ^ 2) := by
  have h1 := vecVariance_starMeanSide_le (P := P) D hX hXs true
  have h2 := vecVariance_starMeanSide_le (P := P) D hX hXs false
  unfold pairVariance
  linarith

/-- The averages are covariant: `A*(D)⁻¹` of `T_y a` is `A*(y + D)⁻¹` of `a`. -/
theorem starMeanSide_translate (a : GeneralCoefficientField d Λ) (y : Vec d) (D : Domain d)
    (X Xs : BlockVec d) (b : Bool) :
    starMeanSide (a.translate y) D X Xs b = starMeanSide a (shiftDomain D y) X Xs b := by
  funext i
  simp only [starMeanSide, meanCoord, GeneralCoefficientField.coarseStarInv_translate]

/-- The variance of a random vector is invariant under the translations of `ℤ^d`. -/
theorem vecVariance_comp_translate_general {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (z : LatticeIndex d) {Y : GeneralCoefficientField d Λ → Vec d}
    (hY : ∀ i, Measurable fun a => Y a i) :
    vecVariance P (fun a => Y (a.translate (latticeShift z))) = vecVariance P Y := by
  unfold vecVariance
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : ∫ a, Y (a.translate (latticeShift z)) i ∂P = ∫ a, Y a i ∂P :=
    (identDistrib_comp_translate hP (hY i) z).integral_eq
  rw [hm]
  exact (identDistrib_comp_translate hP (g := fun a => (Y a i - ∫ b, Y b i ∂P) ^ 2)
    (((hY i).sub_const _).pow_const 2) z).integral_eq

/-! ## Independence of the averages on the corner subcubes -/

theorem indepFun_meanCoord_corner [NeZero d] {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {n : ℕ} (hn : 1 ≤ n) (X Xs : BlockVec d) (α : BlockCoord d) :
    ProbabilityTheory.IndepFun
      (fun a : GeneralCoefficientField d Λ =>
        meanCoord (a.coarseStarInv (subcubeDomain d n (fun _ => 0))) X Xs α)
      (fun a => meanCoord (a.coarseStarInv (subcubeDomain d n (fun _ => 2))) X Xs α) P := by
  have hsep : ∃ t : ℝ, 1 < t ∧ ∀ x ∈ triadicSubcube (d := d) n (fun _ => 0),
      ∀ y ∈ triadicSubcube (d := d) n (fun _ => 2), t ≤ euclideanNorm (x - y) :=
    ⟨(3 : ℝ) ^ n, one_lt_pow₀ (by norm_num) (by omega), fun x hx y hy =>
      le_euclideanNorm_sub_of_corner hx hy⟩
  have hind := hP.2.2 (triadicSubcube (d := d) n (fun _ => 0))
    (triadicSubcube (d := d) n (fun _ => 2)) (isOpen_triadicSubcube n _).measurableSet
    (isOpen_triadicSubcube n _).measurableSet hsep
  have hmeas : ∀ k : Fin d → Fin 3, @Measurable (GeneralCoefficientField d Λ) ℝ
      (generalLocalSigma (triadicSubcube n k)) _
      fun a => meanCoord (a.coarseStarInv (subcubeDomain d n k)) X Xs α := fun k => by
    have h := measurable_meanCoord_localSigma (Λ := Λ) (subcubeDomain d n k) X Xs α
    rw [coe_subcubeDomain] at h
    exact h
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le_right
    (ProbabilityTheory.indep_of_indep_of_le_left hind (hmeas _).comap_le) (hmeas _).comap_le

theorem indepFun_starMeanSide_corner [NeZero d] {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {n : ℕ} (hn : 1 ≤ n) (X Xs : BlockVec d) (b : Bool)
    (i : Fin d) :
    ProbabilityTheory.IndepFun
      (fun a : GeneralCoefficientField d Λ =>
        starMeanSide a (subcubeDomain d n (fun _ => 0)) X Xs b i)
      (fun a => starMeanSide a (subcubeDomain d n (fun _ => 2)) X Xs b i) P :=
  indepFun_meanCoord_corner hP hn X Xs (coordOf b i)

/-! ## The recursion for a random vector -/

theorem euclideanSq_sum_weight_le (A : (Fin d → Fin 3) → Vec d) (v : Vec d)
    (hv : ∀ i, v i = ∑ k, (1 / 3 ^ d : ℝ) * A k i) :
    euclideanSq v ≤ ∑ k, (1 / 3 ^ d : ℝ) * euclideanSq (A k) := by
  have h1 : euclideanSq v = ∑ i, v i ^ 2 := by simp only [euclideanSq, dot, ← sq]
  calc euclideanSq v = ∑ i, (∑ k, (1 / 3 ^ d : ℝ) * A k i) ^ 2 := by
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => by rw [hv i]
    _ ≤ ∑ i, ∑ k, (1 / 3 ^ d : ℝ) * A k i ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_sum_div_le_sum_sq_div (fun k => A k i)
    _ = ∑ k, (1 / 3 ^ d : ℝ) * euclideanSq (A k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        simp only [euclideanSq, dot, ← sq]

theorem integrable_euclideanSq_of_components {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Vec d} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P) :
    Integrable (fun ω => euclideanSq (X ω)) P := by
  simp only [euclideanSq, dot, ← sq]
  exact integrable_finsetSum _ fun i _ => (hX i).integrable_sq

/-- **The contraction step**: if `M` differs from the mean `3^{-d} Σ_k Z_k` of `3^d` random
vectors of variance `σ²`, two of which have independent components, by a vector of variance at
most `δ`, then `var[M] ≤ (1 - 9^{-d}) σ² + (1 + 9^d) δ`. -/
theorem vecVariance_succ_le_of_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → Vec d} {Z : (Fin d → Fin 3) → Ω → Vec d} {σ2 δ : ℝ}
    (hM : ∀ i, MemLp (fun ω => M ω i) 2 P) (hZm : ∀ k i, Measurable fun ω => Z k ω i)
    (hZ : ∀ k i, MemLp (fun ω => Z k ω i) 2 P) (hvar : ∀ k, vecVariance P (Z k) = σ2)
    {k₀ k₁ : Fin d → Fin 3} (hk : k₀ ≠ k₁)
    (hind : ∀ i, ProbabilityTheory.IndepFun (fun ω => Z k₀ ω i) (fun ω => Z k₁ ω i) P)
    (hδ : vecVariance P (fun ω => M ω - (1 / 3 ^ d : ℝ) • ∑ k, Z k ω) ≤ δ) :
    vecVariance P M ≤ (1 - 1 / 9 ^ d) * σ2 + (1 + 9 ^ d) * δ := by
  set w : ℝ := 1 / 3 ^ d with hw
  set Y : Ω → Vec d := fun ω => w • ∑ k, Z k ω
  set X : Ω → Vec d := fun ω => M ω - Y ω
  have hY : ∀ i, MemLp (fun ω => Y ω i) 2 P := memLp_smul_sum_apply w hZ
  have hX : ∀ i, MemLp (fun ω => X ω i) 2 P := fun i => (hM i).sub (hY i)
  have hYvar := vecVariance_smul_sum_le_of_indepFun (P := P) w hZm hZ hvar hk hind
  have hcard : (Fintype.card (Fin d → Fin 3) : ℝ) = 3 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at hYvar
  have hY' : vecVariance P Y ≤ (1 - 2 / 9 ^ d) * σ2 := by
    refine hYvar.trans (le_of_eq ?_)
    rw [hw]
    have h3 : (0 : ℝ) < 3 ^ d := by positivity
    have h9 : (9 : ℝ) ^ d = (3 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h9]
    field_simp
  have hδ' : vecVariance P X ≤ δ := hδ
  have ht : (0 : ℝ) < 1 / 9 ^ d := by positivity
  have hsplit : M = fun ω => X ω + Y ω := funext fun ω => (sub_add_cancel _ _).symm
  have e : vecVariance P M = vecVariance P (fun ω => X ω + Y ω) := congrArg (vecVariance P) hsplit
  rw [e]
  refine (vecVariance_add_le hX hY ht).trans ?_
  have hσ0 : 0 ≤ σ2 := by
    rw [← hvar k₀]
    exact vecVariance_nonneg _
  have hinv : (1 / 9 ^ d : ℝ)⁻¹ = 9 ^ d := by rw [one_div, inv_inv]
  rw [hinv]
  have e1 : (1 + 1 / 9 ^ d) * (1 - 2 / 9 ^ d) ≤ (1 - 1 / 9 ^ d : ℝ) := by
    have h0 : 0 < (9 : ℝ) ^ d := by positivity
    simp only [div_eq_mul_inv]
    have hi : 0 < ((9 : ℝ) ^ d)⁻¹ := inv_pos.mpr h0
    nlinarith [mul_pos hi hi]
  have e2 := mul_le_mul_of_nonneg_left hY' (by positivity : (0 : ℝ) ≤ 1 + 1 / 9 ^ d)
  have e3 := mul_le_mul_of_nonneg_left hδ' (by positivity : (0 : ℝ) ≤ 1 + 9 ^ d)
  have e4 := mul_le_mul_of_nonneg_right e1 hσ0
  nlinarith

/-! ## Step 1: the difference of the averages across one scale -/

/-- The difference `M(□_{n+1}) - 3^{-d} Σ_k M(z_k + □_n)` of the averages (first or second
block). -/
def meanDiff (a : GeneralCoefficientField d Λ) (n : ℕ) (X Xs : BlockVec d) (b : Bool) : Vec d :=
  starMeanSide a (triadicCubeDomain d (n + 1)) X Xs b -
    (1 / 3 ^ d : ℝ) • ∑ k : Fin d → Fin 3, starMeanSide a (subcubeDomain d n k) X Xs b

theorem subcubeDomain_eq (n : ℕ) (k : Fin d → Fin 3) :
    subcubeDomain d n k =
      shiftDomain (triadicCubeDomain d n) (latticeShift (subcubeOffset n k)) :=
  rfl

theorem memLp_meanDiff {P : Measure (GeneralCoefficientField d Λ)} [IsProbabilityMeasure P]
    {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) {n : ℕ}
    (b : Bool) (i : Fin d) : MemLp (fun a => meanDiff a n X Xs b i) 2 P := by
  have hM := memLp_starMeanSide (P := P) (triadicCubeDomain d (n + 1)) hX hXs b i
  have hY := memLp_smul_sum_apply (P := P)
    (Z := fun k a => starMeanSide a (subcubeDomain d n k) X Xs b) (1 / 3 ^ d : ℝ)
    (fun k i => memLp_starMeanSide (subcubeDomain d n k) hX hXs b i) i
  exact hM.sub hY

/-- Jensen: `|⨍_Q (g - h)|² ≤ ⨍_Q |g - h|²`. -/
theorem euclideanSq_setAverage_sub_le {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) {g h : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict Q))
    (hh : MemLp h 2 (volume.restrict Q)) :
    euclideanSq (fun i => ⨍ x in Q, (g x i - h x i)) ≤ ⨍ x in Q, euclideanSq (g x - h x) := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQ
  have hd : MemLp (g - h) 2 (volume.restrict Q) := hg.sub hh
  have hA2 : ∀ i, (⨍ x in Q, (g x i - h x i)) ^ 2 ≤ ⨍ x in Q, (g x i - h x i) ^ 2 := fun i =>
    sq_setAverage_le hQ0 hQ ((MemLp.eval hd i).integrable one_le_two)
      (MemLp.eval hd i).integrable_sq
  have hint : ∀ i, Integrable (fun x => (g x i - h x i) ^ 2) (volume.restrict Q) := fun i =>
    (MemLp.eval hd i).integrable_sq
  have hsum : ⨍ x in Q, euclideanSq (g x - h x) = ∑ i, ⨍ x in Q, (g x i - h x i) ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    simp only [euclideanSq, dot, Pi.sub_apply, ← sq]
    rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [setAverage_eq, smul_eq_mul]
  rw [hsum]
  simp only [euclideanSq, dot, ← sq]
  exact Finset.sum_le_sum fun i _ => hA2 i

/-- The coercivity of the representative pairing, averaged over `Q`. -/
theorem euclideanSq_setAverage_pair_le (a : GeneralCoefficientField d Λ) {Q : Set (Vec d)}
    (hQ0 : volume Q ≠ 0) (hQ : volume Q ≠ ⊤) {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS₁ : MemLp S₁ 2 (volume.restrict Q)) (hS₂ : MemLp S₂ 2 (volume.restrict Q))
    (hT₁ : MemLp T₁ 2 (volume.restrict Q)) (hT₂ : MemLp T₂ 2 (volume.restrict Q)) :
    euclideanSq (fun i => ⨍ x in Q, (S₁ x i - T₁ x i)) +
        euclideanSq (fun i => ⨍ x in Q, (S₂ x i - T₂ x i)) ≤
      2 * blockBoundConst Λ * ⨍ x in Q, (1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) := by
  refine (add_le_add (euclideanSq_setAverage_sub_le hQ0 hQ hS₁ hT₁)
    (euclideanSq_setAverage_sub_le hQ0 hQ hS₂ hT₂)).trans ?_
  have hd1 : MemLp (S₁ - T₁) 2 (volume.restrict Q) := hS₁.sub hT₁
  have hd2 : MemLp (S₂ - T₂) 2 (volume.restrict Q) := hS₂.sub hT₂
  have hi1 : Integrable (fun x => euclideanSq (S₁ x - T₁ x)) (volume.restrict Q) :=
    integrable_euclideanSq_of_memLp hd1
  have hi2 : Integrable (fun x => euclideanSq (S₂ x - T₂ x)) (volume.restrict Q) :=
    integrable_euclideanSq_of_memLp hd2
  have hrp : Integrable (fun x => (1 / 2 : ℝ) * representativePairing (a x)
      (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) (volume.restrict Q) :=
    (a.integrable_representativePairing hd1 hd2 hd1 hd2).const_mul _
  have hsplit : (⨍ x in Q, euclideanSq (S₁ x - T₁ x)) + ⨍ x in Q, euclideanSq (S₂ x - T₂ x) =
      ⨍ x in Q, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x)) := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hi1 hi2, smul_add]
  have hpt : ∀ x, euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x) ≤
      2 * blockBoundConst Λ * ((1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) := fun x => by
    have h := a.euclideanSq_add_le_mul_representativePairing x (S₁ x - T₁ x) (S₂ x - T₂ x)
    unfold blockBoundConst
    linarith
  rw [hsplit]
  calc ⨍ x in Q, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x))
      ≤ ⨍ x in Q, 2 * blockBoundConst Λ * ((1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) :=
        setAverage_mono_of_integrableOn (hi1.add hi2) (hrp.const_mul _) hpt
    _ = 2 * blockBoundConst Λ * ⨍ x in Q, (1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
        ring

/-- The coordinates of the difference of the averages. -/
theorem meanDiff_apply_eq (a : GeneralCoefficientField d Λ) (n : ℕ) (X Xs : BlockVec d)
    (b : Bool) {S : Vec d → Vec d} {T : (Fin d → Fin 3) → Vec d → Vec d}
    (hS : MemLp S 2 (volume.restrict (triadicCube d (n + 1))))
    (hT : ∀ k, MemLp (T k) 2 (volume.restrict (triadicSubcube n k)))
    (hSavg : ∀ i, ⨍ x in triadicCube d (n + 1), S x i =
      starMeanSide a (triadicCubeDomain d (n + 1)) X Xs b i)
    (hTavg : ∀ k i, ⨍ x in triadicSubcube n k, T k x i =
      starMeanSide a (subcubeDomain d n k) X Xs b i) (i : Fin d) :
    meanDiff a n X Xs b i =
      ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * ⨍ x in triadicSubcube n k, (S x i - T k x i) := by
  have hUfin : volume (triadicCube d (n + 1)) ≠ ⊤ := volume_triadicCube_ne_top d (n + 1)
  have : IsFiniteMeasure (volume.restrict (triadicCube d (n + 1))) :=
    isFiniteMeasure_restrict.mpr hUfin
  have hpart := setAverage_eq_sum_of_partition hUfin (isOpen_triadicSubcube (d := d) n)
    (pairwise_disjoint_triadicSubcube n) (triadicSubcube_subset n) (volume_triadicCube_diff n)
    ((MemLp.eval hS i).integrable one_le_two)
  simp only [volumeReal_triadicSubcube_div] at hpart
  unfold meanDiff
  rw [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← hSavg i,
    Finset.sum_congr rfl fun k _ => (hTavg k i).symm, hpart, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hQ : volume (triadicSubcube (d := d) n k) ≠ ⊤ :=
    ne_top_of_le_ne_top hUfin (measure_mono (triadicSubcube_subset n k))
  have : IsFiniteMeasure (volume.restrict (triadicSubcube (d := d) n k)) :=
    isFiniteMeasure_restrict.mpr hQ
  have hSk : MemLp S 2 (volume.restrict (triadicSubcube n k)) :=
    hS.mono_measure (Measure.restrict_mono (triadicSubcube_subset n k) le_rfl)
  have i1 := (MemLp.eval hSk i).integrable one_le_two
  have i2 := (MemLp.eval (hT k) i).integrable one_le_two
  have hsub : (⨍ x in triadicSubcube n k, (S x i - T k x i)) =
      (⨍ x in triadicSubcube n k, S x i) - ⨍ x in triadicSubcube n k, T k x i := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_sub i1 i2, smul_sub]
  rw [hsub]
  ring

/-- **Step 1 of Lemma 10.14, pointwise**: with `C = blockBoundConst Λ`,
`|M_{n+1} - 3^{-d} Σ_k M(z_k + □_n)|² ≤ 2 C (3^{-d} Σ_k J(z_k + □_n) - J(□_{n+1}))`, from
Lemma 10.13, coercivity and Jensen. -/
theorem euclideanSq_meanDiff_le (a : GeneralCoefficientField d Λ) (n : ℕ) (X Xs : BlockVec d) :
    euclideanSq (meanDiff a n X Xs true) + euclideanSq (meanDiff a n X Xs false) ≤
      2 * blockBoundConst Λ * (∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
        a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs) := by
  have hUfin : volume (triadicCube d (n + 1)) ≠ ⊤ := volume_triadicCube_ne_top d (n + 1)
  have hQfin : ∀ k : Fin d → Fin 3, volume (triadicSubcube (d := d) n k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hUfin (measure_mono (triadicSubcube_subset n k))
  have hQ0 : ∀ k : Fin d → Fin 3, volume (triadicSubcube (d := d) n k) ≠ 0 := fun k =>
    ((isOpen_triadicSubcube n k).measure_pos volume (triadicSubcube_nonempty n k)).ne'
  obtain ⟨S₁, S₂, hS⟩ :=
    a.exists_isResponseMaximizer (triadicCubeDomain d (n + 1)) X.1 X.2 Xs.1 Xs.2
  choose T₁ T₂ hT using fun k : Fin d → Fin 3 =>
    a.exists_isResponseMaximizer (subcubeDomain d n k) X.1 X.2 Xs.1 Xs.2
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin d → Fin 3 =>
      ((subcubeDomain d n k : Domain d) : Set (Vec d))) := by
    intro k k' hkk'
    have h := pairwise_disjoint_triadicSubcube (d := d) n hkk'
    simpa only [Function.onFun, coe_subcubeDomain] using h
  have hsub : ∀ k : Fin d → Fin 3, ((subcubeDomain d n k : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (n + 1) : Domain d) : Set (Vec d)) := fun k => by
    rw [coe_subcubeDomain, coe_triadicCubeDomain]
    exact triadicSubcube_subset n k
  have hcover : volume (((triadicCubeDomain d (n + 1) : Domain d) : Set (Vec d)) \
      ⋃ k : Fin d → Fin 3, ((subcubeDomain d n k : Domain d) : Set (Vec d))) = 0 := by
    simp only [coe_subcubeDomain, coe_triadicCubeDomain]
    exact volume_triadicCube_diff n
  have h13 := a.lemma_10_13 (triadicCubeDomain d (n + 1)) (subcubeDomain d n) hdisj hsub hcover
    hS hT
  simp only [coe_subcubeDomain, coe_triadicCubeDomain, volumeReal_triadicSubcube_div] at h13
  have hS' : a.IsResponseMaximizer (triadicCube d (n + 1)) X.1 X.2 Xs.1 Xs.2 S₁ S₂ := hS
  have hT' : ∀ k, a.IsResponseMaximizer (triadicSubcube n k) X.1 X.2 Xs.1 Xs.2 (T₁ k) (T₂ k) :=
    fun k => by
      have h := hT k
      rwa [coe_subcubeDomain] at h
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d (n + 1))) := hS'.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d (n + 1))) := hS'.1.2.1.1
  have hT₁ : ∀ k, MemLp (T₁ k) 2 (volume.restrict (triadicSubcube n k)) := fun k => (hT' k).1.1.1
  have hT₂ : ∀ k, MemLp (T₂ k) 2 (volume.restrict (triadicSubcube n k)) :=
    fun k => (hT' k).1.2.1.1
  have hSk₁ : ∀ k, MemLp S₁ 2 (volume.restrict (triadicSubcube n k)) := fun k =>
    hS₁.mono_measure (Measure.restrict_mono (triadicSubcube_subset n k) le_rfl)
  have hSk₂ : ∀ k, MemLp S₂ 2 (volume.restrict (triadicSubcube n k)) := fun k =>
    hS₂.mono_measure (Measure.restrict_mono (triadicSubcube_subset n k) le_rfl)
  have hid1 := fun i => meanDiff_apply_eq a n X Xs true hS₁ hT₁
    (fun i => setAverage_fst_eq a (triadicCubeDomain d (n + 1)) (U := triadicCube d (n + 1)) rfl
      X Xs hS' i)
    (fun k i => setAverage_fst_eq a (subcubeDomain d n k) (U := triadicSubcube n k)
      (coe_subcubeDomain n k) X Xs (hT' k) i) i
  have hid2 := fun i => meanDiff_apply_eq a n X Xs false hS₂ hT₂
    (fun i => setAverage_snd_eq a (triadicCubeDomain d (n + 1)) (U := triadicCube d (n + 1)) rfl
      X Xs hS' i)
    (fun k i => setAverage_snd_eq a (subcubeDomain d n k) (U := triadicSubcube n k)
      (coe_subcubeDomain n k) X Xs (hT' k) i) i
  have hw : ∑ _k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hJ13 : ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * ⨍ x in triadicSubcube n k,
      (1 / 2 : ℝ) * representativePairing (a x) (S₁ x - T₁ k x) (S₂ x - T₂ k x)
        (S₁ x - T₁ k x) (S₂ x - T₂ k x) =
      ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * (a.blockJ (triadicSubcube n k) X Xs -
        a.blockJ (triadicCube d (n + 1)) X Xs) := h13
  calc euclideanSq (meanDiff a n X Xs true) + euclideanSq (meanDiff a n X Xs false)
      ≤ ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * euclideanSq
          (fun i => ⨍ x in triadicSubcube n k, (S₁ x i - T₁ k x i)) +
        ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * euclideanSq
          (fun i => ⨍ x in triadicSubcube n k, (S₂ x i - T₂ k x i)) :=
        add_le_add
          (euclideanSq_sum_weight_le (fun k i => ⨍ x in triadicSubcube n k, (S₁ x i - T₁ k x i))
            _ hid1)
          (euclideanSq_sum_weight_le (fun k i => ⨍ x in triadicSubcube n k, (S₂ x i - T₂ k x i))
            _ hid2)
    _ = ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * (euclideanSq
          (fun i => ⨍ x in triadicSubcube n k, (S₁ x i - T₁ k x i)) +
        euclideanSq (fun i => ⨍ x in triadicSubcube n k, (S₂ x i - T₂ k x i))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * (2 * blockBoundConst Λ *
          ⨍ x in triadicSubcube n k, (1 / 2 : ℝ) * representativePairing (a x)
            (S₁ x - T₁ k x) (S₂ x - T₂ k x) (S₁ x - T₁ k x) (S₂ x - T₂ k x)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (euclideanSq_setAverage_pair_le a (hQ0 k) (hQfin k) (hSk₁ k) (hSk₂ k) (hT₁ k) (hT₂ k))
          (by positivity)
    _ = 2 * blockBoundConst Λ * ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
          ⨍ x in triadicSubcube n k, (1 / 2 : ℝ) * representativePairing (a x)
            (S₁ x - T₁ k x) (S₂ x - T₂ k x) (S₁ x - T₁ k x) (S₂ x - T₂ k x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 2 * blockBoundConst Λ * (∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
        a.blockJ (triadicSubcube n k) X Xs - a.blockJ (triadicCube d (n + 1)) X Xs) := by
        rw [hJ13]
        congr 1
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

/-- **Step 1 of Lemma 10.14 in expectation**: the expected squared differences are at most
`2 C τ_n`. -/
theorem integral_meanDiff_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (n : ℕ) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) :
    (∫ a, euclideanSq (meanDiff a n X Xs true) ∂P) +
        ∫ a, euclideanSq (meanDiff a n X Xs false) ∂P ≤
      2 * blockBoundConst Λ * blockSubadditivityDefect P n := by
  have : IsProbabilityMeasure P := hP.1
  have hi : ∀ b : Bool, Integrable (fun a => euclideanSq (meanDiff a n X Xs b)) P := fun b =>
    integrable_euclideanSq_of_components fun i => memLp_meanDiff hX hXs b i
  rw [← integral_add (hi true) (hi false)]
  have hJn : Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (triadicCube d (n + 1)) X Xs) P :=
    integrable_blockJ (triadicCubeDomain d (n + 1)) X Xs
  have hJk : ∀ k : Fin d → Fin 3, Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (triadicSubcube n k) X Xs) P := fun k => by
    simpa only [coe_subcubeDomain] using integrable_blockJ (subcubeDomain d n k) X Xs
  have hsum : Integrable (fun a : GeneralCoefficientField d Λ =>
      ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * a.blockJ (triadicSubcube n k) X Xs) P :=
    integrable_finsetSum _ fun k _ => (hJk k).const_mul _
  have hR : Integrable (fun a : GeneralCoefficientField d Λ => 2 * blockBoundConst Λ *
      (∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * a.blockJ (triadicSubcube n k) X Xs -
        a.blockJ (triadicCube d (n + 1)) X Xs)) P :=
    (hsum.sub hJn).const_mul _
  refine (integral_mono_of_nonneg
    (f := fun a => euclideanSq (meanDiff a n X Xs true) + euclideanSq (meanDiff a n X Xs false))
    (Eventually.of_forall fun a =>
    add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _)) hR
    (Eventually.of_forall fun a => euclideanSq_meanDiff_le a n X Xs)).trans ?_
  rw [integral_const_mul, integral_sub hsum hJn,
    integral_finsetSum _ fun k _ => (hJk k).const_mul _]
  simp only [integral_const_mul]
  have hstat : ∀ k : Fin d → Fin 3, ∫ a, a.blockJ (triadicSubcube n k) X Xs ∂P =
      ∫ a, a.blockJ (triadicCube d n) X Xs ∂P := fun k => by
    have h := integral_blockJ_shiftDomain (triadicCubeDomain d n) hP (subcubeOffset n k) X Xs
    have e : (triadicSubcube n k : Set (Vec d)) =
        ((subcubeDomain d n k : Domain d) : Set (Vec d)) := (coe_subcubeDomain n k).symm
    rw [e]
    exact h
  have hw : ∑ _k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hsumJ : ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
      ∫ a, a.blockJ (triadicSubcube n k) X Xs ∂P = ∫ a, a.blockJ (triadicCube d n) X Xs ∂P := by
    simp only [hstat, ← Finset.sum_mul, hw, one_mul]
  rw [hsumJ]
  have hτ : ∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
      ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P ≤ blockSubadditivityDefect P n :=
    le_ciSup (bddAbove_blockSubadditivityDefect hP n)
      ((⟨X, hX⟩, ⟨Xs, hXs⟩) : blockUnitBall d × blockUnitBall d)
  exact mul_le_mul_of_nonneg_left hτ
    (mul_nonneg (by norm_num) (blockBoundConst_pos Λ).le)

/-! ## The recursion for the variance -/

theorem variance_succ_le_side [NeZero d] {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    vecVariance P (fun a => starMeanSide a (triadicCubeDomain d (n + 1)) X Xs b) ≤
      (1 - 1 / 9 ^ d) * vecVariance P (fun a => starMeanSide a (triadicCubeDomain d n) X Xs b) +
        (1 + 9 ^ d) * ∫ a, euclideanSq (meanDiff a n X Xs b) ∂P := by
  have : IsProbabilityMeasure P := hP.1
  have hvar : ∀ k : Fin d → Fin 3,
      vecVariance P (fun a => starMeanSide a (subcubeDomain d n k) X Xs b) =
        vecVariance P (fun a => starMeanSide a (triadicCubeDomain d n) X Xs b) := fun k => by
    have e : (fun a : GeneralCoefficientField d Λ => starMeanSide a (subcubeDomain d n k) X Xs b) =
        fun a => starMeanSide (a.translate (latticeShift (subcubeOffset n k)))
          (triadicCubeDomain d n) X Xs b :=
      funext fun a => (starMeanSide_translate a (latticeShift (subcubeOffset n k))
        (triadicCubeDomain d n) X Xs b).symm
    rw [e]
    exact vecVariance_comp_translate_general
      (Y := fun a => starMeanSide a (triadicCubeDomain d n) X Xs b) hP (subcubeOffset n k)
      fun i => measurable_starMeanSide_apply _ X Xs b i
  have hk : (fun _ : Fin d => (0 : Fin 3)) ≠ fun _ => 2 := fun h => by
    have h0 := congrFun h 0
    exact absurd h0 (by decide)
  exact vecVariance_succ_le_of_decomposition
    (M := fun a => starMeanSide a (triadicCubeDomain d (n + 1)) X Xs b)
    (Z := fun k a => starMeanSide a (subcubeDomain d n k) X Xs b)
    (fun i => memLp_starMeanSide _ hX hXs b i)
    (fun _ i => measurable_starMeanSide_apply _ X Xs b i)
    (fun _ i => memLp_starMeanSide _ hX hXs b i) hvar hk
    (fun i => indepFun_starMeanSide_corner hP hn X Xs b i)
    (vecVariance_le_integral_euclideanSq fun i => memLp_meanDiff hX hXs b i)

/-- **The recursion** `σ²_{n+1} ≤ (1 - 9^{-d}) σ²_n + (1 + 9^d) 2 C τ_n` for `n ≥ 1`. -/
theorem variance_succ_le [NeZero d] {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {n : ℕ} (hn : 1 ≤ n) :
    pairVariance P (triadicCubeDomain d (n + 1)) X Xs ≤
      (1 - 1 / 9 ^ d) * pairVariance P (triadicCubeDomain d n) X Xs +
        (1 + 9 ^ d) * (2 * blockBoundConst Λ) * blockSubadditivityDefect P n := by
  have h1 := variance_succ_le_side hP hX hXs hn true
  have h2 := variance_succ_le_side hP hX hXs hn false
  have h3 := integral_meanDiff_le hP n hX hXs
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + 9 ^ d)
  unfold pairVariance
  nlinarith [h1, h2, h4]

/-! ## Lemma 10.14 -/

/-- **Lemma 10.14**: there are `κ(d) > 0` and `C(d, Λ) < ∞` such that, for every law satisfying
(0.10)-(0.11), every `X, X* ∈ B₁`, every `m ∈ ℕ` and every choice of the maximizers
`S(·, □_m, X, X*) = (S₁, S₂)` of (10.20), the spatial averages `⨍_{□_m} S` are integrable and
`var[⨍_{□_m} S] ≤ C 3^{-mκ} + C Σ_{n=0}^m 3^{-κ(m-n)} τ_n`. The variance of the `ℝ^{2d}`-valued
average is the sum of the variances of its two components. -/
def lemma_10_14_statement (d : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ X ∈ blockUnitBall d, ∀ Xs ∈ blockUnitBall d, ∀ m : ℕ,
      ∀ S₁ S₂ : GeneralCoefficientField d Λ → Vec d → Vec d,
        (∀ a : GeneralCoefficientField d Λ,
          a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 (S₁ a) (S₂ a)) →
        (∀ i, Integrable (fun a => ⨍ x in triadicCube d m, S₁ a x i) P) ∧
        (∀ i, Integrable (fun a => ⨍ x in triadicCube d m, S₂ a x i) P) ∧
        vecVariance P (fun a i => ⨍ x in triadicCube d m, S₁ a x i) +
            vecVariance P (fun a i => ⨍ x in triadicCube d m, S₂ a x i) ≤
          C * (3 : ℝ) ^ (-(κ * m)) + C * ∑ n ∈ Finset.range (m + 1),
            (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) * blockSubadditivityDefect P n

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the recursion `σ_{n+1} ≤ θσ_n + Cτ_n^{1/2}` for the standard deviation, iterated and squared with Cauchy-Schwarz (AKM 4207-4241) replaced by the linear recursion `σ²_{n+1} ≤ (1 − 9^{-d})σ²_n + Kτ_n` for the variance (`le_of_recursion`); the printed step is correct.

**Lemma 10.14**: `lemma_10_14_statement`. -/
theorem lemma_10_14_holds (d : ℕ) : lemma_10_14_statement d := by
  unfold lemma_10_14_statement
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun Λ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩⟩⟩
    simp [vecVariance]
  have : NeZero d := ⟨hd.ne'⟩
  set ρ : ℝ := 1 - 1 / 9 ^ d with hρdef
  have h9 : (1 : ℝ) < 9 ^ d := one_lt_pow₀ (by norm_num) (NeZero.ne d)
  have hρ0 : 0 < ρ := by
    rw [hρdef, sub_pos, div_lt_one (by positivity)]
    exact h9
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    have : (0 : ℝ) < 1 / 9 ^ d := by positivity
    linarith
  set κ : ℝ := Real.logb 3 ρ⁻¹ with hκdef
  have hκ : 0 < κ := Real.logb_pos (by norm_num) (one_lt_inv₀ hρ0 |>.mpr hρ1)
  have h3κ : (3 : ℝ) ^ (-κ) = ρ := by
    rw [Real.rpow_neg (by norm_num), hκdef, Real.rpow_logb (by norm_num) (by norm_num)
      (inv_pos.mpr hρ0), inv_inv]
  have hpowκ : ∀ k : ℕ, (3 : ℝ) ^ (-(κ * k)) = ρ ^ k := fun k => by
    rw [← h3κ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  refine ⟨κ, hκ, fun Λ => ?_⟩
  set B : ℝ := 2 * (d * starMeanBound d Λ ^ 2) with hBdef
  set K : ℝ := (1 + 9 ^ d) * (2 * blockBoundConst Λ) with hKdef
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    positivity
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (blockBoundConst_pos Λ).le)
  refine ⟨max (B / ρ) (K / ρ), le_max_of_le_left (div_nonneg hB0 hρ0.le), ?_⟩
  intro P hP X hX Xs hXs m S₁ S₂ hS
  have : IsProbabilityMeasure P := hP.1
  have e1 : (fun a i => ⨍ x in triadicCube d m, S₁ a x i) =
      fun a => starMeanSide a (triadicCubeDomain d m) X Xs true := funext fun a => funext fun i =>
    setAverage_fst_eq a (triadicCubeDomain d m) (U := triadicCube d m) rfl X Xs (hS a) i
  have e2 : (fun a i => ⨍ x in triadicCube d m, S₂ a x i) =
      fun a => starMeanSide a (triadicCubeDomain d m) X Xs false := funext fun a => funext fun i =>
    setAverage_snd_eq a (triadicCubeDomain d m) (U := triadicCube d m) rfl X Xs (hS a) i
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have e : (fun a => ⨍ x in triadicCube d m, S₁ a x i) =
        fun a => starMeanSide a (triadicCubeDomain d m) X Xs true i := funext fun a =>
      congrFun (congrFun e1 a) i
    rw [e]
    exact (memLp_starMeanSide (triadicCubeDomain d m) hX hXs true i).integrable one_le_two
  · have e : (fun a => ⨍ x in triadicCube d m, S₂ a x i) =
        fun a => starMeanSide a (triadicCubeDomain d m) X Xs false i := funext fun a =>
      congrFun (congrFun e2 a) i
    rw [e]
    exact (memLp_starMeanSide (triadicCubeDomain d m) hX hXs false i).integrable one_le_two
  rw [e1, e2]
  have hrec := le_of_recursion (σ := fun n => pairVariance P (triadicCubeDomain d n) X Xs)
    (τ := blockSubadditivityDefect P) (ρ := ρ) (B := B) (K := K) hρ0 hρ1.le hB0 hK0
    (fun n => blockSubadditivityDefect_nonneg hP n)
    (fun n => pairVariance_le (triadicCubeDomain d n) hX hXs)
    (fun _ hn => variance_succ_le hP hX hXs hn) m
  refine hrec.trans ?_
  have hC1 : B / ρ ≤ max (B / ρ) (K / ρ) := le_max_left _ _
  have hC2 : K / ρ ≤ max (B / ρ) (K / ρ) := le_max_right _ _
  have hpm : (3 : ℝ) ^ (-(κ * m)) = ρ ^ m := hpowκ m
  have hterm : ∀ n ∈ Finset.range (m + 1),
      (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) = ρ ^ (m - n) := fun n hn => by
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [← hpowκ (m - n), Nat.cast_sub hnm]
  have hsum_eq : ∑ n ∈ Finset.range (m + 1),
      (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) * blockSubadditivityDefect P n =
      ∑ n ∈ Finset.range (m + 1), ρ ^ (m - n) * blockSubadditivityDefect P n :=
    Finset.sum_congr rfl fun n hn => by rw [hterm n hn]
  rw [hpm, hsum_eq]
  have hs0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), ρ ^ (m - n) * blockSubadditivityDefect P n :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg (pow_nonneg hρ0.le _) (blockSubadditivityDefect_nonneg hP n)
  have hρm : 0 ≤ ρ ^ m := pow_nonneg hρ0.le m
  have h5 := mul_le_mul_of_nonneg_right hC1 hρm
  have h6 := mul_le_mul_of_nonneg_right hC2 hs0
  linarith

end QSH
