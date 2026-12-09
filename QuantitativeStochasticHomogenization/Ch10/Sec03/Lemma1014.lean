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
* (iv) (2.40): the triangle inequality for `var^{1/2}` (`sqrt_vecVariance_add_le`) gives the
  recursion `σ_{n+1} ≤ θ σ_n + (2 C τ_n)^{1/2}` for the standard deviation, `θ = (1 - 2·9^{-d})^{1/2}`
  (`sqrt_pairVariance_succ_le`); it is iterated (`le_of_sqrt_recursion`) and squared with
  Cauchy-Schwarz (`sq_sum_le_geom`), with `3^{-κ} = θ`.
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

/-- **The triangle inequality for the standard deviation**:
`var[X + Y]^{1/2} ≤ var[X]^{1/2} + var[Y]^{1/2}`, since `var^{1/2}` is a seminorm on `L²(P)`. It is
the minimum over `t > 0` of the bound `var[X + Y] ≤ (1 + t) var[Y] + (1 + t⁻¹) var[X]`. -/
theorem sqrt_vecVariance_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → Vec d} (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) :
    Real.sqrt (vecVariance P (fun ω => X ω + Y ω)) ≤
      Real.sqrt (vecVariance P X) + Real.sqrt (vecVariance P Y) := by
  have ha : 0 ≤ vecVariance P X := vecVariance_nonneg _
  have hb : 0 ≤ vecVariance P Y := vecVariance_nonneg _
  set sa := Real.sqrt (vecVariance P X) with hsadef
  set sb := Real.sqrt (vecVariance P Y) with hsbdef
  have hsa : 0 ≤ sa := Real.sqrt_nonneg _
  have hsb : 0 ≤ sb := Real.sqrt_nonneg _
  have ha2 : vecVariance P X = sa ^ 2 := (Real.sq_sqrt ha).symm
  have hb2 : vecVariance P Y = sb ^ 2 := (Real.sq_sqrt hb).symm
  have hbound : ∀ δ, 0 < δ →
      vecVariance P (fun ω => X ω + Y ω) ≤ (sa + sb) ^ 2 + δ * (sa + sb) := by
    intro δ hδ
    have hA : 0 < sa + δ := by positivity
    have hB : 0 < sb + δ := by positivity
    have htp : 0 < (sa + δ) / (sb + δ) := div_pos hA hB
    have h1 := vecVariance_add_le hX hY htp
    rw [ha2, hb2] at h1
    have e1 : (sa + δ) / (sb + δ) * sb ^ 2 ≤ (sa + δ) * sb := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB]
      nlinarith [mul_nonneg (mul_nonneg hA.le hsb) hδ.le]
    have e2 : ((sa + δ) / (sb + δ))⁻¹ * sa ^ 2 ≤ (sb + δ) * sa := by
      rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hA]
      nlinarith [mul_nonneg (mul_nonneg hB.le hsa) hδ.le]
    nlinarith [h1, e1, e2]
  have key : vecVariance P (fun ω => X ω + Y ω) ≤ (sa + sb) ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : 0 < sa + sb + 1 := by positivity
    refine (hbound _ (div_pos hε hpos)).trans ?_
    have : ε / (sa + sb + 1) * (sa + sb) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    linarith
  calc Real.sqrt (vecVariance P (fun ω => X ω + Y ω)) ≤ Real.sqrt ((sa + sb) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = sa + sb := Real.sqrt_sq (by positivity)

/-- **(2.40) for one decomposition**: if `M` differs from the mean `3^{-d} Σ_k Z_k` of `3^d` random
vectors of variance `σ²`, two of which have independent components, by a vector of variance at
most `δ`, then `var[M]^{1/2} ≤ θ σ + δ^{1/2}` with `θ = (1 - 2·9^{-d})^{1/2}`: the triangle
inequality for `var^{1/2}` and (2.39). -/
theorem sqrt_vecVariance_le_of_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → Vec d} {Z : (Fin d → Fin 3) → Ω → Vec d} {σ2 δ : ℝ}
    (hM : ∀ i, MemLp (fun ω => M ω i) 2 P) (hZm : ∀ k i, Measurable fun ω => Z k ω i)
    (hZ : ∀ k i, MemLp (fun ω => Z k ω i) 2 P) (hvar : ∀ k, vecVariance P (Z k) = σ2)
    {k₀ k₁ : Fin d → Fin 3} (hk : k₀ ≠ k₁)
    (hind : ∀ i, ProbabilityTheory.IndepFun (fun ω => Z k₀ ω i) (fun ω => Z k₁ ω i) P)
    (hδ : vecVariance P (fun ω => M ω - (1 / 3 ^ d : ℝ) • ∑ k, Z k ω) ≤ δ) :
    Real.sqrt (vecVariance P M) ≤ Real.sqrt (1 - 2 / 9 ^ d) * Real.sqrt σ2 + Real.sqrt δ := by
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
  have hσ0 : 0 ≤ σ2 := by
    rw [← hvar k₀]
    exact vecVariance_nonneg _
  have hsplit : M = fun ω => X ω + Y ω := funext fun ω => (sub_add_cancel _ _).symm
  rw [hsplit]
  refine (sqrt_vecVariance_add_le hX hY).trans ?_
  have h1 : Real.sqrt (vecVariance P X) ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ'
  have h2 : Real.sqrt (vecVariance P Y) ≤ Real.sqrt (1 - 2 / 9 ^ d) * Real.sqrt σ2 := by
    rw [← Real.sqrt_mul' _ hσ0]
    exact Real.sqrt_le_sqrt hY'
  linarith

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

/-! ## The recursion for the standard deviation -/

/-- (2.40) for one block of the average: `var[M_{n+1}]^{1/2} ≤ θ var[M_n]^{1/2} + E[|M_{n+1} - 3^{-d}Σ_k M(z_k + □_n)|²]^{1/2}`
for `n ≥ 1`. -/
theorem sqrt_variance_succ_le_side [NeZero d] {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    Real.sqrt (vecVariance P (fun a => starMeanSide a (triadicCubeDomain d (n + 1)) X Xs b)) ≤
      Real.sqrt (1 - 2 / 9 ^ d) *
          Real.sqrt (vecVariance P (fun a => starMeanSide a (triadicCubeDomain d n) X Xs b)) +
        Real.sqrt (∫ a, euclideanSq (meanDiff a n X Xs b) ∂P) := by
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
  exact sqrt_vecVariance_le_of_decomposition
    (M := fun a => starMeanSide a (triadicCubeDomain d (n + 1)) X Xs b)
    (Z := fun k a => starMeanSide a (subcubeDomain d n k) X Xs b)
    (fun i => memLp_starMeanSide _ hX hXs b i)
    (fun _ i => measurable_starMeanSide_apply _ X Xs b i)
    (fun _ i => memLp_starMeanSide _ hX hXs b i) hvar hk
    (fun i => indepFun_starMeanSide_corner hP hn X Xs b i)
    (vecVariance_le_integral_euclideanSq fun i => memLp_meanDiff hX hXs b i)

/-- The triangle inequality in `ℝ²`. -/
private theorem sqrt_sq_add_sq_le_l1014 (a₁ a₂ b₁ b₂ : ℝ) :
    Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have hA2 : Real.sqrt (a₁ ^ 2 + a₂ ^ 2) ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (b₁ ^ 2 + b₂ ^ 2) ^ 2 = b₁ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hAB : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]))
  calc Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
        Real.sqrt ((Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hA2, hB2, hAB])
    _ = _ := Real.sqrt_sq (by positivity)

/-- **The recursion (2.40)** `σ_{n+1} ≤ θ σ_n + (2 C τ_n)^{1/2}` for the standard deviation
`σ_n = var[⨍_{□_n} S]^{1/2}` and `n ≥ 1`, with `θ = (1 - 2·9^{-d})^{1/2}`: the triangle inequality
for `var^{1/2}` applied to (2.36) and (2.39). -/
theorem sqrt_pairVariance_succ_le [NeZero d] {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (pairVariance P (triadicCubeDomain d (n + 1)) X Xs) ≤
      Real.sqrt (1 - 2 / 9 ^ d) * Real.sqrt (pairVariance P (triadicCubeDomain d n) X Xs) +
        Real.sqrt (2 * blockBoundConst Λ * blockSubadditivityDefect P n) := by
  have : IsProbabilityMeasure P := hP.1
  have h1 := sqrt_variance_succ_le_side hP hX hXs hn true
  have h2 := sqrt_variance_succ_le_side hP hX hXs hn false
  have h3 := integral_meanDiff_le hP n hX hXs
  have hIt : 0 ≤ ∫ a, euclideanSq (meanDiff a n X Xs true) ∂P :=
    (vecVariance_nonneg _).trans (vecVariance_le_integral_euclideanSq fun i =>
      memLp_meanDiff hX hXs true i)
  have hIf : 0 ≤ ∫ a, euclideanSq (meanDiff a n X Xs false) ∂P :=
    (vecVariance_nonneg _).trans (vecVariance_le_integral_euclideanSq fun i =>
      memLp_meanDiff hX hXs false i)
  unfold pairVariance
  set θ := Real.sqrt (1 - 2 / 9 ^ d) with hθ
  set vt := vecVariance P (fun a => starMeanSide a (triadicCubeDomain d (n + 1)) X Xs true)
  set vf := vecVariance P (fun a => starMeanSide a (triadicCubeDomain d (n + 1)) X Xs false)
  set ut := vecVariance P (fun a => starMeanSide a (triadicCubeDomain d n) X Xs true)
  set uf := vecVariance P (fun a => starMeanSide a (triadicCubeDomain d n) X Xs false)
  set It := ∫ a, euclideanSq (meanDiff a n X Xs true) ∂P
  set If := ∫ a, euclideanSq (meanDiff a n X Xs false) ∂P
  have hvt : 0 ≤ vt := vecVariance_nonneg _
  have hvf : 0 ≤ vf := vecVariance_nonneg _
  have hut : 0 ≤ ut := vecVariance_nonneg _
  have huf : 0 ≤ uf := vecVariance_nonneg _
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have step1 : Real.sqrt (vt + vf) ≤ Real.sqrt ((θ * Real.sqrt ut + Real.sqrt It) ^ 2 +
      (θ * Real.sqrt uf + Real.sqrt If) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have g1 := pow_le_pow_left₀ (Real.sqrt_nonneg vt) h1 2
    have g2 := pow_le_pow_left₀ (Real.sqrt_nonneg vf) h2 2
    rw [Real.sq_sqrt hvt] at g1
    rw [Real.sq_sqrt hvf] at g2
    linarith
  have step2 := sqrt_sq_add_sq_le_l1014 (θ * Real.sqrt ut) (θ * Real.sqrt uf) (Real.sqrt It)
    (Real.sqrt If)
  have e1 : Real.sqrt ((θ * Real.sqrt ut) ^ 2 + (θ * Real.sqrt uf) ^ 2) =
      θ * Real.sqrt (ut + uf) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hut, Real.sq_sqrt huf, ← mul_add,
      Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0]
  have e2 : Real.sqrt (Real.sqrt It ^ 2 + Real.sqrt If ^ 2) = Real.sqrt (It + If) := by
    rw [Real.sq_sqrt hIt, Real.sq_sqrt hIf]
  have step3 : Real.sqrt (It + If) ≤
      Real.sqrt (2 * blockBoundConst Λ * blockSubadditivityDefect P n) := Real.sqrt_le_sqrt h3
  rw [e1, e2] at step2
  linarith

/-- **The iteration** of the recursion `s_{n+1} ≤ θ s_n + θ c t_n` (`n ≥ 1`), for `s_n ≤ θ S`:
`s_m ≤ θ^m S + c Σ_{n<m} θ^{m-n} t_n`. -/
theorem le_of_sqrt_recursion {s t : ℕ → ℝ} {θ S c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : 0 ≤ S) (hc : 0 ≤ c) (ht : ∀ n, 0 ≤ t n) (hsS : ∀ n, s n ≤ θ * S)
    (hrec : ∀ n, 1 ≤ n → s (n + 1) ≤ θ * s n + θ * c * t n) (m : ℕ) :
    s m ≤ θ ^ m * S + c * ∑ n ∈ Finset.range m, θ ^ (m - n) * t n := by
  have hsum0 : ∀ j, 0 ≤ ∑ n ∈ Finset.range j, θ ^ (j - n) * t n := fun j =>
    Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hθ0.le _) (ht n)
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    nlinarith [hsS 0]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, pow_one]
      nlinarith [hsS 1, mul_nonneg hc (hsum0 1)]
    · have h := hrec m hm
      have hsplit : ∑ n ∈ Finset.range (m + 1), θ ^ (m + 1 - n) * t n =
          θ * ∑ n ∈ Finset.range m, θ ^ (m - n) * t n + θ * t m := by
        rw [Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel_left, pow_one]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnm : n ≤ m := (Finset.mem_range.mp hn).le
        rw [Nat.sub_add_comm hnm, pow_succ]
        ring
      rw [hsplit, pow_succ]
      have := mul_le_mul_of_nonneg_left ih hθ0.le
      nlinarith [this, h]

/-- **Squaring with Cauchy-Schwarz**: `(Σ_{n<m} θ^{m-n} t_n)² ≤ (1 - θ)⁻¹ Σ_{n<m} θ^{m-n} t_n²`. -/
theorem sq_sum_le_geom {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (t : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range m, θ ^ (m - n) * t n) ^ 2 ≤
      (1 - θ)⁻¹ * ∑ n ∈ Finset.range m, θ ^ (m - n) * t n ^ 2 := by
  have hp : ∀ n, 0 ≤ θ ^ (m - n) := fun n => pow_nonneg hθ0 _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun n => Real.sqrt (θ ^ (m - n))) (fun n => Real.sqrt (θ ^ (m - n)) * t n)
  have e1 : ∀ n, Real.sqrt (θ ^ (m - n)) * (Real.sqrt (θ ^ (m - n)) * t n) =
      θ ^ (m - n) * t n := fun n => by rw [← mul_assoc, Real.mul_self_sqrt (hp n)]
  have e2 : ∀ n, Real.sqrt (θ ^ (m - n)) ^ 2 = θ ^ (m - n) := fun n => Real.sq_sqrt (hp n)
  have e3 : ∀ n, (Real.sqrt (θ ^ (m - n)) * t n) ^ 2 = θ ^ (m - n) * t n ^ 2 := fun n => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at hcs
  have hgeom : ∑ n ∈ Finset.range m, θ ^ (m - n) ≤ (1 - θ)⁻¹ := by
    calc ∑ n ∈ Finset.range m, θ ^ (m - n) ≤ ∑ n ∈ Finset.range m, θ ^ (m - 1 - n) :=
          Finset.sum_le_sum fun n _ => pow_le_pow_of_le_one hθ0 hθ1.le (by omega)
      _ = ∑ j ∈ Finset.range m, θ ^ j := Finset.sum_range_reflect (fun j => θ ^ j) m
      _ ≤ θ ^ 0 / (1 - θ) := by
          rw [Finset.range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one hθ0 hθ1
      _ = (1 - θ)⁻¹ := by rw [pow_zero, one_div]
  have hS0 : 0 ≤ ∑ n ∈ Finset.range m, θ ^ (m - n) * t n ^ 2 :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hp n) (sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right hgeom hS0)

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

/-- **Lemma 10.14**: `lemma_10_14_statement`. The proof is that of Lemma 2.13 (AKM 4085-4241):
the recursion (2.40) `σ_{n+1} ≤ θσ_n + (2Cτ_n)^{1/2}` for the standard deviation
(`sqrt_pairVariance_succ_le`, `n ≥ 1`), its iteration `σ_m ≤ θ^m S + c Σ θ^{m-n} τ_n^{1/2}`
(`le_of_sqrt_recursion`, from `σ_1 ≤ C`), and the square with Cauchy-Schwarz
(`sq_sum_le_geom`), with `3^{-κ} = θ`.

Print slip (lc-coord, 8 Dec): the print sets `κ := log θ/log 3` (AKM 4236-4241, 25184), negative for
`θ ∈ (0,1)`; read `κ := −log θ/log 3`, `3^{−κ} = θ`. -/
theorem lemma_10_14_holds (d : ℕ) : lemma_10_14_statement d := by
  unfold lemma_10_14_statement
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun Λ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩⟩⟩
    simp [vecVariance]
  have : NeZero d := ⟨hd.ne'⟩
  have h9 : (9 : ℝ) ≤ 9 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) (Nat.one_le_iff_ne_zero.2 hd.ne')
  have hq0 : (0 : ℝ) < 1 - 2 / 9 ^ d := by
    have : 2 / (9 : ℝ) ^ d ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
    linarith
  have hq1 : (1 : ℝ) - 2 / 9 ^ d < 1 := by
    have : (0 : ℝ) < 2 / 9 ^ d := by positivity
    linarith
  set θ : ℝ := Real.sqrt (1 - 2 / 9 ^ d) with hθdef
  have hθ0 : 0 < θ := Real.sqrt_pos.2 hq0
  have hθ1 : θ < 1 := by
    rw [hθdef, Real.sqrt_lt' one_pos, one_pow]
    exact hq1
  set κ : ℝ := Real.logb 3 θ⁻¹ with hκdef
  have hκ : 0 < κ := Real.logb_pos (by norm_num) (one_lt_inv₀ hθ0 |>.mpr hθ1)
  have h3κ : (3 : ℝ) ^ (-κ) = θ := by
    rw [Real.rpow_neg (by norm_num), hκdef, Real.rpow_logb (by norm_num) (by norm_num)
      (inv_pos.mpr hθ0), inv_inv]
  have hpowκ : ∀ k : ℕ, (3 : ℝ) ^ (-(κ * k)) = θ ^ k := fun k => by
    rw [← h3κ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  refine ⟨κ, hκ, fun Λ => ?_⟩
  set B : ℝ := 2 * (d * starMeanBound d Λ ^ 2) with hBdef
  set C₀ : ℝ := 2 * blockBoundConst Λ with hC₀def
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    positivity
  have hC₀0 : 0 ≤ C₀ := mul_nonneg (by norm_num) (blockBoundConst_pos Λ).le
  set S : ℝ := Real.sqrt B / θ with hSdef
  set c : ℝ := Real.sqrt C₀ / θ with hcdef
  have hS0 : 0 ≤ S := div_nonneg (Real.sqrt_nonneg _) hθ0.le
  have hc0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hθ0.le
  have hinv : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.2 (by linarith)
  set Cf : ℝ := max (2 * S ^ 2) (2 * c ^ 2 * (1 - θ)⁻¹) with hCfdef
  refine ⟨Cf, le_max_of_le_left (by positivity), ?_⟩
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
  show pairVariance P (triadicCubeDomain d m) X Xs ≤ _
  -- the standard deviations `σ_n` and the recursion (2.40)
  set σ : ℕ → ℝ := fun n => Real.sqrt (pairVariance P (triadicCubeDomain d n) X Xs) with hσdef
  set τ : ℕ → ℝ := blockSubadditivityDefect P with hτdef
  have hτ : ∀ n, 0 ≤ τ n := fun n => blockSubadditivityDefect_nonneg hP n
  have hθS : θ * S = Real.sqrt B := by
    rw [hSdef]
    field_simp
  have hθc : θ * c = Real.sqrt C₀ := by
    rw [hcdef]
    field_simp
  have hσS : ∀ n, σ n ≤ θ * S := fun n => by
    rw [hθS]
    exact Real.sqrt_le_sqrt (pairVariance_le (triadicCubeDomain d n) hX hXs)
  have hrec : ∀ n, 1 ≤ n → σ (n + 1) ≤ θ * σ n + θ * c * Real.sqrt (τ n) := fun n hn => by
    have h := sqrt_pairVariance_succ_le hP hX hXs hn
    rw [hθc, ← Real.sqrt_mul hC₀0]
    exact h
  -- the iteration
  have hit := le_of_sqrt_recursion hθ0 hθ1.le hS0 hc0 (fun n => Real.sqrt_nonneg (τ n)) hσS
    hrec m
  -- the square, with Cauchy-Schwarz
  have hpv : pairVariance P (triadicCubeDomain d m) X Xs = σ m ^ 2 :=
    (Real.sq_sqrt (add_nonneg (vecVariance_nonneg _) (vecVariance_nonneg _))).symm
  set T := ∑ n ∈ Finset.range m, θ ^ (m - n) * Real.sqrt (τ n) with hTdef
  have hsq1 : σ m ^ 2 ≤ (θ ^ m * S + c * T) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hit 2
  have hsq2 : (θ ^ m * S + c * T) ^ 2 ≤ 2 * (θ ^ m * S) ^ 2 + 2 * (c * T) ^ 2 := by
    nlinarith [sq_nonneg (θ ^ m * S - c * T)]
  have hCS : T ^ 2 ≤ (1 - θ)⁻¹ * ∑ n ∈ Finset.range m, θ ^ (m - n) * τ n := by
    have h := sq_sum_le_geom hθ0.le hθ1 (fun n => Real.sqrt (τ n)) m
    have e : ∑ n ∈ Finset.range m, θ ^ (m - n) * Real.sqrt (τ n) ^ 2 =
        ∑ n ∈ Finset.range m, θ ^ (m - n) * τ n :=
      Finset.sum_congr rfl fun n _ => by rw [Real.sq_sqrt (hτ n)]
    rw [e] at h
    exact h
  set R := ∑ n ∈ Finset.range (m + 1), θ ^ (m - n) * τ n with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hθ0.le _) (hτ n)
  have hRle : ∑ n ∈ Finset.range m, θ ^ (m - n) * τ n ≤ R := by
    rw [hRdef, Finset.sum_range_succ]
    have := mul_nonneg (pow_nonneg hθ0.le (m - m)) (hτ m)
    linarith
  have hθm : (θ ^ m) ^ 2 ≤ θ ^ m := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)
  have k1 : 2 * (θ ^ m * S) ^ 2 ≤ 2 * S ^ 2 * θ ^ m := by
    have := mul_le_mul_of_nonneg_left hθm (sq_nonneg S)
    nlinarith [this]
  have k2 : 2 * (c * T) ^ 2 ≤ 2 * c ^ 2 * (1 - θ)⁻¹ * R := by
    have h := mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_left hRle hinv))
      (sq_nonneg c)
    nlinarith [h]
  have k3 : 2 * S ^ 2 * θ ^ m ≤ Cf * θ ^ m :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ0.le _)
  have k4 : 2 * c ^ 2 * (1 - θ)⁻¹ * R ≤ Cf * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
  have hterm : ∀ n ∈ Finset.range (m + 1),
      (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) = θ ^ (m - n) := fun n hn => by
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [← hpowκ (m - n), Nat.cast_sub hnm]
  have hsum_eq : ∑ n ∈ Finset.range (m + 1),
      (3 : ℝ) ^ (-(κ * ((m : ℝ) - n))) * blockSubadditivityDefect P n = R :=
    Finset.sum_congr rfl fun n hn => by rw [hterm n hn]
  rw [hpowκ m, hsum_eq, hpv]
  linarith

end QSH
