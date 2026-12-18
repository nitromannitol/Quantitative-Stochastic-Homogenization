import QuantitativeStochasticHomogenization.Ch10.Sec02.QuantitiesBridge
import QuantitativeStochasticHomogenization.Ch10.Sec02.HodgeSet
import QuantitativeStochasticHomogenization.Ch10.Sec02.BoundedZeroTrace

/-!
# Lemma 10.7: `J(U, X, X*) = μ(U, X) + μ*(U, X*) - X·X*`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2. The proof follows the printed one. It is
written on a set `U`: on a bounded open set for the minimizer of (10.15), and on an `IsL2HodgeSet`
(bounded, open, nonempty, `L²_sol,0(U)^⊥ ⊆ L²_pot(U)`) for the maximizer of (10.16) and Lemma 10.7
itself (`…_of_isL2HodgeSet`). The statements on a bounded open convex domain `D` of the
coarse-graining library (`lemma_10_7`, …) are these, through `isL2HodgeSet_of_domain`.

* (10.24) `responseValue_zero_eq`: the integrand of (10.16) is `X*·S - ½ S·AS`.
* (10.25) `integral_linear_eq_zero_of_pot0_sol0`: `∫_U X*·S = 0` on `L²_pot,0(U) × L²_sol,0(U)`.
* `exists_isMuStarMaximizer_of_isL2HodgeSet`: the maximizer `S*` of (10.24), by the uniform
  concavity on the closed subspace `L²_pot(U) × L²_sol(U)` of `L²(U; ℝ^{2d})` (Lax–Milgram on the
  orthogonal complement of `L²_sol,0(U) × {0}` and `{0} × L²_pot,0(U)`, with
  `L²_sol,0(U)^⊥ ⊆ L²_pot(U)`).
* `integral_pairing_eq_of_isMuStarMaximizer_of_isBounded`: the first variation of `S*`; with
  (10.25) it gives `S* ∈ S(U)`, hence `doubleMuStar_eq_doubleJ_of_isL2HodgeSet` (10.23).
* (10.26): the minimizer `S₀` of (10.15) (`exists_isMuMinimizer_of_isBounded`, from the
  decomposition `exists_isResponseField_add_of_isBounded`, which uses that `∇H¹₀(U)` is closed on a
  bounded set), and `S₀ ∈ S(U)` (`integral_pairing_eq_zero_of_isMuMinimizer_of_isBounded`).
* (10.27) `responseValue_sub_minimizer_eq`: for `S ∈ S(U)`,
  `μ(U, X) + ⨍_U (X*·S - ½ S·AS) - X·X*` is the value of `S - S₀` in (10.20).
* `lemma_10_7_of_isL2HodgeSet` (10.22): the supremum over `S(U)`, compared with (10.23) and
  (10.20).
* `lemma_10_7_maximizer_of_isL2HodgeSet`: the second statement, by the same comparison.

The pointwise algebra of the bilinear form `X'·A X` of (10.7) (`representativePairing_comm`,
`representativePairing_add_smul`, `representativePairing_self_nonneg`,
`integrable_representativePairing`, …) is in this file; Lemma 10.10 uses it after Lemma 10.7.

The decomposition `exists_isResponseField_add` and `average_le_responseValue` are also used in the
proof of Lemma 10.17.
-/

open MeasureTheory
open scoped Matrix

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The bilinear form `X'·A X` pointwise -/

private theorem dot_eq_dp (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

theorem inv_symmetricPart_transpose (m : Mat d) :
    ((symmetricPart m)⁻¹).transpose = (symmetricPart m)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, symmetricPart_transpose]

/-- The bilinear form `X'·A X` of (10.7) is symmetric. -/
theorem representativePairing_comm (m : Mat d) (p' q' p q : Vec d) :
    representativePairing m p' q' p q = representativePairing m p q p' q' := by
  have hS : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m) *ᵥ w) = w ⬝ᵥ ((symmetricPart m) *ᵥ v) :=
    dot_mulVec_comm_of_symm (symmetricPart_transpose m)
  have hSi : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ w) =
      w ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ v) :=
    dot_mulVec_comm_of_symm (inv_symmetricPart_transpose m)
  unfold representativePairing
  simp only [dot_eq_dp, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  have h1 := hS p' p
  have h2 := hSi q' q
  have h3 := hSi q' ((antisymmetricPart m) *ᵥ p)
  have h4 := hSi ((antisymmetricPart m) *ᵥ p') q
  have h5 := hSi ((antisymmetricPart m) *ᵥ p') ((antisymmetricPart m) *ᵥ p)
  linarith

/-- The quadratic form `X·A X` along a line `X + t Y`. -/
theorem representativePairing_add_smul (m : Mat d) (t : ℝ) (p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m (p₁ + t • p₂) (q₁ + t • q₂) (p₁ + t • p₂) (q₁ + t • q₂) =
      representativePairing m p₁ q₁ p₁ q₁ + 2 * t * representativePairing m p₁ q₁ p₂ q₂ +
        t ^ 2 * representativePairing m p₂ q₂ p₂ q₂ := by
  have hS : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m) *ᵥ w) = w ⬝ᵥ ((symmetricPart m) *ᵥ v) :=
    dot_mulVec_comm_of_symm (symmetricPart_transpose m)
  have hSi : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ w) =
      w ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ v) :=
    dot_mulVec_comm_of_symm (inv_symmetricPart_transpose m)
  have hu : ∀ (p q p' q' : Vec d),
      (q + t • q') - (antisymmetricPart m) *ᵥ (p + t • p') =
        (q - (antisymmetricPart m) *ᵥ p) + t • (q' - (antisymmetricPart m) *ᵥ p') := by
    intro p q p' q'
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
    abel
  unfold representativePairing
  rw [hu]
  simp only [dot_eq_dp, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hS p₂ p₁, hSi (q₂ - (antisymmetricPart m) *ᵥ p₂) (q₁ - (antisymmetricPart m) *ᵥ p₁)]
  ring

/-- `X'·A X'` for the difference of two elements. -/
theorem representativePairing_sub_self (m : Mat d) (p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m (p₁ - p₂) (q₁ - q₂) (p₁ - p₂) (q₁ - q₂) =
      representativePairing m p₁ q₁ p₁ q₁ - 2 * representativePairing m p₁ q₁ p₂ q₂ +
        representativePairing m p₂ q₂ p₂ q₂ := by
  have h := representativePairing_add_smul m (-1) p₁ q₁ p₂ q₂
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
  rw [h]
  ring

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- `X·A(x) X ≥ 0`. -/
theorem representativePairing_self_nonneg (x : Vec d) (p q : Vec d) :
    0 ≤ representativePairing (a x) p q p q := by
  unfold representativePairing
  have h1 := (euclideanSq_nonneg p).trans (a.euclideanSq_le_dot_symmetricPart x p)
  have h2 := (a.dot_inv_symmetricPart_bounds x
    (q - (antisymmetricPart (a x)).mulVec p)).1
  have h3 : 0 ≤ (max Λ 1)⁻¹ * euclideanSq (q - (antisymmetricPart (a x)).mulVec p) :=
    mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_right _ _))) (euclideanSq_nonneg _)
  exact add_nonneg h1 (h3.trans h2)

private theorem two_dot_le (u v : Vec d) : 2 * dot u v ≤ euclideanSq u + euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - v i)]

private theorem euclideanSq_sub_le' (u v : Vec d) :
    euclideanSq (u - v) ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u i + v i)]

/-- `X·A(x) X ≤ (1 + 2Λ²)|p|² + 3|q|²`. -/
theorem representativePairing_self_le (x : Vec d) (p q : Vec d) :
    representativePairing (a x) p q p q ≤
      (1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q := by
  have hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ ((a x).mulVec ξ) := fun ξ hξ =>
    (euclideanSq_pos_of_ne_zero hξ).trans_le (a.elliptic x ξ).1
  have h1 := linearRepresentative_sub_dot hpos p q
  rw [linearRepresentative_eq_half_representativePairing] at h1
  have h2 := (a.dot_inv_symmetricPart_bounds x ((a x).mulVec p - q)).2
  have h3 := a.euclideanSq_mulVec_le x p
  have h4 := euclideanSq_sub_le' ((a x).mulVec p) q
  have h5 := two_dot_le p q
  linarith

end GeneralCoefficientField

/-! ## Integrability of `S'·A S` for `L²` fields -/

private theorem aestronglyMeasurable_mulVec_apply {μ : Measure (Vec d)} {M : Vec d → Mat d}
    {v : Vec d → Vec d} (hM : ∀ i j, AEStronglyMeasurable (fun x => M x i j) μ)
    (hv : ∀ i, AEStronglyMeasurable (fun x => v x i) μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => (M x).mulVec (v x) i) μ := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hM i j).mul (hv j)

private theorem aestronglyMeasurable_dot {μ : Measure (Vec d)} {v w : Vec d → Vec d}
    (hv : ∀ i, AEStronglyMeasurable (fun x => v x i) μ)
    (hw : ∀ i, AEStronglyMeasurable (fun x => w x i) μ) :
    AEStronglyMeasurable (fun x => dot (v x) (w x)) μ := by
  unfold dot
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hv j).mul (hw j)

private theorem integrable_euclideanSq {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) :
    Integrable (fun x => euclideanSq (f x)) (volume.restrict U) := by
  simp only [euclideanSq, dot]
  exact integrable_finsetSum _ fun i _ =>
    (_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hf i).integrable_mul
      (_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hf i)

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

theorem aestronglyMeasurable_representativePairing {μ : Measure (Vec d)} (hμ : μ ≪ volume)
    {T₁ T₂ S₁ S₂ : Vec d → Vec d}
    (hT₁ : ∀ i, AEStronglyMeasurable (fun x => T₁ x i) μ)
    (hT₂ : ∀ i, AEStronglyMeasurable (fun x => T₂ x i) μ)
    (hS₁ : ∀ i, AEStronglyMeasurable (fun x => S₁ x i) μ)
    (hS₂ : ∀ i, AEStronglyMeasurable (fun x => S₂ x i) μ) :
    AEStronglyMeasurable
      (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) μ := by
  have hs := a.aestronglyMeasurable_symmetricPart_apply hμ
  have hm := a.aestronglyMeasurable_antisymmetricPart_apply hμ
  have hsi := a.aestronglyMeasurable_inv_symmetricPart_apply hμ
  unfold representativePairing
  refine (aestronglyMeasurable_dot hT₁ (aestronglyMeasurable_mulVec_apply
    (M := fun x => symmetricPart (a x)) hs hS₁)).add ?_
  exact aestronglyMeasurable_dot
    (v := fun x => T₂ x - (antisymmetricPart (a x)).mulVec (T₁ x))
    (fun i => (hT₂ i).sub (aestronglyMeasurable_mulVec_apply
      (M := fun x => antisymmetricPart (a x)) hm hT₁ i))
    (aestronglyMeasurable_mulVec_apply (M := fun x => (symmetricPart (a x))⁻¹)
      (v := fun x => S₂ x - (antisymmetricPart (a x)).mulVec (S₁ x)) hsi
      (fun i => (hS₂ i).sub (aestronglyMeasurable_mulVec_apply
        (M := fun x => antisymmetricPart (a x)) hm hS₁ i)))

/-- For `L²(U)` fields `T = (T₁, T₂)` and `S = (S₁, S₂)`, the function `T·A S` is integrable
on `U`. -/
theorem integrable_representativePairing {U : Set (Vec d)} {T₁ T₂ S₁ S₂ : Vec d → Vec d}
    (hT₁ : MemLp T₁ 2 (volume.restrict U)) (hT₂ : MemLp T₂ 2 (volume.restrict U))
    (hS₁ : MemLp S₁ 2 (volume.restrict U)) (hS₂ : MemLp S₂ 2 (volume.restrict U)) :
    Integrable (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x))
      (volume.restrict U) := by
  have hμ : volume.restrict U ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hcoord : ∀ {f : Vec d → Vec d}, MemLp f 2 (volume.restrict U) →
      ∀ i, AEStronglyMeasurable (fun x => f x i) (volume.restrict U) := fun hf i =>
    (_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hf i).aestronglyMeasurable
  have hg : Integrable (fun x => (4 + 2 * Λ ^ 2) *
      (euclideanSq (T₁ x) + euclideanSq (T₂ x) + euclideanSq (S₁ x) + euclideanSq (S₂ x)))
      (volume.restrict U) :=
    (((integrable_euclideanSq hT₁).add (integrable_euclideanSq hT₂)).add
      (integrable_euclideanSq hS₁) |>.add (integrable_euclideanSq hS₂)).const_mul _
  refine hg.mono' (a.aestronglyMeasurable_representativePairing hμ (hcoord hT₁) (hcoord hT₂)
    (hcoord hS₁) (hcoord hS₂)) (Filter.Eventually.of_forall fun x => ?_)
  have hsub := a.representativePairing_self_nonneg x (T₁ x - S₁ x) (T₂ x - S₂ x)
  rw [representativePairing_sub_self] at hsub
  have hadd := a.representativePairing_self_nonneg x (T₁ x + (1 : ℝ) • S₁ x)
    (T₂ x + (1 : ℝ) • S₂ x)
  rw [representativePairing_add_smul] at hadd
  have hTT := a.representativePairing_self_le x (T₁ x) (T₂ x)
  have hSS := a.representativePairing_self_le x (S₁ x) (S₂ x)
  have e1 := euclideanSq_nonneg (T₁ x)
  have e2 := euclideanSq_nonneg (T₂ x)
  have e3 := euclideanSq_nonneg (S₁ x)
  have e4 := euclideanSq_nonneg (S₂ x)
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_nonneg hΛ e1, mul_nonneg hΛ e3]

end GeneralCoefficientField

theorem toHilbertBlockL2OfBlockField_blockField {U : Set (Vec d)} {f g : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g) :
    _root_.Homogenization.toHilbertBlockL2OfBlockField
        (_root_.Homogenization.memBlockL2_blockField hf hg) =
      _root_.Homogenization.toHilbertBlockL2OfComponents hf hg := by
  apply MeasureTheory.Lp.ext
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfBlockField
      (_root_.Homogenization.memBlockL2_blockField hf hg),
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg] with x h1 h2
  rw [h1, h2]
  rfl

theorem toHilbertBlockL2OfComponents_add {U : Set (Vec d)} {f g f' g' : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g)
    (hf' : _root_.Homogenization.MemVectorL2 U f') (hg' : _root_.Homogenization.MemVectorL2 U g') :
    _root_.Homogenization.toHilbertBlockL2OfComponents (hf.add hf') (hg.add hg') =
      _root_.Homogenization.toHilbertBlockL2OfComponents hf hg +
        _root_.Homogenization.toHilbertBlockL2OfComponents hf' hg' := by
  apply MeasureTheory.Lp.ext
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfComponents (hf.add hf') (hg.add hg'),
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg,
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf' hg',
    MeasureTheory.Lp.coeFn_add (_root_.Homogenization.toHilbertBlockL2OfComponents hf hg)
      (_root_.Homogenization.toHilbertBlockL2OfComponents hf' hg')] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  apply _root_.Homogenization.HilbertBlockVec.ext
  · ext i
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField]
  · ext i
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField]

private theorem dot_sub_right_aux (x u v : Vec d) : dot x (u - v) = dot x u - dot x v := by
  unfold dot
  simp [mul_sub, Finset.sum_sub_distrib]

private theorem representativePairing_zero_left_aux (m : Mat d) (p q : Vec d) :
    representativePairing m 0 0 p q = 0 := by
  simp [representativePairing, dot]

private theorem integrable_dot_const_of_memLp {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (qs : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict U)) :
    Integrable (fun x => dot qs (T x)) (volume.restrict U) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)

private theorem integral_dot_eq_zero_of_integral_coord_eq_zero {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (qs : Vec d)
    {T : Vec d → Vec d} (hT : MemLp T 2 (volume.restrict U))
    (h0 : ∀ i, ∫ x in U, T x i = 0) : ∫ x in U, dot qs (T x) = 0 := by
  unfold dot
  rw [integral_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)]
  simp [integral_const_mul, h0]

/-! ## The spaces `L²_pot(U)`, `L²_sol(U)`, `L²_pot,0(U)`, `L²_sol,0(U)` on a set -/

theorem IsL2PotOn.add_smul {U : Set (Vec d)} {V T : Vec d → Vec d} (hV : IsL2PotOn U V)
    (hT : IsL2PotOn U T) (t : ℝ) : IsL2PotOn U (fun x => V x + t • T x) :=
  _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    (_root_.Homogenization.isPotentialOn_add
      (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hV)
      (_root_.Homogenization.isPotentialOn_smul
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hT) t))

theorem IsL2SolOn.add_smul {U : Set (Vec d)} {V T : Vec d → Vec d} (hV : IsL2SolOn U V)
    (hT : IsL2SolOn U T) (t : ℝ) : IsL2SolOn U (fun x => V x + t • T x) :=
  _root_.Homogenization.Internal.Ch02.BookCh02.solenoidalFieldOn_of_isSolenoidalOn
    (hV.1.add (hT.1.const_smul t))
    (_root_.Homogenization.isSolenoidalOn_add_of_memVectorL2 hV.1 (hT.1.const_smul t) hV.2
      (_root_.Homogenization.isSolenoidalOn_smul hT.2 t))

theorem IsL2Pot0On.isL2PotOn {U : Set (Vec d)} {f : Vec d → Vec d} (h : IsL2Pot0On U f) :
    IsL2PotOn U f :=
  _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    (_root_.Homogenization.IsPotentialZeroTraceOn.isPotentialOn
      (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn
        h))

theorem IsL2Sol0On.isL2SolOn {U : Set (Vec d)} {f : Vec d → Vec d} (h : IsL2Sol0On U f) :
    IsL2SolOn U f :=
  ⟨h.1, fun φ => h.2 φ.toH1Function⟩

theorem IsL2Pot0On.add_smul {U : Set (Vec d)} {V T : Vec d → Vec d} (hV : IsL2Pot0On U V)
    (hT : IsL2Pot0On U T) (t : ℝ) : IsL2Pot0On U (fun x => V x + t • T x) := by
  obtain ⟨φ, hφ⟩ := _root_.Homogenization.isPotentialZeroTraceOn_add
    (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn
      hV)
    (_root_.Homogenization.isPotentialZeroTraceOn_smul
      (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn
        hT) t)
  exact ⟨hV.1.add (hT.1.const_smul t), φ, Filter.EventuallyEq.of_eq hφ.symm⟩

theorem IsL2Sol0On.add_smul {U : Set (Vec d)} {V T : Vec d → Vec d} (hV : IsL2Sol0On U V)
    (hT : IsL2Sol0On U T) (t : ℝ) : IsL2Sol0On U (fun x => V x + t • T x) :=
  ⟨hV.1.add (hT.1.const_smul t),
    _root_.Homogenization.isSolenoidalZeroNormalTraceOn_add_of_memVectorL2 hV.1
      (hT.1.const_smul t) hV.2 (_root_.Homogenization.isSolenoidalZeroNormalTraceOn_smul hT.2 t)⟩

theorem isL2PotOn_const_of_isBounded {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (p : Vec d) : IsL2PotOn U (fun _ => p) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  exact _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    ⟨_root_.Homogenization.H1Function.affineOnIsSobolevRegularDomain
        (isSobolevRegularDomain_of_isBounded hUm hUb) p,
      funext fun x => _root_.Homogenization.H1Function.affineOnIsSobolevRegularDomain_grad
        (isSobolevRegularDomain_of_isBounded hUm hUb) p x⟩

theorem isL2SolOn_const_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (q : Vec d) : IsL2SolOn U (fun _ => q) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  exact ⟨memLp_const q,
    _root_.Homogenization.IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
      (isSobolevRegularDomain_of_isBounded hUo.measurableSet hUb)
      (toReal_volume_pos_of_isOpen hUo hUb hne).ne' q⟩

/-- The fields of `L²_pot,0(U)` have vanishing average on a bounded set. -/
theorem integral_coord_eq_zero_of_isL2Pot0On_of_isBounded {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {T : Vec d → Vec d} (hT : IsL2Pot0On U T) (i : Fin d) :
    ∫ x in U, T x i = 0 := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  exact congrFun (_root_.Homogenization.IsPotentialZeroTraceOn.integral_eq_zero
    (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn
      hT)) i

/-- The fields of `L²_sol,0(U)` have vanishing average on a bounded open set. -/
theorem integral_coord_eq_zero_of_isL2Sol0On_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {T : Vec d → Vec d} (hT : IsL2Sol0On U T) (i : Fin d) :
    ∫ x in U, T x i = 0 :=
  congrFun (_root_.Homogenization.IsSolenoidalZeroNormalTraceOn.integral_eq_zero
    (isSobolevRegularDomain_of_isBounded hUo.measurableSet hUb) hT.2) i

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- The decomposition `(V, g) = S - T` with `S ∈ S(U)` and `T ∈ L²_pot,0(U) × L²_sol,0(U)` on a
bounded open set, for `d ≥ 1`: `S` is the Hilbert minimizer over
`(V, g) + L²_pot,0(U) × L²_sol,0(U)`, a closed affine space on every bounded set
(`hasPotentialZeroTraceClosureRealization_of_isBounded`). -/
theorem exists_isResponseField_add_of_neZero_of_isBounded [NeZero d] {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (V g : Vec d → Vec d)
    (hV : IsL2PotOn U V) (hg : IsL2SolOn U g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On U T₁ ∧ IsL2Sol0On U T₂ ∧
      a.IsResponseField U (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  classical
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hvol : 0 < (volume U).toReal :=
    toReal_volume_pos_of_isOpen hUo hUb hne
  obtain ⟨b, hEll, hab⟩ := a.exists_cgEllipticRepresentativeOn hUo.measurableSet
  let M := (_root_.Homogenization.MuCoeffOperatorData.ofIsEllipticFieldOn
    hEll).toMuOperatorRealizationOfIsEllipticFieldOn hEll hvol
  let R := _root_.Homogenization.potentialSolenoidalL2RecoveryData_ofSubmoduleClosures_of_potentialZeroTraceClosureRealization
    (hasPotentialZeroTraceClosureRealization_of_isBounded hUb)
  let Rc := R.toMuCorrectionSpaceRecoveryData
  let K := Rc.correctionSpace
  let B := _root_.Homogenization.energyBilinOfOperator M.operator
  let x₀ := _root_.Homogenization.toHilbertBlockL2OfComponents hV.1 hg.1
  let S := _root_.Homogenization.affineMinimizerMap K B M.operatorCoercive x₀
  have hk : S - x₀ ∈ K := _root_.Homogenization.sub_affineMinimizerMap_apply_mem K B _ x₀
  let Z := Rc.repr ⟨S - x₀, hk⟩
  have hZ : Z.toHilbertBlockL2 = S - x₀ := Rc.repr_eq _
  have hS1 : _root_.Homogenization.MemVectorL2 U (fun x => V x + Z.potential x) :=
    hV.1.add Z.potential_memL2
  have hS2 : _root_.Homogenization.MemVectorL2 U (fun x => g x + Z.flux x) :=
    hg.1.add Z.flux_memL2
  have hSeq : S = _root_.Homogenization.toHilbertBlockL2OfComponents hS1 hS2 := by
    have h1 : _root_.Homogenization.toHilbertBlockL2OfComponents hS1 hS2 = x₀ + Z.toHilbertBlockL2 :=
      toHilbertBlockL2OfComponents_add hV.1 hg.1 Z.potential_memL2 Z.flux_memL2
    rw [h1, hZ]
    abel
  have hP0 : IsL2Pot0On U Z.potential := by
    rcases Z.isPotentialZeroTrace with ⟨φ, hφ⟩
    exact ⟨Z.potential_memL2, φ, by rw [hφ]⟩
  have hS0 : IsL2Sol0On U Z.flux := ⟨Z.flux_memL2, Z.isSolenoidalZeroNormalTrace⟩
  refine ⟨Z.potential, Z.flux, hP0, hS0, ?_, ?_, ?_⟩
  · refine _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
      (_root_.Homogenization.isPotentialOn_add
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialOn_of_potentialFieldOn hV)
        (_root_.Homogenization.IsPotentialZeroTraceOn.isPotentialOn Z.isPotentialZeroTrace))
  · exact _root_.Homogenization.Internal.Ch02.BookCh02.solenoidalFieldOn_of_isSolenoidalOn hS2
      (_root_.Homogenization.isSolenoidalOn_add_of_memVectorL2 hg.1 Z.flux_memL2 hg.2
        (_root_.Homogenization.IsSolenoidalZeroNormalTraceOn.isSolenoidalOn
          Z.isSolenoidalZeroNormalTrace))
  · intro T₁ T₂ hT₁ hT₂
    have hw : _root_.Homogenization.toHilbertBlockL2OfComponents hT₁.1 hT₂.1 ∈ K :=
      Rc.mem_correctionSpace hT₁.1 hT₂.1
        (_root_.Homogenization.Internal.Ch02.BookCh02.isPotentialZeroTraceOn_of_potentialZeroTraceFieldOn hT₁)
        hT₂.2
    have h0 : B S (_root_.Homogenization.toHilbertBlockL2OfComponents hT₁.1 hT₂.1) = 0 :=
      _root_.Homogenization.affineMinimizerMap_firstVariation K B M.operatorCoercive x₀ ⟨_, hw⟩
    rw [hSeq, ← toHilbertBlockL2OfBlockField_blockField hS1 hS2,
      ← toHilbertBlockL2OfBlockField_blockField hT₁.1 hT₂.1,
      M.energyBilin_eq_volumeAverage_swap_of_memBlockL2] at h0
    have h1 : ∫ x in U, _root_.Homogenization.blockVecDot (_root_.Homogenization.blockField T₁ T₂ x)
        (_root_.Homogenization.blockMatVecMul (_root_.Homogenization.blockCoeffField b x)
          (_root_.Homogenization.blockField (fun x => V x + Z.potential x)
            (fun x => g x + Z.flux x) x)) = 0 := by
      unfold _root_.Homogenization.volumeAverage at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (inv_ne_zero hvol.ne')
      · exact h
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hab] with x hx
    have hcoef : _root_.Homogenization.blockCoeffField b x =
        _root_.Homogenization.blockMatrixOfCoeff (a x) := by
      change _root_.Homogenization.blockMatrixOfCoeff (b x) = _
      rw [hx]
    rw [hcoef]
    exact (blockVecDot_blockMatrixOfCoeff a x _ _ _ _).symm

theorem exists_isResponseField_add_of_neZero [NeZero d] (V g : Vec d → Vec d)
    (hV : IsL2PotOn D V) (hg : IsL2SolOn D g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x) :=
  a.exists_isResponseField_add_of_neZero_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty V g hV hg

/-- The fields of `L²_pot,0(D) × L²_sol,0(D)` have vanishing average. -/
theorem integral_coord_eq_zero_of_isL2Pot0On {T : Vec d → Vec d} (hT : IsL2Pot0On D T) (i : Fin d) :
    ∫ x in (D : Set (Vec d)), T x i = 0 :=
  integral_coord_eq_zero_of_isL2Pot0On_of_isBounded (isL2HodgeSet_of_domain D).isBounded hT i

theorem integral_coord_eq_zero_of_isL2Sol0On {T : Vec d → Vec d} (hT : IsL2Sol0On D T) (i : Fin d) :
    ∫ x in (D : Set (Vec d)), T x i = 0 :=
  integral_coord_eq_zero_of_isL2Sol0On_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded hT i

/-- Core inequality of (10.23): if `S = U + T` lies in `S(D)` with `T ∈ L²_pot,0 × L²_sol,0`, the
value of `U ∈ L²_pot × L²_sol` in (10.16) is at most the value of `S` in (10.20) at `X = 0`. -/
theorem average_le_responseValue (qs ps : Vec d) {V g T₁ T₂ : Vec d → Vec d}
    (hT₁ : IsL2Pot0On D T₁) (hT₂ : IsL2Sol0On D T₂)
    (hS : a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x)) :
    ⨍ x in (D : Set (Vec d)),
        (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x)) ≤
      a.responseValue D 0 0 qs ps (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  classical
  let U : Set (Vec d) := (D : Set (Vec d))
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    D.isDomain.isFiniteMeasure_restrict_volume
  have hS1 : MemLp (fun x => V x + T₁ x) 2 (volume.restrict U) := hS.1.1
  have hS2 : MemLp (fun x => g x + T₂ x) 2 (volume.restrict U) := hS.2.1.1
  have hT1 : MemLp T₁ 2 (volume.restrict U) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict U) := hT₂.1
  have iSS := a.integrable_representativePairing hS1 hS2 hS1 hS2
  have iTS := a.integrable_representativePairing hT1 hT2 hS1 hS2
  have iTT := a.integrable_representativePairing hT1 hT2 hT1 hT2
  have lS : Integrable (fun x => dot qs (V x + T₁ x) + dot ps (g x + T₂ x)) (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hS1).add (integrable_dot_const_of_memLp ps hS2)
  have lT : Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x)) (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hT1).add (integrable_dot_const_of_memLp ps hT2)
  have hTS : ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x) = 0 :=
    hS.2.2 T₁ T₂ hT₁ hT₂
  have hlT : ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x)) = 0 := by
    rw [integral_add (integrable_dot_const_of_memLp qs hT1) (integrable_dot_const_of_memLp ps hT2),
      integral_dot_eq_zero_of_integral_coord_eq_zero qs hT1
        (integral_coord_eq_zero_of_isL2Pot0On D hT₁),
      integral_dot_eq_zero_of_integral_coord_eq_zero ps hT2
        (integral_coord_eq_zero_of_isL2Sol0On D hT₂), add_zero]
  have hTT : 0 ≤ ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) :=
    integral_nonneg fun x => a.representativePairing_self_nonneg x _ _
  have hpt : ∀ x, dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x) =
      ((-(1 / 2 : ℝ) * representativePairing (a x) (V x + T₁ x) (g x + T₂ x)
          (V x + T₁ x) (g x + T₂ x) -
        representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
          (dot qs (V x + T₁ x) + dot ps (g x + T₂ x))) +
        (representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x) -
          (dot qs (T₁ x) + dot ps (T₂ x)))) -
        (1 / 2 : ℝ) * representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
    intro x
    have hV : V x = (V x + T₁ x) - T₁ x := by abel
    have hg : g x = (g x + T₂ x) - T₂ x := by abel
    rw [representativePairing_zero_left_aux, linearRepresentative_eq_half_representativePairing]
    conv_lhs => rw [hV, hg]
    rw [representativePairing_sub_self, dot_sub_right_aux, dot_sub_right_aux,
      representativePairing_comm (a x) (V x + T₁ x) (g x + T₂ x) (T₁ x) (T₂ x)]
    ring
  have iP0 : Integrable (fun x => representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x))
      (volume.restrict U) :=
    a.integrable_representativePairing (memLp_const 0) (memLp_const 0) hS1 hS2
  have iH : Integrable (fun x => -(1 / 2 : ℝ) *
      representativePairing (a x) (V x + T₁ x) (g x + T₂ x) (V x + T₁ x) (g x + T₂ x) -
        representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
          (dot qs (V x + T₁ x) + dot ps (g x + T₂ x))) (volume.restrict U) :=
    ((iSS.const_mul _).sub iP0).add lS
  have hint : ∫ x in U, (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x)) =
      (∫ x in U, (-(1 / 2 : ℝ) *
        representativePairing (a x) (V x + T₁ x) (g x + T₂ x) (V x + T₁ x) (g x + T₂ x) -
          representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
            (dot qs (V x + T₁ x) + dot ps (g x + T₂ x)))) +
        ((∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x)) -
          ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x))) - (1 / 2 : ℝ) *
          ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
    have iR : Integrable (fun x => representativePairing (a x) (T₁ x) (T₂ x)
        (V x + T₁ x) (g x + T₂ x) - (dot qs (T₁ x) + dot ps (T₂ x))) (volume.restrict U) :=
      iTS.sub lT
    have iHR : Integrable (fun x => -(1 / 2 : ℝ) *
        representativePairing (a x) (V x + T₁ x) (g x + T₂ x) (V x + T₁ x) (g x + T₂ x) -
          representativePairing (a x) 0 0 (V x + T₁ x) (g x + T₂ x) +
            (dot qs (V x + T₁ x) + dot ps (g x + T₂ x)) +
          (representativePairing (a x) (T₁ x) (T₂ x) (V x + T₁ x) (g x + T₂ x) -
            (dot qs (T₁ x) + dot ps (T₂ x)))) (volume.restrict U) := iH.add iR
    have iQ : Integrable (fun x => (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) (volume.restrict U) :=
      iTT.const_mul _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iHR iQ,
      integral_add iH iR, integral_sub iTS lT, integral_const_mul]
  unfold responseValue
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  rw [hint, hTS, hlT]
  linarith

theorem representativePairing_eq_zero_of_dim_zero (m : Mat 0) (p' q' p q : Vec 0) :
    representativePairing m p' q' p q = 0 := by
  simp [representativePairing, dot]

/-- The decomposition `(V, g) = S - T` with `S ∈ S(U)` and `T ∈ L²_pot,0(U) × L²_sol,0(U)` on a
bounded open set. -/
theorem exists_isResponseField_add_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (V g : Vec d → Vec d)
    (hV : IsL2PotOn U V) (hg : IsL2SolOn U g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On U T₁ ∧ IsL2Sol0On U T₂ ∧
      a.IsResponseField U (fun x => V x + T₁ x) (fun x => g x + T₂ x) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ f : Vec 0 → Vec 0, f = 0 := fun f => funext fun x => Subsingleton.elim _ _
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · have h := _root_.Homogenization.Book.Ch01.potentialZeroTraceFieldOn_of_h10
        (U := U) 0
      convert h using 1
    · exact ⟨MeasureTheory.MemLp.zero, fun φ => by simp [_root_.Homogenization.vecDot]⟩
    · have e1 : (fun x => V x + (0 : Vec 0 → Vec 0) x) = V := Subsingleton.elim _ _
      have e2 : (fun x => g x + (0 : Vec 0 → Vec 0) x) = g := Subsingleton.elim _ _
      rw [e1, e2]
      exact ⟨hV, hg, fun T₁ T₂ _ _ => by
        simp [representativePairing_eq_zero_of_dim_zero]⟩
  · have : NeZero d := ⟨hd.ne'⟩
    exact a.exists_isResponseField_add_of_neZero_of_isBounded hUo hUb hne V g hV hg

theorem exists_isResponseField_add (V g : Vec d → Vec d)
    (hV : IsL2PotOn D V) (hg : IsL2SolOn D g) :
    ∃ T₁ T₂ : Vec d → Vec d, IsL2Pot0On D T₁ ∧ IsL2Sol0On D T₂ ∧
      a.IsResponseField D (fun x => V x + T₁ x) (fun x => g x + T₂ x) :=
  a.exists_isResponseField_add_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty V g hV hg



/-! ## The maximizer of (10.16) and the minimizer of (10.15) -/

/-- `S* = (S₁, S₂)` is a maximizer of (10.16): an element of `L²_pot(U) × L²_sol(U)` whose value
`⨍_U (q*·S₁ + p*·S₂ - ½ S·AS)` dominates that of every element. -/
def IsMuStarMaximizer (U : Set (Vec d)) (qs ps : Vec d) (S₁ S₂ : Vec d → Vec d) : Prop :=
  IsL2PotOn U S₁ ∧ IsL2SolOn U S₂ ∧
    ∀ V g : Vec d → Vec d, IsL2PotOn U V → IsL2SolOn U g →
      ⨍ x in U, (dot qs (V x) + dot ps (g x) - linearRepresentative (a x) (V x) (g x)) ≤
        ⨍ x in U, (dot qs (S₁ x) + dot ps (S₂ x) - linearRepresentative (a x) (S₁ x) (S₂ x))

/-- `S₀ = (S₁, S₂)` is a minimizer of (10.15): an element of `(p, q) + L²_pot,0(U) × L²_sol,0(U)`
whose energy `⨍_U ½ S·AS` is at most that of every element of this affine space. -/
def IsMuMinimizer (U : Set (Vec d)) (p q : Vec d) (S₁ S₂ : Vec d → Vec d) : Prop :=
  IsL2Pot0On U (fun x => S₁ x - p) ∧ IsL2Sol0On U (fun x => S₂ x - q) ∧
    ∀ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) → IsL2Sol0On U (fun x => h x - q) →
      ⨍ x in U, linearRepresentative (a x) (S₁ x) (S₂ x) ≤
        ⨍ x in U, linearRepresentative (a x) (V x) (h x)

private theorem scalar_eq_zero_of_quadratic_le (c q : ℝ) (hq : 0 ≤ q)
    (h : ∀ t : ℝ, t * c - t ^ 2 / 2 * q ≤ 0) : c = 0 := by
  by_contra hc
  have hc' : c ≠ 0 := hc
  have hq1 : 0 < q + 1 := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have h' := h (c / (q + 1))
  have e : c / (q + 1) * c - (c / (q + 1)) ^ 2 / 2 * q =
      c ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by
    field_simp
    ring
  rw [e] at h'
  have : 0 < c ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by positivity
  linarith

private theorem integral_affine_quadratic {μ : Measure (Vec d)} {A B C : Vec d → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (t : ℝ) :
    ∫ x, (A x + t * B x - t ^ 2 / 2 * C x) ∂μ =
      ∫ x, A x ∂μ + t * ∫ x, B x ∂μ - t ^ 2 / 2 * ∫ x, C x ∂μ := by
  have h1 : Integrable (fun x => A x + t * B x) μ := hA.add (hB.const_mul t)
  have h2 : Integrable (fun x => t ^ 2 / 2 * C x) μ := hC.const_mul _
  rw [integral_sub h1 h2, integral_add hA (hB.const_mul t), integral_const_mul,
    integral_const_mul]

private theorem integral_le_of_setAverage_le {U : Set (Vec d)} (hvol : 0 < (volume U).toReal)
    {f g : Vec d → ℝ} (h : ⨍ x in U, f x ≤ ⨍ x in U, g x) : ∫ x in U, f x ≤ ∫ x in U, g x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (inv_pos.2 (by rwa [measureReal_def]))

private theorem dot_add_smul_right_aux (x u v : Vec d) (t : ℝ) :
    dot x (u + t • v) = dot x u + t * dot x v := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem representativePairing_sub_right (m : Mat d) (p' q' p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m p' q' (p₁ - p₂) (q₁ - q₂) =
      representativePairing m p' q' p₁ q₁ - representativePairing m p' q' p₂ q₂ := by
  unfold representativePairing
  have h : (q₁ - q₂) - (antisymmetricPart m).mulVec (p₁ - p₂) =
      (q₁ - (antisymmetricPart m).mulVec p₁) - (q₂ - (antisymmetricPart m).mulVec p₂) := by
    rw [Matrix.mulVec_sub]
    abel
  rw [h, Matrix.mulVec_sub, Matrix.mulVec_sub, dot_sub_right_aux, dot_sub_right_aux]
  ring

theorem isL2PotOn_add_smul {V T : Vec d → Vec d} (hV : IsL2PotOn D V) (hT : IsL2PotOn D T)
    (t : ℝ) : IsL2PotOn D (fun x => V x + t • T x) :=
  IsL2PotOn.add_smul hV hT t

theorem isL2SolOn_add_smul {V T : Vec d → Vec d} (hV : IsL2SolOn D V) (hT : IsL2SolOn D T)
    (t : ℝ) : IsL2SolOn D (fun x => V x + t • T x) :=
  IsL2SolOn.add_smul hV hT t

theorem isL2PotOn_of_isL2Pot0On {f : Vec d → Vec d} (h : IsL2Pot0On D f) : IsL2PotOn D f :=
  IsL2Pot0On.isL2PotOn h

theorem isL2SolOn_of_isL2Sol0On {f : Vec d → Vec d} (h : IsL2Sol0On D f) : IsL2SolOn D f :=
  IsL2Sol0On.isL2SolOn h

theorem isL2PotOn_const (p : Vec d) : IsL2PotOn D (fun _ => p) :=
  isL2PotOn_const_of_isBounded (isL2HodgeSet_of_domain D).measurableSet
    (isL2HodgeSet_of_domain D).isBounded p

theorem isL2SolOn_const (q : Vec d) : IsL2SolOn D (fun _ => q) :=
  isL2SolOn_const_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty q

private theorem integral_linear_eq_zero_of_pot0_sol0 {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (qs ps : Vec d) {T₁ T₂ : Vec d → Vec d}
    (hT₁ : IsL2Pot0On U T₁) (hT₂ : IsL2Sol0On U T₂) :
    ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x)) = 0 := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hT1 : MemLp T₁ 2 (volume.restrict U) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict U) := hT₂.1
  rw [integral_add (integrable_dot_const_of_memLp qs hT1) (integrable_dot_const_of_memLp ps hT2),
    integral_dot_eq_zero_of_integral_coord_eq_zero qs hT1
      (integral_coord_eq_zero_of_isL2Pot0On_of_isBounded hUb hT₁),
    integral_dot_eq_zero_of_integral_coord_eq_zero ps hT2
      (integral_coord_eq_zero_of_isL2Sol0On_of_isBounded hUo hUb hT₂), add_zero]

/-- First variation of a maximizer of (10.16): for every `T ∈ L²_pot × L²_sol`,
`⨍_U T·AS* = ⨍_U X*·T`. -/
theorem integral_pairing_eq_of_isMuStarMaximizer_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {qs ps : Vec d}
    {M₁ M₂ T₁ T₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer U qs ps M₁ M₂)
    (hT₁ : IsL2PotOn U T₁) (hT₂ : IsL2SolOn U T₂) :
    ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x) =
      ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x)) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hvol : 0 < (volume U).toReal :=
    toReal_volume_pos_of_isOpen hUo hUb hne
  have hM1 : MemLp M₁ 2 (volume.restrict U) := hM.1.1
  have hM2 : MemLp M₂ 2 (volume.restrict U) := hM.2.1.1
  have hT1 : MemLp T₁ 2 (volume.restrict U) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict U) := hT₂.1
  have iMM := a.integrable_representativePairing hM1 hM2 hM1 hM2
  have iTM := a.integrable_representativePairing hT1 hT2 hM1 hM2
  have iTT := a.integrable_representativePairing hT1 hT2 hT1 hT2
  have lM : Integrable (fun x => dot qs (M₁ x) + dot ps (M₂ x))
      (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hM1).add (integrable_dot_const_of_memLp ps hM2)
  have lT : Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x))
      (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hT1).add (integrable_dot_const_of_memLp ps hT2)
  have iG : Integrable (fun x => dot qs (M₁ x) + dot ps (M₂ x) -
      linearRepresentative (a x) (M₁ x) (M₂ x)) (volume.restrict U) := by
    have e : (fun x => dot qs (M₁ x) + dot ps (M₂ x) - linearRepresentative (a x) (M₁ x) (M₂ x)) =
        fun x => (dot qs (M₁ x) + dot ps (M₂ x)) -
          (1 / 2 : ℝ) * representativePairing (a x) (M₁ x) (M₂ x) (M₁ x) (M₂ x) := by
      funext x
      rw [linearRepresentative_eq_half_representativePairing]
    rw [e]
    exact lM.sub (iMM.const_mul _)
  have iB : Integrable (fun x => (dot qs (T₁ x) + dot ps (T₂ x)) -
      representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x))
      (volume.restrict U) := lT.sub iTM
  have key : ∀ t : ℝ, t * (∫ x in U, ((dot qs (T₁ x) + dot ps (T₂ x)) -
        representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x))) -
      t ^ 2 / 2 * (∫ x in U,
        representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) ≤ 0 := by
    intro t
    have hU1 : IsL2PotOn U (fun x => M₁ x + t • T₁ x) := IsL2PotOn.add_smul hM.1 hT₁ t
    have hU2 : IsL2SolOn U (fun x => M₂ x + t • T₂ x) := IsL2SolOn.add_smul hM.2.1 hT₂ t
    have hle : ∫ x in U, (dot qs (M₁ x + t • T₁ x) + dot ps (M₂ x + t • T₂ x) -
        linearRepresentative (a x) (M₁ x + t • T₁ x) (M₂ x + t • T₂ x)) ≤
        ∫ x in U, (dot qs (M₁ x) + dot ps (M₂ x) -
          linearRepresentative (a x) (M₁ x) (M₂ x)) :=
      integral_le_of_setAverage_le hvol (hM.2.2 _ _ hU1 hU2)
    have hpt : ∀ x, (dot qs (M₁ x + t • T₁ x) + dot ps (M₂ x + t • T₂ x) -
        linearRepresentative (a x) (M₁ x + t • T₁ x) (M₂ x + t • T₂ x)) =
        (dot qs (M₁ x) + dot ps (M₂ x) - linearRepresentative (a x) (M₁ x) (M₂ x)) +
          t * ((dot qs (T₁ x) + dot ps (T₂ x)) -
            representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x)) -
          t ^ 2 / 2 * representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
      intro x
      simp only [dot_add_smul_right_aux, linearRepresentative_eq_half_representativePairing,
        representativePairing_add_smul]
      rw [representativePairing_comm (a x) (M₁ x) (M₂ x) (T₁ x) (T₂ x)]
      ring
    have hint : ∫ x in U, (dot qs (M₁ x + t • T₁ x) + dot ps (M₂ x + t • T₂ x) -
        linearRepresentative (a x) (M₁ x + t • T₁ x) (M₂ x + t • T₂ x)) =
        (∫ x in U, (dot qs (M₁ x) + dot ps (M₂ x) -
          linearRepresentative (a x) (M₁ x) (M₂ x))) +
        t * (∫ x in U, ((dot qs (T₁ x) + dot ps (T₂ x)) -
          representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x))) -
        t ^ 2 / 2 * (∫ x in U,
          representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) :=
      (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
        (integral_affine_quadratic iG iB iTT t)
    linarith
  have hc := scalar_eq_zero_of_quadratic_le _ _
    (integral_nonneg fun x => a.representativePairing_self_nonneg x _ _) key
  rw [integral_sub lT iTM] at hc
  linarith

theorem integral_pairing_eq_of_isMuStarMaximizer {qs ps : Vec d} {M₁ M₂ T₁ T₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer (D : Set (Vec d)) qs ps M₁ M₂)
    (hT₁ : IsL2PotOn D T₁) (hT₂ : IsL2SolOn D T₂) :
    ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x) =
      ∫ x in (D : Set (Vec d)), (dot qs (T₁ x) + dot ps (T₂ x)) :=
  a.integral_pairing_eq_of_isMuStarMaximizer_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty hM hT₁ hT₂



/-! ## Linear algebra of the pairing and integrals of linear combinations -/

private theorem dot_comm_aux (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem integral_lin3 {μ : Measure (Vec d)} {f₁ f₂ f₃ : Vec d → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (c₁ c₂ c₃ : ℝ) :
    ∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ =
      c₁ * ∫ x, f₁ x ∂μ + c₂ * ∫ x, f₂ x ∂μ + c₃ * ∫ x, f₃ x ∂μ := by
  have j₂ : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add j₂ (h₃.const_mul c₃), integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_lin7 {μ : Measure (Vec d)} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : Vec d → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ) (h₇ : Integrable f₇ μ)
    (c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) :
    ∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x + c₆ * f₆ x + c₇ * f₇ x) ∂μ =
      c₁ * ∫ x, f₁ x ∂μ + c₂ * ∫ x, f₂ x ∂μ + c₃ * ∫ x, f₃ x ∂μ + c₄ * ∫ x, f₄ x ∂μ +
        c₅ * ∫ x, f₅ x ∂μ + c₆ * ∫ x, f₆ x ∂μ + c₇ * ∫ x, f₇ x ∂μ := by
  have j₂ : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ := (h₁.const_mul c₁).add (h₂.const_mul c₂)
  have j₃ : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ := j₂.add (h₃.const_mul c₃)
  have j₄ : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) μ :=
    j₃.add (h₄.const_mul c₄)
  have j₅ : Integrable
      (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) μ :=
    j₄.add (h₅.const_mul c₅)
  have j₆ : Integrable
      (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x + c₆ * f₆ x) μ :=
    j₅.add (h₆.const_mul c₆)
  rw [integral_add j₆ (h₇.const_mul c₇), integral_add j₅ (h₆.const_mul c₆),
    integral_add j₄ (h₅.const_mul c₅), integral_add j₃ (h₄.const_mul c₄),
    integral_add j₂ (h₃.const_mul c₃), integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)]
  simp only [integral_const_mul]

/-- First variation of a minimizer of (10.15) on a bounded open set: for every
`T ∈ L²_pot,0(U) × L²_sol,0(U)`, `∫_U T·AS₀ = 0`, since the energy of `S₀ - tT` is at least that
of `S₀` for every `t`. -/
theorem integral_pairing_eq_zero_of_isMuMinimizer_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {p q : Vec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d} (hS : a.IsMuMinimizer U p q S₁ S₂)
    (hT₁ : IsL2Pot0On U T₁) (hT₂ : IsL2Sol0On U T₂) :
    ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) = 0 := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hvol : 0 < (volume U).toReal := toReal_volume_pos_of_isOpen hUo hUb hne
  have hS1 : MemLp S₁ 2 (volume.restrict U) := by
    have e : ((fun x => S₁ x - p) + fun _ : Vec d => p) = S₁ := by
      funext x
      simp
    exact e ▸ hS.1.1.add (memLp_const p)
  have hS2 : MemLp S₂ 2 (volume.restrict U) := by
    have e : ((fun x => S₂ x - q) + fun _ : Vec d => q) = S₂ := by
      funext x
      simp
    exact e ▸ hS.2.1.1.add (memLp_const q)
  have hT1 : MemLp T₁ 2 (volume.restrict U) := hT₁.1
  have hT2 : MemLp T₂ 2 (volume.restrict U) := hT₂.1
  have iSS := a.integrable_representativePairing hS1 hS2 hS1 hS2
  have iTS := a.integrable_representativePairing hT1 hT2 hS1 hS2
  have iTT := a.integrable_representativePairing hT1 hT2 hT1 hT2
  have key : ∀ t : ℝ,
      t * (∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) -
        t ^ 2 / 2 * (∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) ≤ 0 := by
    intro t
    have hV : IsL2Pot0On U (fun x => (S₁ x + (-t) • T₁ x) - p) := by
      have h := IsL2Pot0On.add_smul hS.1 hT₁ (-t)
      have e : (fun x => (S₁ x - p) + (-t) • T₁ x) = fun x => (S₁ x + (-t) • T₁ x) - p := by
        funext x
        abel
      exact e ▸ h
    have hh : IsL2Sol0On U (fun x => (S₂ x + (-t) • T₂ x) - q) := by
      have h := IsL2Sol0On.add_smul hS.2.1 hT₂ (-t)
      have e : (fun x => (S₂ x - q) + (-t) • T₂ x) = fun x => (S₂ x + (-t) • T₂ x) - q := by
        funext x
        abel
      exact e ▸ h
    have hle := integral_le_of_setAverage_le hvol
      (hS.2.2 (fun x => S₁ x + (-t) • T₁ x) (fun x => S₂ x + (-t) • T₂ x) hV hh)
    have hpt : ∀ x, linearRepresentative (a x) (S₁ x + (-t) • T₁ x) (S₂ x + (-t) • T₂ x) =
        (1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) +
          (-t) * representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) +
          t ^ 2 / 2 * representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) := by
      intro x
      rw [linearRepresentative_eq_half_representativePairing, representativePairing_add_smul,
        representativePairing_comm (a x) (S₁ x) (S₂ x) (T₁ x) (T₂ x)]
      ring
    have hint : ∫ x in U,
        linearRepresentative (a x) (S₁ x + (-t) • T₁ x) (S₂ x + (-t) • T₂ x) =
        (1 / 2 : ℝ) * (∫ x in U, representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) +
          (-t) * (∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) +
          t ^ 2 / 2 * ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x) :=
      (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
        (integral_lin3 iSS iTS iTT _ _ _)
    have hint0 : ∫ x in U, linearRepresentative (a x) (S₁ x) (S₂ x) =
        (1 / 2 : ℝ) * ∫ x in U, representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun x =>
        linearRepresentative_eq_half_representativePairing (a x) (S₁ x) (S₂ x))).trans
        (integral_const_mul _ _)
    rw [hint, hint0] at hle
    linarith
  exact scalar_eq_zero_of_quadratic_le _ _
    (integral_nonneg fun x => a.representativePairing_self_nonneg x _ _) key

/-- First variation of a minimizer of (10.15) on a bounded open convex domain `D`. -/
theorem integral_pairing_eq_zero_of_isMuMinimizer {p q : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂)
    (hT₁ : IsL2Pot0On D T₁) (hT₂ : IsL2Sol0On D T₂) :
    ∫ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) = 0 :=
  a.integral_pairing_eq_zero_of_isMuMinimizer_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty hS hT₁ hT₂

/-- `X'·A X` is linear in `X`. -/
theorem representativePairing_add_smul_right (m : Mat d) (t : ℝ) (p' q' p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m p' q' (p₁ + t • p₂) (q₁ + t • q₂) =
      representativePairing m p' q' p₁ q₁ + t * representativePairing m p' q' p₂ q₂ := by
  have hu : (q₁ + t • q₂) - (antisymmetricPart m) *ᵥ (p₁ + t • p₂) =
      (q₁ - (antisymmetricPart m) *ᵥ p₁) + t • (q₂ - (antisymmetricPart m) *ᵥ p₂) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
    abel
  unfold representativePairing
  rw [hu]
  simp only [dot_eq_dp, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  ring

/-- **`S(U)` is a linear space**: `S + tT ∈ S(U)` for `S, T ∈ S(U)`. -/
theorem isResponseField_add_smul_on {U : Set (Vec d)} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseField U S₁ S₂) (hT : a.IsResponseField U T₁ T₂) (t : ℝ) :
    a.IsResponseField U (fun x => S₁ x + t • T₁ x) (fun x => S₂ x + t • T₂ x) := by
  refine ⟨IsL2PotOn.add_smul hS.1 hT.1 t, IsL2SolOn.add_smul hS.2.1 hT.2.1 t,
    fun U₁ U₂ hU₁ hU₂ => ?_⟩
  have hU₁m : MemLp U₁ 2 (volume.restrict U) := hU₁.1
  have hU₂m : MemLp U₂ 2 (volume.restrict U) := hU₂.1
  have iUS := a.integrable_representativePairing hU₁m hU₂m hS.1.1 hS.2.1.1
  have iUT := a.integrable_representativePairing hU₁m hU₂m hT.1.1 hT.2.1.1
  simp only [representativePairing_add_smul_right]
  rw [integral_add iUS (iUT.const_mul t), integral_const_mul, hS.2.2 U₁ U₂ hU₁ hU₂,
    hT.2.2 U₁ U₂ hU₁ hU₂, mul_zero, add_zero]

/-- `S(U)` is closed under sums. -/
private theorem isResponseField_add {U : Set (Vec d)} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseField U S₁ S₂) (hT : a.IsResponseField U T₁ T₂) :
    a.IsResponseField U (fun x => S₁ x + T₁ x) (fun x => S₂ x + T₂ x) := by
  have e1 : (fun x => S₁ x + (1 : ℝ) • T₁ x) = fun x => S₁ x + T₁ x := by
    funext x; simp
  have e2 : (fun x => S₂ x + (1 : ℝ) • T₂ x) = fun x => S₂ x + T₂ x := by
    funext x; simp
  have h := a.isResponseField_add_smul_on hS hT 1
  rw [e1, e2] at h
  exact h

/-- `S(U)` is closed under differences. -/
private theorem isResponseField_sub {U : Set (Vec d)} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseField U S₁ S₂) (hT : a.IsResponseField U T₁ T₂) :
    a.IsResponseField U (fun x => S₁ x - T₁ x) (fun x => S₂ x - T₂ x) := by
  have e1 : (fun x => S₁ x + (-1 : ℝ) • T₁ x) = fun x => S₁ x - T₁ x := by
    funext x; simp [sub_eq_add_neg]
  have e2 : (fun x => S₂ x + (-1 : ℝ) • T₂ x) = fun x => S₂ x - T₂ x := by
    funext x; simp [sub_eq_add_neg]
  have h := a.isResponseField_add_smul_on hS hT (-1)
  rw [e1, e2] at h
  exact h

/-! ## (10.24): `μ*(U, X*) = sup_{S ∈ L²_pot × L²_sol} ⨍ (X*·S - ½ S·AS)` -/

/-- **(10.24)**: the integrand of (10.16) is `X*·S - ½ S·AS`; it is the value of `S` in (10.20)
at `X = 0`. -/
private theorem responseValue_zero_eq {U : Set (Vec d)} (qs ps : Vec d) (T₁ T₂ : Vec d → Vec d) :
    a.responseValue U 0 0 qs ps T₁ T₂ =
      ⨍ x in U,
        (dot qs (T₁ x) + dot ps (T₂ x) - linearRepresentative (a x) (T₁ x) (T₂ x)) := by
  unfold responseValue
  congr 1
  funext x
  rw [representativePairing_zero_left_aux, linearRepresentative_eq_half_representativePairing]
  ring

/-! ## The maximizer `S*` of (10.24)

The functional `S ↦ ⨍_D (X*·S - ½ S·AS)` is uniformly concave on the closed subspace
`L²_pot(D) × L²_sol(D)` of `L²(D; ℝ^{2d})`, so it has a maximizer. The closed subspace is the
orthogonal complement of the fields `(g, 0)`, `g ∈ L²_sol,0(D)`, and `(0, f)`, `f ∈ L²_pot,0(D)`:
a field orthogonal to `L²_sol,0(D)` is a potential field (the Hodge converse on convex domains of
the coarse-graining library), and a field orthogonal to `L²_pot,0(D)` is solenoidal by definition.
The maximizer is the stationary point given by the Lax–Milgram theorem. -/

private theorem inner_toHilbertBlockL2OfComponents {U : Set (Vec d)} {f g f' g' : Vec d → Vec d}
    (hf : _root_.Homogenization.MemVectorL2 U f) (hg : _root_.Homogenization.MemVectorL2 U g)
    (hf' : _root_.Homogenization.MemVectorL2 U f') (hg' : _root_.Homogenization.MemVectorL2 U g') :
    inner ℝ (_root_.Homogenization.toHilbertBlockL2OfComponents hf hg)
        (_root_.Homogenization.toHilbertBlockL2OfComponents hf' hg') =
      ∫ x in U, (_root_.Homogenization.vecDot (f x) (f' x) +
        _root_.Homogenization.vecDot (g x) (g' x)) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf hg,
    _root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hf' hg'] with x h1 h2
  rw [h1, h2]
  simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
    _root_.Homogenization.blockField, _root_.Homogenization.blockVecDot]

/-- The stationary point of (10.24), for `d ≥ 1`: `S* ∈ L²_pot(U) × L²_sol(U)` with
`∫_U T·AS* = ∫_U X*·T` for every `T ∈ L²_pot(U) × L²_sol(U)`. -/
private theorem exists_stationary_10_24 [NeZero d] {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (qs ps : Vec d) :
    ∃ M₁ M₂ : Vec d → Vec d, IsL2PotOn U M₁ ∧ IsL2SolOn U M₂ ∧
      ∀ T₁ T₂ : Vec d → Vec d, IsL2PotOn U T₁ → IsL2SolOn U T₂ →
        ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x) =
          ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x)) := by
  classical
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) := hU.isFiniteMeasure
  have hvol : 0 < (volume U).toReal :=
    toReal_volume_pos_of_isOpen hU.isOpen hU.isBounded hU.nonempty
  obtain ⟨b, hEll, hab⟩ := a.exists_cgEllipticRepresentativeOn hU.measurableSet
  let M := (_root_.Homogenization.MuCoeffOperatorData.ofIsEllipticFieldOn
    hEll).toMuOperatorRealizationOfIsEllipticFieldOn hEll hvol
  -- the fields `(g, 0)`, `g ∈ L²_sol,0`, and `(0, f)`, `f ∈ L²_pot,0`
  let G : Set (_root_.Homogenization.HilbertBlockL2 U) :=
    {v | ∃ (f g : Vec d → Vec d) (hf : _root_.Homogenization.MemVectorL2 U f)
      (hg : _root_.Homogenization.MemVectorL2 U g),
      ((IsL2Sol0On U f ∧ g = 0) ∨ (f = 0 ∧ IsL2Pot0On U g)) ∧
        v = _root_.Homogenization.toHilbertBlockL2OfComponents hf hg}
  -- the closed subspace `L²_pot(U) × L²_sol(U)`
  let W : ClosedSubmodule ℝ (_root_.Homogenization.HilbertBlockL2 U) :=
    ⟨(Submodule.span ℝ G)ᗮ, (Submodule.span ℝ G).isClosed_orthogonal⟩
  have hq : _root_.Homogenization.MemVectorL2 U (fun _ : Vec d => qs) :=
    memLp_const qs
  have hp : _root_.Homogenization.MemVectorL2 U (fun _ : Vec d => ps) :=
    memLp_const ps
  let c : _root_.Homogenization.HilbertBlockL2 U :=
    (volume U).toReal⁻¹ • _root_.Homogenization.toHilbertBlockL2OfComponents hq hp
  -- the linear part `S ↦ ⨍_U X*·S`
  let ℓ : W.toSubmodule →L[ℝ] ℝ := (innerSL ℝ c).comp W.toSubmodule.subtypeL
  have hW := _root_.Homogenization.isCoercive_restrictBilin W M.operatorCoercive
  -- the stationary point, by the Lax–Milgram theorem on `W`
  let s : W.toSubmodule :=
    hW.continuousLinearEquivOfBilin.symm (_root_.Homogenization.subspaceRieszMap W ℓ)
  have hs : ∀ w : W.toSubmodule,
      _root_.Homogenization.energyBilinOfOperator M.operator s w =
        inner ℝ c (w : _root_.Homogenization.HilbertBlockL2 U) := by
    intro w
    have h1 := hW.continuousLinearEquivOfBilin_apply s w
    rw [_root_.Homogenization.restrictBilin_apply] at h1
    rw [← h1]
    simp only [s, ContinuousLinearEquiv.apply_symm_apply,
      _root_.Homogenization.inner_subspaceRieszMap_apply, ℓ, ContinuousLinearMap.coe_comp,
      Function.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply]
  -- representatives of `s`
  let sv : _root_.Homogenization.HilbertBlockL2 U := s
  let M₁ : Vec d → Vec d := fun x => (sv x).toBlockVec.1
  let M₂ : Vec d → Vec d := fun x => (sv x).toBlockVec.2
  have hM1 : _root_.Homogenization.MemVectorL2 U M₁ :=
    ((ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).comp
      (_root_.Homogenization.HilbertBlockVec.continuousLinearEquivBlockVec
        d).toContinuousLinearMap).comp_memLp' (MeasureTheory.Lp.memLp sv)
  have hM2 : _root_.Homogenization.MemVectorL2 U M₂ :=
    ((ContinuousLinearMap.snd ℝ (Vec d) (Vec d)).comp
      (_root_.Homogenization.HilbertBlockVec.continuousLinearEquivBlockVec
        d).toContinuousLinearMap).comp_memLp' (MeasureTheory.Lp.memLp sv)
  have hsv : sv = _root_.Homogenization.toHilbertBlockL2OfComponents hM1 hM2 := by
    apply MeasureTheory.Lp.ext
    filter_upwards [_root_.Homogenization.coeFn_toHilbertBlockL2OfComponents hM1 hM2] with x hx
    rw [hx]
    simp [_root_.Homogenization.hilbertBlockField, _root_.Homogenization.hilbertifyBlockField,
      _root_.Homogenization.blockField, M₁, M₂]
  have horth : ∀ v ∈ G, inner ℝ v sv = 0 := fun v hv =>
    (Submodule.mem_orthogonal _ _).1 s.2 v (Submodule.subset_span hv)
  have h0 : _root_.Homogenization.MemVectorL2 U (0 : Vec d → Vec d) :=
    MeasureTheory.MemLp.zero
  -- `M₁` is orthogonal to `L²_sol,0(U)`, hence a potential field
  have hMpot : IsL2PotOn U M₁ := by
    refine hU.isL2PotOn_of_orthogonal M₁ hM1 fun g hg => ?_
    have h := horth _ ⟨g, 0, hg.1, h0, Or.inl ⟨hg, rfl⟩, rfl⟩
    rw [hsv, inner_toHilbertBlockL2OfComponents] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp [_root_.Homogenization.vecDot, dot]
  -- `M₂` is orthogonal to `L²_pot,0(U)`, hence solenoidal
  have hMsol : IsL2SolOn U M₂ := by
    refine ⟨hM2, fun φ => ?_⟩
    have h := horth _ ⟨0, φ.toH1Function.grad, h0, φ.toH1Function.grad_memVectorL2,
      Or.inr ⟨rfl, _root_.Homogenization.Book.Ch01.potentialZeroTraceFieldOn_of_h10 φ⟩, rfl⟩
    rw [hsv, inner_toHilbertBlockL2OfComponents] at h
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp [_root_.Homogenization.vecDot, mul_comm]
  refine ⟨M₁, M₂, hMpot, hMsol, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  have hT1 : _root_.Homogenization.MemVectorL2 U T₁ := hT₁.1
  have hT2 : _root_.Homogenization.MemVectorL2 U T₂ := hT₂.1
  -- `T = (T₁, T₂)` lies in `W`
  have htW : _root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2 ∈ W.toSubmodule := by
    have hle : Submodule.span ℝ G ≤ LinearMap.ker
        (innerSL ℝ (_root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2)).toLinearMap := by
      rw [Submodule.span_le]
      rintro v ⟨f, g, hf, hg, hcase, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [inner_toHilbertBlockL2OfComponents]
      rcases hcase with ⟨hf0, rfl⟩ | ⟨rfl, hg0⟩
      · obtain ⟨u, hu⟩ := hT₁.2
        refine (integral_congr_ae ?_).trans (hf0.2 u)
        filter_upwards [hu] with x hx
        simp [hx, _root_.Homogenization.vecDot, mul_comm]
      · obtain ⟨φ, hφ⟩ := hg0.2
        refine (integral_congr_ae ?_).trans (hT₂.2 φ)
        filter_upwards [hφ] with x hx
        simp [hx, _root_.Homogenization.vecDot]
    show _ ∈ (Submodule.span ℝ G)ᗮ
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    have h := hle hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h
    rw [real_inner_comm]
    exact h
  have hst := hs ⟨_, htW⟩
  change _root_.Homogenization.energyBilinOfOperator M.operator sv
      (_root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2) =
    inner ℝ c (_root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2) at hst
  have hB : _root_.Homogenization.energyBilinOfOperator M.operator sv
      (_root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2) =
      (volume U).toReal⁻¹ *
        ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (M₁ x) (M₂ x) := by
    rw [hsv, ← toHilbertBlockL2OfBlockField_blockField hM1 hM2,
      ← toHilbertBlockL2OfBlockField_blockField hT1 hT2,
      M.energyBilin_eq_volumeAverage_swap_of_memBlockL2]
    unfold _root_.Homogenization.volumeAverage
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hab] with x hx
    have hcoef : _root_.Homogenization.blockCoeffField b x =
        _root_.Homogenization.blockMatrixOfCoeff (a x) := by
      change _root_.Homogenization.blockMatrixOfCoeff (b x) = _
      rw [hx]
    rw [hcoef]
    exact blockVecDot_blockMatrixOfCoeff a x _ _ _ _
  have hc : inner ℝ c (_root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2) =
      (volume U).toReal⁻¹ *
        ∫ x in U, (dot qs (T₁ x) + dot ps (T₂ x)) := by
    show inner ℝ ((volume U).toReal⁻¹ •
        _root_.Homogenization.toHilbertBlockL2OfComponents hq hp)
        (_root_.Homogenization.toHilbertBlockL2OfComponents hT1 hT2) = _
    rw [real_inner_smul_left, inner_toHilbertBlockL2OfComponents]
    rfl
  rw [hB, hc] at hst
  exact mul_left_cancel₀ (inv_ne_zero hvol.ne') hst

/-- **The maximizer `S*` of (10.24) exists** on an `IsL2HodgeSet`. Filled gap (the print takes the
maximizer for granted, p. 401): for `d ≥ 1`, the stationary point of
`exists_stationary_10_24` is the maximizer, by the uniform concavity: the value of `S*` minus that
of `S` is `⨍_U ½ (S - S*)·A(S - S*) ≥ 0`. -/
theorem exists_isMuStarMaximizer_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (qs ps : Vec d) :
    ∃ M₁ M₂ : Vec d → Vec d, a.IsMuStarMaximizer U qs ps M₁ M₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ => 0, fun _ => 0, isL2PotOn_const_of_isBounded hU.isOpen.measurableSet hU.isBounded 0,
      isL2SolOn_const_of_isBounded hU.isOpen hU.isBounded hU.nonempty 0,
      fun V g _ _ => ?_⟩
    simp [linearRepresentative_eq_half_representativePairing,
      representativePairing_eq_zero_of_dim_zero, dot]
  · have : NeZero d := ⟨hd.ne'⟩
    have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
      isFiniteMeasure_volumeMeasureOn_of_isBounded hU.isBounded
    obtain ⟨M₁, M₂, hM₁, hM₂, hcrit⟩ := a.exists_stationary_10_24 hU qs ps
    refine ⟨M₁, M₂, hM₁, hM₂, fun V g hV hg => ?_⟩
    have hV1 : MemLp V 2 (volume.restrict U) := hV.1
    have hg1 : MemLp g 2 (volume.restrict U) := hg.1
    have hM1 : MemLp M₁ 2 (volume.restrict U) := hM₁.1
    have hM2 : MemLp M₂ 2 (volume.restrict U) := hM₂.1
    have e1 : (fun x => V x + (-1 : ℝ) • M₁ x) = fun x => V x - M₁ x := by
      funext x; simp [sub_eq_add_neg]
    have e2 : (fun x => g x + (-1 : ℝ) • M₂ x) = fun x => g x - M₂ x := by
      funext x; simp [sub_eq_add_neg]
    have hE1 : IsL2PotOn U (fun x => V x - M₁ x) := e1 ▸ IsL2PotOn.add_smul hV hM₁ (-1)
    have hE2 : IsL2SolOn U (fun x => g x - M₂ x) := e2 ▸ IsL2SolOn.add_smul hg hM₂ (-1)
    have hc := hcrit _ _ hE1 hE2
    have iVV := a.integrable_representativePairing hV1 hg1 hV1 hg1
    have iVM := a.integrable_representativePairing hV1 hg1 hM1 hM2
    have iMV := a.integrable_representativePairing hM1 hM2 hV1 hg1
    have iMM := a.integrable_representativePairing hM1 hM2 hM1 hM2
    have lV : Integrable (fun x => dot qs (V x) + dot ps (g x)) (volume.restrict U) :=
      (integrable_dot_const_of_memLp qs hV1).add (integrable_dot_const_of_memLp ps hg1)
    have lM : Integrable (fun x => dot qs (M₁ x) + dot ps (M₂ x))
        (volume.restrict U) :=
      (integrable_dot_const_of_memLp qs hM1).add (integrable_dot_const_of_memLp ps hM2)
    -- the stationarity at `T = S - S*`
    have hc1 : ∫ x in U,
        representativePairing (a x) (V x - M₁ x) (g x - M₂ x) (M₁ x) (M₂ x) =
        (∫ x in U, representativePairing (a x) (M₁ x) (M₂ x) (V x) (g x)) -
          ∫ x in U, representativePairing (a x) (M₁ x) (M₂ x) (M₁ x) (M₂ x) := by
      have hpt : ∀ x, representativePairing (a x) (V x - M₁ x) (g x - M₂ x) (M₁ x) (M₂ x) =
          representativePairing (a x) (M₁ x) (M₂ x) (V x) (g x) -
            representativePairing (a x) (M₁ x) (M₂ x) (M₁ x) (M₂ x) := fun x => by
        rw [representativePairing_comm, representativePairing_sub_right]
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iMV iMM]
    have hc2 : ∫ x in U, (dot qs (V x - M₁ x) + dot ps (g x - M₂ x)) =
        (∫ x in U, (dot qs (V x) + dot ps (g x))) -
          ∫ x in U, (dot qs (M₁ x) + dot ps (M₂ x)) := by
      have hpt : ∀ x, dot qs (V x - M₁ x) + dot ps (g x - M₂ x) =
          (dot qs (V x) + dot ps (g x)) - (dot qs (M₁ x) + dot ps (M₂ x)) := fun x => by
        rw [dot_sub_right_aux, dot_sub_right_aux]
        ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub lV lM]
    have hMV : ∫ x in U, representativePairing (a x) (M₁ x) (M₂ x) (V x) (g x) =
        ∫ x in U, representativePairing (a x) (V x) (g x) (M₁ x) (M₂ x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => representativePairing_comm _ _ _ _ _)
    -- `∫ (S - S*)·A(S - S*) ≥ 0`
    have hEE : 0 ≤ ∫ x in U,
        representativePairing (a x) (V x - M₁ x) (g x - M₂ x) (V x - M₁ x) (g x - M₂ x) :=
      integral_nonneg fun x => a.representativePairing_self_nonneg x _ _
    have hEE' : ∫ x in U,
        representativePairing (a x) (V x - M₁ x) (g x - M₂ x) (V x - M₁ x) (g x - M₂ x) =
        1 * (∫ x in U, representativePairing (a x) (V x) (g x) (V x) (g x)) +
          (-2) * (∫ x in U,
            representativePairing (a x) (V x) (g x) (M₁ x) (M₂ x)) +
          1 * ∫ x in U, representativePairing (a x) (M₁ x) (M₂ x) (M₁ x) (M₂ x) := by
      have hpt : ∀ x,
          representativePairing (a x) (V x - M₁ x) (g x - M₂ x) (V x - M₁ x) (g x - M₂ x) =
            1 * representativePairing (a x) (V x) (g x) (V x) (g x) +
              (-2) * representativePairing (a x) (V x) (g x) (M₁ x) (M₂ x) +
              1 * representativePairing (a x) (M₁ x) (M₂ x) (M₁ x) (M₂ x) := fun x => by
        rw [representativePairing_sub_self]
        ring
      exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
        (integral_lin3 iVV iVM iMM 1 (-2) 1)
    have hval : ∀ (F₁ F₂ : Vec d → Vec d), MemLp F₁ 2 (volume.restrict U) →
        MemLp F₂ 2 (volume.restrict U) →
        ∫ x in U,
          (dot qs (F₁ x) + dot ps (F₂ x) - linearRepresentative (a x) (F₁ x) (F₂ x)) =
        (∫ x in U, (dot qs (F₁ x) + dot ps (F₂ x))) -
          (1 / 2 : ℝ) * ∫ x in U,
            representativePairing (a x) (F₁ x) (F₂ x) (F₁ x) (F₂ x) := by
      intro F₁ F₂ hF₁ hF₂
      have iL : Integrable (fun x => dot qs (F₁ x) + dot ps (F₂ x))
          (volume.restrict U) :=
        (integrable_dot_const_of_memLp qs hF₁).add (integrable_dot_const_of_memLp ps hF₂)
      have iP : Integrable (fun x => (1 / 2 : ℝ) *
          representativePairing (a x) (F₁ x) (F₂ x) (F₁ x) (F₂ x))
          (volume.restrict U) :=
        (a.integrable_representativePairing hF₁ hF₂ hF₁ hF₂).const_mul _
      have hpt : ∀ x, dot qs (F₁ x) + dot ps (F₂ x) - linearRepresentative (a x) (F₁ x) (F₂ x) =
          (dot qs (F₁ x) + dot ps (F₂ x)) -
            (1 / 2 : ℝ) * representativePairing (a x) (F₁ x) (F₂ x) (F₁ x) (F₂ x) := fun x => by
        rw [linearRepresentative_eq_half_representativePairing]
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iL iP,
        integral_const_mul]
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
    rw [hval V g hV1 hg1, hval M₁ M₂ hM1 hM2]
    rw [hc1, hc2, hMV] at hc
    linarith

theorem exists_isMuStarMaximizer (qs ps : Vec d) :
    ∃ M₁ M₂ : Vec d → Vec d, a.IsMuStarMaximizer (D : Set (Vec d)) qs ps M₁ M₂ :=
  a.exists_isMuStarMaximizer_of_isL2HodgeSet (isL2HodgeSet_of_domain D) qs ps


/-! ## `S* ∈ S(U)` and (10.23) -/

/-- **`S* ∈ S(U)`**: the first variation of the maximizer `S*` of (10.24), with (10.25), gives
`∫_U T·AS* = ∫_U X*·T = 0` for every `T ∈ L²_pot,0(U) × L²_sol,0(U)`. -/
private theorem isResponseField_of_isMuStarMaximizer {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {qs ps : Vec d} {M₁ M₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer U qs ps M₁ M₂) : a.IsResponseField U M₁ M₂ := by
  refine ⟨hM.1, hM.2.1, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  rw [a.integral_pairing_eq_of_isMuStarMaximizer_of_isBounded hUo hUb hne hM
    (IsL2Pot0On.isL2PotOn hT₁)
    (IsL2Sol0On.isL2SolOn hT₂)]
  exact integral_linear_eq_zero_of_pot0_sol0 hUo hUb qs ps hT₁ hT₂

/-- `μ*(U, X*)` is the value of its maximizer `S*`. -/
private theorem doubleMuStar_eq_of_isMuStarMaximizer {U : Set (Vec d)} {qs ps : Vec d}
    {M₁ M₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer U qs ps M₁ M₂) :
    a.doubleMuStar U qs ps = ⨍ x in U,
      (dot qs (M₁ x) + dot ps (M₂ x) - linearRepresentative (a x) (M₁ x) (M₂ x)) := by
  unfold doubleMuStar
  refine IsGreatest.csSup_eq ⟨⟨M₁, M₂, hM.1, hM.2.1, rfl⟩, ?_⟩
  rintro _ ⟨V, g, hV, hg, rfl⟩
  exact hM.2.2 V g hV hg

/-- **(10.23)**: `μ*(U, X*) = sup_{S ∈ S(U)} ⨍_U (X*·S - ½ S·AS)`, that is, `J(U, 0, X*)`: the
maximizer `S*` of (10.24) lies in `S(U) ⊆ L²_pot(U) × L²_sol(U)`. -/
theorem doubleMuStar_eq_doubleJ_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (qs ps : Vec d) :
    a.doubleMuStar U qs ps = a.doubleJ U 0 0 qs ps := by
  obtain ⟨M₁, M₂, hM⟩ := a.exists_isMuStarMaximizer_of_isL2HodgeSet hU qs ps
  have hMR := a.isResponseField_of_isMuStarMaximizer hU.isOpen hU.isBounded hU.nonempty hM
  rw [a.doubleMuStar_eq_of_isMuStarMaximizer hM]
  unfold doubleJ
  symm
  refine IsGreatest.csSup_eq ⟨⟨M₁, M₂, hMR, (a.responseValue_zero_eq qs ps M₁ M₂).symm⟩, ?_⟩
  rintro _ ⟨T₁, T₂, hT, rfl⟩
  rw [a.responseValue_zero_eq qs ps T₁ T₂]
  exact hM.2.2 T₁ T₂ hT.1 hT.2.1

theorem doubleMuStar_eq_doubleJ (qs ps : Vec d) :
    a.doubleMuStar D qs ps = a.doubleJ D 0 0 qs ps :=
  a.doubleMuStar_eq_doubleJ_of_isL2HodgeSet (isL2HodgeSet_of_domain D) qs ps

/-! ## (10.26): the minimizer `S₀` of `μ(D, X)` -/

/-- **(10.26)**: the minimizing pair `S₀ ∈ X + L²_pot,0(U) × L²_sol,0(U)` of (10.15) exists on a
bounded open set. Filled gap (the print states the minimizer without an argument): `S₀ = X + T`
with `T` given by `exists_isResponseField_add_of_isBounded`, so that `S₀ ∈ S(U)`; for an admissible
`S`, `E = S - S₀ ∈ L²_pot,0(U) × L²_sol,0(U)`, so `∫_U E·AS₀ = 0` and the energy of `S` is that of
`S₀` plus `⨍_U ½ E·AE ≥ 0`. -/
theorem exists_isMuMinimizer_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) (p q : Vec d) :
    ∃ S₁ S₂ : Vec d → Vec d, a.IsMuMinimizer U p q S₁ S₂ := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  obtain ⟨T₁, T₂, hT₁, hT₂, hR⟩ := a.exists_isResponseField_add_of_isBounded hUo hUb hne
    (fun _ => p) (fun _ => q) (isL2PotOn_const_of_isBounded hUo.measurableSet hUb p)
    (isL2SolOn_const_of_isBounded hUo hUb hne q)
  have hR' : a.IsResponseField U (fun x => p + T₁ x) (fun x => q + T₂ x) := hR
  refine ⟨fun x => p + T₁ x, fun x => q + T₂ x, by simpa only [add_sub_cancel_left] using hT₁,
    by simpa only [add_sub_cancel_left] using hT₂, fun V h hV hh => ?_⟩
  beta_reduce
  have hS1 : MemLp (fun x => p + T₁ x) 2 (volume.restrict U) := hR'.1.1
  have hS2 : MemLp (fun x => q + T₂ x) 2 (volume.restrict U) := hR'.2.1.1
  -- `E = (V, h) - S₀ ∈ L²_pot,0(U) × L²_sol,0(U)`
  have hE1 : IsL2Pot0On U (fun x => V x - (p + T₁ x)) := by
    have h' := IsL2Pot0On.add_smul hV hT₁ (-1)
    have e : (fun x => V x - p + (-1 : ℝ) • T₁ x) = fun x => V x - (p + T₁ x) := by
      funext x
      rw [neg_one_smul]
      abel
    exact e ▸ h'
  have hE2 : IsL2Sol0On U (fun x => h x - (q + T₂ x)) := by
    have h' := IsL2Sol0On.add_smul hh hT₂ (-1)
    have e : (fun x => h x - q + (-1 : ℝ) • T₂ x) = fun x => h x - (q + T₂ x) := by
      funext x
      rw [neg_one_smul]
      abel
    exact e ▸ h'
  have iSS := a.integrable_representativePairing hS1 hS2 hS1 hS2
  have iES := a.integrable_representativePairing hE1.1 hE2.1 hS1 hS2
  have iEE := a.integrable_representativePairing hE1.1 hE2.1 hE1.1 hE2.1
  have hES : ∫ x in U, representativePairing (a x) (V x - (p + T₁ x)) (h x - (q + T₂ x))
      (p + T₁ x) (q + T₂ x) = 0 := hR'.2.2 _ _ hE1 hE2
  have hpt : ∀ x, linearRepresentative (a x) (V x) (h x) =
      (1 / 2 : ℝ) * representativePairing (a x) (p + T₁ x) (q + T₂ x) (p + T₁ x) (q + T₂ x) +
        1 * representativePairing (a x) (V x - (p + T₁ x)) (h x - (q + T₂ x))
          (p + T₁ x) (q + T₂ x) +
        (1 / 2 : ℝ) * representativePairing (a x) (V x - (p + T₁ x)) (h x - (q + T₂ x))
          (V x - (p + T₁ x)) (h x - (q + T₂ x)) := by
    intro x
    have h' := representativePairing_add_smul (a x) 1 (p + T₁ x) (q + T₂ x)
      (V x - (p + T₁ x)) (h x - (q + T₂ x))
    have e1 : p + T₁ x + (1 : ℝ) • (V x - (p + T₁ x)) = V x := by
      rw [one_smul]
      abel
    have e2 : q + T₂ x + (1 : ℝ) • (h x - (q + T₂ x)) = h x := by
      rw [one_smul]
      abel
    rw [e1, e2] at h'
    rw [linearRepresentative_eq_half_representativePairing, h',
      representativePairing_comm (a x) (p + T₁ x) (q + T₂ x) (V x - (p + T₁ x))
        (h x - (q + T₂ x))]
    ring
  have hint : ∫ x in U, linearRepresentative (a x) (V x) (h x) =
      (1 / 2 : ℝ) * (∫ x in U,
          representativePairing (a x) (p + T₁ x) (q + T₂ x) (p + T₁ x) (q + T₂ x)) +
        1 * (∫ x in U, representativePairing (a x) (V x - (p + T₁ x)) (h x - (q + T₂ x))
          (p + T₁ x) (q + T₂ x)) +
        (1 / 2 : ℝ) * ∫ x in U, representativePairing (a x) (V x - (p + T₁ x))
          (h x - (q + T₂ x)) (V x - (p + T₁ x)) (h x - (q + T₂ x)) :=
    (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans (integral_lin3 iSS iES iEE _ _ _)
  have hint0 : ∫ x in U, linearRepresentative (a x) (p + T₁ x) (q + T₂ x) =
      (1 / 2 : ℝ) * ∫ x in U,
        representativePairing (a x) (p + T₁ x) (q + T₂ x) (p + T₁ x) (q + T₂ x) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x =>
      linearRepresentative_eq_half_representativePairing (a x) (p + T₁ x) (q + T₂ x))).trans
      (integral_const_mul _ _)
  have hEE : 0 ≤ ∫ x in U, representativePairing (a x) (V x - (p + T₁ x)) (h x - (q + T₂ x))
      (V x - (p + T₁ x)) (h x - (q + T₂ x)) :=
    integral_nonneg fun x => a.representativePairing_self_nonneg x _ _
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  rw [hint, hint0, hES]
  linarith

/-- **(10.26)**: the minimizing pair `S₀ ∈ X + L²_pot,0(D) × L²_sol,0(D)` of (10.15) exists. -/
theorem exists_isMuMinimizer (p q : Vec d) :
    ∃ S₁ S₂ : Vec d → Vec d, a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂ :=
  a.exists_isMuMinimizer_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty p q

/-- `μ(U, X)` is the energy of its minimizer `S₀`. -/
private theorem doubleMu_eq_of_isMuMinimizer {U : Set (Vec d)} {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer U p q S₁ S₂) :
    a.doubleMu U p q = ⨍ x in U, linearRepresentative (a x) (S₁ x) (S₂ x) := by
  unfold doubleMu
  refine IsLeast.csInf_eq ⟨⟨S₁, S₂, hS.1, hS.2.1, rfl⟩, ?_⟩
  rintro _ ⟨V, h, hV, hh, rfl⟩
  exact hS.2.2 V h hV hh

private theorem isL2PotOn_of_isMuMinimizer {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer U p q S₁ S₂) : IsL2PotOn U S₁ := by
  have h : IsL2PotOn U (fun x => (S₁ x - p) + (1 : ℝ) • (fun _ : Vec d => p) x) :=
    IsL2PotOn.add_smul (IsL2Pot0On.isL2PotOn hS.1)
      (isL2PotOn_const_of_isBounded hUo.measurableSet hUb p) 1
  have e : (fun x => (S₁ x - p) + (1 : ℝ) • (fun _ : Vec d => p) x) = S₁ := by
    funext x
    simp
  exact e ▸ h

private theorem isL2SolOn_of_isMuMinimizer {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer U p q S₁ S₂) : IsL2SolOn U S₂ := by
  have h : IsL2SolOn U (fun x => (S₂ x - q) + (1 : ℝ) • (fun _ : Vec d => q) x) :=
    IsL2SolOn.add_smul (IsL2Sol0On.isL2SolOn hS.2.1) (isL2SolOn_const_of_isBounded hUo hUb hne q) 1
  have e : (fun x => (S₂ x - q) + (1 : ℝ) • (fun _ : Vec d => q) x) = S₂ := by
    funext x
    simp
  exact e ▸ h

/-- `S₀ ∈ S(U)`: the first variation of (10.15). -/
theorem isResponseField_of_isMuMinimizer_of_isBounded {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer U p q S₁ S₂) : a.IsResponseField U S₁ S₂ :=
  ⟨a.isL2PotOn_of_isMuMinimizer hUo hUb hS, a.isL2SolOn_of_isMuMinimizer hUo hUb hne hS,
    fun _ _ hT₁ hT₂ =>
      a.integral_pairing_eq_zero_of_isMuMinimizer_of_isBounded hUo hUb hne hS hT₁ hT₂⟩

theorem isResponseField_of_isMuMinimizer {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂) : a.IsResponseField D S₁ S₂ :=
  a.isResponseField_of_isMuMinimizer_of_isBounded (isL2HodgeSet_of_domain D).isOpen
    (isL2HodgeSet_of_domain D).isBounded (isL2HodgeSet_of_domain D).nonempty hS

/-! ## The identity (10.27) -/

/-- **(10.27)** and the computation after it: for `S ∈ S(U)` and the minimizer `S₀` of (10.15),
`⨍_U ½ S₀·AS₀ + ⨍_U (X*·S - ½ S·AS) - X·X*` is the value of `S - S₀` in (10.20). The proof uses
`⨍_U S₀ = X` (from (10.25) on `S₀ - X`), `∫_U S·AS₀ = ∫_U S·AX` (as `S ∈ S(U)` and
`S₀ - X ∈ L²_pot,0(U) × L²_sol,0(U)`), and the same identity for `S = S₀`. -/
private theorem responseValue_sub_minimizer_eq {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) {p q qs ps : Vec d}
    {S₁ S₂ Z₁ Z₂ : Vec d → Vec d}
    (hS : a.IsResponseField U S₁ S₂) (hZ : a.IsMuMinimizer U p q Z₁ Z₂) :
    a.responseValue U p q qs ps (fun x => S₁ x - Z₁ x) (fun x => S₂ x - Z₂ x) =
      (⨍ x in U, linearRepresentative (a x) (Z₁ x) (Z₂ x)) +
        (⨍ x in U,
          (dot qs (S₁ x) + dot ps (S₂ x) - linearRepresentative (a x) (S₁ x) (S₂ x))) -
        (dot p qs + dot q ps) := by
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
    isFiniteMeasure_volumeMeasureOn_of_isBounded hUb
  have hvol : 0 < (volume U).toReal :=
    toReal_volume_pos_of_isOpen hUo hUb hne
  have hZR := a.isResponseField_of_isMuMinimizer_of_isBounded hUo hUb hne hZ
  have hS1 : MemLp S₁ 2 (volume.restrict U) := hS.1.1
  have hS2 : MemLp S₂ 2 (volume.restrict U) := hS.2.1.1
  have hZ1 : MemLp Z₁ 2 (volume.restrict U) := hZR.1.1
  have hZ2 : MemLp Z₂ 2 (volume.restrict U) := hZR.2.1.1
  have hp : MemLp (fun _ : Vec d => p) 2 (volume.restrict U) := memLp_const p
  have hq : MemLp (fun _ : Vec d => q) 2 (volume.restrict U) := memLp_const q
  have iSS := a.integrable_representativePairing hS1 hS2 hS1 hS2
  have iSZ := a.integrable_representativePairing hS1 hS2 hZ1 hZ2
  have iZZ := a.integrable_representativePairing hZ1 hZ2 hZ1 hZ2
  have iXS := a.integrable_representativePairing hp hq hS1 hS2
  have iXZ := a.integrable_representativePairing hp hq hZ1 hZ2
  have iZX := a.integrable_representativePairing hZ1 hZ2 hp hq
  have lS : Integrable (fun x => dot qs (S₁ x) + dot ps (S₂ x))
      (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hS1).add (integrable_dot_const_of_memLp ps hS2)
  have lZ : Integrable (fun x => dot qs (Z₁ x) + dot ps (Z₂ x))
      (volume.restrict U) :=
    (integrable_dot_const_of_memLp qs hZ1).add (integrable_dot_const_of_memLp ps hZ2)
  -- `∫_U S·AS₀ = ∫_U X·AS`, as `S ∈ S(U)` and `S₀ - X ∈ L²_pot,0 × L²_sol,0`
  have h24 : ∫ x in U, representativePairing (a x) (S₁ x) (S₂ x) (Z₁ x) (Z₂ x) =
      ∫ x in U, representativePairing (a x) p q (S₁ x) (S₂ x) := by
    have h : ∫ x in U,
        representativePairing (a x) (Z₁ x - p) (Z₂ x - q) (S₁ x) (S₂ x) = 0 :=
      hS.2.2 _ _ hZ.1 hZ.2.1
    have hpt : ∀ x, representativePairing (a x) (Z₁ x - p) (Z₂ x - q) (S₁ x) (S₂ x) =
        representativePairing (a x) (S₁ x) (S₂ x) (Z₁ x) (Z₂ x) -
          representativePairing (a x) p q (S₁ x) (S₂ x) := fun x => by
      rw [representativePairing_comm, representativePairing_sub_right,
        representativePairing_comm (a x) (S₁ x) (S₂ x) p q]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iSZ iXS] at h
    linarith
  -- the same identity for `S = S₀ ∈ S(U)`
  have h35 : ∫ x in U, representativePairing (a x) (Z₁ x) (Z₂ x) (Z₁ x) (Z₂ x) =
      ∫ x in U, representativePairing (a x) p q (Z₁ x) (Z₂ x) := by
    have h : ∫ x in U,
        representativePairing (a x) (Z₁ x - p) (Z₂ x - q) (Z₁ x) (Z₂ x) = 0 :=
      hZR.2.2 _ _ hZ.1 hZ.2.1
    have hpt : ∀ x, representativePairing (a x) (Z₁ x - p) (Z₂ x - q) (Z₁ x) (Z₂ x) =
        representativePairing (a x) (Z₁ x) (Z₂ x) (Z₁ x) (Z₂ x) -
          representativePairing (a x) p q (Z₁ x) (Z₂ x) := fun x => by
      rw [representativePairing_comm, representativePairing_sub_right,
        representativePairing_comm (a x) (Z₁ x) (Z₂ x) p q]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iZZ iXZ] at h
    linarith
  -- `⨍_U S₀ = X`, by (10.25) on `S₀ - X`
  have h7 : ∫ x in U, (dot qs (Z₁ x) + dot ps (Z₂ x)) =
      (volume.restrict U).real Set.univ * (dot p qs + dot q ps) := by
    have h : ∫ x in U, (dot qs (Z₁ x - p) + dot ps (Z₂ x - q)) = 0 :=
      integral_linear_eq_zero_of_pot0_sol0 hUo hUb qs ps hZ.1 hZ.2.1
    have hpt : ∀ x, dot qs (Z₁ x - p) + dot ps (Z₂ x - q) =
        (dot qs (Z₁ x) + dot ps (Z₂ x)) - (dot p qs + dot q ps) := fun x => by
      rw [dot_sub_right_aux, dot_sub_right_aux, dot_comm_aux qs p, dot_comm_aux ps q]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub lZ (integrable_const _), integral_const, smul_eq_mul] at h
    linarith
  -- the left-hand side of (10.27) as a combination of integrals
  have hpt : ∀ x,
      (-(1 / 2 : ℝ) * representativePairing (a x) (S₁ x - Z₁ x) (S₂ x - Z₂ x)
          (S₁ x - Z₁ x) (S₂ x - Z₂ x) -
        representativePairing (a x) p q (S₁ x - Z₁ x) (S₂ x - Z₂ x) +
        (dot qs (S₁ x - Z₁ x) + dot ps (S₂ x - Z₂ x))) =
      (-(1 / 2 : ℝ)) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) +
        1 * representativePairing (a x) (S₁ x) (S₂ x) (Z₁ x) (Z₂ x) +
        (-(1 / 2 : ℝ)) * representativePairing (a x) (Z₁ x) (Z₂ x) (Z₁ x) (Z₂ x) +
        (-1) * representativePairing (a x) p q (S₁ x) (S₂ x) +
        1 * representativePairing (a x) p q (Z₁ x) (Z₂ x) +
        1 * (dot qs (S₁ x) + dot ps (S₂ x)) +
        (-1) * (dot qs (Z₁ x) + dot ps (Z₂ x)) := fun x => by
    rw [representativePairing_sub_self, representativePairing_sub_right, dot_sub_right_aux,
      dot_sub_right_aux]
    ring
  have hL : ∫ x in U, (-(1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x - Z₁ x) (S₂ x - Z₂ x) (S₁ x - Z₁ x) (S₂ x - Z₂ x) -
        representativePairing (a x) p q (S₁ x - Z₁ x) (S₂ x - Z₂ x) +
        (dot qs (S₁ x - Z₁ x) + dot ps (S₂ x - Z₂ x))) =
      (1 / 2 : ℝ) * (∫ x in U,
          representativePairing (a x) (Z₁ x) (Z₂ x) (Z₁ x) (Z₂ x)) +
        ((∫ x in U, (dot qs (S₁ x) + dot ps (S₂ x))) -
          (1 / 2 : ℝ) * ∫ x in U,
            representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) -
        (volume.restrict U).real Set.univ * (dot p qs + dot q ps) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_lin7 iSS iSZ iZZ iXS iXZ lS lZ, h24, h7]
    linarith
  -- the averages of the right-hand side
  have hZlin : ∫ x in U, linearRepresentative (a x) (Z₁ x) (Z₂ x) =
      (1 / 2 : ℝ) * ∫ x in U,
        representativePairing (a x) (Z₁ x) (Z₂ x) (Z₁ x) (Z₂ x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      linearRepresentative_eq_half_representativePairing _ _ _)
  have hSlin : ∫ x in U,
        (dot qs (S₁ x) + dot ps (S₂ x) - linearRepresentative (a x) (S₁ x) (S₂ x)) =
      (∫ x in U, (dot qs (S₁ x) + dot ps (S₂ x))) -
        (1 / 2 : ℝ) * ∫ x in U,
          representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) := by
    have hpt' : ∀ x, dot qs (S₁ x) + dot ps (S₂ x) - linearRepresentative (a x) (S₁ x) (S₂ x) =
        (dot qs (S₁ x) + dot ps (S₂ x)) -
          (1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) := fun x => by
      rw [linearRepresentative_eq_half_representativePairing]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt'), integral_sub lS (iSS.const_mul _),
      integral_const_mul]
  have hV : (volume.restrict U).real Set.univ =
      volume.real U := by
    rw [measureReal_restrict_apply_univ]
  have hV0 : volume.real U ≠ 0 := by
    rw [measureReal_def]
    exact hvol.ne'
  show ⨍ x in U, (-(1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x - Z₁ x) (S₂ x - Z₂ x) (S₁ x - Z₁ x) (S₂ x - Z₂ x) -
        representativePairing (a x) p q (S₁ x - Z₁ x) (S₂ x - Z₂ x) +
        (dot qs (S₁ x - Z₁ x) + dot ps (S₂ x - Z₂ x))) = _
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, hL,
    hZlin, hSlin, hV]
  field_simp

/-! ## Lemma 10.7 -/

/-- **Lemma 10.7, (10.22)**: `J(U, X, X*) = μ(U, X) + μ*(U, X*) - X·X*`. By (10.27), the value of
`T ∈ S(U)` in (10.20) is `μ(U, X) + ⨍_U (X*·(T + S₀) - ½ (T + S₀)·A(T + S₀)) - X·X*`, with
`T + S₀ ∈ S(U)`; compared with (10.23), its supremum over `S(U)` is `μ(U, X) + μ*(U, X*) - X·X*`,
attained at `T = S* - S₀`. -/
theorem lemma_10_7_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U) (p q qs ps : Vec d) :
    a.doubleJ U p q qs ps =
      a.doubleMu U p q + a.doubleMuStar U qs ps - (dot p qs + dot q ps) := by
  obtain ⟨M₁, M₂, hM⟩ := a.exists_isMuStarMaximizer_of_isL2HodgeSet hU qs ps
  obtain ⟨Z₁, Z₂, hZ⟩ := a.exists_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty p q
  have hMR := a.isResponseField_of_isMuStarMaximizer hU.isOpen hU.isBounded hU.nonempty hM
  have hZR := a.isResponseField_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty hZ
  rw [a.doubleMu_eq_of_isMuMinimizer hZ, a.doubleMuStar_eq_of_isMuStarMaximizer hM]
  unfold doubleJ
  refine IsGreatest.csSup_eq ⟨⟨_, _, a.isResponseField_sub hMR hZR,
    (a.responseValue_sub_minimizer_eq hU.isOpen hU.isBounded hU.nonempty hMR hZ).symm⟩, ?_⟩
  rintro _ ⟨T₁, T₂, hT, rfl⟩
  have h := a.responseValue_sub_minimizer_eq hU.isOpen hU.isBounded hU.nonempty
    (qs := qs) (ps := ps)
    (a.isResponseField_add hT hZR) hZ
  have e1 : (fun x => (T₁ x + Z₁ x) - Z₁ x) = T₁ := funext fun x => add_sub_cancel_right _ _
  have e2 : (fun x => (T₂ x + Z₂ x) - Z₂ x) = T₂ := funext fun x => add_sub_cancel_right _ _
  rw [e1, e2] at h
  rw [h]
  have := hM.2.2 _ _ (a.isResponseField_add hT hZR).1 (a.isResponseField_add hT hZR).2.1
  linarith


/-- **Lemma 10.7, (10.22)** on a bounded open convex domain `D`. -/
theorem lemma_10_7 (p q qs ps : Vec d) :
    a.doubleJ D p q qs ps =
      a.doubleMu D p q + a.doubleMuStar D qs ps - (dot p qs + dot q ps) :=
  a.lemma_10_7_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q qs ps

/-- **Lemma 10.7, second statement**: if `S*` is a maximizer of `μ*(U, X*)` in (10.16) and `S₀` a
minimizer of `μ(U, X)` in (10.15), then `S* - S₀` is the maximizer `S(·, U, X, X*)` of (10.20):
`S* - S₀ ∈ S(U)`, and by (10.27) its value dominates that of every `T ∈ S(U)`, as in the proof of
(10.22). -/
theorem lemma_10_7_maximizer_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (p q qs ps : Vec d) {M₁ M₂ S₁ S₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer U qs ps M₁ M₂)
    (hS : a.IsMuMinimizer U p q S₁ S₂) :
    a.IsResponseMaximizer U p q qs ps (fun x => M₁ x - S₁ x) (fun x => M₂ x - S₂ x) := by
  have hMR := a.isResponseField_of_isMuStarMaximizer hU.isOpen hU.isBounded hU.nonempty hM
  have hSR := a.isResponseField_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty hS
  refine ⟨a.isResponseField_sub hMR hSR, fun T₁ T₂ hT => ?_⟩
  have h := a.responseValue_sub_minimizer_eq hU.isOpen hU.isBounded hU.nonempty
    (qs := qs) (ps := ps)
    (a.isResponseField_add hT hSR) hS
  have e1 : (fun x => (T₁ x + S₁ x) - S₁ x) = T₁ := funext fun x => add_sub_cancel_right _ _
  have e2 : (fun x => (T₂ x + S₂ x) - S₂ x) = T₂ := funext fun x => add_sub_cancel_right _ _
  rw [e1, e2] at h
  rw [h, a.responseValue_sub_minimizer_eq hU.isOpen hU.isBounded hU.nonempty hMR hS]
  have := hM.2.2 _ _ (a.isResponseField_add hT hSR).1 (a.isResponseField_add hT hSR).2.1
  linarith


/-- **Lemma 10.7, second statement**, on a bounded open convex domain `D`. -/
theorem lemma_10_7_maximizer (p q qs ps : Vec d) {M₁ M₂ S₁ S₂ : Vec d → Vec d}
    (hM : a.IsMuStarMaximizer (D : Set (Vec d)) qs ps M₁ M₂)
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂) :
    a.IsResponseMaximizer D p q qs ps (fun x => M₁ x - S₁ x) (fun x => M₂ x - S₂ x) :=
  a.lemma_10_7_maximizer_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q qs ps hM hS
end GeneralCoefficientField

end QSH
