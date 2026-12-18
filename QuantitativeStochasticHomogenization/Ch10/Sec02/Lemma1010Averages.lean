import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1012

/-!
# Lemma 10.10: the averages of the maximizer and of its flux, (10.42)-(10.43)

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2. Let `S = S(·, D, X, X*)` be the maximizer of (10.20)
on a bounded open convex domain `D`, with `X = (p, q)` and `X* = (q*, p*)`. Differentiating the quadratic
representation (10.41) of `J` in `X*` and in `X` (the maximizer gives a lower bound for `J` at the
perturbed data, with equality at the base point) yields, for general `(X, X*)`,

* `⨍_D S = A*(D)⁻¹ X* - X`, that is
  `⨍_D S₁ = (A*(D)⁻¹ X*)₁ - p` and `⨍_D S₂ = (A*(D)⁻¹ X*)₂ - q`;
* `-⨍_D Y·A S = Y·A(D) X - Y·X*` for every constant `Y = (p', q')`.

The relations (10.42) and (10.43) as printed (`A(D) X = -⨍_D A S` and `A*(D)⁻¹ X* = ⨍_D S`) hold at
`X* = 0` and `X = 0` respectively (erratum 10.42-10.43); (10.43) at `X = 0` is proved as (2.14)
(`average_dot_eq_of_isResponseMaximizer_zero`), from (2.18)-(2.19), (10.41) and (10.45); (10.42) at
`X* = 0` is proved as (2.13) (`lemma_10_10_fluxAverage`), from (1.49)
(`average_pairing_eq_of_isMuMinimizer`) and Lemma 2.1 (`isResponseMaximizer_zero_sub_of_isMuMinimizer`).

Every statement is proved on a set `U` with the Hodge property (the versions `…_of_isL2HodgeSet`,
with `A(U)`, `A*(U)⁻¹` the matrices `coarseMatrixOn`, `coarseStarInvOn`); the statements for a
domain `D` are their special cases.
-/

open MeasureTheory
open scoped Matrix

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary algebra -/

private theorem dot_eq_dotProduct_avg (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

private theorem avg_dot_add_smul_left (x y z : Vec d) (t : ℝ) :
    dot (x + t • y) z = dot x z + t * dot y z := by
  simp only [dot_eq_dotProduct_avg, add_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem avg_dot_add_smul_right (x y z : Vec d) (t : ℝ) :
    dot x (y + t • z) = dot x y + t * dot x z := by
  simp only [dot_eq_dotProduct_avg, dotProduct_add, dotProduct_smul, smul_eq_mul]

private theorem avg_dot_single_left (i : Fin d) (v : Vec d) : dot (Pi.single i (1 : ℝ)) v = v i := by
  simp [dot, Pi.single_apply]

private theorem avg_dot_single_right (i : Fin d) (v : Vec d) :
    dot v (Pi.single i (1 : ℝ)) = v i := by
  simp [dot, Pi.single_apply]

private theorem avg_dot_zero_left (v : Vec d) : dot (0 : Vec d) v = 0 := by simp [dot]

private theorem avg_dot_zero_right (v : Vec d) : dot v (0 : Vec d) = 0 := by simp [dot]

private theorem average_lin2_avg {μ : Measure (Vec d)} {f g : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (α β : ℝ) :
    ⨍ x, (α * f x + β * g x) ∂μ = α * ⨍ x, f x ∂μ + β * ⨍ x, g x ∂μ := by
  simp only [average_eq, smul_eq_mul]
  rw [integral_add (hf.const_mul α) (hg.const_mul β), integral_const_mul, integral_const_mul]
  ring

/-- A function `c t + b t²` that is nonnegative for every `t` has `c = 0`. -/
private theorem eq_zero_of_forall_linear_add_sq_nonneg {c b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ c * t + b * t ^ 2) : c = 0 := by
  by_contra hc
  have hc' : c ≠ 0 := hc
  have hc2 : 0 < c ^ 2 := by positivity
  have hs : 0 < (|b| + 1)⁻¹ := by positivity
  have h1 := h (-c * (|b| + 1)⁻¹)
  have h2 : b * (|b| + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [le_abs_self b]
  nlinarith [mul_pos (mul_pos hc2 hs) (sub_pos.2 h2)]

/-- The bilinear form `X'·A X` is linear in `X'`. -/
private theorem representativePairing_add_smul_left (m : Mat d) (t : ℝ) (p₁ q₁ p₂ q₂ u v : Vec d) :
    representativePairing m (p₁ + t • p₂) (q₁ + t • q₂) u v =
      representativePairing m p₁ q₁ u v + t * representativePairing m p₂ q₂ u v := by
  have hu : (q₁ + t • q₂) - (antisymmetricPart m) *ᵥ (p₁ + t • p₂) =
      (q₁ - (antisymmetricPart m) *ᵥ p₁) + t • (q₂ - (antisymmetricPart m) *ᵥ p₂) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
    abel
  unfold representativePairing
  rw [hu]
  simp only [dot_eq_dotProduct_avg, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private theorem blockVecDot_blockMatVecMul_comm_of_isSymmetric
    {A : _root_.Homogenization.BlockMat d} (hA : _root_.Homogenization.IsSymmetricBlockMat A)
    (X Y : _root_.Homogenization.BlockVec d) :
    _root_.Homogenization.blockVecDot X (_root_.Homogenization.blockMatVecMul A Y) =
      _root_.Homogenization.blockVecDot Y (_root_.Homogenization.blockMatVecMul A X) := by
  have e : ∀ α β, _root_.Homogenization.toFullBlockMat A α β =
      _root_.Homogenization.blockMatEntry A α β := fun α β => by
    cases α <;> cases β <;> rfl
  have hsym : (_root_.Homogenization.toFullBlockMat A).transpose =
      _root_.Homogenization.toFullBlockMat A := by
    ext α β
    simp only [Matrix.transpose_apply, e]
    exact (hA α β).symm
  rw [← _root_.Homogenization.dotProduct_toFullBlockVec,
    ← _root_.Homogenization.dotProduct_toFullBlockVec,
    _root_.Homogenization.toFullBlockVec_blockMatVecMul,
    _root_.Homogenization.toFullBlockVec_blockMatVecMul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

/-- The quadratic form of a symmetric block matrix along a line `W + t E`. -/
private theorem blockQuadratic_add_smul {A : _root_.Homogenization.BlockMat d}
    (hA : _root_.Homogenization.IsSymmetricBlockMat A)
    (W E : _root_.Homogenization.BlockVec d) (t : ℝ) :
    _root_.Homogenization.blockVecDot (W + t • E)
        (_root_.Homogenization.blockMatVecMul A (W + t • E)) =
      _root_.Homogenization.blockVecDot W (_root_.Homogenization.blockMatVecMul A W) +
        2 * t * _root_.Homogenization.blockVecDot E (_root_.Homogenization.blockMatVecMul A W) +
        t ^ 2 * _root_.Homogenization.blockVecDot E (_root_.Homogenization.blockMatVecMul A E) := by
  have hc := blockVecDot_blockMatVecMul_comm_of_isSymmetric hA W E
  simp only [_root_.Homogenization.blockMatVecMul_add, _root_.Homogenization.blockMatVecMul_smul,
    _root_.Homogenization.blockVecDot_add_left, _root_.Homogenization.blockVecDot_add_right,
    _root_.Homogenization.blockVecDot_smul_left, _root_.Homogenization.blockVecDot_smul_right, hc]
  ring

/-! ## The averages -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

private theorem integrable_dot_left {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (e : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict U)) :
    Integrable (fun x => dot e (T x)) (volume.restrict U) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (e i)

private theorem integrable_response_integrand_avg {U : Set (Vec d)}
    [IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U)] (p q qs ps : Vec d)
    {S₁ S₂ : Vec d → Vec d}
    (hS₁ : MemLp S₁ 2 (volume.restrict U))
    (hS₂ : MemLp S₂ 2 (volume.restrict U)) :
    Integrable (fun x => -(1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))
      (volume.restrict U) :=
  (((a.integrable_representativePairing hS₁ hS₂ hS₁ hS₂).const_mul _).sub
    (a.integrable_representativePairing (memLp_const p) (memLp_const q) hS₁ hS₂)).add
    ((integrable_dot_left qs hS₁).add (integrable_dot_left ps hS₂))

/-- On a set `U` with the Hodge property:
**Lemma 10.10, (10.43) in general form**: for the maximizer `S = S(·, U, X, X*)` and constants
`E = (e₁, e₂)`, `⨍_U E·S = E·A*(U)⁻¹X* - E·X`. -/
theorem average_dot_eq_of_isResponseMaximizer_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (e₁ e₂ : Vec d) :
    ⨍ x in U, (dot e₁ (S₁ x) + dot e₂ (S₂ x)) =
      _root_.Homogenization.blockVecDot (e₁, e₂)
          (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) -
        (dot p e₁ + dot q e₂) := by
  have := hU.isFiniteMeasure
  have hS₁ : MemLp S₁ 2 (volume.restrict U) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict U) := hS.1.2.1.1
  have hI := a.integrable_response_integrand_avg p q qs ps hS₁ hS₂
  have hg : Integrable (fun x => dot e₁ (S₁ x) + dot e₂ (S₂ x))
      (volume.restrict U) :=
    (integrable_dot_left e₁ hS₁).add (integrable_dot_left e₂ hS₂)
  have hrv : ∀ t : ℝ, a.responseValue U p q (qs + t • e₁) (ps + t • e₂) S₁ S₂ =
      a.responseValue U p q qs ps S₁ S₂ +
        t * ⨍ x in U, (dot e₁ (S₁ x) + dot e₂ (S₂ x)) := by
    intro t
    have h := average_lin2_avg hI hg 1 t
    simp only [one_mul] at h
    unfold responseValue
    rw [← h]
    congr 1
    funext x
    simp only [avg_dot_add_smul_left]
    ring
  have hle : ∀ t : ℝ, a.responseValue U p q (qs + t • e₁) (ps + t • e₂) S₁ S₂ ≤
      a.doubleJ U p q (qs + t • e₁) (ps + t • e₂) := fun t => by
    obtain ⟨T₁, T₂, hT⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU p q
      (qs + t • e₁) (ps + t • e₂)
    rw [a.doubleJ_eq_responseValue_on hT]
    exact hT.2 S₁ S₂ hS.1
  have hJ0 := a.doubleJ_eq_responseValue_on hS
  have hB := a.isSymmetricBlockMat_coarseStarInvOn U
  have hquad : ∀ t : ℝ, a.doubleJ U p q (qs + t • e₁) (ps + t • e₂) =
      a.doubleJ U p q qs ps +
        t * (_root_.Homogenization.blockVecDot (e₁, e₂)
              (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) -
            (dot p e₁ + dot q e₂)) +
        t ^ 2 * ((1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (e₁, e₂)
              (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (e₁, e₂))) := by
    intro t
    rw [a.lemma_10_10_quadratic_of_isL2HodgeSet hU p q (qs + t • e₁) (ps + t • e₂),
      a.lemma_10_10_quadratic_of_isL2HodgeSet hU p q qs ps]
    have hW : ((qs + t • e₁, ps + t • e₂) : Vec d × Vec d) = (qs, ps) + t • (e₁, e₂) := rfl
    rw [hW, blockQuadratic_add_smul hB, avg_dot_add_smul_right, avg_dot_add_smul_right]
    ring
  have hc := eq_zero_of_forall_linear_add_sq_nonneg
    (c := _root_.Homogenization.blockVecDot (e₁, e₂)
            (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) -
          (dot p e₁ + dot q e₂) - ⨍ x in U, (dot e₁ (S₁ x) + dot e₂ (S₂ x)))
    (b := (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (e₁, e₂)
            (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (e₁, e₂))) fun t => by
    have h := hle t
    rw [hrv t, hquad t, hJ0] at h
    linarith
  linarith

/-- **Lemma 10.10, (10.43) in general form**: for the maximizer `S = S(·, D, X, X*)` and constants
`E = (e₁, e₂)`, `⨍_D E·S = E·A*(D)⁻¹X* - E·X`. -/
theorem average_dot_eq_of_isResponseMaximizer {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (e₁ e₂ : Vec d) :
    ⨍ x in (D : Set (Vec d)), (dot e₁ (S₁ x) + dot e₂ (S₂ x)) =
      _root_.Homogenization.blockVecDot (e₁, e₂)
          (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) -
        (dot p e₁ + dot q e₂) :=
  a.average_dot_eq_of_isResponseMaximizer_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS e₁ e₂

/-- On a set `U` with the Hodge property:
**Lemma 10.10, (10.43) in general form, first component**: `⨍_U S₁ = (A*(U)⁻¹X*)₁ - p`. -/
theorem lemma_10_10_average_fst_general_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (i : Fin d) :
    ⨍ x in U, S₁ x i =
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).1 i - p i := by
  have h := a.average_dot_eq_of_isResponseMaximizer_of_isL2HodgeSet hU hS (Pi.single i 1) 0
  have hf : (fun x => dot (Pi.single i (1 : ℝ)) (S₁ x) + dot (0 : Vec d) (S₂ x)) =
      fun x => S₁ x i := by
    funext x
    rw [avg_dot_single_left, avg_dot_zero_left, add_zero]
  have hb : _root_.Homogenization.blockVecDot (Pi.single i (1 : ℝ), (0 : Vec d))
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) =
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).1 i := by
    simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot, Pi.single_apply]
  rw [hf] at h
  rw [h, hb, avg_dot_single_right, avg_dot_zero_right]
  ring

/-- **Lemma 10.10, (10.43) in general form, first component**: `⨍_D S₁ = (A*(D)⁻¹X*)₁ - p`. -/
theorem lemma_10_10_average_fst_general {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (i : Fin d) :
    ⨍ x in (D : Set (Vec d)), S₁ x i =
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)).1 i - p i :=
  a.lemma_10_10_average_fst_general_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS i

/-- On a set `U` with the Hodge property:
**Lemma 10.10, (10.43) in general form, second component**: `⨍_U S₂ = (A*(U)⁻¹X*)₂ - q`. -/
theorem lemma_10_10_average_snd_general_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (i : Fin d) :
    ⨍ x in U, S₂ x i =
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).2 i - q i := by
  have h := a.average_dot_eq_of_isResponseMaximizer_of_isL2HodgeSet hU hS 0 (Pi.single i 1)
  have hf : (fun x => dot (0 : Vec d) (S₁ x) + dot (Pi.single i (1 : ℝ)) (S₂ x)) =
      fun x => S₂ x i := by
    funext x
    rw [avg_dot_single_left, avg_dot_zero_left, zero_add]
  have hb : _root_.Homogenization.blockVecDot ((0 : Vec d), Pi.single i (1 : ℝ))
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) =
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).2 i := by
    simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot, Pi.single_apply]
  rw [hf] at h
  rw [h, hb, avg_dot_single_right, avg_dot_zero_right]
  ring

/-- **Lemma 10.10, (10.43) in general form, second component**: `⨍_D S₂ = (A*(D)⁻¹X*)₂ - q`. -/
theorem lemma_10_10_average_snd_general {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (i : Fin d) :
    ⨍ x in (D : Set (Vec d)), S₂ x i =
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)).2 i - q i :=
  a.lemma_10_10_average_snd_general_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS i

/-- On a set `U` with the Hodge property:
**Lemma 10.10, (10.43) as (2.14)** (p. 44, Lemma 2.2 Step 2 carried over): for
`S = S(·, U, 0, X*)` and constants `E = (e₁, e₂)`, `⨍_U E·S = E·A*(U)⁻¹X*`. With
`S' = S(·, U, 0, E)`, (2.19) and (2.18) (`doubleJ_add_smul`) and (10.41) give
`⨍_U S·AS' = E·A*(U)⁻¹X*`, and (10.45) for `S'` tested with `T = S` gives
`⨍_U S·AS' = ⨍_U E·S`. -/
theorem average_dot_eq_of_isResponseMaximizer_zero_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U 0 0 qs ps S₁ S₂) (e₁ e₂ : Vec d) :
    ⨍ x in U, (dot e₁ (S₁ x) + dot e₂ (S₂ x)) =
      _root_.Homogenization.blockVecDot (e₁, e₂)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) := by
  have := hU.isFiniteMeasure
  obtain ⟨S₁', S₂', hS'⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU 0 0 e₁ e₂
  have hv := a.lemma_10_10_firstVariation_on hS' hS.1
  have hz : ∀ x, representativePairing (a x) 0 0 (S₁ x) (S₂ x) = 0 := fun x => by
    unfold representativePairing
    simp [dot]
  simp only [hz, neg_zero, zero_add] at hv
  have hJ := a.doubleJ_add_smul_on hS hS' 1
  simp only [smul_zero, add_zero, one_smul, one_mul, one_pow] at hJ
  have hq : ∀ qs' ps' : Vec d, a.doubleJ U 0 0 qs' ps' =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs', ps')
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs', ps')) := fun qs' ps' => by
    rw [a.lemma_10_10_quadratic_of_isL2HodgeSet hU 0 0 qs' ps']
    simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.blockMatVecMul,
      _root_.Homogenization.vecDot, dot]
  rw [hq, hq, hq] at hJ
  have hW : ((qs + e₁, ps + e₂) : Vec d × Vec d) = (qs, ps) + (1 : ℝ) • (e₁, e₂) := by simp
  rw [hW, blockQuadratic_add_smul (a.isSymmetricBlockMat_coarseStarInvOn U)] at hJ
  linarith

/-- **Lemma 10.10, (10.43) as (2.14)** (p. 44, Lemma 2.2 Step 2 carried over): for
`S = S(·, D, 0, X*)` and constants `E = (e₁, e₂)`, `⨍_D E·S = E·A*(D)⁻¹X*`. With
`S' = S(·, D, 0, E)`, (2.19) and (2.18) (`doubleJ_add_smul`) and (10.41) give
`⨍_D S·AS' = E·A*(D)⁻¹X*`, and (10.45) for `S'` tested with `T = S` gives
`⨍_D S·AS' = ⨍_D E·S`. -/
theorem average_dot_eq_of_isResponseMaximizer_zero {qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D 0 0 qs ps S₁ S₂) (e₁ e₂ : Vec d) :
    ⨍ x in (D : Set (Vec d)), (dot e₁ (S₁ x) + dot e₂ (S₂ x)) =
      _root_.Homogenization.blockVecDot (e₁, e₂)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) :=
  a.average_dot_eq_of_isResponseMaximizer_zero_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS e₁ e₂

/-- Departure from the printed proof (erratum 10.42-10.43): printed "for every `X, X*`" (p. 406); by the
general form `⨍_U S = A*(U)⁻¹X* - X` (`lemma_10_10_average_fst_general`) the printed identity
fails at `X* = 0`, `X ≠ 0`, so (10.43) is stated at `X = 0`, as (2.14).

On a set `U` with the Hodge property:
**Lemma 10.10, (10.43)**: for the maximizer `S = S(·, U, 0, X*)`, `⨍_U S = A*(U)⁻¹ X*`, by
(2.14) carried over (`average_dot_eq_of_isResponseMaximizer_zero`). -/
theorem lemma_10_10_average_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U 0 0 qs ps S₁ S₂) :
    (∀ i, ⨍ x in U, S₁ x i =
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).1 i) ∧
      ∀ i, ⨍ x in U, S₂ x i =
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)).2 i := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := a.average_dot_eq_of_isResponseMaximizer_zero_of_isL2HodgeSet hU hS (Pi.single i 1) 0
    have hf : (fun x => dot (Pi.single i (1 : ℝ)) (S₁ x) + dot (0 : Vec d) (S₂ x)) =
        fun x => S₁ x i := by
      funext x
      rw [avg_dot_single_left, avg_dot_zero_left, add_zero]
    rw [hf] at h
    rw [h]
    simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot, Pi.single_apply]
  · have h := a.average_dot_eq_of_isResponseMaximizer_zero_of_isL2HodgeSet hU hS 0 (Pi.single i 1)
    have hf : (fun x => dot (0 : Vec d) (S₁ x) + dot (Pi.single i (1 : ℝ)) (S₂ x)) =
        fun x => S₂ x i := by
      funext x
      rw [avg_dot_single_left, avg_dot_zero_left, zero_add]
    rw [hf] at h
    rw [h]
    simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot, Pi.single_apply]

/-- Departure from the printed proof (erratum 10.42-10.43): printed "for every `X, X*`" (p. 406); by the
general form `⨍_D S = A*(D)⁻¹X* - X` (`lemma_10_10_average_fst_general`) the printed identity
fails at `X* = 0`, `X ≠ 0`, so (10.43) is stated at `X = 0`, as (2.14).

**Lemma 10.10, (10.43)**: for the maximizer `S = S(·, D, 0, X*)`, `⨍_D S = A*(D)⁻¹ X*`, by
(2.14) carried over (`average_dot_eq_of_isResponseMaximizer_zero`). -/
theorem lemma_10_10_average {qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D 0 0 qs ps S₁ S₂) :
    (∀ i, ⨍ x in (D : Set (Vec d)), S₁ x i =
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)).1 i) ∧
      ∀ i, ⨍ x in (D : Set (Vec d)), S₂ x i =
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)).2 i :=
  a.lemma_10_10_average_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS

/-- On a set `U` with the Hodge property:
**Lemma 10.10, (10.42) in general form**: for the maximizer `S = S(·, U, X, X*)` and every constant
`Y = (p', q')`, `-⨍_U Y·A S = Y·A(U) X - Y·X*`. -/
theorem lemma_10_10_fluxAverage_general_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (p' q' : Vec d) :
    -⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
          (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) -
        (dot p' qs + dot q' ps) := by
  have := hU.isFiniteMeasure
  have hS₁ : MemLp S₁ 2 (volume.restrict U) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict U) := hS.1.2.1.1
  have hI := a.integrable_response_integrand_avg p q qs ps hS₁ hS₂
  have hh : Integrable (fun x => representativePairing (a x) p' q' (S₁ x) (S₂ x))
      (volume.restrict U) :=
    a.integrable_representativePairing (memLp_const p') (memLp_const q') hS₁ hS₂
  have hrv : ∀ t : ℝ, a.responseValue U (p + t • p') (q + t • q') qs ps S₁ S₂ =
      a.responseValue U p q qs ps S₁ S₂ +
        (-t) * ⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x) := by
    intro t
    have h := average_lin2_avg hI hh 1 (-t)
    simp only [one_mul] at h
    unfold responseValue
    rw [← h]
    congr 1
    funext x
    rw [representativePairing_add_smul_left]
    ring
  have hle : ∀ t : ℝ, a.responseValue U (p + t • p') (q + t • q') qs ps S₁ S₂ ≤
      a.doubleJ U (p + t • p') (q + t • q') qs ps := fun t => by
    obtain ⟨T₁, T₂, hT⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU
      (p + t • p') (q + t • q') qs ps
    rw [a.doubleJ_eq_responseValue_on hT]
    exact hT.2 S₁ S₂ hS.1
  have hJ0 := a.doubleJ_eq_responseValue_on hS
  have hA := a.isSymmetricBlockMat_coarseMatrixOn U
  have hquad : ∀ t : ℝ, a.doubleJ U (p + t • p') (q + t • q') qs ps =
      a.doubleJ U p q qs ps +
        t * (_root_.Homogenization.blockVecDot (p', q')
              (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) -
            (dot p' qs + dot q' ps)) +
        t ^ 2 * ((1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p', q')
              (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p', q'))) := by
    intro t
    rw [a.lemma_10_10_quadratic_of_isL2HodgeSet hU (p + t • p') (q + t • q') qs ps,
      a.lemma_10_10_quadratic_of_isL2HodgeSet hU p q qs ps]
    have hW : ((p + t • p', q + t • q') : Vec d × Vec d) = (p, q) + t • (p', q') := rfl
    rw [hW, blockQuadratic_add_smul hA, avg_dot_add_smul_left, avg_dot_add_smul_left]
    ring
  have hc := eq_zero_of_forall_linear_add_sq_nonneg
    (c := _root_.Homogenization.blockVecDot (p', q')
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) -
          (dot p' qs + dot q' ps) +
        ⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x))
    (b := (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p', q')
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p', q'))) fun t => by
    have h := hle t
    rw [hrv t, hquad t, hJ0] at h
    linarith
  linarith

/-- **Lemma 10.10, (10.42) in general form**: for the maximizer `S = S(·, D, X, X*)` and every constant
`Y = (p', q')`, `-⨍_D Y·A S = Y·A(D) X - Y·X*`. -/
theorem lemma_10_10_fluxAverage_general {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (p' q' : Vec d) :
    -⨍ x in (D : Set (Vec d)), representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
          (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) -
        (dot p' qs + dot q' ps) :=
  a.lemma_10_10_fluxAverage_general_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS p' q'

/-! ## (10.42) at `X* = 0` as (2.13), from (1.49) and Lemma 2.1 (p. 44) -/

private theorem representativePairing_zero_sub_right (m : Mat d) (p' q' p q : Vec d) :
    representativePairing m p' q' (0 - p) (0 - q) = -representativePairing m p' q' p q := by
  have h0 := representativePairing_add_smul_right m 1 p' q' 0 0 0 0
  have h1 := representativePairing_add_smul_right m (-1) p' q' 0 0 p q
  simp only [smul_zero, add_zero, one_mul] at h0
  have e1 : (0 : Vec d) + (-1 : ℝ) • p = 0 - p := by rw [neg_one_smul, zero_add, zero_sub]
  have e2 : (0 : Vec d) + (-1 : ℝ) • q = 0 - q := by rw [neg_one_smul, zero_add, zero_sub]
  rw [e1, e2] at h1
  rw [h1]
  linarith

/-- On a set `U` with the Hodge property:
`S = 0` is a maximizer of `μ*(U, 0)` in (10.16): its value `0` dominates `⨍_U -½ S·AS`. -/
theorem isMuStarMaximizer_zero_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    :
    a.IsMuStarMaximizer U 0 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨isL2PotOn_const_of_isBounded hU.measurableSet hU.isBounded 0,
    isL2SolOn_const_of_isBounded hU.isOpen hU.isBounded hU.nonempty 0, fun V g _ _ => ?_⟩
  have h0 : ∀ x, linearRepresentative (a x) (0 : Vec d) 0 = 0 := fun x => by
    rw [linearRepresentative_eq_half_representativePairing]
    have h := representativePairing_add_smul_right (a x) 1 0 0 0 0 0 0
    simp only [smul_zero, add_zero, one_mul] at h
    linarith
  simp only [avg_dot_zero_left, h0, zero_add, sub_zero, zero_sub]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_zero, mul_zero]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonpos fun x => ?_)
  change _ ≤ (0 : ℝ)
  rw [linearRepresentative_eq_half_representativePairing]
  have := a.representativePairing_self_nonneg x (V x) (g x)
  linarith

/-- `S = 0` is a maximizer of `μ*(D, 0)` in (10.16): its value `0` dominates `⨍_D -½ S·AS`. -/
theorem isMuStarMaximizer_zero :
    a.IsMuStarMaximizer (D : Set (Vec d)) 0 0 (fun _ => 0) (fun _ => 0) :=
  a.isMuStarMaximizer_zero_of_isL2HodgeSet (isL2HodgeSet_of_domain D)

/-- On a set `U` with the Hodge property:
**Lemma 2.1 carried over** (Lemma 10.7, second statement, with the maximizer `0` of
`μ*(U, 0)`): `S(·, U, X, 0) = -S₀` for the minimizer `S₀` of `μ(U, X)` in (10.15). -/
theorem isResponseMaximizer_zero_sub_of_isMuMinimizer_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer U p q S₁ S₂) :
    a.IsResponseMaximizer U p q 0 0 (fun x => 0 - S₁ x) (fun x => 0 - S₂ x) :=
  a.lemma_10_7_maximizer_of_isL2HodgeSet hU p q 0 0 (a.isMuStarMaximizer_zero_of_isL2HodgeSet hU) hS

/-- **Lemma 2.1 carried over** (Lemma 10.7, second statement, with the maximizer `0` of
`μ*(D, 0)`): `S(·, D, X, 0) = -S₀` for the minimizer `S₀` of `μ(D, X)` in (10.15). -/
theorem isResponseMaximizer_zero_sub_of_isMuMinimizer {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂) :
    a.IsResponseMaximizer D p q 0 0 (fun x => 0 - S₁ x) (fun x => 0 - S₂ x) :=
  a.isResponseMaximizer_zero_sub_of_isMuMinimizer_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS

/-- On a set `U` with the Hodge property:
**(1.49) carried over**: for the minimizer `S₀` of `μ(U, X)` and every constant `Y = (p', q')`,
`⨍_U Y·AS₀ = Y·A(U)X`. As in Step 1 of the proof of Proposition 1.10 (pp. 24–25): by
polarization, `Y·A(U)X = ⨍_U S₀(Y)·AS₀(X)` (`blockVecDot_coarseMatrix_eq_average`, with
`S(·, U, X, 0) = -S₀(X)`), and the first variation of `S₀(X)` tested with
`S₀(Y) - Y ∈ L²_pot,0(U) × L²_sol,0(U)` gives `⨍_U (S₀(Y) - Y)·AS₀(X) = 0`. -/
theorem average_pairing_eq_of_isMuMinimizer_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer U p q S₁ S₂) (p' q' : Vec d) :
    ⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) := by
  have := hU.isFiniteMeasure
  obtain ⟨R₁, R₂, hR⟩ := a.exists_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty
    p' q'
  have hpol := a.blockVecDot_coarseMatrix_eq_average_of_isL2HodgeSet hU
    (a.isResponseMaximizer_zero_sub_of_isMuMinimizer_of_isL2HodgeSet hU hS)
    (a.isResponseMaximizer_zero_sub_of_isMuMinimizer_of_isL2HodgeSet hU hR)
  have hvar := a.integral_pairing_eq_zero_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded
    hU.nonempty hS hR.1 hR.2.1
  have hS₁ : MemLp S₁ 2 (volume.restrict U) :=
    (a.isResponseField_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty hS).1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict U) :=
    (a.isResponseField_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty hS).2.1.1
  have hR₁ : MemLp R₁ 2 (volume.restrict U) :=
    (a.isResponseField_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty hR).1.1
  have hR₂ : MemLp R₂ 2 (volume.restrict U) :=
    (a.isResponseField_of_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty hR).2.1.1
  have iRS := a.integrable_representativePairing hR₁ hR₂ hS₁ hS₂
  have iYS := a.integrable_representativePairing (memLp_const p') (memLp_const q') hS₁ hS₂
  -- `R·AS = (R - Y)·AS + Y·AS` pointwise
  have hpt : ∀ x, representativePairing (a x) (R₁ x) (R₂ x) (S₁ x) (S₂ x) =
      representativePairing (a x) (R₁ x - p') (R₂ x - q') (S₁ x) (S₂ x) +
        representativePairing (a x) p' q' (S₁ x) (S₂ x) := fun x => by
    have h := representativePairing_add_smul_right (a x) 1 (S₁ x) (S₂ x) (R₁ x - p') (R₂ x - q')
      p' q'
    rw [one_smul, one_smul, sub_add_cancel, sub_add_cancel, one_mul] at h
    rw [representativePairing_comm (a x) (R₁ x), h, representativePairing_comm (a x) (S₁ x),
      representativePairing_comm (a x) (S₁ x)]
  have hneg : (⨍ x in U, representativePairing (a x) (0 - R₁ x) (0 - R₂ x)
      (0 - S₁ x) (0 - S₂ x)) =
      ⨍ x in U, representativePairing (a x) (R₁ x) (R₂ x) (S₁ x) (S₂ x) := by
    congr 1
    funext x
    rw [representativePairing_zero_sub_right, representativePairing_comm (a x) (0 - R₁ x),
      representativePairing_zero_sub_right, representativePairing_comm (a x) (S₁ x), neg_neg]
  rw [hpol, hneg, setAverage_eq, setAverage_eq, integral_congr_ae
    (Filter.Eventually.of_forall hpt), integral_add
    ((iRS.sub iYS).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      rw [hpt x]
      ring)) iYS, hvar, zero_add]

/-- **(1.49) carried over**: for the minimizer `S₀` of `μ(D, X)` and every constant `Y = (p', q')`,
`⨍_D Y·AS₀ = Y·A(D)X`. As in Step 1 of the proof of Proposition 1.10 (pp. 24–25): by
polarization, `Y·A(D)X = ⨍_D S₀(Y)·AS₀(X)` (`blockVecDot_coarseMatrix_eq_average`, with
`S(·, D, X, 0) = -S₀(X)`), and the first variation of `S₀(X)` tested with
`S₀(Y) - Y ∈ L²_pot,0(D) × L²_sol,0(D)` gives `⨍_D (S₀(Y) - Y)·AS₀(X) = 0`. -/
theorem average_pairing_eq_of_isMuMinimizer {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsMuMinimizer (D : Set (Vec d)) p q S₁ S₂) (p' q' : Vec d) :
    ⨍ x in (D : Set (Vec d)), representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) :=
  a.average_pairing_eq_of_isMuMinimizer_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS p' q'

/-- Departure from the printed proof (erratum 10.42-10.43): printed "for every `X, X*`" (p. 406); by the
general form `-⨍_U Y·AS = Y·A(U)X - Y·X*` (`lemma_10_10_fluxAverage_general`) the printed identity
fails at `X = 0`, `X* ≠ 0`, so (10.42) is stated at `X* = 0`, as (2.13).

On a set `U` with the Hodge property:
**Lemma 10.10, (10.42)**: for the maximizer `S = S(·, U, X, 0)`, `A(U) X = -⨍_U A S`, tested
against every constant `Y = (p', q')`. As (2.13) is proved (p. 44), from (1.49) and
Lemma 2.1: `S = -S₀` for the minimizer `S₀` of `μ(U, X)` (Lemma 10.7, second statement,
`isResponseMaximizer_zero_sub_of_isMuMinimizer`, and uniqueness), and `⨍_U Y·AS₀ = Y·A(U)X`
(`average_pairing_eq_of_isMuMinimizer`). -/
theorem lemma_10_10_fluxAverage_of_isL2HodgeSet
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q 0 0 S₁ S₂) (p' q' : Vec d) :
    -⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) := by
  obtain ⟨R₁, R₂, hR⟩ := a.exists_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty p q
  obtain ⟨u1, u2⟩ := a.isResponseMaximizer_unique_of_isL2HodgeSet hU hS
    (a.isResponseMaximizer_zero_sub_of_isMuMinimizer_of_isL2HodgeSet hU hR)
  have e : (⨍ x in U, representativePairing (a x) p' q' (S₁ x) (S₂ x)) =
      ⨍ x in U, -representativePairing (a x) p' q' (R₁ x) (R₂ x) := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [u1, u2] with x h1 h2
    rw [h1, h2]
    exact representativePairing_zero_sub_right _ _ _ _ _
  rw [e, ← a.average_pairing_eq_of_isMuMinimizer_of_isL2HodgeSet hU hR p' q', setAverage_eq,
    setAverage_eq, integral_neg, smul_neg, neg_neg]



/-- Departure from the printed proof (erratum 10.42-10.43): printed "for every `X, X*`" (p. 406); by the
general form `-⨍_D Y·AS = Y·A(D)X - Y·X*` (`lemma_10_10_fluxAverage_general`) the printed identity
fails at `X = 0`, `X* ≠ 0`, so (10.42) is stated at `X* = 0`, as (2.13).

**Lemma 10.10, (10.42)**: for the maximizer `S = S(·, D, X, 0)`, `A(D) X = -⨍_D A S`, tested
against every constant `Y = (p', q')`. As (2.13) is proved (p. 44), from (1.49) and
Lemma 2.1: `S = -S₀` for the minimizer `S₀` of `μ(D, X)` (Lemma 10.7, second statement,
`isResponseMaximizer_zero_sub_of_isMuMinimizer`, and uniqueness), and `⨍_D Y·AS₀ = Y·A(D)X`
(`average_pairing_eq_of_isMuMinimizer`). -/
theorem lemma_10_10_fluxAverage {p q : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q 0 0 S₁ S₂) (p' q' : Vec d) :
    -⨍ x in (D : Set (Vec d)), representativePairing (a x) p' q' (S₁ x) (S₂ x) =
      _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) :=
  a.lemma_10_10_fluxAverage_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS p' q'

end GeneralCoefficientField

end QSH
