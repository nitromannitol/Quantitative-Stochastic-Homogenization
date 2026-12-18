import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma107

/-!
# Lemma 10.10: basic properties of `J`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, on a bounded open set `U` on which `∇H¹(U)` is
closed in `L²(U)` (`IsL2HodgeSet U`, the premise (0.33) of the printed steps); the statements on a
bounded open convex domain `D` follow through `isL2HodgeSet_of_domain`.

* existence of the maximizer `S(·, U, X, X*)` as the difference of the maximizer of (10.16) and the
  minimizer of (10.15), the second statement of Lemma 10.7
  (`exists_isResponseMaximizer_of_isL2HodgeSet`);

and, by the proof of Lemma 2.2 carried over (pp. 43–44):

* the first variation (10.45) by the competitor `S + tT` (`lemma_10_10_firstVariation_on`), its
  converse (an element of `S(U)` satisfying (10.45) is the maximizer) and the quadratic response
  (10.46);
* uniqueness (a.e.) from (10.46) (`isResponseMaximizer_unique_of_isL2HodgeSet`);
* linearity (2.18) of `(X, X*) ↦ S` (`isResponseMaximizer_add_smul_on`), `J = ⨍ ½ S·AS` (2.19)
  (`doubleJ_eq_half_average_on`) and the quadratic expansion of `J` (`doubleJ_add_smul_on`);
* `A(U)` (`coarseMatrixOn`) and `A*(U)⁻¹` (`coarseStarInvOn`) defined from `μ` and `μ*` as in
  Lemma 2.2 Step 2 (pp. 43–44): `μ = J(·, 0)` and `μ* = J(0, ·)` are quadratic by (2.20) and
  (2.6) (Lemma 10.7), and the matrices are their polarizations (`polarBlockMat`); `A*(U)`
  (`coarseStarOn`) is the inverse of `A*(U)⁻¹`; on a domain `D` they are `coarseMatrix D`,
  `coarseStarInv D` and `coarseStar D` by definition;
* the representation (10.41) (`lemma_10_10_quadratic_of_isL2HodgeSet`), immediate from (2.6);
* the bounds (10.40), Lemma 2.2 Step 3 (p. 44): the upper bound by the affine competitor in
  `μ` (Lemma 1.1, `lemma_10_10_le_of_isL2HodgeSet`), `A* ≤ A` from `J ≥ 0`, and the lower bound by
  Young's inequality and (2.19); the positive definiteness and `A*(U)A*(U)⁻¹ = Id`
  (`lemma_10_10_posDef_of_isL2HodgeSet`) are read off these bounds, with the bound
  `μ*(U, X*) ≥ |X*|² / (2(3 + 2Λ²))` by constant fields in (10.16), the dual of the affine
  competitor of Lemma 1.1.

On a domain `D` the matrices are also identified with those of the coarse-graining library
(Armstrong and Kuusi, `BlockCoarseMatrixTheory`; `coarseMatrix_eq_coarseBlockMatrix` and the two
following statements); the proofs above do not use that identification.

The matrices are 2×2 block matrices of `d×d` matrices (`Homogenization.BlockMat d`), that is,
`2d×2d` matrices, and `X = (p, q)`, `X* = (q*, p*)` as in (10.21).
-/
open MeasureTheory
open scoped Matrix

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- **Lemma 10.10**: the maximizer `S(·, U, X, X*)` of (10.20) exists on an `IsL2HodgeSet`: by
the second statement of Lemma 10.7 (p. 400), the difference of the maximizer of (10.16)
and the minimizer of (10.15) is the maximizer. -/
theorem exists_isResponseMaximizer_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (p q qs ps : Vec d) : ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseMaximizer U p q qs ps S₁ S₂ := by
  obtain ⟨M₁, M₂, hM⟩ := a.exists_isMuStarMaximizer_of_isL2HodgeSet hU qs ps
  obtain ⟨Z₁, Z₂, hZ⟩ := a.exists_isMuMinimizer_of_isBounded hU.isOpen hU.isBounded hU.nonempty p q
  exact ⟨_, _, a.lemma_10_7_maximizer_of_isL2HodgeSet hU p q qs ps hM hZ⟩

/-- **Lemma 10.10**: the maximizer `S(·, D, X, X*)` of (10.20) exists. -/
theorem exists_isResponseMaximizer (p q qs ps : Vec d) :
    ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseMaximizer D p q qs ps S₁ S₂ :=
  a.exists_isResponseMaximizer_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q qs ps

end GeneralCoefficientField

/-! ## Two pointwise helpers -/

private theorem dot_eq_dp (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

private theorem euclideanSq_sub_le' (u v : Vec d) :
    euclideanSq (u - v) ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u i + v i)]

/-! ## The polarization of a quadratic function on `ℝ^{2d}` -/

section Polarization

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockBasis
  blockMatEntry ofFullBlockMat toFullBlockMat toFullBlockVec ofFullBlockVec IsSymmetricBlockMat
  FullBlockVec)

/-- The polarization of `f : ℝ^{2d} → ℝ`: the entries `2 f(e_α)` on the diagonal and
`f(e_α + e_β) - f(e_α) - f(e_β)` off it. -/
noncomputable def polarBlockMat (f : BlockVec d → ℝ) : BlockMat d :=
  ofFullBlockMat <| Matrix.of fun α β =>
    if α = β then 2 * f (blockBasis α)
    else f (blockBasis α + blockBasis β) - f (blockBasis α) - f (blockBasis β)

theorem blockMatEntry_polarBlockMat (f : BlockVec d → ℝ) (α β : BlockCoord d) :
    blockMatEntry (polarBlockMat f) α β =
      if α = β then 2 * f (blockBasis α)
      else f (blockBasis α + blockBasis β) - f (blockBasis α) - f (blockBasis β) := by
  rw [polarBlockMat, _root_.Homogenization.blockMatEntry_ofFullBlockMat, Matrix.of_apply]

/-- The polarization is a symmetric matrix. -/
theorem isSymmetricBlockMat_polarBlockMat (f : BlockVec d → ℝ) :
    IsSymmetricBlockMat (polarBlockMat f) := by
  intro α β
  rw [blockMatEntry_polarBlockMat, blockMatEntry_polarBlockMat]
  by_cases h : α = β
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm (blockBasis α)]
    ring

/-- If `f(X) = ½ X·MX` with `M` symmetric, the polarization of `f` is `M`. -/
theorem polarBlockMat_eq_of_half {f : BlockVec d → ℝ} {M : BlockMat d}
    (hM : IsSymmetricBlockMat M)
    (hf : ∀ X, f X = (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul M X)) :
    polarBlockMat f = M := by
  rw [← _root_.Homogenization.ofFullBlockMat_toFullBlockMat M, polarBlockMat]
  congr 1
  ext α β
  rw [Matrix.of_apply]
  have hE : toFullBlockMat M α β = blockMatEntry M α β := by
    cases α <;> cases β <;> rfl
  rw [hE]
  by_cases h : α = β
  · subst h
    rw [ite_eq_left rfl, hf, _root_.Homogenization.blockBasis_pairing]
    ring
  · rw [ite_eq_right h, hf, hf, hf, _root_.Homogenization.blockBasis_sum_pairing,
      _root_.Homogenization.blockBasis_pairing, _root_.Homogenization.blockBasis_pairing, hM β α]
    ring

/-- If `f(X + tY) = f(X) + t B(X, Y) + t² f(Y)` with `B` symmetric and linear in its first
argument, then the polarization `M` of `f` represents `B`: `X·MY = B(X, Y)`. -/
theorem blockVecDot_polarBlockMat_eq {f : BlockVec d → ℝ} (B : BlockVec d → BlockVec d → ℝ)
    (hlin : ∀ X Y Z : BlockVec d, ∀ t : ℝ, B (X + t • Y) Z = B X Z + t * B Y Z)
    (hsymm : ∀ X Y, B X Y = B Y X)
    (hexp : ∀ X Y : BlockVec d, ∀ t : ℝ, f (X + t • Y) = f X + t * B X Y + t ^ 2 * f Y)
    (X Y : BlockVec d) :
    blockVecDot X (blockMatVecMul (polarBlockMat f) Y) = B X Y := by
  have hB0 : ∀ Z, B 0 Z = 0 := fun Z => by
    have h := hlin 0 0 Z 1
    rw [smul_zero, add_zero] at h
    linarith
  have hf0 : f 0 = 0 := by
    have h := hexp 0 0 1
    rw [smul_zero, add_zero, hB0] at h
    linarith
  have hhalf : ∀ X, f X = (1 / 2 : ℝ) * B X X := fun X => by
    have h1 := hexp 0 X 2
    have h2 := hexp X X 1
    rw [zero_add, hf0, hB0] at h1
    rw [one_smul, ← two_smul ℝ X] at h2
    linarith
  let Bf : LinearMap.BilinForm ℝ (FullBlockVec d) :=
    LinearMap.mk₂ ℝ (fun x y => B (ofFullBlockVec x) (ofFullBlockVec y))
      (fun x x' y => by
        have h := hlin (ofFullBlockVec x) (ofFullBlockVec x') (ofFullBlockVec y) 1
        rw [one_smul, one_mul] at h
        rw [_root_.Homogenization.ofFullBlockVec_add]
        exact h)
      (fun c x y => by
        have h := hlin 0 (ofFullBlockVec x) (ofFullBlockVec y) c
        rw [zero_add, hB0, zero_add] at h
        rw [_root_.Homogenization.ofFullBlockVec_smul, smul_eq_mul]
        exact h)
      (fun x y y' => by
        have h := hlin (ofFullBlockVec y) (ofFullBlockVec y') (ofFullBlockVec x) 1
        rw [one_smul, one_mul] at h
        rw [_root_.Homogenization.ofFullBlockVec_add, hsymm, h, hsymm (ofFullBlockVec y),
          hsymm (ofFullBlockVec y')])
      (fun c x y => by
        have h := hlin 0 (ofFullBlockVec y) (ofFullBlockVec x) c
        rw [zero_add, hB0, zero_add] at h
        rw [_root_.Homogenization.ofFullBlockVec_smul, smul_eq_mul, hsymm, h, hsymm])
  have hbasis : ∀ α : BlockCoord d, ofFullBlockVec (Pi.single α 1) = blockBasis α := fun α => by
    cases α with
    | inl i =>
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
          simp [ofFullBlockVec, blockBasis, Pi.single_apply]
    | inr i =>
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
          simp [ofFullBlockVec, blockBasis, Pi.single_apply]
  have hP : polarBlockMat f = ofFullBlockMat (LinearMap.toMatrix₂' ℝ Bf) := by
    rw [polarBlockMat]
    congr 1
    ext α β
    rw [Matrix.of_apply, LinearMap.toMatrix₂'_apply]
    change _ = B (ofFullBlockVec (Pi.single α 1)) (ofFullBlockVec (Pi.single β 1))
    rw [hbasis, hbasis]
    by_cases h : α = β
    · subst h
      rw [ite_eq_left rfl, hhalf]
      ring
    · rw [ite_eq_right h]
      have h1 := hexp (blockBasis α) (blockBasis β) 1
      rw [one_smul] at h1
      rw [h1]
      ring
  rw [hP, _root_.Homogenization.blockVecDot_blockMatVecMul_eq_toLinearMap₂',
    _root_.Homogenization.toFullBlockMat_ofFullBlockMat, Matrix.toLinearMap₂'_toMatrix']
  change B (ofFullBlockVec (toFullBlockVec X)) (ofFullBlockVec (toFullBlockVec Y)) = B X Y
  rw [_root_.Homogenization.ofFullBlockVec_toFullBlockVec,
    _root_.Homogenization.ofFullBlockVec_toFullBlockVec]

/-- If `f(X + tY) = f(X) + t B(X, Y) + t² f(Y)` with `B` symmetric and linear in its first
argument, then `f(X) = ½ X·MX` for the polarization `M` of `f`. -/
theorem eq_half_blockVecDot_polarBlockMat {f : BlockVec d → ℝ} (B : BlockVec d → BlockVec d → ℝ)
    (hlin : ∀ X Y Z : BlockVec d, ∀ t : ℝ, B (X + t • Y) Z = B X Z + t * B Y Z)
    (hsymm : ∀ X Y, B X Y = B Y X)
    (hexp : ∀ X Y : BlockVec d, ∀ t : ℝ, f (X + t • Y) = f X + t * B X Y + t ^ 2 * f Y)
    (X : BlockVec d) :
    f X = (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (polarBlockMat f) X) := by
  rw [blockVecDot_polarBlockMat_eq B hlin hsymm hexp X X]
  have hB0 : ∀ Z, B 0 Z = 0 := fun Z => by
    have h := hlin 0 0 Z 1
    rw [smul_zero, add_zero] at h
    linarith
  have hf0 : f 0 = 0 := by
    have h := hexp 0 0 1
    rw [smul_zero, add_zero, hB0] at h
    linarith
  have h1 := hexp 0 X 2
  have h2 := hexp X X 1
  rw [zero_add, hf0, hB0] at h1
  rw [one_smul, ← two_smul ℝ X] at h2
  linarith


end Polarization

/-! ## Linearity of averages -/

private theorem average_lin2 {μ : Measure (Vec d)} {f g : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (α β : ℝ) :
    ⨍ x, (α * f x + β * g x) ∂μ = α * ⨍ x, f x ∂μ + β * ⨍ x, g x ∂μ := by
  simp only [average_eq, smul_eq_mul]
  rw [integral_add (hf.const_mul α) (hg.const_mul β), integral_const_mul, integral_const_mul]
  ring

private theorem average_lin3 {μ : Measure (Vec d)} {f g h : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (α β γ : ℝ) :
    ⨍ x, (α * f x + β * g x + γ * h x) ∂μ =
      α * ⨍ x, f x ∂μ + β * ⨍ x, g x ∂μ + γ * ⨍ x, h x ∂μ := by
  simp only [average_eq, smul_eq_mul]
  have h12 : Integrable (fun x => α * f x + β * g x) μ :=
    (hf.const_mul α).add (hg.const_mul β)
  rw [integral_add h12 (hh.const_mul γ), integral_add (hf.const_mul α) (hg.const_mul β),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)
  {U : Set (Vec d)}

private theorem memLp_fst {T₁ T₂ : Vec d → Vec d} (hT : a.IsResponseField U T₁ T₂) :
    MemLp T₁ 2 (volume.restrict U) :=
  hT.1.1

private theorem memLp_snd {T₁ T₂ : Vec d → Vec d} (hT : a.IsResponseField U T₁ T₂) :
    MemLp T₂ 2 (volume.restrict U) :=
  hT.2.1.1

private theorem integrable_pairing {T₁ T₂ S₁ S₂ : Vec d → Vec d}
    (hT : a.IsResponseField U T₁ T₂) (hS : a.IsResponseField U S₁ S₂) :
    Integrable (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x))
      (volume.restrict U) :=
  a.integrable_representativePairing (a.memLp_fst hT) (a.memLp_snd hT) (a.memLp_fst hS)
    (a.memLp_snd hS)

private theorem integrable_pairing_const [IsFiniteMeasure (volume.restrict U)]
    (p q : Vec d) {T₁ T₂ : Vec d → Vec d}
    (hT : a.IsResponseField U T₁ T₂) :
    Integrable (fun x => representativePairing (a x) p q (T₁ x) (T₂ x))
      (volume.restrict U) :=
  a.integrable_representativePairing (memLp_const p) (memLp_const q) (a.memLp_fst hT)
    (a.memLp_snd hT)

private theorem integrable_dot_const [IsFiniteMeasure (volume.restrict U)]
    (qs : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict U)) :
    Integrable (fun x => dot qs (T x)) (volume.restrict U) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)

private theorem integrable_linear [IsFiniteMeasure (volume.restrict U)]
    (qs ps : Vec d) {T₁ T₂ : Vec d → Vec d}
    (hT : a.IsResponseField U T₁ T₂) :
    Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x)) (volume.restrict U) :=
  (integrable_dot_const qs (a.memLp_fst hT)).add
    (integrable_dot_const ps (a.memLp_snd hT))

private theorem dot_add_smul_right' (x u v : Vec d) (t : ℝ) :
    dot x (u + t • v) = dot x u + t * dot x v := by
  simp only [dot_eq_dp, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- If `t c - t² b ≤ 0` for every `t`, then `c = 0`. -/
private theorem eq_zero_of_forall_mul_sub_sq_mul_nonpos {c b : ℝ}
    (h : ∀ t : ℝ, t * c - t ^ 2 * b ≤ 0) : c = 0 := by
  have hk0 : 0 < 1 + |b| := by positivity
  have hbk : b ≤ 1 + |b| := (le_abs_self b).trans (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, c = 2 * (1 + |b|) * u := ⟨c / (2 * (1 + |b|)), by field_simp⟩
  have h1 := h u
  have h2 := mul_le_mul_of_nonneg_left hbk (sq_nonneg u)
  rw [hu] at h1
  have h3 : (1 + |b|) * u ^ 2 ≤ 0 := by nlinarith
  have h4 : u ^ 2 ≤ 0 := le_of_mul_le_mul_left (by rwa [mul_zero]) hk0
  have h5 : u = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h4 (sq_nonneg u))
  rw [hu, h5, mul_zero]

theorem isResponseField_add_smul {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseField D S₁ S₂) (hT : a.IsResponseField D T₁ T₂) (t : ℝ) :
    a.IsResponseField D (fun x => S₁ x + t • T₁ x) (fun x => S₂ x + t • T₂ x) :=
  a.isResponseField_add_smul_on hS hT t

/-- **Lemma 10.10, first variation (10.45)** (p. 43, Lemma 2.2 Step 1 carried over): for
the maximizer `S = S(·, U, X, X*)` and every `T ∈ S(U)`, `⨍_U T·AS = ⨍_U (-X·AT + X*·T)`. The
competitor `S + tT ∈ S(U)` has the value
`⨍(-½S·AS - X·AS + X*·S) + t ⨍(-T·AS - X·AT + X*·T) - ½t² ⨍T·AT`, at most that of `S` for every
`t`, so the coefficient of `t` vanishes. -/
theorem lemma_10_10_firstVariation_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (hT : a.IsResponseField U T₁ T₂) :
    ⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
      ⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))) := by
  have iSS := a.integrable_pairing hS.1 hS.1
  have iTS := a.integrable_pairing hT hS.1
  have iTT := a.integrable_pairing hT hT
  have gS := a.integrable_pairing_const p q hS.1
  have gT := a.integrable_pairing_const p q hT
  have lS := a.integrable_linear qs ps hS.1
  have lT := a.integrable_linear qs ps hT
  have iF : Integrable (fun x => -(1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))
      (volume.restrict U) := ((iSS.const_mul _).sub gS).add lS
  have lR : Integrable (fun x => -representativePairing (a x) p q (T₁ x) (T₂ x) +
      (dot qs (T₁ x) + dot ps (T₂ x))) (volume.restrict U) := gT.neg.add lT
  have iG : Integrable (fun x => -representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) +
      (-representativePairing (a x) p q (T₁ x) (T₂ x) + (dot qs (T₁ x) + dot ps (T₂ x))))
      (volume.restrict U) := iTS.neg.add lR
  have hexp : ∀ t : ℝ, a.responseValue U p q qs ps (fun x => S₁ x + t • T₁ x)
      (fun x => S₂ x + t • T₂ x) =
      a.responseValue U p q qs ps S₁ S₂ +
        t * (⨍ x in U, (-representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) +
          (-representativePairing (a x) p q (T₁ x) (T₂ x) + (dot qs (T₁ x) + dot ps (T₂ x))))) +
        (-(t ^ 2 / 2)) * (⨍ x in U,
          representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) := by
    intro t
    have h := average_lin3 iF iG iTT 1 t (-(t ^ 2 / 2))
    rw [one_mul] at h
    unfold responseValue
    rw [← h]
    congr 1
    funext x
    beta_reduce
    rw [representativePairing_add_smul, representativePairing_add_smul_right,
      dot_add_smul_right', dot_add_smul_right',
      representativePairing_comm (a x) (S₁ x) (S₂ x) (T₁ x) (T₂ x)]
    ring
  have hle : ∀ t : ℝ, t * (⨍ x in U,
      (-representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) +
        (-representativePairing (a x) p q (T₁ x) (T₂ x) + (dot qs (T₁ x) + dot ps (T₂ x))))) -
      t ^ 2 * ((⨍ x in U,
        representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) / 2) ≤ 0 := by
    intro t
    have h1 := hS.2 _ _ (a.isResponseField_add_smul_on hS.1 hT t)
    rw [hexp t] at h1
    linarith
  have hG0 := eq_zero_of_forall_mul_sub_sq_mul_nonpos hle
  have hsplit : (⨍ x in U,
      (-representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) +
        (-representativePairing (a x) p q (T₁ x) (T₂ x) + (dot qs (T₁ x) + dot ps (T₂ x))))) =
      -1 * (⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) +
        1 * (⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
          (dot qs (T₁ x) + dot ps (T₂ x)))) := by
    rw [← average_lin2 iTS lR]
    congr 1
    funext x
    ring
  linarith

theorem lemma_10_10_firstVariation {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (hT : a.IsResponseField D T₁ T₂) :
    ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
      ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))) :=
  a.lemma_10_10_firstVariation_on hS hT

/-- The difference of the response values of `S` and `T`, once the first variation (10.45)
holds at `T` and at `S`, is `⨍_U ½ (T - S)·A(T - S)`. -/
private theorem responseValue_sub_eq [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseField U S₁ S₂) (hT : a.IsResponseField U T₁ T₂)
    (hvarT : ⨍ x in U,
        representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
      ⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))))
    (hvarS : ⨍ x in U,
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) =
      ⨍ x in U, (-representativePairing (a x) p q (S₁ x) (S₂ x) +
        (dot qs (S₁ x) + dot ps (S₂ x)))) :
    a.responseValue U p q qs ps S₁ S₂ - a.responseValue U p q qs ps T₁ T₂ =
      ⨍ x in U, (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) := by
  have iTT := a.integrable_pairing hT hT
  have iTS := a.integrable_pairing hT hS
  have iSS := a.integrable_pairing hS hS
  have gT := a.integrable_pairing_const p q hT
  have gS := a.integrable_pairing_const p q hS
  have lT := a.integrable_linear qs ps hT
  have lS := a.integrable_linear qs ps hS
  have rv : ∀ {U₁ U₂ : Vec d → Vec d},
      Integrable (fun x => representativePairing (a x) (U₁ x) (U₂ x) (U₁ x) (U₂ x))
        (volume.restrict U) →
      Integrable (fun x => representativePairing (a x) p q (U₁ x) (U₂ x))
        (volume.restrict U) →
      Integrable (fun x => dot qs (U₁ x) + dot ps (U₂ x)) (volume.restrict U) →
      a.responseValue U p q qs ps U₁ U₂ =
        -(1 / 2 : ℝ) * (⨍ x in U,
            representativePairing (a x) (U₁ x) (U₂ x) (U₁ x) (U₂ x)) +
          -1 * (⨍ x in U, representativePairing (a x) p q (U₁ x) (U₂ x)) +
          1 * (⨍ x in U, (dot qs (U₁ x) + dot ps (U₂ x))) := by
    intro U₁ U₂ h1 h2 h3
    rw [← average_lin3 h1 h2 h3]
    unfold responseValue
    congr 1
    funext x
    ring
  have hvT : (⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
      (dot qs (T₁ x) + dot ps (T₂ x)))) =
      -1 * (⨍ x in U, representativePairing (a x) p q (T₁ x) (T₂ x)) +
        1 * (⨍ x in U, (dot qs (T₁ x) + dot ps (T₂ x))) := by
    rw [← average_lin2 gT lT]
    congr 1
    funext x
    ring
  have hvS : (⨍ x in U, (-representativePairing (a x) p q (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x)))) =
      -1 * (⨍ x in U, representativePairing (a x) p q (S₁ x) (S₂ x)) +
        1 * (⨍ x in U, (dot qs (S₁ x) + dot ps (S₂ x))) := by
    rw [← average_lin2 gS lS]
    congr 1
    funext x
    ring
  have hq : (⨍ x in U, (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x)) =
      (1 / 2 : ℝ) * (⨍ x in U,
          representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) +
        (-1) * (⨍ x in U,
          representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) +
        (1 / 2 : ℝ) * (⨍ x in U,
          representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) := by
    rw [← average_lin3 iTT iTS iSS]
    congr 1
    funext x
    rw [representativePairing_sub_self]
    ring
  rw [hq, rv iSS gS lS, rv iTT gT lT]
  have e1 := hvarT.trans hvT
  have e2 := hvarS.trans hvS
  linarith

/-- `J(U, X, X*)` is attained at the maximizer. -/
theorem doubleJ_eq_responseValue_on {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) :
    a.doubleJ U p q qs ps = a.responseValue U p q qs ps S₁ S₂ := by
  unfold doubleJ
  refine IsGreatest.csSup_eq ⟨⟨S₁, S₂, hS.1, rfl⟩, ?_⟩
  rintro _ ⟨T₁, T₂, hT, rfl⟩
  exact hS.2 T₁ T₂ hT

theorem doubleJ_eq_responseValue {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) :
    a.doubleJ D p q qs ps = a.responseValue D p q qs ps S₁ S₂ :=
  a.doubleJ_eq_responseValue_on hS

/-- **Lemma 10.10, quadratic response (10.46)**: for `T ∈ S(U)`,
`⨍_U ½ (T - S)·A(T - S) = J(U, X, X*) - ⨍_U (-½ T·AT - X·AT + X*·T)`. -/
theorem lemma_10_10_quadraticResponse_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (hT : a.IsResponseField U T₁ T₂) :
    ⨍ x in U, (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) =
      a.doubleJ U p q qs ps - a.responseValue U p q qs ps T₁ T₂ := by
  rw [a.doubleJ_eq_responseValue_on hS,
    a.responseValue_sub_eq hS.1 hT (a.lemma_10_10_firstVariation_on hS hT)
      (a.lemma_10_10_firstVariation_on hS hS.1)]

theorem lemma_10_10_quadraticResponse {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (hT : a.IsResponseField D T₁ T₂) :
    ⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) =
      a.doubleJ D p q qs ps - a.responseValue D p q qs ps T₁ T₂ :=
  a.lemma_10_10_quadraticResponse_on hS hT

/-- **Lemma 10.10, (10.45)**: an element of `S(U)` satisfying the first variation is the
maximizer. -/
theorem isResponseMaximizer_of_firstVariation_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseField U S₁ S₂)
    (hvar : ∀ T₁ T₂ : Vec d → Vec d, a.IsResponseField U T₁ T₂ →
      ⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
        ⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
          (dot qs (T₁ x) + dot ps (T₂ x)))) :
    a.IsResponseMaximizer U p q qs ps S₁ S₂ := by
  refine ⟨hS, fun T₁ T₂ hT => ?_⟩
  have h := a.responseValue_sub_eq hS hT (hvar T₁ T₂ hT) (hvar S₁ S₂ hS)
  have hnn : 0 ≤ ⨍ x in U, (1 / 2 : ℝ) *
      representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) := by
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun x => ?_)
    exact mul_nonneg (by norm_num) (a.representativePairing_self_nonneg x _ _)
  linarith

theorem isResponseMaximizer_of_firstVariation {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseField D S₁ S₂)
    (hvar : ∀ T₁ T₂ : Vec d → Vec d, a.IsResponseField D T₁ T₂ →
      ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
        ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
          (dot qs (T₁ x) + dot ps (T₂ x)))) :
    a.IsResponseMaximizer D p q qs ps S₁ S₂ :=
  a.isResponseMaximizer_of_firstVariation_on hS hvar

/-- **Lemma 10.10, (10.45)** as a characterization: the maximizer `S(·, U, X, X*)` is the unique
element of `S(U)` with `⨍_U T·AS = ⨍_U (-X·AT + X*·T)` for all `T ∈ S(U)`. -/
theorem isResponseMaximizer_iff_firstVariation_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d} :
    a.IsResponseMaximizer U p q qs ps S₁ S₂ ↔
      a.IsResponseField U S₁ S₂ ∧
        ∀ T₁ T₂ : Vec d → Vec d, a.IsResponseField U T₁ T₂ →
          ⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
            ⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
              (dot qs (T₁ x) + dot ps (T₂ x))) :=
  ⟨fun hS => ⟨hS.1, fun _ _ hT => a.lemma_10_10_firstVariation_on hS hT⟩,
    fun h => a.isResponseMaximizer_of_firstVariation_on h.1 h.2⟩

theorem isResponseMaximizer_iff_firstVariation {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d} :
    a.IsResponseMaximizer D p q qs ps S₁ S₂ ↔
      a.IsResponseField D S₁ S₂ ∧
        ∀ T₁ T₂ : Vec d → Vec d, a.IsResponseField D T₁ T₂ →
          ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
            ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
              (dot qs (T₁ x) + dot ps (T₂ x))) :=
  a.isResponseMaximizer_iff_firstVariation_on

end GeneralCoefficientField

/-! ## The bounds (10.40) -/

private theorem euclideanSq_add_le' (u v : Vec d) :
    euclideanSq (u + v) ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (u i - v i)]

private theorem dot_le_half_add {K : ℝ} (hK : 0 < K) (u v : Vec d) :
    dot u v ≤ (1 / (2 * K)) * euclideanSq v + (K / 2) * euclideanSq u := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : 1 / (2 * K) * (v i * v i) + K / 2 * (u i * u i) - u i * v i =
      (v i - K * u i) ^ 2 / (2 * K) := by
    field_simp
    ring
  have h := div_nonneg (sq_nonneg (v i - K * u i)) (by positivity : (0 : ℝ) ≤ 2 * K)
  linarith

private theorem representativePairing_zero_left (m : Mat d) (p q : Vec d) :
    representativePairing m 0 0 p q = 0 := by
  unfold representativePairing
  simp [dot]

private theorem blockVecDot_zero_pair (Y : _root_.Homogenization.BlockVec d) :
    _root_.Homogenization.blockVecDot ((0 : Vec d), (0 : Vec d)) Y = 0 := by
  simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot]

private theorem blockVecDot_blockMatVecMul_comm_of_symm {A : _root_.Homogenization.BlockMat d}
    (hA : _root_.Homogenization.IsSymmetricBlockMat A) (X Y : _root_.Homogenization.BlockVec d) :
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

private theorem setAverage_le_const {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {f : Vec d → ℝ} {c : ℝ} (hf : Integrable f (volume.restrict U))
    (h : ∀ x, f x ≤ c) : ⨍ x in U, f x ≤ c := by
  have hμ : 0 < volume.real U := hU.toReal_volume_pos
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.isBounded.measure_lt_top.ne
  have hint : ∫ x in U, f x ≤ ∫ x in U, c :=
    integral_mono hf (integrable_const c) fun x => h x
  rw [setIntegral_const, smul_eq_mul] at hint
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real U)⁻¹ * ∫ x in U, f x
      ≤ (volume.real U)⁻¹ * (volume.real U * c) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hμ.le)
    _ = c := by field_simp

private theorem const_le_setAverage {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    {f : Vec d → ℝ} {c : ℝ} (hf : Integrable f (volume.restrict U))
    (h : ∀ x, c ≤ f x) : c ≤ ⨍ x in U, f x := by
  have h' := setAverage_le_const hU hf.neg (c := -c) fun x => neg_le_neg (h x)
  rw [average_neg] at h'
  linarith

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)
  {U : Set (Vec d)}

/-- `|a(x)ᵀ p|² ≤ Λ²|p|²`. -/
theorem euclideanSq_transpose_mulVec_le (x p : Vec d) :
    euclideanSq ((a x).transpose.mulVec p) ≤ Λ ^ 2 * euclideanSq p := by
  have h1 : euclideanSq ((a x).transpose.mulVec p) =
      dot ((a x).mulVec ((a x).transpose.mulVec p)) p :=
    dotProduct_mulVec_transpose (a x) _ p
  have h2 := dot_le_euclideanNorm_mul ((a x).mulVec ((a x).transpose.mulVec p)) p
  have h3 := (a.elliptic x ((a x).transpose.mulVec p)).2
  have hnw : 0 ≤ euclideanNorm ((a x).transpose.mulVec p) := Real.sqrt_nonneg _
  have hnp : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hw := euclideanNorm_mul_self ((a x).transpose.mulVec p)
  have hp := euclideanNorm_mul_self p
  have h4 : euclideanNorm ((a x).transpose.mulVec p) * euclideanNorm ((a x).transpose.mulVec p) ≤
      euclideanNorm p * (Λ * euclideanNorm ((a x).transpose.mulVec p)) := by
    rw [hw, h1]
    exact h2.trans (by
      rw [mul_comm (euclideanNorm ((a x).mulVec _))]
      exact mul_le_mul_of_nonneg_left h3 hnp)
  rw [← hw, ← hp]
  rcases hnw.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (sq_nonneg Λ) (mul_self_nonneg _)
  · have h5 : euclideanNorm ((a x).transpose.mulVec p) ≤ Λ * euclideanNorm p := by
      refine le_of_mul_le_mul_left ?_ hpos
      nlinarith
    calc euclideanNorm ((a x).transpose.mulVec p) * euclideanNorm ((a x).transpose.mulVec p)
        ≤ (Λ * euclideanNorm p) * (Λ * euclideanNorm p) := mul_self_le_mul_self hnw h5
      _ = Λ ^ 2 * (euclideanNorm p * euclideanNorm p) := by ring

/-- `|m(x) p|² ≤ Λ²|p|²` for the antisymmetric part `m(x)` of `a(x)`. -/
theorem euclideanSq_antisymmetricPart_mulVec_le (x p : Vec d) :
    euclideanSq ((antisymmetricPart (a x)).mulVec p) ≤ Λ ^ 2 * euclideanSq p := by
  have e : (antisymmetricPart (a x)).mulVec p =
      (1 / 2 : ℝ) • ((a x).mulVec p - (a x).transpose.mulVec p) := by
    unfold antisymmetricPart
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec]
  rw [e, euclideanSq_smul]
  have h1 := euclideanSq_sub_le' ((a x).mulVec p) ((a x).transpose.mulVec p)
  have h2 := a.euclideanSq_mulVec_le x p
  have h3 := a.euclideanSq_transpose_mulVec_le x p
  have h4 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [h4]
  linarith

/-- The coercivity of `X·A(x) X`: `|p|² + |q|² ≤ (1 + 2Λ² + 2 max(Λ, 1)) X·A(x) X`. -/
theorem euclideanSq_add_le_mul_representativePairing (x p q : Vec d) :
    euclideanSq p + euclideanSq q ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * representativePairing (a x) p q p q := by
  unfold representativePairing
  set u := q - (antisymmetricPart (a x)).mulVec p with hu
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 := a.euclideanSq_le_dot_symmetricPart x p
  have h2 := (a.dot_inv_symmetricPart_bounds x u).1
  have h2' : euclideanSq u ≤ max Λ 1 * dot u ((symmetricPart (a x))⁻¹.mulVec u) := by
    rwa [inv_mul_le_iff₀ hM] at h2
  have hq : q = u + (antisymmetricPart (a x)).mulVec p := by rw [hu]; abel
  have h3 : euclideanSq q ≤ 2 * euclideanSq u + 2 * (Λ ^ 2 * euclideanSq p) := by
    have h5 := euclideanSq_add_le' u ((antisymmetricPart (a x)).mulVec p)
    rw [← hq] at h5
    have h6 := a.euclideanSq_antisymmetricPart_mulVec_le x p
    linarith
  have hW : 0 ≤ dot u ((symmetricPart (a x))⁻¹.mulVec u) :=
    le_trans (mul_nonneg (inv_nonneg.mpr hM.le) (euclideanSq_nonneg u)) h2
  have hP : 0 ≤ dot p ((symmetricPart (a x)).mulVec p) := (euclideanSq_nonneg p).trans h1
  have hK1 : 0 ≤ 1 + 2 * Λ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hK1, mul_nonneg hM.le hP, mul_nonneg hK1 hW]

private theorem dot_add_smul_left' (u v x : Vec d) (t : ℝ) :
    dot (u + t • v) x = dot u x + t * dot v x := by
  simp only [dot_eq_dp, add_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem eq_zero_of_euclideanSq_eq_zero' {x : Vec d} (h : euclideanSq x = 0) : x = 0 := by
  simp only [euclideanSq, dot] at h
  funext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp
    h i (Finset.mem_univ i))

/-- **Lemma 10.10, uniqueness** (p. 43): by (10.46) with `T` a second maximizer,
`⨍_U ½ (T - S)·A(T - S) = J(U, X, X*) - J(U, X, X*) = 0`, and
`|p|² + |q|² ≤ C (p, q)·A(x)(p, q)`. -/
theorem isResponseMaximizer_unique_of_isL2HodgeSet (hU : IsL2HodgeSet U) {p q qs ps : Vec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) (hT : a.IsResponseMaximizer U p q qs ps T₁ T₂) :
    S₁ =ᵐ[volume.restrict U] T₁ ∧ S₂ =ᵐ[volume.restrict U] T₂ := by
  have := hU.isFiniteMeasure
  have h46 := a.lemma_10_10_quadraticResponse_on hS hT.1
  rw [← a.doubleJ_eq_responseValue_on hT, sub_self, setAverage_eq, smul_eq_mul] at h46
  have hvol : 0 < volume.real U := hU.toReal_volume_pos
  have hint0 : ∫ x in U, (1 / 2 : ℝ) *
      representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) = 0 := by
    rcases mul_eq_zero.mp h46 with h | h
    · exact absurd h (inv_ne_zero hvol.ne')
    · exact h
  have h1 : MemLp (fun x => T₁ x - S₁ x) 2 (volume.restrict U) :=
    (a.memLp_fst hT.1).sub (a.memLp_fst hS.1)
  have h2 : MemLp (fun x => T₂ x - S₂ x) 2 (volume.restrict U) :=
    (a.memLp_snd hT.1).sub (a.memLp_snd hS.1)
  have hFi := (a.integrable_representativePairing h1 h2 h1 h2).const_mul (1 / 2 : ℝ)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (by norm_num)
    (a.representativePairing_self_nonneg x _ _)) hFi).mp hint0
  have hpt : ∀ᵐ x ∂(volume.restrict U),
      euclideanSq (T₁ x - S₁ x) = 0 ∧ euclideanSq (T₂ x - S₂ x) = 0 := by
    filter_upwards [hae] with x hx
    have hx' : representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x)
        (T₂ x - S₂ x) = 0 := by
      have := hx
      simp only [Pi.zero_apply] at this
      linarith
    have hb := a.euclideanSq_add_le_mul_representativePairing x (T₁ x - S₁ x) (T₂ x - S₂ x)
    rw [hx', mul_zero] at hb
    have e1 := euclideanSq_nonneg (T₁ x - S₁ x)
    have e2 := euclideanSq_nonneg (T₂ x - S₂ x)
    exact ⟨by linarith, by linarith⟩
  constructor
  · filter_upwards [hpt] with x hx
    exact (sub_eq_zero.mp (eq_zero_of_euclideanSq_eq_zero' hx.1)).symm
  · filter_upwards [hpt] with x hx
    exact (sub_eq_zero.mp (eq_zero_of_euclideanSq_eq_zero' hx.2)).symm

theorem isResponseMaximizer_unique {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (hT : a.IsResponseMaximizer D p q qs ps T₁ T₂) :
    S₁ =ᵐ[volume.restrict D] T₁ ∧ S₂ =ᵐ[volume.restrict D] T₂ :=
  a.isResponseMaximizer_unique_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS hT

/-- **Lemma 10.10, linearity (2.18)** (p. 43): if `S` is the maximizer for `(X, X*)` and
`S'` for `(Y, Y*)`, then `S + tS'` is the maximizer for `(X + tY, X* + tY*)`: it lies in `S(U)` and
satisfies (10.45), which characterizes the maximizer. -/
theorem isResponseMaximizer_add_smul_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps p' q' qs' ps' : Vec d}
    {S₁ S₂ S₁' S₂' : Vec d → Vec d} (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂)
    (hS' : a.IsResponseMaximizer U p' q' qs' ps' S₁' S₂') (t : ℝ) :
    a.IsResponseMaximizer U (p + t • p') (q + t • q') (qs + t • qs') (ps + t • ps')
      (fun x => S₁ x + t • S₁' x) (fun x => S₂ x + t • S₂' x) := by
  refine a.isResponseMaximizer_of_firstVariation_on (a.isResponseField_add_smul_on hS.1 hS'.1 t)
    fun T₁ T₂ hT => ?_
  have h1 := a.lemma_10_10_firstVariation_on hS hT
  have h2 := a.lemma_10_10_firstVariation_on hS' hT
  have iTS := a.integrable_pairing hT hS.1
  have iTS' := a.integrable_pairing hT hS'.1
  have lR : Integrable (fun x => -representativePairing (a x) p q (T₁ x) (T₂ x) +
      (dot qs (T₁ x) + dot ps (T₂ x))) (volume.restrict U) :=
    (a.integrable_pairing_const p q hT).neg.add (a.integrable_linear qs ps hT)
  have lR' : Integrable (fun x => -representativePairing (a x) p' q' (T₁ x) (T₂ x) +
      (dot qs' (T₁ x) + dot ps' (T₂ x))) (volume.restrict U) :=
    (a.integrable_pairing_const p' q' hT).neg.add (a.integrable_linear qs' ps' hT)
  calc ⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x)
        (S₁ x + t • S₁' x) (S₂ x + t • S₂' x)
      = 1 * (⨍ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) +
          t * (⨍ x in U,
            representativePairing (a x) (T₁ x) (T₂ x) (S₁' x) (S₂' x)) := by
        rw [← average_lin2 iTS iTS']
        congr 1
        funext x
        rw [representativePairing_add_smul_right]
        ring
    _ = 1 * (⨍ x in U, (-representativePairing (a x) p q (T₁ x) (T₂ x) +
          (dot qs (T₁ x) + dot ps (T₂ x)))) +
        t * (⨍ x in U, (-representativePairing (a x) p' q' (T₁ x) (T₂ x) +
          (dot qs' (T₁ x) + dot ps' (T₂ x)))) := by rw [h1, h2]
    _ = _ := by
        rw [← average_lin2 lR lR']
        congr 1
        funext x
        rw [representativePairing_comm (a x) (p + t • p') (q + t • q'),
          representativePairing_add_smul_right, representativePairing_comm (a x) (T₁ x) (T₂ x) p q,
          representativePairing_comm (a x) (T₁ x) (T₂ x) p' q', dot_add_smul_left',
          dot_add_smul_left']
        ring

theorem isResponseMaximizer_add_smul {p q qs ps p' q' qs' ps' : Vec d}
    {S₁ S₂ S₁' S₂' : Vec d → Vec d} (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂)
    (hS' : a.IsResponseMaximizer D p' q' qs' ps' S₁' S₂') (t : ℝ) :
    a.IsResponseMaximizer D (p + t • p') (q + t • q') (qs + t • qs') (ps + t • ps')
      (fun x => S₁ x + t • S₁' x) (fun x => S₂ x + t • S₂' x) :=
  a.isResponseMaximizer_add_smul_on hS hS' t

/-- **Lemma 10.10, (2.19)** (p. 43): `J(U, X, X*) = ⨍_U ½ S·AS` for the maximizer `S`,
by (10.45) with `T = S`. -/
theorem doubleJ_eq_half_average_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂) :
    a.doubleJ U p q qs ps =
      ⨍ x in U, (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) := by
  rw [a.doubleJ_eq_responseValue_on hS]
  have h := a.lemma_10_10_firstVariation_on hS hS.1
  have iSS := a.integrable_pairing hS.1 hS.1
  have lR : Integrable (fun x => -representativePairing (a x) p q (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x))) (volume.restrict U) :=
    (a.integrable_pairing_const p q hS.1).neg.add (a.integrable_linear qs ps hS.1)
  have e1 : a.responseValue U p q qs ps S₁ S₂ =
      -(1 / 2 : ℝ) * (⨍ x in U,
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) +
      1 * (⨍ x in U, (-representativePairing (a x) p q (S₁ x) (S₂ x) +
        (dot qs (S₁ x) + dot ps (S₂ x)))) := by
    rw [← average_lin2 iSS lR]
    unfold responseValue
    congr 1
    funext x
    ring
  have e2 : (⨍ x in U, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) =
      (1 / 2 : ℝ) * (⨍ x in U,
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) +
      0 * (⨍ x in U, representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) := by
    rw [← average_lin2 iSS iSS]
    congr 1
    funext x
    ring
  rw [e1, e2, h]
  ring

theorem doubleJ_eq_half_average {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) :
    a.doubleJ D p q qs ps =
      ⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) :=
  a.doubleJ_eq_half_average_on hS

/-- **Lemma 10.10, `J` is quadratic** (p. 43, from (2.18)-(2.19)): with the maximizers
`S` of `(X, X*)` and `S'` of `(Y, Y*)`,
`J(U, X + tY, X* + tY*) = J(U, X, X*) + t ⨍_U S·AS' + t² J(U, Y, Y*)`. -/
theorem doubleJ_add_smul_on [IsFiniteMeasure (volume.restrict U)]
    {p q qs ps p' q' qs' ps' : Vec d} {S₁ S₂ S₁' S₂' : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q qs ps S₁ S₂)
    (hS' : a.IsResponseMaximizer U p' q' qs' ps' S₁' S₂') (t : ℝ) :
    a.doubleJ U (p + t • p') (q + t • q') (qs + t • qs') (ps + t • ps') =
      a.doubleJ U p q qs ps +
        t * (⨍ x in U,
          representativePairing (a x) (S₁ x) (S₂ x) (S₁' x) (S₂' x)) +
        t ^ 2 * a.doubleJ U p' q' qs' ps' := by
  rw [a.doubleJ_eq_half_average_on (a.isResponseMaximizer_add_smul_on hS hS' t),
    a.doubleJ_eq_half_average_on hS, a.doubleJ_eq_half_average_on hS']
  have iSS := (a.integrable_pairing hS.1 hS.1).const_mul (1 / 2 : ℝ)
  have iSS' := a.integrable_pairing hS.1 hS'.1
  have iS'S' := (a.integrable_pairing hS'.1 hS'.1).const_mul (1 / 2 : ℝ)
  have h := average_lin3 iSS iSS' iS'S' 1 t (t ^ 2)
  rw [one_mul] at h
  rw [← h]
  congr 1
  funext x
  rw [representativePairing_add_smul]
  ring

theorem doubleJ_add_smul {p q qs ps p' q' qs' ps' : Vec d} {S₁ S₂ S₁' S₂' : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂)
    (hS' : a.IsResponseMaximizer D p' q' qs' ps' S₁' S₂') (t : ℝ) :
    a.doubleJ D (p + t • p') (q + t • q') (qs + t • qs') (ps + t • ps') =
      a.doubleJ D p q qs ps +
        t * (⨍ x in (D : Set (Vec d)),
          representativePairing (a x) (S₁ x) (S₂ x) (S₁' x) (S₂' x)) +
        t ^ 2 * a.doubleJ D p' q' qs' ps' :=
  a.doubleJ_add_smul_on hS hS' t

/-- `J(U, X, X*) ≥ 0`. -/
theorem doubleJ_nonneg_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q qs ps : Vec d) :
    0 ≤ a.doubleJ U p q qs ps := by
  obtain ⟨S₁, S₂, hS⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU p q qs ps
  have h0 : a.IsResponseField U (fun _ => 0) (fun _ => 0) :=
    ⟨isL2PotOn_const_of_isBounded hU.measurableSet hU.isBounded 0,
      isL2SolOn_const_of_isBounded hU.isOpen hU.isBounded hU.nonempty 0, fun T₁ T₂ _ _ => by
        simp [representativePairing, dot]⟩
  have h := hS.2 _ _ h0
  rw [← a.doubleJ_eq_responseValue_on hS] at h
  refine le_of_eq_of_le ?_ h
  simp [responseValue, representativePairing, dot]

theorem doubleJ_nonneg (p q qs ps : Vec d) : 0 ≤ a.doubleJ D p q qs ps :=
  a.doubleJ_nonneg_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q qs ps

/-! ## (10.41) from Lemma 10.7, with `A(U)` and `A*(U)⁻¹` defined from `μ` and `μ*`

Lemma 2.2 Step 2 (pp. 43–44) carried over: `J` is quadratic (2.20), so by (2.6), i.e.
Lemma 10.7, `μ = J(·, 0)` and `μ* = J(0, ·)` are quadratic; `A(U)` and `A*(U)⁻¹` are the symmetric
matrices with `μ(U, X) = ½ X·A(U)X` and `μ*(U, X*) = ½ X*·A*(U)⁻¹X*` (their polarizations), and
(10.41) is then immediate from (2.6). -/

/-- `J(U, 0, 0) = 0`, from the quadratic expansion of `J` at `X = Y = 0`. -/
theorem doubleJ_zero_of_isL2HodgeSet (hU : IsL2HodgeSet U) : a.doubleJ U 0 0 0 0 = 0 := by
  have := hU.isFiniteMeasure
  obtain ⟨S₁, S₂, hS⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU 0 0 0 0
  have h1 := a.doubleJ_add_smul_on hS hS 1
  have h2 := a.doubleJ_add_smul_on hS hS 2
  simp only [smul_zero, add_zero] at h1 h2
  nlinarith

theorem doubleJ_zero : a.doubleJ D 0 0 0 0 = 0 :=
  a.doubleJ_zero_of_isL2HodgeSet (isL2HodgeSet_of_domain D)

/-- `μ*(U, 0) = 0`, by (10.23). -/
theorem doubleMuStar_zero_of_isL2HodgeSet (hU : IsL2HodgeSet U) : a.doubleMuStar U 0 0 = 0 := by
  rw [a.doubleMuStar_eq_doubleJ_of_isL2HodgeSet hU, a.doubleJ_zero_of_isL2HodgeSet hU]

theorem doubleMuStar_zero : a.doubleMuStar D 0 0 = 0 :=
  a.doubleMuStar_zero_of_isL2HodgeSet (isL2HodgeSet_of_domain D)

/-- **(2.6) at `X* = 0`**: `μ(U, X) = J(U, X, 0)`, by Lemma 10.7. -/
theorem doubleMu_eq_doubleJ_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q : Vec d) :
    a.doubleMu U p q = a.doubleJ U p q 0 0 := by
  rw [a.lemma_10_7_of_isL2HodgeSet hU, a.doubleMuStar_zero_of_isL2HodgeSet hU]
  simp [dot]

theorem doubleMu_eq_doubleJ (p q : Vec d) : a.doubleMu D p q = a.doubleJ D p q 0 0 :=
  a.doubleMu_eq_doubleJ_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q

/-- **`J` is quadratic** (p. 43), along a linear map `ℓ : ℝ^{2d} → ℝ^{2d} × ℝ^{2d}`: with
maximizers `S(Y)` of `ℓ Y`, the polarization `M` of `Y ↦ J(U, ℓ Y)` represents the bilinear form
`(Y, Y') ↦ ⨍_U S(Y)·AS(Y')`, and `J(U, ℓ Y) = ½ Y·MY`. The bilinear form is linear by (2.18) and
uniqueness, and the expansion is `doubleJ_add_smul`. -/
private theorem doubleJ_comp_polar (hU : IsL2HodgeSet U)
    (ℓ : _root_.Homogenization.BlockVec d →ₗ[ℝ]
      _root_.Homogenization.BlockVec d × _root_.Homogenization.BlockVec d) :
    ∃ S₁ S₂ : _root_.Homogenization.BlockVec d → Vec d → Vec d,
      (∀ Z, a.IsResponseMaximizer U (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2 (S₁ Z) (S₂ Z)) ∧
      (∀ Y Y', _root_.Homogenization.blockVecDot Y (_root_.Homogenization.blockMatVecMul
        (polarBlockMat fun Z => a.doubleJ U (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2) Y') =
          ⨍ x in U,
            representativePairing (a x) (S₁ Y x) (S₂ Y x) (S₁ Y' x) (S₂ Y' x)) ∧
      ∀ Y, a.doubleJ U (ℓ Y).1.1 (ℓ Y).1.2 (ℓ Y).2.1 (ℓ Y).2.2 =
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot Y (_root_.Homogenization.blockMatVecMul
          (polarBlockMat fun Z => a.doubleJ U (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2) Y) := by
  have := hU.isFiniteMeasure
  choose S₁ S₂ hS using fun Z : _root_.Homogenization.BlockVec d =>
    a.exists_isResponseMaximizer_of_isL2HodgeSet hU (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2
  have hlin : ∀ (Z Z' W : _root_.Homogenization.BlockVec d) (t : ℝ),
      (⨍ x in U, representativePairing (a x) (S₁ (Z + t • Z') x)
        (S₂ (Z + t • Z') x) (S₁ W x) (S₂ W x)) =
      (⨍ x in U, representativePairing (a x) (S₁ Z x) (S₂ Z x) (S₁ W x) (S₂ W x)) +
        t * ⨍ x in U,
          representativePairing (a x) (S₁ Z' x) (S₂ Z' x) (S₁ W x) (S₂ W x) := by
    intro Z Z' W t
    have hadd := a.isResponseMaximizer_add_smul_on (hS Z) (hS Z') t
    have hS' := hS (Z + t • Z')
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd] at hS'
    obtain ⟨h1, h2⟩ := a.isResponseMaximizer_unique_of_isL2HodgeSet hU hS' hadd
    have e : (⨍ x in U, representativePairing (a x) (S₁ (Z + t • Z') x)
        (S₂ (Z + t • Z') x) (S₁ W x) (S₂ W x)) =
        ⨍ x in U,
          (1 * representativePairing (a x) (S₁ Z x) (S₂ Z x) (S₁ W x) (S₂ W x) +
            t * representativePairing (a x) (S₁ Z' x) (S₂ Z' x) (S₁ W x) (S₂ W x)) := by
      rw [setAverage_eq, setAverage_eq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [hx1, hx2]
      rw [representativePairing_comm (a x) (S₁ Z x + t • S₁ Z' x),
        representativePairing_add_smul_right, representativePairing_comm (a x) (S₁ W x) (S₂ W x)
          (S₁ Z x), representativePairing_comm (a x) (S₁ W x) (S₂ W x) (S₁ Z' x)]
      ring
    rw [e, average_lin2 (a.integrable_pairing (hS Z).1 (hS W).1)
      (a.integrable_pairing (hS Z').1 (hS W).1), one_mul]
  have hsymm : ∀ Z Z' : _root_.Homogenization.BlockVec d,
      (⨍ x in U, representativePairing (a x) (S₁ Z x) (S₂ Z x) (S₁ Z' x) (S₂ Z' x)) =
        ⨍ x in U,
          representativePairing (a x) (S₁ Z' x) (S₂ Z' x) (S₁ Z x) (S₂ Z x) := by
    intro Z Z'
    rw [setAverage_eq, setAverage_eq]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      representativePairing_comm _ _ _ _ _)
  have hexp : ∀ (Z Z' : _root_.Homogenization.BlockVec d) (t : ℝ),
      a.doubleJ U (ℓ (Z + t • Z')).1.1 (ℓ (Z + t • Z')).1.2 (ℓ (Z + t • Z')).2.1
          (ℓ (Z + t • Z')).2.2 =
        a.doubleJ U (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2 +
          t * (⨍ x in U,
            representativePairing (a x) (S₁ Z x) (S₂ Z x) (S₁ Z' x) (S₂ Z' x)) +
          t ^ 2 * a.doubleJ U (ℓ Z').1.1 (ℓ Z').1.2 (ℓ Z').2.1 (ℓ Z').2.2 := by
    intro Z Z' t
    have h := a.doubleJ_add_smul_on (hS Z) (hS Z') t
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    exact h
  refine ⟨S₁, S₂, hS, fun Y Y' => ?_, fun Y => ?_⟩
  · exact blockVecDot_polarBlockMat_eq
      (f := fun Z => a.doubleJ U (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2)
      (fun Z Z' => ⨍ x in U,
        representativePairing (a x) (S₁ Z x) (S₂ Z x) (S₁ Z' x) (S₂ Z' x)) hlin hsymm hexp Y Y'
  · exact eq_half_blockVecDot_polarBlockMat
      (f := fun Z => a.doubleJ U (ℓ Z).1.1 (ℓ Z).1.2 (ℓ Z).2.1 (ℓ Z).2.2)
      (fun Z Z' => ⨍ x in U,
        representativePairing (a x) (S₁ Z x) (S₂ Z x) (S₁ Z' x) (S₂ Z' x)) hlin hsymm hexp Y

/-- The matrix `A(U)` of (10.40)–(10.41) on a set: the symmetric matrix with
`μ(U, X) = ½ X·A(U)X` (`doubleMu_eq_half_coarseMatrix_of_isL2HodgeSet`), the polarization of `μ`. -/
noncomputable def coarseMatrixOn (U : Set (Vec d)) : _root_.Homogenization.BlockMat d :=
  polarBlockMat fun X => a.doubleMu U X.1 X.2

/-- The matrix `A*(U)⁻¹` of (10.41) on a set, as in Lemma 2.2 Step 2 (p. 44): the
polarization of `μ*`. -/
noncomputable def coarseStarInvOn (U : Set (Vec d)) : _root_.Homogenization.BlockMat d :=
  polarBlockMat fun X => a.doubleMuStar U X.1 X.2

/-- The matrix `A*(U)` of (10.40) on a set, the inverse of `A*(U)⁻¹`. -/
noncomputable def coarseStarOn (U : Set (Vec d)) : _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.Book.Ch02.blockMatInv (a.coarseStarInvOn U)

/-- The matrix `A(D)` of (10.40)–(10.41): the symmetric matrix with `μ(D, X) = ½ X·A(D)X`
(`doubleMu_eq_half_coarseMatrix`), the polarization of `μ`. -/
noncomputable def coarseMatrix : _root_.Homogenization.BlockMat d :=
  polarBlockMat fun X => a.doubleMu D X.1 X.2

/-- The matrix `A*(D)⁻¹` of (10.41), as in Lemma 2.2 Step 2 (p. 44): `μ*` is quadratic,
and `A*(D)⁻¹` is the symmetric matrix with `μ*(D, X*) = ½ X*·A*(D)⁻¹X*`
(`doubleMuStar_eq_half_coarseStarInv`), the polarization of `μ*`. -/
noncomputable def coarseStarInv : _root_.Homogenization.BlockMat d :=
  polarBlockMat fun X => a.doubleMuStar D X.1 X.2

/-- The matrix `A*(D)` of (10.40), the inverse of `A*(D)⁻¹`. -/
noncomputable def coarseStar : _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.Book.Ch02.blockMatInv (a.coarseStarInv D)

theorem coarseMatrixOn_domain : a.coarseMatrixOn D = a.coarseMatrix D := rfl

theorem coarseStarInvOn_domain : a.coarseStarInvOn D = a.coarseStarInv D := rfl

theorem coarseStarOn_domain : a.coarseStarOn D = a.coarseStar D := rfl

/-- **`μ(U, X) = ½ X·A(U)X`**: `μ = J(·, 0)` by Lemma 10.7 is quadratic, and `A(U)` is its
polarization. -/
theorem doubleMu_eq_half_coarseMatrix_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q : Vec d) :
    a.doubleMu U p q =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) := by
  have hf : (fun X : _root_.Homogenization.BlockVec d => a.doubleMu U X.1 X.2) = fun X =>
      a.doubleJ U (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d)
          (_root_.Homogenization.BlockVec d) X).1.1
        (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).1.2
        (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).2.1
        (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).2.2 := by
    funext X
    rw [a.doubleMu_eq_doubleJ_of_isL2HodgeSet hU]
    rfl
  obtain ⟨-, -, -, -, hq⟩ := a.doubleJ_comp_polar hU
    (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d))
  have h := hq (p, q)
  rw [← hf] at h
  rw [a.doubleMu_eq_doubleJ_of_isL2HodgeSet hU]
  exact h

theorem doubleMu_eq_half_coarseMatrix (p q : Vec d) :
    a.doubleMu D p q =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) :=
  a.doubleMu_eq_half_coarseMatrix_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q

/-- **Polarization of `μ`** (as in Step 1 of the proof of Proposition 1.10, p. 24): for the
maximizers `S` of `(X, 0)` and `S'` of `(Y, 0)`, `Y·A(U)X = ⨍_U S'·AS`. -/
theorem blockVecDot_coarseMatrix_eq_average_of_isL2HodgeSet (hU : IsL2HodgeSet U)
    {p q p' q' : Vec d} {S₁ S₂ S₁' S₂' : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U p q 0 0 S₁ S₂)
    (hS' : a.IsResponseMaximizer U p' q' 0 0 S₁' S₂') :
    _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) =
      ⨍ x in U, representativePairing (a x) (S₁' x) (S₂' x) (S₁ x) (S₂ x) := by
  have hf : (fun X : _root_.Homogenization.BlockVec d => a.doubleMu U X.1 X.2) = fun X =>
      a.doubleJ U (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d)
          (_root_.Homogenization.BlockVec d) X).1.1
        (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).1.2
        (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).2.1
        (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).2.2 := by
    funext X
    rw [a.doubleMu_eq_doubleJ_of_isL2HodgeSet hU]
    rfl
  obtain ⟨T₁, T₂, hT, hbil, -⟩ := a.doubleJ_comp_polar hU
    (LinearMap.inl ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d))
  have h := hbil (p', q') (p, q)
  rw [← hf] at h
  unfold coarseMatrixOn
  rw [h]
  have hT0 : a.IsResponseMaximizer U p q 0 0 (T₁ (p, q)) (T₂ (p, q)) := hT (p, q)
  have hT1 : a.IsResponseMaximizer U p' q' 0 0 (T₁ (p', q')) (T₂ (p', q')) := hT (p', q')
  obtain ⟨u1, u2⟩ := a.isResponseMaximizer_unique_of_isL2HodgeSet hU hT0 hS
  obtain ⟨v1, v2⟩ := a.isResponseMaximizer_unique_of_isL2HodgeSet hU hT1 hS'
  rw [setAverage_eq, setAverage_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [u1, u2, v1, v2] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem blockVecDot_coarseMatrix_eq_average {p q p' q' : Vec d} {S₁ S₂ S₁' S₂' : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q 0 0 S₁ S₂)
    (hS' : a.IsResponseMaximizer D p' q' 0 0 S₁' S₂') :
    _root_.Homogenization.blockVecDot (p', q')
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) =
      ⨍ x in (D : Set (Vec d)), representativePairing (a x) (S₁' x) (S₂' x) (S₁ x) (S₂ x) :=
  a.blockVecDot_coarseMatrix_eq_average_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hS hS'

/-- **`μ*(U, X*) = ½ X*·A*(U)⁻¹X*`**: `μ* = J(0, ·)` by (10.23) is quadratic, and `A*(U)⁻¹` is its
polarization. -/
theorem doubleMuStar_eq_half_coarseStarInv_of_isL2HodgeSet (hU : IsL2HodgeSet U) (qs ps : Vec d) :
    a.doubleMuStar U qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) := by
  have hf : (fun X : _root_.Homogenization.BlockVec d => a.doubleMuStar U X.1 X.2) = fun X =>
      a.doubleJ U (LinearMap.inr ℝ (_root_.Homogenization.BlockVec d)
          (_root_.Homogenization.BlockVec d) X).1.1
        (LinearMap.inr ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).1.2
        (LinearMap.inr ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).2.1
        (LinearMap.inr ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d) X).2.2 := by
    funext X
    rw [a.doubleMuStar_eq_doubleJ_of_isL2HodgeSet hU]
    rfl
  obtain ⟨-, -, -, -, hq⟩ := a.doubleJ_comp_polar hU
    (LinearMap.inr ℝ (_root_.Homogenization.BlockVec d) (_root_.Homogenization.BlockVec d))
  have h := hq (qs, ps)
  rw [← hf] at h
  rw [a.doubleMuStar_eq_doubleJ_of_isL2HodgeSet hU]
  exact h

theorem doubleMuStar_eq_half_coarseStarInv (qs ps : Vec d) :
    a.doubleMuStar D qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) :=
  a.doubleMuStar_eq_half_coarseStarInv_of_isL2HodgeSet (isL2HodgeSet_of_domain D) qs ps

/-- **Lemma 10.10, (10.41)** (pp. 43–44): `J(U, X, X*) = ½ X·A(U)X + ½ X*·A*(U)⁻¹X* - X·X*`,
immediate from (2.6), i.e. Lemma 10.7, with `μ(U, X) = ½ X·A(U)X` and
`μ*(U, X*) = ½ X*·A*(U)⁻¹X*`. -/
theorem lemma_10_10_quadratic_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q qs ps : Vec d) :
    a.doubleJ U p q qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
          (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) +
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
          (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) -
        (dot p qs + dot q ps) := by
  rw [a.lemma_10_7_of_isL2HodgeSet hU, a.doubleMu_eq_half_coarseMatrix_of_isL2HodgeSet hU,
    a.doubleMuStar_eq_half_coarseStarInv_of_isL2HodgeSet hU]

theorem lemma_10_10_quadratic (p q qs ps : Vec d) :
    a.doubleJ D p q qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
          (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) +
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
          (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) -
        (dot p qs + dot q ps) :=
  a.lemma_10_10_quadratic_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q qs ps

/-- `A(D)` is the coarse block matrix `coarseBlockMatrix` of the coarse-graining library: both are
symmetric and represent `μ`. -/
theorem coarseMatrix_eq_coarseBlockMatrix :
    a.coarseMatrix D = _root_.Homogenization.Book.Ch02.coarseBlockMatrix D (a.toCGCoeffOn D) :=
  polarBlockMat_eq_of_half
    (_root_.Homogenization.Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix D _) fun X => by
    show a.doubleMu D X.1 X.2 = _
    rw [a.doubleMu_eq D]
    exact (_root_.Homogenization.Book.Ch02.doubledMuTheory D
      (a.toCGCoeffOn D)).doubledMu_eq_coarseBlockMatrix X

/-- `A*(D)⁻¹` is the matrix `coarseStarredBlockMatrixInv` of the coarse-graining library: both are
symmetric and represent `μ* = J(0, ·)`. -/
theorem coarseStarInv_eq_coarseStarredBlockMatrixInv :
    a.coarseStarInv D =
      _root_.Homogenization.Book.Ch02.coarseStarredBlockMatrixInv D (a.toCGCoeffOn D) :=
  polarBlockMat_eq_of_half
    (_root_.Homogenization.isSymmetricBlockMat_blockReflect
      (_root_.Homogenization.Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix D _)) fun X => by
    show a.doubleMuStar D X.1 X.2 = _
    rw [a.doubleMuStar_eq_doubleJ D, a.doubleJ_eq D,
      (_root_.Homogenization.Book.Ch02.blockCoarseMatrixTheory D
        (a.toCGCoeffOn D)).doubled_response_splitting, blockVecDot_zero_pair, blockVecDot_zero_pair]
    ring

/-- `A*(D)` is the matrix `coarseStarredBlockMatrix` of the coarse-graining library. -/
theorem coarseStar_eq_coarseStarredBlockMatrix :
    a.coarseStar D =
      _root_.Homogenization.Book.Ch02.coarseStarredBlockMatrix D (a.toCGCoeffOn D) := by
  unfold coarseStar
  rw [a.coarseStarInv_eq_coarseStarredBlockMatrixInv D]
  rfl

/-! ### Positive definiteness of `A*(U)⁻¹` and the inverse `A*(U)` -/

private theorem blockMat_eq_of_toFullBlockMat_eq {A B : _root_.Homogenization.BlockMat d}
    (h : _root_.Homogenization.toFullBlockMat A = _root_.Homogenization.toFullBlockMat B) :
    A = B := by
  rw [← _root_.Homogenization.ofFullBlockMat_toFullBlockMat A,
    ← _root_.Homogenization.ofFullBlockMat_toFullBlockMat B, h]

private theorem toFullBlockMat_blockMatMul (A B : _root_.Homogenization.BlockMat d) :
    _root_.Homogenization.toFullBlockMat (_root_.Homogenization.Book.Ch02.blockMatMul A B) =
      _root_.Homogenization.toFullBlockMat A * _root_.Homogenization.toFullBlockMat B := by
  ext α β
  cases α <;> cases β <;>
    simp [_root_.Homogenization.Book.Ch02.blockMatMul, _root_.Homogenization.toFullBlockMat,
      Matrix.mul_apply, Fintype.sum_sum_type]

private theorem toFullBlockMat_blockIdentity :
    _root_.Homogenization.toFullBlockMat (_root_.Homogenization.Book.Ch02.blockIdentity d) = 1 := by
  ext α β
  cases α <;> cases β <;>
    simp [_root_.Homogenization.Book.Ch02.blockIdentity, _root_.Homogenization.Book.Ch02.blockDiag,
      _root_.Homogenization.toFullBlockMat, Matrix.one_apply]

/-- A positive definite block matrix has an invertible `2d×2d` matrix: a vector of its kernel
has `X·AX = 0`. -/
private theorem isUnit_det_of_blockPosDef {A : _root_.Homogenization.BlockMat d}
    (hA : _root_.Homogenization.Book.Ch02.BlockPosDef A) :
    IsUnit (_root_.Homogenization.toFullBlockMat A).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet => ?_
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff
    (M := _root_.Homogenization.toFullBlockMat A)).mpr hdet
  have hX : _root_.Homogenization.ofFullBlockVec v ≠ 0 := fun h0 => hv (by
    rw [← _root_.Homogenization.toFullBlockVec_ofFullBlockVec v, h0]
    funext α
    cases α <;> rfl)
  have h := hA _ hX
  rw [← _root_.Homogenization.dotProduct_toFullBlockVec,
    _root_.Homogenization.toFullBlockVec_blockMatVecMul,
    _root_.Homogenization.toFullBlockVec_ofFullBlockVec, hMv, dotProduct_zero] at h
  exact lt_irrefl _ h

/-- `A·A⁻¹ = A⁻¹·A = Id` for a positive definite block matrix. -/
private theorem blockMatMul_blockMatInv_of_blockPosDef {A : _root_.Homogenization.BlockMat d}
    (hA : _root_.Homogenization.Book.Ch02.BlockPosDef A) :
    _root_.Homogenization.Book.Ch02.blockMatMul A (_root_.Homogenization.Book.Ch02.blockMatInv A) =
        _root_.Homogenization.Book.Ch02.blockIdentity d ∧
      _root_.Homogenization.Book.Ch02.blockMatMul
          (_root_.Homogenization.Book.Ch02.blockMatInv A) A =
        _root_.Homogenization.Book.Ch02.blockIdentity d := by
  have hdet := isUnit_det_of_blockPosDef hA
  constructor <;> refine blockMat_eq_of_toFullBlockMat_eq ?_ <;>
    rw [toFullBlockMat_blockMatMul, toFullBlockMat_blockIdentity,
      _root_.Homogenization.Book.Ch02.blockMatInv,
      _root_.Homogenization.toFullBlockMat_ofFullBlockMat]
  · exact Matrix.mul_nonsing_inv _ hdet
  · exact Matrix.nonsing_inv_mul _ hdet

/-- **The lower bound for `A*(U)⁻¹`**: `X*·A*(U)⁻¹X* ≥ (3 + 2Λ²)⁻¹|X*|²`. The constant fields
`S = (3 + 2Λ²)⁻¹X*` are admissible in (10.16) (the dual of the affine competitor of Lemma 1.1,
p. 44), and `X*·S - ½ S·A(x)S ≥ ½(3 + 2Λ²)⁻¹|X*|²` pointwise; the maximizer of (10.16)
attains `μ*(U, X*) = ½ X*·A*(U)⁻¹X*`. -/
private theorem coarseStarInvOn_lower (hU : IsL2HodgeSet U) (qs ps : Vec d) :
    (3 + 2 * Λ ^ 2)⁻¹ * (euclideanSq qs + euclideanSq ps) ≤
      _root_.Homogenization.blockVecDot (qs, ps)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) := by
  have hK : 0 < 3 + 2 * Λ ^ 2 := by positivity
  set K := 3 + 2 * Λ ^ 2 with hKdef
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.isBounded.measure_lt_top.ne
  obtain ⟨M₁, M₂, hM⟩ := a.exists_isMuStarMaximizer_of_isL2HodgeSet hU qs ps
  have hmu : a.doubleMuStar U qs ps = ⨍ x in U,
      (dot qs (M₁ x) + dot ps (M₂ x) - linearRepresentative (a x) (M₁ x) (M₂ x)) := by
    unfold doubleMuStar
    refine IsGreatest.csSup_eq ⟨⟨M₁, M₂, hM.1, hM.2.1, rfl⟩, ?_⟩
    rintro _ ⟨V, g, hV, hg, rfl⟩
    exact hM.2.2 V g hV hg
  have hc := hM.2.2 (fun _ => K⁻¹ • qs) (fun _ => K⁻¹ • ps)
    (isL2PotOn_const_of_isBounded hU.measurableSet hU.isBounded _)
    (isL2SolOn_const_of_isBounded hU.isOpen hU.isBounded hU.nonempty _)
  have hint : Integrable (fun x => dot qs (K⁻¹ • qs) + dot ps (K⁻¹ • ps) -
      linearRepresentative (a x) (K⁻¹ • qs) (K⁻¹ • ps)) (volume.restrict U) := by
    simp only [linearRepresentative_eq_half_representativePairing]
    exact (integrable_const _).sub ((a.integrable_representativePairing (memLp_const _)
      (memLp_const _) (memLp_const _) (memLp_const _)).const_mul _)
  have hlow := const_le_setAverage hU hint
    (c := (1 / 2 : ℝ) * (K⁻¹ * (euclideanSq qs + euclideanSq ps))) fun x => by
    have hsq : ∀ v : Vec d, euclideanSq (K⁻¹ • v) = K⁻¹ ^ 2 * euclideanSq v := fun v => by
      simp only [euclideanSq, dot_eq_dp, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hd : ∀ v : Vec d, dot v (K⁻¹ • v) = K⁻¹ * euclideanSq v := fun v => by
      simp only [euclideanSq, dot_eq_dp, dotProduct_smul, smul_eq_mul]
    have hr := a.representativePairing_self_le x (K⁻¹ • qs) (K⁻¹ • ps)
    rw [hsq, hsq] at hr
    have h1 : (1 + 2 * Λ ^ 2) * (K⁻¹ ^ 2 * euclideanSq qs) ≤ K * (K⁻¹ ^ 2 * euclideanSq qs) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (euclideanSq_nonneg qs))
    have h2 : 3 * (K⁻¹ ^ 2 * euclideanSq ps) ≤ K * (K⁻¹ ^ 2 * euclideanSq ps) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg Λ])
        (mul_nonneg (sq_nonneg _) (euclideanSq_nonneg ps))
    have e : K * K⁻¹ ^ 2 = K⁻¹ := by field_simp
    have e1 : K * (K⁻¹ ^ 2 * euclideanSq qs) = K⁻¹ * euclideanSq qs := by rw [← mul_assoc, e]
    have e2 : K * (K⁻¹ ^ 2 * euclideanSq ps) = K⁻¹ * euclideanSq ps := by rw [← mul_assoc, e]
    rw [linearRepresentative_eq_half_representativePairing, hd, hd]
    linarith
  rw [a.doubleMuStar_eq_half_coarseStarInv_of_isL2HodgeSet hU] at hmu
  linarith

/-- `A*(U)⁻¹` is positive definite and `A*(U)` is its inverse. -/
private theorem coarseStarInvOn_posDef_inverse (hU : IsL2HodgeSet U) :
    _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarInvOn U) ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarInvOn U) (a.coarseStarOn U) =
        _root_.Homogenization.Book.Ch02.blockIdentity d ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarOn U) (a.coarseStarInvOn U) =
        _root_.Homogenization.Book.Ch02.blockIdentity d := by
  have hpd : _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarInvOn U) := by
    rintro ⟨qs, ps⟩ hX
    have hK : 0 < 3 + 2 * Λ ^ 2 := by positivity
    have hpos : 0 < euclideanSq qs + euclideanSq ps := by
      rcases (add_nonneg (euclideanSq_nonneg qs) (euclideanSq_nonneg ps)).lt_or_eq with h | h
      · exact h
      · refine absurd ?_ hX
        have h1 : euclideanSq qs = 0 := by linarith [euclideanSq_nonneg qs, euclideanSq_nonneg ps]
        have h2 : euclideanSq ps = 0 := by linarith [euclideanSq_nonneg qs, euclideanSq_nonneg ps]
        rw [eq_zero_of_euclideanSq_eq_zero' h1, eq_zero_of_euclideanSq_eq_zero' h2]
        rfl
    exact lt_of_lt_of_le (by positivity) (a.coarseStarInvOn_lower hU qs ps)
  exact ⟨hpd, blockMatMul_blockMatInv_of_blockPosDef hpd⟩

/-- **Lemma 10.10, (10.40)**: `A*(U) ≤ A(U)`. -/
theorem lemma_10_10_star_le_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q : Vec d) :
    _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) ≤
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) := by
  obtain ⟨-, hMN, -⟩ := a.coarseStarInvOn_posDef_inverse hU
  have hMY : _root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U)
      (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) = (p, q) := by
    rw [← _root_.Homogenization.blockMatVecMul_blockMatMul, hMN,
      _root_.Homogenization.blockMatVecMul_blockIdentity]
  have hJ := a.doubleJ_nonneg_of_isL2HodgeSet hU p q
    (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)).1
    (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)).2
  rw [a.lemma_10_10_quadratic_of_isL2HodgeSet hU, Prod.mk.eta, hMY] at hJ
  have hc := _root_.Homogenization.blockVecDot_comm
    (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) (p, q)
  have hd : dot p (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)).1 +
      dot q (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)).2 =
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) := rfl
  linarith

theorem lemma_10_10_star_le (p q : Vec d) :
    _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) ≤
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) :=
  a.lemma_10_10_star_le_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q

/-- **Lemma 10.10, (10.40)**: `X·A(U)X ≤ (1 + 2Λ²)|p|² + 3|q|²`. As in Lemma 1.1 (p. 44),
the affine competitor `(∇v, h) = (p, q)` in (10.15) gives
`μ(U, X) ≤ ⨍_U A(p, q, ·) = ⨍_U ½ X·A(x)X ≤ ½ ((1 + 2Λ²)|p|² + 3|q|²)`, and
`μ(U, X) = ½ X·A(U)X`. -/
theorem lemma_10_10_le_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q : Vec d) :
    _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) ≤
      (1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.isBounded.measure_lt_top.ne
  have hlin : ∀ x (V h : Vec d), linearRepresentative (a x) V h =
      (1 / 2 : ℝ) * representativePairing (a x) V h V h := fun x V h =>
    linearRepresentative_eq_half_representativePairing (a x) V h
  have hpot : IsL2Pot0On U (fun x => (fun _ => p) x - p) := by
    simp only [sub_self]
    obtain ⟨u, hu⟩ := _root_.Homogenization.isPotentialZeroTraceOn_zero
      (U := U) (d := d)
    exact ⟨MemLp.zero', u, Filter.EventuallyEq.of_eq (by rw [hu]; rfl)⟩
  have hsol : IsL2Sol0On U (fun x => (fun _ => q) x - q) := by
    simp only [sub_self]
    exact ⟨MemLp.zero', fun φ => _root_.Homogenization.isSolenoidalZeroNormalTraceOn_zero φ⟩
  have hbdd : BddBelow {E : ℝ | ∃ V h : Vec d → Vec d,
      IsL2Pot0On U (fun x => V x - p) ∧
      IsL2Sol0On U (fun x => h x - q) ∧
      E = ⨍ x in U, linearRepresentative (a x) (V x) (h x)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V, h, -, -, rfl⟩
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun x => ?_)
    rw [hlin]
    exact mul_nonneg (by norm_num) (a.representativePairing_self_nonneg x _ _)
  have hint : Integrable (fun x => linearRepresentative (a x) p q)
      (volume.restrict U) := by
    simp only [hlin]
    exact (a.integrable_representativePairing (memLp_const p) (memLp_const q) (memLp_const p)
      (memLp_const q)).const_mul _
  have hmu : a.doubleMu U p q ≤ (1 / 2 : ℝ) * ((1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q) := by
    unfold doubleMu
    refine csInf_le_of_le hbdd ⟨fun _ => p, fun _ => q, hpot, hsol, rfl⟩ ?_
    refine setAverage_le_const hU hint fun x => ?_
    rw [hlin]
    have := a.representativePairing_self_le x p q
    linarith
  rw [a.doubleMu_eq_half_coarseMatrix_of_isL2HodgeSet hU] at hmu
  linarith

theorem lemma_10_10_le (p q : Vec d) :
    _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) ≤
      (1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q :=
  a.lemma_10_10_le_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q

/-- `X*·A*(U)⁻¹X* ≤ C |X*|²`, as in Lemma 2.2 Step 3 (p. 44): for `S = S(·, U, 0, X*)`,
`J = ⨍ ½ S·AS` (2.19) and `⨍ S·AS = ⨍ X*·S` ((10.45) with `T = S`); Young's inequality
`X*·S ≤ ½K|X*|² + ½K⁻¹|S|² ≤ ½K|X*|² + ½ S·AS` gives `J ≤ ½K|X*|²`, and
`J(U, 0, X*) = ½ X*·A*(U)⁻¹X*` (10.41). -/
private theorem blockVecDot_blockMatVecMul_starInv_le (hU : IsL2HodgeSet U) (qs ps : Vec d) :
    _root_.Homogenization.blockVecDot (qs, ps)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (qs, ps)) ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * (euclideanSq qs + euclideanSq ps) := by
  have := hU.isFiniteMeasure
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : 0 < 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by positivity
  set K := 1 + 2 * Λ ^ 2 + 2 * max Λ 1 with hKdef
  obtain ⟨S₁, S₂, hS⟩ := a.exists_isResponseMaximizer_of_isL2HodgeSet hU 0 0 qs ps
  have hJ := a.doubleJ_eq_half_average_on hS
  have hv := a.lemma_10_10_firstVariation_on hS hS.1
  have hq := a.lemma_10_10_quadratic_of_isL2HodgeSet hU 0 0 qs ps
  rw [blockVecDot_zero_pair] at hq
  have hz : ∀ v : Vec d, dot (0 : Vec d) v = 0 := fun v => by simp [dot]
  rw [hz, hz] at hq
  have iSS := a.integrable_pairing hS.1 hS.1
  have lR : Integrable (fun x => -representativePairing (a x) 0 0 (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x))) (volume.restrict U) :=
    (a.integrable_pairing_const 0 0 hS.1).neg.add (a.integrable_linear qs ps hS.1)
  have eJ : (⨍ x in U, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) =
      (1 / 2 : ℝ) * (⨍ x in U,
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) +
      0 * (⨍ x in U, representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) := by
    rw [← average_lin2 iSS iSS]
    congr 1
    funext x
    ring
  have eY : (⨍ x in U, (1 * (-representativePairing (a x) 0 0 (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x))) + (-(1 / 2 : ℝ)) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x))) =
      1 * (⨍ x in U, (-representativePairing (a x) 0 0 (S₁ x) (S₂ x) +
        (dot qs (S₁ x) + dot ps (S₂ x)))) +
      (-(1 / 2 : ℝ)) * (⨍ x in U,
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) :=
    average_lin2 lR iSS 1 (-(1 / 2 : ℝ))
  have hY : (⨍ x in U, (1 * (-representativePairing (a x) 0 0 (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x))) + (-(1 / 2 : ℝ)) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x))) ≤
      (K / 2) * (euclideanSq qs + euclideanSq ps) := by
    refine setAverage_le_const hU ((lR.const_mul 1).add (iSS.const_mul _)) fun x => ?_
    have hlow := a.euclideanSq_add_le_mul_representativePairing x (S₁ x) (S₂ x)
    have h1 := dot_le_half_add hK qs (S₁ x)
    have h2 := dot_le_half_add hK ps (S₂ x)
    have hc : 0 ≤ 1 / (2 * K) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hlow hc
    have e : 1 / (2 * K) * (K * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) =
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) / 2 := by
      field_simp
    rw [representativePairing_zero_left]
    nlinarith
  rw [eY, ← hv] at hY
  rw [eJ] at hJ
  linarith

/-- **Lemma 10.10, (10.40)**: `X·A*(U)X ≥ (1 + 2Λ² + 2 max(Λ, 1))⁻¹ |X|²`. -/
theorem lemma_10_10_lower_of_isL2HodgeSet (hU : IsL2HodgeSet U) (p q : Vec d) :
    (1 + 2 * Λ ^ 2 + 2 * max Λ 1)⁻¹ * (euclideanSq p + euclideanSq q) ≤
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) := by
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : 0 < 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by positivity
  set K := 1 + 2 * Λ ^ 2 + 2 * max Λ 1 with hKdef
  obtain ⟨hpd, hMN, -⟩ := a.coarseStarInvOn_posDef_inverse hU
  have hsymM : _root_.Homogenization.IsSymmetricBlockMat (a.coarseStarInvOn U) :=
    isSymmetricBlockMat_polarBlockMat _
  have hMY : _root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U)
      (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) = (p, q) := by
    rw [← _root_.Homogenization.blockMatVecMul_blockMatMul, hMN,
      _root_.Homogenization.blockMatVecMul_blockIdentity]
  set Y := _root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q) with hY
  have hpsd : ∀ Z : _root_.Homogenization.BlockVec d,
      0 ≤ _root_.Homogenization.blockVecDot Z
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) Z) := fun Z => by
    by_cases hZ : Z = 0
    · subst hZ
      simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot]
    · exact (hpd Z hZ).le
  have hup := a.blockVecDot_blockMatVecMul_starInv_le hU p q
  have key := hpsd (Y + (-K⁻¹) • (p, q))
  simp only [_root_.Homogenization.blockMatVecMul_add, _root_.Homogenization.blockMatVecMul_smul,
    _root_.Homogenization.blockVecDot_add_left, _root_.Homogenization.blockVecDot_add_right,
    _root_.Homogenization.blockVecDot_smul_left, _root_.Homogenization.blockVecDot_smul_right,
    hMY] at key
  have h1 : _root_.Homogenization.blockVecDot Y
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) (p, q)) =
      _root_.Homogenization.blockVecDot (p, q) (p, q) := by
    rw [blockVecDot_blockMatVecMul_comm_of_symm hsymM, hMY]
  have h2 := _root_.Homogenization.blockVecDot_comm Y (p, q)
  have hXX : _root_.Homogenization.blockVecDot (p, q) (p, q) = euclideanSq p + euclideanSq q := rfl
  have e : K⁻¹ ^ 2 * (K * (euclideanSq p + euclideanSq q)) =
      K⁻¹ * (euclideanSq p + euclideanSq q) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left hup (sq_nonneg K⁻¹)
  rw [h1, h2, hXX] at key
  nlinarith

theorem lemma_10_10_lower (p q : Vec d) :
    (1 + 2 * Λ ^ 2 + 2 * max Λ 1)⁻¹ * (euclideanSq p + euclideanSq q) ≤
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) :=
  a.lemma_10_10_lower_of_isL2HodgeSet (isL2HodgeSet_of_domain D) p q

/-- **Lemma 10.10**: `A(U)`, `A*(U)` and `A*(U)⁻¹` are positive definite, and `A*(U)⁻¹` is the
inverse of `A*(U)`, read off the bounds (10.40) as in Lemma 2.2 Step 3 (p. 44):
`A*(U)⁻¹ ≥ (3 + 2Λ²)⁻¹` (`coarseStarInvOn_lower`) makes `A*(U)⁻¹` invertible; then
`X·A*(U)X = Y·A*(U)⁻¹Y > 0` for `Y = A*(U)X ≠ 0`, and `A(U) ≥ A*(U)`. -/
theorem lemma_10_10_posDef_of_isL2HodgeSet (hU : IsL2HodgeSet U) :
    _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseMatrixOn U) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarOn U) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarInvOn U) ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarOn U) (a.coarseStarInvOn U) =
        _root_.Homogenization.Book.Ch02.blockIdentity d ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarInvOn U) (a.coarseStarOn U) =
        _root_.Homogenization.Book.Ch02.blockIdentity d := by
  obtain ⟨hpd, hMN, hNM⟩ := a.coarseStarInvOn_posDef_inverse hU
  have hstar : _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarOn U) := by
    intro X hX
    set Y := _root_.Homogenization.blockMatVecMul (a.coarseStarOn U) X with hYdef
    have hMY : _root_.Homogenization.blockMatVecMul (a.coarseStarInvOn U) Y = X := by
      rw [hYdef, ← _root_.Homogenization.blockMatVecMul_blockMatMul, hMN,
        _root_.Homogenization.blockMatVecMul_blockIdentity]
    have hY : Y ≠ 0 := fun h0 => hX (by
      rw [← hMY, h0]
      simpa using _root_.Homogenization.blockMatVecMul_smul (a.coarseStarInvOn U) 0 Y)
    have h := hpd Y hY
    rwa [hMY, _root_.Homogenization.blockVecDot_comm] at h
  refine ⟨fun X hX => ?_, hstar, hpd, hNM, hMN⟩
  have h := a.lemma_10_10_star_le_of_isL2HodgeSet hU X.1 X.2
  rw [Prod.mk.eta] at h
  exact lt_of_lt_of_le (hstar X hX) h

theorem lemma_10_10_posDef :
    _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseMatrix D) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStar D) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarInv D) ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStar D) (a.coarseStarInv D) =
        _root_.Homogenization.Book.Ch02.blockIdentity d ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarInv D) (a.coarseStar D) =
        _root_.Homogenization.Book.Ch02.blockIdentity d :=
  a.lemma_10_10_posDef_of_isL2HodgeSet (isL2HodgeSet_of_domain D)

end GeneralCoefficientField

/-- **Lemma 10.10, (10.40)** on every `IsL2HodgeSet`: `C⁻¹ ≤ A*(U) ≤ A(U) ≤ C`, with
`C = 1 + 2Λ² + 2 max(Λ, 1)` depending only on `Λ`. -/
theorem lemma_10_10_bounds_of_isL2HodgeSet :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (U : Set (Vec d)), IsL2HodgeSet U →
      ∀ p q : Vec d,
      C⁻¹ * (euclideanSq p + euclideanSq q) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStarOn U) (p, q)) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrixOn U) (p, q)) ≤
          C * (euclideanSq p + euclideanSq q) := by
  have hM : 1 ≤ max Λ 1 := le_max_right _ _
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  refine ⟨1 + 2 * Λ ^ 2 + 2 * max Λ 1, by linarith, fun a U hU p q => ?_⟩
  refine ⟨a.lemma_10_10_lower_of_isL2HodgeSet hU p q, a.lemma_10_10_star_le_of_isL2HodgeSet hU p q,
    ?_⟩
  have h := a.lemma_10_10_le_of_isL2HodgeSet hU p q
  have hp := euclideanSq_nonneg p
  have hq := euclideanSq_nonneg q
  nlinarith [mul_le_mul_of_nonneg_right (show 1 + 2 * Λ ^ 2 ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 by
    linarith) hp, mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 by
    linarith) hq]

/-- **Lemma 10.10, (10.40)**: `C⁻¹ ≤ A*(D) ≤ A(D) ≤ C`. -/
theorem lemma_10_10_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ)
      (D : _root_.Homogenization.Book.Ch02.Domain d) (p q : Vec d),
      C⁻¹ * (euclideanSq p + euclideanSq q) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) ≤
          C * (euclideanSq p + euclideanSq q) := by
  obtain ⟨C, hC, h⟩ := lemma_10_10_bounds_of_isL2HodgeSet (d := d) (Λ := Λ)
  exact ⟨C, hC, fun a D p q => h a D (isL2HodgeSet_of_domain D) p q⟩

end QSH
