import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Proposition 4.27, Step 6: the commutator average from `J₁` (block algebra)

ROUTE DEVIATION (erratum E-4.27-S6): this file is item 6 of the replacement of Proposition 4.27,
Step 6 (AKM (4.163)-(4.166)), approved with conditions N1, N2 and N4. It is not a step of the
printed proof. It is deterministic linear algebra.

Notation, at a fixed center and scale with the heat kernel weight `Φ`:
* `𝔾`, `𝔽`: the matrices whose `i`-th columns are `∫Φ Wᵢ` and `∫Φ a Wᵢ`, `Wᵢ = eᵢ + ∇φ_{eᵢ}`;
* `M`: the Gram matrix `M_{ij} = ∫Φ Wᵢ·a Wⱼ` (`J1Gram`), and `N = M⁻¹`;
* the load of (4.8) is `b = 𝔾ᵀq − 𝔽ᵀp` (`J1Load`), and `J₁ = ½ b·M⁻¹b`
  (`ae_J1Heat_eq_half_dot_inv`); here this is `blockJ1 𝔾 𝔽 N p q`;
* `𝕏 := 𝔽 − ā𝔾`, the matrix of the averages `∫Φ (a − ā)Wᵢ` of the commutator.

Proved here:
* polarization: `P_qq := 𝔾N𝔾ᵀ` and `B := 𝔾N𝔽ᵀ` are fixed combinations of values of `J₁` with loads
  in the unit ball (`blockJ1_polar_qq_half_l263`, `blockJ1_polar_pq_l263`);
* `Bᵀ − āP_qq = 𝕏N𝔾ᵀ = 𝕏𝔾⁻¹P_qq` (`transpose_sub_mul_eq_l263`, `mul_mul_transpose_eq_l263`);
* with `𝕏̂ := (Bᵀ − āP_qq)ā`: `𝕏 − 𝕏̂ = 𝕏𝔾⁻¹((𝔾 − I) − (P_qq − ā⁻¹)ā)`
  (`commutator_sub_hat_eq_l263`), so `𝕏 − 𝕏̂` is quadratic in the small quantities
  `𝕏`, `𝔾 − I` and `P_qq − ā⁻¹`;
* the bound on the event `|𝔾 − I| ≤ 1/2`, in any normed ring
  (`norm_sub_hat_le_l263`): `|𝕏 − 𝕏̂| ≤ 2|I| |𝕏| (|𝔾 − I| + |P_qq − ā⁻¹| |ā|)`.
-/

open Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The quadratic form of `J₁` in the block matrices -/

/-- `J₁` as a function of the block matrices: `½ (𝔾ᵀq − 𝔽ᵀp)·N(𝔾ᵀq − 𝔽ᵀp)`, (4.8) with
`N = M⁻¹`. -/
def blockJ1 (G F N : Mat d) (p q : Vec d) : ℝ :=
  (1 / 2 : ℝ) * ((Gᵀ *ᵥ q - Fᵀ *ᵥ p) ⬝ᵥ (N *ᵥ (Gᵀ *ᵥ q - Fᵀ *ᵥ p)))

/-- The library form `½ b·N b` with the load `b = 𝔾ᵀq − 𝔽ᵀp` is `blockJ1`. -/
theorem half_dot_eq_blockJ1_l263 {G F N : Mat d} {b p q : Vec d}
    (hb : b = Gᵀ *ᵥ q - Fᵀ *ᵥ p) :
    (1 / 2 : ℝ) * dot b (N *ᵥ b) = blockJ1 G F N p q := by
  subst hb; rfl

/-- The inverse of a symmetric matrix is symmetric. -/
theorem transpose_inv_eq_l263 {M : Mat d} (hM : Mᵀ = M) : (M⁻¹)ᵀ = M⁻¹ := by
  rw [transpose_nonsing_inv, hM]

theorem transpose_mulVec_dotProduct_l263 (A : Mat d) (q w : Vec d) :
    (Aᵀ *ᵥ q) ⬝ᵥ w = q ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem dotProduct_mulVec_comm_l263 {N : Mat d} (hN : Nᵀ = N) (u v : Vec d) :
    u ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ (N *ᵥ u) := by
  have h := transpose_mulVec_dotProduct_l263 N v u
  rw [hN, dotProduct_comm] at h
  exact h

/-- `J₁` is 2-homogeneous in the loads. -/
theorem blockJ1_smul_l263 (G F N : Mat d) (c : ℝ) (p q : Vec d) :
    blockJ1 G F N (c • p) (c • q) = c ^ 2 * blockJ1 G F N p q := by
  have hv : Gᵀ *ᵥ (c • q) - Fᵀ *ᵥ (c • p) = c • (Gᵀ *ᵥ q - Fᵀ *ᵥ p) := by
    rw [mulVec_smul, mulVec_smul, smul_sub]
  unfold blockJ1
  rw [hv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-! ## Polarization -/

/-- **`P_qq` by polarization.** `J₁(0, q + q′) − J₁(0, q) − J₁(0, q′) = q′·(𝔾N𝔾ᵀ)q`. -/
theorem blockJ1_polar_qq_l263 {G F N : Mat d} (hN : Nᵀ = N) (q q' : Vec d) :
    blockJ1 G F N 0 (q + q') - blockJ1 G F N 0 q - blockJ1 G F N 0 q' =
      q' ⬝ᵥ ((G * N * Gᵀ) *ᵥ q) := by
  have hs := dotProduct_mulVec_comm_l263 hN (Gᵀ *ᵥ q) (Gᵀ *ᵥ q')
  have ht : q' ⬝ᵥ ((G * N * Gᵀ) *ᵥ q) = (Gᵀ *ᵥ q') ⬝ᵥ (N *ᵥ (Gᵀ *ᵥ q)) := by
    rw [transpose_mulVec_dotProduct_l263, mulVec_mulVec, mulVec_mulVec]
  rw [ht]
  unfold blockJ1
  simp only [mulVec_zero, sub_zero, mulVec_add, add_dotProduct, dotProduct_add]
  linear_combination (1 / 2 : ℝ) * hs

/-- **`P_qq` from loads in the unit ball.** By 2-homogeneity,
`q′·(𝔾N𝔾ᵀ)q = 4 J₁(0, (q + q′)/2) − J₁(0, q) − J₁(0, q′)`; for `q, q′ ∈ B₁` all three loads
lie in `B₁`. -/
theorem blockJ1_polar_qq_half_l263 {G F N : Mat d} (hN : Nᵀ = N) (q q' : Vec d) :
    q' ⬝ᵥ ((G * N * Gᵀ) *ᵥ q) =
      4 * blockJ1 G F N 0 ((1 / 2 : ℝ) • (q + q')) - blockJ1 G F N 0 q -
        blockJ1 G F N 0 q' := by
  have h2 := blockJ1_smul_l263 G F N 2 0 ((1 / 2 : ℝ) • (q + q'))
  rw [smul_zero, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  rw [← blockJ1_polar_qq_l263 hN q q', h2]
  ring

/-- **`B` by polarization.** `J₁(p, 0) + J₁(0, q) − J₁(p, q) = q·(𝔾N𝔽ᵀ)p`. -/
theorem blockJ1_polar_pq_l263 {G F N : Mat d} (hN : Nᵀ = N) (p q : Vec d) :
    blockJ1 G F N p 0 + blockJ1 G F N 0 q - blockJ1 G F N p q =
      q ⬝ᵥ ((G * N * Fᵀ) *ᵥ p) := by
  have hs := dotProduct_mulVec_comm_l263 hN (Gᵀ *ᵥ q) (Fᵀ *ᵥ p)
  have ht : q ⬝ᵥ ((G * N * Fᵀ) *ᵥ p) = (Gᵀ *ᵥ q) ⬝ᵥ (N *ᵥ (Fᵀ *ᵥ p)) := by
    rw [transpose_mulVec_dotProduct_l263, mulVec_mulVec, mulVec_mulVec]
  rw [ht]
  unfold blockJ1
  simp only [mulVec_zero, sub_zero, zero_sub, mulVec_sub, mulVec_neg, sub_dotProduct,
    dotProduct_sub, neg_dotProduct, dotProduct_neg, neg_neg]
  linear_combination (-1 / 2 : ℝ) * hs

/-- The entries of a matrix are values of its bilinear form at the unit vectors. -/
theorem entry_eq_dotProduct_l263 (A : Mat d) (i j : Fin d) :
    A i j = unitVector i ⬝ᵥ (A *ᵥ unitVector j) := by
  simp [unitVector, mulVec, dotProduct, Pi.single_apply]

/-! ## The commutator identity -/

/-- **`Bᵀ − āP_qq = 𝕏N𝔾ᵀ`**, for `N` symmetric, with `B = 𝔾N𝔽ᵀ`, `P_qq = 𝔾N𝔾ᵀ` and
`𝕏 = 𝔽 − ā𝔾`. -/
theorem transpose_sub_mul_eq_l263 {G F N abar : Mat d} (hN : Nᵀ = N) :
    (G * N * Fᵀ)ᵀ - abar * (G * N * Gᵀ) = (F - abar * G) * N * Gᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hN]
  noncomm_ring

/-- **`𝕏N𝔾ᵀ = 𝕏𝔾⁻¹P_qq`**, for a left inverse `𝔾⁻¹` of `𝔾`. -/
theorem mul_mul_transpose_eq_l263 {R : Type*} [Ring R] {X G Ginv N Gt : R}
    (hGG : Ginv * G = 1) : X * N * Gt = X * Ginv * (G * N * Gt) := by
  calc X * N * Gt = X * 1 * N * Gt := by rw [mul_one]
    _ = X * (Ginv * G) * N * Gt := by rw [hGG]
    _ = X * Ginv * (G * N * Gt) := by noncomm_ring

/-- The ring identity behind `𝕏 − 𝕏̂ = 𝕏𝔾⁻¹((𝔾 − I) − (P_qq − ā⁻¹)ā)`. -/
theorem sub_mul_mul_eq_l263 {R : Type*} [Ring R] {X G Ginv N Gt abar ainv : R}
    (hGG : Ginv * G = 1) (haa : ainv * abar = 1) :
    X - X * N * Gt * abar = X * Ginv * ((G - 1) - (G * N * Gt - ainv) * abar) := by
  have h : X * Ginv * ((G - 1) - (G * N * Gt - ainv) * abar) =
      X * (Ginv * G) - X * Ginv - X * (Ginv * G) * N * Gt * abar +
        X * Ginv * (ainv * abar) := by
    noncomm_ring
  rw [h, hGG, haa]
  noncomm_ring

/-- **`𝕏 − 𝕏̂ = 𝕏𝔾⁻¹((𝔾 − I) − (P_qq − ā⁻¹)ā)`**, with `𝕏̂ := (Bᵀ − āP_qq)ā`, for `N` symmetric,
`𝔾⁻¹𝔾 = I` and `ā⁻¹ā = I`. Equivalently `𝕏 − 𝕏̂ = 𝕏(I − 𝔾⁻¹P_qqā)`. -/
theorem commutator_sub_hat_eq_l263 {G F N abar Ginv ainv : Mat d} (hN : Nᵀ = N)
    (hGG : Ginv * G = 1) (haa : ainv * abar = 1) :
    (F - abar * G) - ((G * N * Fᵀ)ᵀ - abar * (G * N * Gᵀ)) * abar =
      (F - abar * G) * Ginv * ((G - 1) - (G * N * Gᵀ - ainv) * abar) := by
  rw [transpose_sub_mul_eq_l263 hN]
  exact sub_mul_mul_eq_l263 hGG haa

/-- The form `𝕏 − 𝕏̂ = 𝕏(I − 𝔾⁻¹P_qqā)`. -/
theorem commutator_sub_hat_eq_one_sub_l263 {G F N abar Ginv : Mat d} (hN : Nᵀ = N)
    (hGG : Ginv * G = 1) :
    (F - abar * G) - ((G * N * Fᵀ)ᵀ - abar * (G * N * Gᵀ)) * abar =
      (F - abar * G) * (1 - Ginv * (G * N * Gᵀ) * abar) := by
  rw [transpose_sub_mul_eq_l263 hN]
  have h : (F - abar * G) * (1 - Ginv * (G * N * Gᵀ) * abar) =
      (F - abar * G) - (F - abar * G) * (Ginv * G) * N * Gᵀ * abar := by
    noncomm_ring
  rw [h, hGG, mul_one]

/-! ## The bound on the event `|𝔾 − I| ≤ 1/2` -/

/-- A left inverse of an element within `1/2` of the identity has norm at most `2|1|`. -/
theorem norm_le_of_mul_eq_one_l263 {R : Type*} [NormedRing R] {G Ginv : R}
    (hGG : Ginv * G = 1) (hG : ‖G - 1‖ ≤ 1 / 2) : ‖Ginv‖ ≤ 2 * ‖(1 : R)‖ := by
  have he : Ginv * (1 - G) + 1 = Ginv := by
    rw [mul_sub, mul_one, hGG]; abel
  have h1 : ‖Ginv‖ ≤ ‖Ginv‖ * ‖1 - G‖ + ‖(1 : R)‖ := by
    calc ‖Ginv‖ = ‖Ginv * (1 - G) + 1‖ := by rw [he]
      _ ≤ ‖Ginv * (1 - G)‖ + ‖(1 : R)‖ := norm_add_le _ _
      _ ≤ ‖Ginv‖ * ‖1 - G‖ + ‖(1 : R)‖ := add_le_add (norm_mul_le _ _) le_rfl
  have h2 : ‖Ginv‖ * ‖1 - G‖ ≤ ‖Ginv‖ * (1 / 2) := by
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
  linarith

/-- The norm of the right side of `commutator_sub_hat_eq_l263`. -/
theorem norm_mul_mul_sub_le_l263 {R : Type*} [NormedRing R] (X Ginv G P ainv abar : R) :
    ‖X * Ginv * ((G - 1) - (P - ainv) * abar)‖ ≤
      ‖X‖ * ‖Ginv‖ * (‖G - 1‖ + ‖P - ainv‖ * ‖abar‖) := by
  have h2 : ‖(G - 1) - (P - ainv) * abar‖ ≤ ‖G - 1‖ + ‖P - ainv‖ * ‖abar‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  calc ‖X * Ginv * ((G - 1) - (P - ainv) * abar)‖
      ≤ ‖X * Ginv‖ * ‖(G - 1) - (P - ainv) * abar‖ := norm_mul_le _ _
    _ ≤ (‖X‖ * ‖Ginv‖) * (‖G - 1‖ + ‖P - ainv‖ * ‖abar‖) :=
        mul_le_mul (norm_mul_le _ _) h2 (norm_nonneg _) (by positivity)

/-- **The quadratic error on the event `|𝔾 − I| ≤ 1/2`**, in any normed ring (for `Mat d`, any
submultiplicative matrix norm): `|𝕏 − 𝕏̂| ≤ 2|I| |𝕏| (|𝔾 − I| + |P_qq − ā⁻¹| |ā|)`, where
`𝕏 − 𝕏̂ = X − X N Gt ā` as in `sub_mul_mul_eq_l263`. -/
theorem norm_sub_hat_le_l263 {R : Type*} [NormedRing R] {X G Ginv N Gt abar ainv : R}
    (hGG : Ginv * G = 1) (haa : ainv * abar = 1) (hG : ‖G - 1‖ ≤ 1 / 2) :
    ‖X - X * N * Gt * abar‖ ≤
      2 * ‖(1 : R)‖ * ‖X‖ * (‖G - 1‖ + ‖G * N * Gt - ainv‖ * ‖abar‖) := by
  rw [sub_mul_mul_eq_l263 hGG haa]
  have hinv := norm_le_of_mul_eq_one_l263 hGG hG
  refine (norm_mul_mul_sub_le_l263 X Ginv G (G * N * Gt) ainv abar).trans ?_
  have h0 : 0 ≤ ‖G - 1‖ + ‖G * N * Gt - ainv‖ * ‖abar‖ := by positivity
  calc ‖X‖ * ‖Ginv‖ * (‖G - 1‖ + ‖G * N * Gt - ainv‖ * ‖abar‖)
      ≤ ‖X‖ * (2 * ‖(1 : R)‖) * (‖G - 1‖ + ‖G * N * Gt - ainv‖ * ‖abar‖) := by
        gcongr
    _ = 2 * ‖(1 : R)‖ * ‖X‖ * (‖G - 1‖ + ‖G * N * Gt - ainv‖ * ‖abar‖) := by ring

end QSH
