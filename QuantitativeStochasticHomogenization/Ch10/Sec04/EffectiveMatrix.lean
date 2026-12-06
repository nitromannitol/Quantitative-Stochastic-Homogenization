import QuantitativeStochasticHomogenization.Ch10.Sec04.Statements

/-!
# Section 10.4: the matrix `ā` of Lemma 10.17 in the statement of Theorem 10.20

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, (10.63).

The matrix `ā` of Theorem 10.20 is any matrix with
`IsEffectiveMatrix P ā`: the quadratic form `(p, q) ↦ ½ (p, q)·Ā (p, q)` variationally represents
`p ↦ ā p` (Definition 10.2). By `lemma_10_17_holds` such a matrix exists; here we record its facts.

* `effectiveMatrix_unique`: there is at most one such matrix (Definition 10.2 determines `φ`).
* `exists_effectiveMatrix_bounds`: `|ξ|² ≤ ξ·āξ` and `|āξ| ≤ C |ξ|` with `C` depending only on
  `d` and `Λ`, by uniqueness and Lemma 10.17.
* `blockMatVecMul_effective_eq` (10.63): `Ā (e, ā e) = (ā e, e)`, by differentiating the minimality
  properties of the variational representation in `q` and in `p` (`blockQuad_stationary`).
* `effectiveMeanVec_neg_eq` and `blockMatVecMul_effective_effectiveMeanVec`: for `X_e = -(e, ā e)`
  and `X* = 0` the constant of Section 10.4 is `S(X_e, 0) = (e, ā e)` (the limit of the averages
  `A*(□_m)⁻¹·0 - X_e`), and `Ā S(X_e, 0) = (ā e, e) = -Ā X_e`, which is the flux limit
  `X* - Ā X_e` of Lemma 10.10. Hence `½ (π₁ S + π₂ ĀS) = e` and `½ (π₂ S + π₁ ĀS) = ā e`,
  which identify the limits of the gradient and flux averages in (10.64)-(10.66).
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockVecDot blockMatVecMul IsSymmetricBlockMat
  blockMatVecMul_add blockMatVecMul_smul blockVecDot_add_left blockVecDot_add_right
  blockVecDot_smul_left blockVecDot_smul_right)

variable {d : ℕ} {Λ : ℝ}

/-- The matrix `ā` of Lemma 10.17 for a law `P`: the quadratic form `(p, q) ↦ ½ (p, q)·Ā (p, q)`
variationally represents `p ↦ ā p` in the sense of Definition 10.2. This is the hypothesis on `ā` in
`theorem_10_20_statement`. -/
def IsEffectiveMatrix (P : Measure (GeneralCoefficientField d Λ)) (abar : Mat d) : Prop :=
  VariationallyRepresents
    (fun p q : Vec d => (1 / 2 : ℝ) * blockVecDot (p, q)
      (blockMatVecMul (effectiveBlockMatrix P) (p, q)))
    (fun p => abar.mulVec p)

/-- **Uniqueness in Lemma 10.17**: two matrices variationally represented by the same quadratic
form `½ X·ĀX` are equal, since `F(p, q) = p·q` holds exactly for `q = ā p`. -/
theorem effectiveMatrix_unique {P : Measure (GeneralCoefficientField d Λ)} {abar abar' : Mat d}
    (h : IsEffectiveMatrix P abar) (h' : IsEffectiveMatrix P abar') : abar = abar' := by
  have hv : ∀ p : Vec d, abar.mulVec p = abar'.mulVec p := fun p =>
    (h'.2.2 p (abar.mulVec p)).1 ((h.2.2 p (abar.mulVec p)).2 rfl)
  exact Matrix.toLin'.injective (LinearMap.ext hv)

/-- **Lemma 10.17, bounds**: there is `C(d, Λ) < ∞` such that every matrix `ā` represented by
`½ X·ĀX` (`IsEffectiveMatrix`) satisfies `|ξ|² ≤ ξ·āξ` and `|āξ| ≤ C |ξ|`, by `lemma_10_17_holds`
and `effectiveMatrix_unique`. -/
theorem exists_effectiveMatrix_bounds (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ abar : Mat d, IsEffectiveMatrix P abar →
        (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (abar.mulVec ξ)) ∧
          ∀ ξ : Vec d, euclideanNorm (abar.mulVec ξ) ≤ C * euclideanNorm ξ := by
  obtain ⟨C, hC, h⟩ := lemma_10_17_holds d Λ
  refine ⟨C, hC, fun P hP abar hrep => ?_⟩
  obtain ⟨a, h1, h2, ha⟩ := h P hP
  obtain rfl := effectiveMatrix_unique (P := P) ha hrep
  exact ⟨h1, h2⟩

/-- A vector is determined by its scalar products with all vectors. -/
theorem eq_of_forall_dot_eq {x y : Vec d} (h : ∀ w : Vec d, dot w x = dot w y) : x = y := by
  by_contra hne
  have hpos := euclideanSq_pos_of_ne_zero (sub_ne_zero.2 hne)
  have h0 := h (x - y)
  have h1 := dot_sub_right_vec (x - y) x y
  unfold euclideanSq at hpos
  linarith

/-- **First-order condition for a symmetric block matrix**: if
`½ X₀·AX₀ + t L ≤ ½ (X₀ + t v)·A(X₀ + t v)` for every `t ∈ ℝ`, then `v·AX₀ = L`. -/
theorem blockQuad_stationary {A : _root_.Homogenization.BlockMat d} (hA : IsSymmetricBlockMat A)
    (X₀ v : BlockVec d) (L : ℝ)
    (h : ∀ t : ℝ, (1 / 2 : ℝ) * blockVecDot X₀ (blockMatVecMul A X₀) + t * L ≤
      (1 / 2 : ℝ) * blockVecDot (X₀ + t • v) (blockMatVecMul A (X₀ + t • v))) :
    blockVecDot v (blockMatVecMul A X₀) = L := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = blockVecDot v (blockMatVecMul A X₀) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = blockVecDot v (blockMatVecMul A v) := ⟨_, rfl⟩
  have hexp : ∀ t : ℝ, blockVecDot (X₀ + t • v) (blockMatVecMul A (X₀ + t • v)) =
      blockVecDot X₀ (blockMatVecMul A X₀) + 2 * t * c + t ^ 2 * B := fun t => by
    simp only [blockMatVecMul_add, blockMatVecMul_smul, blockVecDot_add_left,
      blockVecDot_add_right, blockVecDot_smul_left, blockVecDot_smul_right]
    rw [_root_.Homogenization.blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hA X₀ v,
      ← hc, ← hB]
    ring
  by_contra hne
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c - L := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := fun h0 => hne (by rw [← hc]; linarith)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (|B| + 1)⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact inv_pos.2 (by positivity)
  have hsB : s * B ≤ 1 := by
    have h1 : s * (|B| + 1) = 1 := by
      rw [hs]
      exact inv_mul_cancel₀ (by positivity)
    nlinarith [le_abs_self B, mul_pos hs0 hs0]
  have h2 := h (-(δ * s))
  rw [hexp] at h2
  have h3 : 0 ≤ δ ^ 2 * s * (s * B / 2 - 1) := by
    have : c = δ + L := by linarith
    subst this
    nlinarith [h2]
  have h4 : δ ^ 2 * s * (s * B / 2 - 1) ≤ δ ^ 2 * s * (-1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 0 < δ ^ 2 * s := by positivity
  linarith

/-- **(10.63)**: `Ā (e, ā e) = (ā e, e)` for the matrix `ā` of Lemma 10.17. In the book,
`X_e := -(e, ā e)` and `Ā X_e = -(ā e, e)`.

By the representation, `q ↦ ½ (e, q)·Ā (e, q) - e·q` attains its minimum `0` at `q = ā e`, and
`p ↦ ½ (p, ā e)·Ā (p, ā e) - p·ā e` attains its minimum at `p = e`; differentiating in `q` and in
`p` gives the second and the first component of `Ā (e, ā e)` (`blockQuad_stationary`). -/
theorem blockMatVecMul_effective_eq {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {abar : Mat d} (hrep : IsEffectiveMatrix P abar) (e : Vec d) :
    blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e) = (abar.mulVec e, e) := by
  obtain ⟨C, -, hC⟩ := exists_effective_bounds d Λ
  have hsym : IsSymmetricBlockMat (effectiveBlockMatrix P) := (hC P hP).1
  obtain ⟨-, hge, heq⟩ := hrep
  have hF : (1 / 2 : ℝ) * blockVecDot (e, abar.mulVec e)
      (blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e)) = dot e (abar.mulVec e) :=
    (heq e (abar.mulVec e)).2 rfl
  have hdot_add : ∀ x y z : Vec d, dot x (y + z) = dot x y + dot x z := fun x y z => by
    simp only [dot_eq_dotProduct_vec, dotProduct_add]
  have hdot_smul : ∀ (t : ℝ) (x y : Vec d), dot x (t • y) = t * dot x y := fun t x y => by
    simp only [dot_eq_dotProduct_vec, dotProduct_smul, smul_eq_mul]
  have hdot_add' : ∀ x y z : Vec d, dot (x + y) z = dot x z + dot y z := fun x y z => by
    simp only [dot_eq_dotProduct_vec, add_dotProduct]
  have hdot_smul' : ∀ (t : ℝ) (x y : Vec d), dot (t • x) y = t * dot x y := fun t x y => by
    simp only [dot_eq_dotProduct_vec, smul_dotProduct, smul_eq_mul]
  have hdot0 : ∀ x : Vec d, dot x 0 = 0 := fun x => by
    simp only [dot_eq_dotProduct_vec, dotProduct_zero]
  refine Prod.ext ?_ ?_
  · -- the first component: minimality in `p`
    refine eq_of_forall_dot_eq fun w => ?_
    have h := blockQuad_stationary hsym (e, abar.mulVec e) (w, 0) (dot w (abar.mulVec e))
      fun t => by
        have hs : ((e, abar.mulVec e) + t • ((w, 0) : BlockVec d) : BlockVec d) =
            (e + t • w, abar.mulVec e) := Prod.ext (by simp) (by simp)
        rw [hs]
        have h1 := hge (e + t • w) (abar.mulVec e)
        have h2 : dot (e + t • w) (abar.mulVec e) =
            dot e (abar.mulVec e) + t * dot w (abar.mulVec e) := by
          rw [hdot_add', hdot_smul']
        change _ ≤ (1 / 2 : ℝ) * blockVecDot (e + t • w, abar.mulVec e)
          (blockMatVecMul (effectiveBlockMatrix P) (e + t • w, abar.mulVec e))
        linarith
    have h' : blockVecDot (w, (0 : Vec d)) (blockMatVecMul (effectiveBlockMatrix P)
        (e, abar.mulVec e)) =
        dot w (blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e)).1 +
          dot 0 (blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e)).2 := rfl
    rw [h', dot_zero_left_vec, add_zero] at h
    exact h
  · -- the second component: minimality in `q`
    refine eq_of_forall_dot_eq fun w => ?_
    have h := blockQuad_stationary hsym (e, abar.mulVec e) (0, w) (dot e w) fun t => by
      have hs : ((e, abar.mulVec e) + t • (((0 : Vec d), w) : BlockVec d) : BlockVec d) =
          (e, abar.mulVec e + t • w) := Prod.ext (by simp) (by simp)
      rw [hs]
      have h1 := hge e (abar.mulVec e + t • w)
      have h2 : dot e (abar.mulVec e + t • w) = dot e (abar.mulVec e) + t * dot e w := by
        rw [hdot_add, hdot_smul]
      change _ ≤ (1 / 2 : ℝ) * blockVecDot (e, abar.mulVec e + t • w)
        (blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e + t • w))
      linarith
    have h' : blockVecDot ((0 : Vec d), w) (blockMatVecMul (effectiveBlockMatrix P)
        (e, abar.mulVec e)) =
        dot 0 (blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e)).1 +
          dot w (blockMatVecMul (effectiveBlockMatrix P) (e, abar.mulVec e)).2 := rfl
    rw [h', dot_zero_left_vec, zero_add] at h
    exact h.trans (dot_comm_vec e w)

/-- For `X_e = -(e, ā e)` and `X* = 0`, the constant `S(X_e, 0)` of Section 10.4 is `(e, ā e)`:
`S(X, 0) = Ā⁻¹ 0 - X = -X`. -/
theorem effectiveMeanVec_neg_eq (P : Measure (GeneralCoefficientField d Λ)) (abar : Mat d)
    (e : Vec d) :
    effectiveMeanVec P (-(e, abar.mulVec e)) 0 = (e, abar.mulVec e) := by
  have h0 : blockMatVecMul (_root_.Homogenization.Book.Ch02.blockMatInv (effectiveBlockMatrix P))
      (0 : BlockVec d) = 0 := by
    simpa using blockMatVecMul_smul
      (_root_.Homogenization.Book.Ch02.blockMatInv (effectiveBlockMatrix P)) 0 (0 : BlockVec d)
  unfold effectiveMeanVec
  rw [h0, zero_sub, neg_neg]

/-- (10.63) in the form used for the correctors: `Ā S(X_e, 0) = (ā e, e)` for `X_e = -(e, ā e)`
(equivalently `Ā X_e = -(ā e, e)`, and `0 - Ā X_e = Ā S(X_e, 0)`). -/
theorem blockMatVecMul_effective_effectiveMeanVec {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {abar : Mat d} (hrep : IsEffectiveMatrix P abar) (e : Vec d) :
    blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P (-(e, abar.mulVec e)) 0) =
      (abar.mulVec e, e) := by
  rw [effectiveMeanVec_neg_eq]
  exact blockMatVecMul_effective_eq hP hrep e

end QSH
