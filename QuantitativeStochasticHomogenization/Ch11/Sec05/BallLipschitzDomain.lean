import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Euclidean balls are Lipschitz domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Definition B.1, used in Proposition 11.14: the Euclidean ball `B_r(z)`, `r > 0`, is a Lipschitz
domain (`isLipschitzDomain_ball`).

Near a boundary point `x`, let `u = (x - z) / r` and let `Q` be the Householder reflection
`I - 2 v vᵀ / |v|²`, `v = u + e_i`, which is orthogonal and sends `u` to `-e_i`. In the coordinates
`Q (y - z)`, the ball is the region above the graph of the `1`-Lipschitz function
`w ↦ (Q z)_i - √(r² - |w - (Q z)'|²)`, on the neighborhood where the `ℓ¹` norm of the horizontal
coordinates is below `r / 2` and the vertical coordinate is negative.
-/

open Set
open scoped Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

namespace BallChart

/-- The Householder reflection `I - 2 v vᵀ / |v|²` (the identity when `v = 0`). -/
def householder (v : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 / dot v v) • Matrix.vecMulVec v v

private theorem dot_add_right (u v w : Vec d) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_comm (u v : Vec d) : dot u v = dot v u := by
  simp [dot, mul_comm]

private theorem dot_unitVector_right (i : Fin d) (q : Vec d) : dot q (unitVector i) = q i := by
  simp [dot, unitVector, Pi.single_apply]

private theorem householder_mulVec (v y : Vec d) :
    householder v *ᵥ y = y - (2 / dot v v * dot v y) • v := by
  rw [householder, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  ext a
  simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_eq_mul, dot, dotProduct]
  ring

private theorem householder_mul_self (v : Vec d) : householder v * householder v = 1 := by
  by_cases hv : dot v v = 0
  · simp [householder, hv]
  · have h : Matrix.vecMulVec v v * Matrix.vecMulVec v v = dot v v • Matrix.vecMulVec v v := by
      rw [Matrix.vecMulVec_mul_vecMulVec]
      ext a b
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
      simp only [Pi.smul_apply, smul_eq_mul, dot]
      ring
    rw [householder]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, h]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring

private theorem householder_mem (v : Vec d) :
    householder v ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hsymm : (householder v)ᵀ = householder v := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rfl
    · simp [householder, Matrix.vecMulVec, mul_comm, hab, Ne.symm hab]
  rw [hsymm]
  exact householder_mul_self v

/-- The Householder reflection of `u + e_i` sends a unit vector `u` to `-e_i`. -/
theorem householder_mulVec_unit (i : Fin d) {u : Vec d} (hu : dot u u = 1) :
    householder (u + unitVector i) *ᵥ u = -unitVector i := by
  obtain ⟨v, hv⟩ : ∃ v, v = u + unitVector i := ⟨_, rfl⟩
  rw [← hv]
  have hvi : v i = u i + 1 := by simp [hv, unitVector]
  have hvu : dot v u = 1 + u i := by
    rw [dot_comm, hv, dot_add_right, hu, dot_unitVector_right]
  have hvv : dot v v = 2 * dot v u := by
    have : dot v v = dot v u + dot v (unitVector i) := by rw [← dot_add_right, ← hv]
    rw [this, dot_unitVector_right, hvi, hvu]
    ring
  rw [householder_mulVec]
  by_cases h0 : dot v v = 0
  · have hv0 : v = 0 := by
      have hsum : ∑ j, v j * v j = 0 := h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).1 hsum
      ext j
      exact mul_self_eq_zero.1 (this j (Finset.mem_univ j))
    have hu' : u = -unitVector i := by
      rw [hv0] at hv
      exact eq_neg_of_add_eq_zero_left hv.symm
    rw [h0] at *
    simpa using hu'
  · have hne : dot v u ≠ 0 := fun h => h0 (by rw [hvv, h]; ring)
    have : 2 / dot v v * dot v u = 1 := by
      rw [hvv]
      field_simp
    rw [this, one_smul, hv]
    abel

private theorem euclideanSq_mulVec_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    euclideanSq (Q *ᵥ v) = euclideanSq v := by
  unfold euclideanSq dot
  change (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.vecMul_one]

private theorem euclideanSq_nonneg (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem euclideanSq_smul (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp [euclideanSq, dot, Finset.mul_sum, sq, mul_mul_mul_comm]

private theorem mem_ball_iff {z y : Vec d} {r : ℝ} (hr : 0 < r) :
    y ∈ ball z r ↔ euclideanSq (y - z) < r ^ 2 := by
  simp only [ball, mem_ofPred_eq, euclideanNorm]
  exact Real.sqrt_lt' hr

private theorem continuous_euclideanSq_sub (z : Vec d) :
    Continuous fun y : Vec d => euclideanSq (y - z) := by
  unfold euclideanSq dot
  fun_prop

private theorem isOpen_ball (z : Vec d) (r : ℝ) : IsOpen (ball z r) := by
  have h : ball z r = {y | euclideanNorm (y - z) < r} := rfl
  rw [h]
  exact isOpen_lt ((continuous_euclideanSq_sub z).sqrt) continuous_const

private theorem isConnected_ball (z : Vec d) {r : ℝ} (hr : 0 < r) : IsConnected (ball z r) := by
  have hz : z ∈ ball z r := by
    rw [mem_ball_iff hr, sub_self]
    simpa [euclideanSq, dot] using pow_pos hr 2
  have hstar : StarConvex ℝ z (ball z r) := fun y hy a b ha hb hab => by
    rw [mem_ball_iff hr]
    have h : a • z + b • y - z = b • (y - z) := by
      obtain rfl : a = 1 - b := by linarith
      module
    rw [h, euclideanSq_smul]
    have h1 := (mem_ball_iff hr).1 hy
    have h2 := euclideanSq_nonneg (y - z)
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    calc b ^ 2 * euclideanSq (y - z) ≤ 1 * euclideanSq (y - z) :=
          mul_le_mul_of_nonneg_right hb2 h2
      _ < r ^ 2 := by rw [one_mul]; exact h1
  exact (hstar.isPathConnected hz).isConnected

/-- A boundary point of the ball lies on the sphere. -/
theorem euclideanSq_eq_of_mem_frontier {z x : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ frontier (ball z r)) : euclideanSq (x - z) = r ^ 2 := by
  have hcl : closure (ball z r) ⊆ {y | euclideanSq (y - z) ≤ r ^ 2} :=
    closure_minimal (fun y hy => ((mem_ball_iff hr).1 hy).le)
      (isClosed_le (continuous_euclideanSq_sub z) continuous_const)
  have h1 : euclideanSq (x - z) ≤ r ^ 2 := hcl hx.1
  have h2 : x ∉ ball z r := by
    have := hx.2
    rwa [(isOpen_ball z r).interior_eq] at this
  exact le_antisymm h1 (not_lt.1 fun h => h2 ((mem_ball_iff hr).2 h))

/-- The sum of squares of the horizontal coordinates. -/
def sqExcept (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) : ℝ := ∑ j, w j ^ 2

/-- The `ℓ¹` norm of the horizontal coordinates. -/
def absSum (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) : ℝ := ∑ j, |w j|

private theorem absSum_nonneg (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) : 0 ≤ absSum i w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem continuous_absSum (i : Fin d) : Continuous (absSum i) := by
  unfold absSum
  fun_prop

private theorem euclideanSq_eq (i : Fin d) (p : Vec d) :
    euclideanSq p = p i ^ 2 + sqExcept i (coordsExcept i p) := by
  unfold euclideanSq dot sqExcept coordsExcept
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp [sq]

private theorem sqExcept_le_absSum_sq (i : Fin d) (w : {j : Fin d // j ≠ i} → ℝ) :
    sqExcept i w ≤ absSum i w ^ 2 := by
  calc sqExcept i w = ∑ j, |w j| ^ 2 := by simp [sqExcept]
    _ ≤ ∑ j, |w j| * absSum i w := Finset.sum_le_sum fun j _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)) (abs_nonneg _)
    _ = absSum i w ^ 2 := by rw [← Finset.sum_mul, sq]; rfl

private theorem abs_sqExcept_sub_le (i : Fin d) (a b : {j : Fin d // j ≠ i} → ℝ) {D : ℝ}
    (hD : ∀ j, |a j - b j| ≤ D) :
    |sqExcept i a - sqExcept i b| ≤ D * (absSum i a + absSum i b) := by
  calc |sqExcept i a - sqExcept i b| = |∑ j, (a j - b j) * (a j + b j)| := by
        simp only [sqExcept, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
    _ ≤ ∑ j, |(a j - b j) * (a j + b j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, D * (|a j| + |b j|) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hD j) (abs_add_le _ _) (abs_nonneg _)
          ((abs_nonneg _).trans (hD j))
    _ = D * (absSum i a + absSum i b) := by
        rw [absSum, absSum, ← Finset.sum_add_distrib, Finset.mul_sum]

private theorem abs_sqrt_sub_sqrt_mul_le {r A B : ℝ} (hr : 0 < r) (hA : r ^ 2 / 4 ≤ A)
    (hB : r ^ 2 / 4 ≤ B) : |√A - √B| * r ≤ |A - B| := by
  have hA0 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have ha : r / 2 ≤ √A := (Real.le_sqrt (by positivity) hA0).2 (by nlinarith)
  have hb : r / 2 ≤ √B := (Real.le_sqrt (by positivity) hB0).2 (by nlinarith)
  have h : A - B = (√A - √B) * (√A + √B) := by
    have h1 := Real.mul_self_sqrt hA0
    have h2 := Real.mul_self_sqrt hB0
    nlinarith
  rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √A + √B)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private theorem sq_add_lt_iff {t s r : ℝ} (ht : t < 0) :
    t ^ 2 + s < r ^ 2 ↔ -√(r ^ 2 - s) < t := by
  rw [neg_lt, Real.lt_sqrt (neg_nonneg.2 ht.le), neg_sq]
  constructor <;> intro h <;> linarith

/-- **The chart of the ball.** For `Q` orthogonal, the ball `B_r(z)` is, in a neighborhood `N`
of the points with `Q (y - z) = -r e_i`, the region above the graph of a `1`-Lipschitz function of
the horizontal coordinates. -/
theorem exists_chart {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    ∃ (N : Set (Vec d)) (W : Set ({j : Fin d // j ≠ i} → ℝ))
      (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ),
      IsOpen N ∧ IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
      LipschitzOnWith 1 γ W ∧
      ball z r ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} ∧
      ∀ y, Q *ᵥ (y - z) = (-r) • unitVector i → y ∈ N := by
  have hQc : Continuous fun y : Vec d => Q *ᵥ (y - z) :=
    continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
  have hQy : ∀ y : Vec d, Q *ᵥ y = Q *ᵥ (y - z) + Q *ᵥ z := fun y => by
    rw [← Matrix.mulVec_add, sub_add_cancel]
  have hw : ∀ y : Vec d, coordsExcept i (Q *ᵥ y) - coordsExcept i (Q *ᵥ z) =
      coordsExcept i (Q *ᵥ (y - z)) := fun y => by
    ext j
    simp [coordsExcept, Matrix.mulVec_sub]
  have hiff : ∀ y : Vec d, absSum i (coordsExcept i (Q *ᵥ (y - z))) < r / 2 →
      (Q *ᵥ (y - z)) i < 0 → (y ∈ ball z r ↔
        -√(r ^ 2 - sqExcept i (coordsExcept i (Q *ᵥ (y - z)))) < (Q *ᵥ (y - z)) i) := by
    intro y hT hp
    rw [mem_ball_iff hr, ← euclideanSq_mulVec_of_mem_orthogonalGroup hQ (y - z),
      euclideanSq_eq i, sq_add_lt_iff hp]
  refine ⟨{y | absSum i (coordsExcept i (Q *ᵥ (y - z))) < r / 2 ∧ (Q *ᵥ (y - z)) i < 0},
    {w | absSum i (w - coordsExcept i (Q *ᵥ z)) < r / 2},
    fun w => (Q *ᵥ z) i - √(r ^ 2 - sqExcept i (w - coordsExcept i (Q *ᵥ z))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt ((continuous_absSum i).comp ((continuous_coordsExcept i).comp hQc))
      continuous_const).inter
      (isOpen_lt ((continuous_apply i).comp hQc) continuous_const)
  · exact isOpen_lt ((continuous_absSum i).comp (continuous_id.sub continuous_const))
      continuous_const
  · intro y hy
    show absSum i (coordsExcept i (Q *ᵥ y) - coordsExcept i (Q *ᵥ z)) < r / 2
    rw [hw]
    exact hy.1
  · refine LipschitzOnWith.of_dist_le_mul fun w₁ h₁ w₂ h₂ => ?_
    have hA : ∀ w : {j : Fin d // j ≠ i} → ℝ, absSum i (w - coordsExcept i (Q *ᵥ z)) < r / 2 →
        r ^ 2 / 4 ≤ r ^ 2 - sqExcept i (w - coordsExcept i (Q *ᵥ z)) := fun w hw' => by
      have h1 := sqExcept_le_absSum_sq i (w - coordsExcept i (Q *ᵥ z))
      have h2 : absSum i (w - coordsExcept i (Q *ᵥ z)) ^ 2 ≤ (r / 2) ^ 2 :=
        pow_le_pow_left₀ (absSum_nonneg _ _) hw'.le 2
      nlinarith
    have hD : ∀ j, |(w₁ - coordsExcept i (Q *ᵥ z)) j - (w₂ - coordsExcept i (Q *ᵥ z)) j| ≤
        dist w₁ w₂ := fun j => by
      have := dist_le_pi_dist w₁ w₂ j
      rw [Real.dist_eq] at this
      simpa using this
    have h3 := abs_sqExcept_sub_le i _ _ hD
    have h4 := abs_sqrt_sub_sqrt_mul_le hr (hA w₁ h₁) (hA w₂ h₂)
    have h5 : |(r ^ 2 - sqExcept i (w₁ - coordsExcept i (Q *ᵥ z))) -
        (r ^ 2 - sqExcept i (w₂ - coordsExcept i (Q *ᵥ z)))| ≤ dist w₁ w₂ * r := by
      have h6 : (r ^ 2 - sqExcept i (w₁ - coordsExcept i (Q *ᵥ z))) -
          (r ^ 2 - sqExcept i (w₂ - coordsExcept i (Q *ᵥ z))) =
          -(sqExcept i (w₁ - coordsExcept i (Q *ᵥ z)) -
            sqExcept i (w₂ - coordsExcept i (Q *ᵥ z))) := by ring
      rw [h6, abs_neg]
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
      have h8 : absSum i (w₁ - coordsExcept i (Q *ᵥ z)) < r / 2 := h₁
      have h9 : absSum i (w₂ - coordsExcept i (Q *ᵥ z)) < r / 2 := h₂
      linarith
    have h7 : |√(r ^ 2 - sqExcept i (w₁ - coordsExcept i (Q *ᵥ z))) -
        √(r ^ 2 - sqExcept i (w₂ - coordsExcept i (Q *ᵥ z)))| ≤ dist w₁ w₂ :=
      le_of_mul_le_mul_right (h4.trans h5) hr
    rw [Real.dist_eq]
    simp only [NNReal.coe_one, one_mul]
    rw [show (Q *ᵥ z) i - √(r ^ 2 - sqExcept i (w₁ - coordsExcept i (Q *ᵥ z))) -
        ((Q *ᵥ z) i - √(r ^ 2 - sqExcept i (w₂ - coordsExcept i (Q *ᵥ z)))) =
        -(√(r ^ 2 - sqExcept i (w₁ - coordsExcept i (Q *ᵥ z))) -
          √(r ^ 2 - sqExcept i (w₂ - coordsExcept i (Q *ᵥ z)))) by ring, abs_neg]
    exact h7
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hN⟩
      refine ⟨hN, ?_⟩
      have h := (hiff y hN.1 hN.2).1 hb
      rw [hw, hQy y, Pi.add_apply]
      linarith
    · rintro ⟨hN, hlt⟩
      refine ⟨(hiff y hN.1 hN.2).2 ?_, hN⟩
      rw [hw, hQy y, Pi.add_apply] at hlt
      linarith
  · intro y h
    have h0 : absSum i (coordsExcept i ((-r) • unitVector i)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        simp [coordsExcept, unitVector, j.2]
    rw [Set.mem_ofPred_eq, h, h0]
    refine ⟨half_pos hr, ?_⟩
    simp [unitVector, hr]

end BallChart

/-- **Balls are Lipschitz domains** (Definition B.1): the Euclidean ball `B_r(z)` with `r > 0` is
a Lipschitz domain; near a boundary point it is the region above the graph of
`w ↦ c - √(r² - |w - w₀|²)` in coordinates rotated by a Householder reflection. -/
theorem isLipschitzDomain_ball (z : Vec d) {r : ℝ} (hr : 0 < r) :
    IsLipschitzDomain (ball z r) := by
  refine ⟨BallChart.isOpen_ball z r, BallChart.isConnected_ball z hr, fun x hx => ?_⟩
  have hxs := BallChart.euclideanSq_eq_of_mem_frontier hr hx
  obtain ⟨i⟩ : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : euclideanSq (x - z) = 0 := by simp [euclideanSq, dot]
    nlinarith [pow_pos hr 2]
  obtain ⟨u, hxu⟩ : ∃ u : Vec d, u = (1 / r) • (x - z) := ⟨_, rfl⟩
  have hu : dot u u = 1 := by
    change euclideanSq u = 1
    rw [hxu, BallChart.euclideanSq_smul, hxs]
    field_simp
  have hQ := BallChart.householder_mem (u + unitVector i)
  have hQx : BallChart.householder (u + unitVector i) *ᵥ (x - z) = (-r) • unitVector i := by
    have h1 : x - z = r • u := by
      rw [hxu, smul_smul, mul_one_div_cancel hr.ne', one_smul]
    rw [h1, Matrix.mulVec_smul, BallChart.householder_mulVec_unit i hu, smul_neg, neg_smul]
  obtain ⟨N, W, γ, hNo, hWo, hmaps, hlip, hset, hmem⟩ := BallChart.exists_chart hQ i z hr
  exact ⟨N, hNo, hmem x hQx, _, hQ, i, γ, W, hWo, hmaps,
    isCkAlphaOn_zero_one_iff.2 ⟨1, hlip⟩, hset⟩

end QSH
