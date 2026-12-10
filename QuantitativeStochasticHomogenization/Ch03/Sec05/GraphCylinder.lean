import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryChartNormal

/-!
# Graph cylinders and the class `G_η` (fill F2 of the gap erratum L331-unif)

The class of domains on which Theorem 2.18 is used, with constants uniform in the domain, in the
proof of Lemma 3.31 (coord-check qa-272i §3 F2): in a chart `(Q, i)` (`Q` orthogonal, `i` the
vertical coordinate), the graph cylinder of a function `ψ` of the horizontal coordinates is
`{|(Qx)'| < a, ψ((Qx)') < (Qx)_i < ψ((Qx)') + a}`, with `(Qx)'` the coordinates of `Qx` other than
`i` and `|·|` the Euclidean norm (`graphCylinder`); the class `G_η` of side `a` consists of the
graph cylinders of the `η`-Lipschitz `ψ` with `ψ(0) = 0` (`InGraphClass`).

The rotation `Q` is part of the class: the chart of a `C^{1,γ}` domain at a boundary point
(`exists_c1HolderChartBall_fderiv_eq_zero`) rotates the normal to the direction `i`, and the
coefficient field is not rotated, so the class must contain the rotated cylinders.

* `isOpen_graphCylinder`: a graph cylinder of a continuous `ψ` is open;
* `euclideanSq_lt_of_mem_graphCylinder`: for `ψ(0) = 0` and `ψ` `η`-Lipschitz, every point of the
  cylinder has `|x|² < a² + (a(1 + η))²`.
-/

open MeasureTheory Set
open scoped Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The graph cylinder** `{|(Qx)'| < a, ψ((Qx)') < (Qx)_i < ψ((Qx)') + a}` in the chart
`(Q, i)`, with `(Qx)'` the coordinates of `Qx` other than `i` and `|(Qx)'|` their Euclidean
norm. -/
def graphCylinder (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (a : ℝ) :
    Set (Vec d) :=
  {x | ∑ k : {k : Fin d // k ≠ i}, (Q *ᵥ x) k ^ 2 < a ^ 2 ∧
    ψ (coordsExcept i (Q *ᵥ x)) < (Q *ᵥ x) i ∧ (Q *ᵥ x) i < ψ (coordsExcept i (Q *ᵥ x)) + a}

/-- **The class `G_η` of side `a`**: the graph cylinders of side `a`, in a chart `(Q, i)` with `Q`
orthogonal, of the `η`-Lipschitz functions `ψ` with `ψ(0) = 0`. -/
def InGraphClass (η a : ℝ) (W : Set (Vec d)) : Prop :=
  ∃ (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
    Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ ψ 0 = 0 ∧ LipschitzWith (Real.toNNReal η) ψ ∧
      W = graphCylinder Q i ψ a

theorem isOpen_graphCylinder (Q : Mat d) (i : Fin d) {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hψ : Continuous ψ) (a : ℝ) : IsOpen (graphCylinder Q i ψ a) := by
  have hQ : Continuous fun x : Vec d => Q *ᵥ x := continuous_const.matrix_mulVec continuous_id
  have hc : Continuous fun x : Vec d => coordsExcept i (Q *ᵥ x) :=
    (continuous_coordsExcept i).comp hQ
  have hψc : Continuous fun x : Vec d => ψ (coordsExcept i (Q *ᵥ x)) := hψ.comp hc
  have hi : Continuous fun x : Vec d => (Q *ᵥ x) i := (continuous_apply i).comp hQ
  have hs : Continuous fun x : Vec d => ∑ k : {k : Fin d // k ≠ i}, (Q *ᵥ x) k ^ 2 :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k.1).comp hQ).pow 2
  exact (isOpen_lt hs continuous_const).inter ((isOpen_lt hψc hi).inter
    (isOpen_lt hi (hψc.add continuous_const)))

/-- `|x|² = x_i² + |x'|²`. -/
theorem euclideanSq_eq_sq_add_sum_ne (i : Fin d) (x : Vec d) :
    euclideanSq x = x i ^ 2 + ∑ k : {k : Fin d // k ≠ i}, x k ^ 2 := by
  rw [euclideanSq_eq_sum_sq, Fintype.sum_eq_add_sum_subtype_ne _ i]

/-- The sup norm of `x'` is at most its Euclidean norm. -/
theorem norm_coordsExcept_le_sqrt_sum (i : Fin d) (x : Vec d) :
    ‖coordsExcept i x‖ ≤ Real.sqrt (∑ k : {k : Fin d // k ≠ i}, x k ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k : {k : Fin d // k ≠ i} => x k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- In a graph cylinder of side `a > 0`, `‖(Qx)'‖ < a` (sup norm). -/
theorem norm_coordsExcept_lt_of_mem_graphCylinder {Q : Mat d} {i : Fin d}
    {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {a : ℝ} (ha : 0 < a) {x : Vec d}
    (hx : x ∈ graphCylinder Q i ψ a) : ‖coordsExcept i (Q *ᵥ x)‖ < a := by
  refine (norm_coordsExcept_le_sqrt_sum i _).trans_lt ?_
  rw [Real.sqrt_lt' ha]
  exact hx.1

/-- **The size of a graph cylinder**: for `ψ(0) = 0`, `ψ` `η`-Lipschitz and `Q` orthogonal, every
point of the cylinder of side `a > 0` has `|x|² < a² + (a(1 + η))²`. -/
theorem euclideanSq_lt_of_mem_graphCylinder {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    (hψ0 : ψ 0 = 0) (hψ : LipschitzWith (Real.toNNReal η) ψ) {x : Vec d}
    (hx : x ∈ graphCylinder Q i ψ a) : euclideanSq x < a ^ 2 + (a * (1 + η)) ^ 2 := by
  have hn := norm_coordsExcept_lt_of_mem_graphCylinder ha hx
  have hψb : |ψ (coordsExcept i (Q *ᵥ x))| ≤ η * a := by
    have h := hψ.dist_le_mul (coordsExcept i (Q *ᵥ x)) 0
    rw [hψ0, Real.dist_eq, sub_zero, dist_zero_right, Real.coe_toNNReal _ hη] at h
    exact h.trans (mul_le_mul_of_nonneg_left hn.le hη)
  have hxi : |(Q *ᵥ x) i| < a * (1 + η) := by
    rw [abs_lt]
    obtain ⟨-, h1, h2⟩ := hx
    rw [abs_le] at hψb
    constructor <;> nlinarith
  have hsq : (Q *ᵥ x) i ^ 2 < (a * (1 + η)) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hxi (abs_nonneg _) two_ne_zero
  have e : euclideanSq x = euclideanSq (Q *ᵥ x) := by
    unfold euclideanSq
    rw [ConvexChart.dot_mulVec_self ((Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).1 hQ)]
  rw [e, euclideanSq_eq_sq_add_sum_ne i]
  linarith [hx.1]

end QSH
