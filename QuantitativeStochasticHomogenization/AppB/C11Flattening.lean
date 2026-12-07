import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.Ch01.Sec05.LinearImage
import QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import EllipticRegularity.Parabolic.SliceEstimate.WeakC1

/-!
# Flattening a `C^{1,1}` chart

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 (through Grisvard 2.4.2.5) and
Proposition B.14: the boundary of a `C^{1,1}` domain is flattened in each chart of Definition B.1.

For a chart `(Q, i, γ, W)` (`Q` orthogonal, `γ` a function of the coordinates `y' = (y_j)_{j ≠ i}`,
`C¹` on the open set `W`), the flattening map is `Φ(x) = Qx - γ((Qx)') e_i` (`chartFlatten`) and
its inverse is `Ψ(y) = Qᵀ(y + γ(y') e_i)` (`chartUnflatten`). Both are a shear composed with an
orthogonal map, so they are inverse bijections of `ℝ^d` which map the open set
`{x | (Qx)' ∈ W}` onto `{y | y' ∈ W}`, with Jacobian determinant `±1`.

* `chartFlatten_chartUnflatten`, `chartUnflatten_chartFlatten`, the open sets, continuity, the
  derivatives `hasFDerivAt_chartFlatten`, `hasFDerivAt_chartUnflatten` with the matrices
  `shearMatrix`, `det_shearMatrix`, the Lipschitz bound on the derivative
  `exists_abs_shearMatrix_sub_le`, and the change of variables `setIntegral_preimage_chartUnflatten`,
  `map_restrict_preimage_chartUnflatten` (measure preservation).
* `chartFlatten_image_inter`, `chartFlatten_image_frontier_inter`: `Φ` maps `U ∩ N` onto
  `Φ(N) ∩ {y_i > 0}` and `∂U ∩ N` onto `Φ(N) ∩ {y_i = 0}`.
* `HasWeakGradient.comp_chartUnflatten`: `u ∘ Ψ` has weak gradient `DΨᵀ (Du ∘ Ψ)` on `Φ(V)`.
* `HasWeakDivergence.comp_chartUnflatten_mulVec`: `-∇·(A∇u) = h` on `V` becomes
  `-∇·(B∇(u ∘ Ψ)) = h ∘ Ψ` on `Φ(V)`, `B = (DΦ A DΦᵀ) ∘ Ψ` (`flattenedCoefficient`), symmetric when
  `A` is.

The weak derivatives are transported with `C¹` test functions (`φ ∘ Φ` is only `C¹`):
`HasWeakDivergence.integral_of_contDiff_one` extends the weak identity to `C¹` tests by
mollification, and in the directions `j ≠ i` the term `∂_jγ(x') ∂_i χ` is handled by
`HasWeakPartialDerivative.integral_mul_comp_coordsExcept`, which approximates the continuous
function `∂_jγ` of `x'` uniformly by smooth functions (`∂_i` does not see `x'`).
-/

open MeasureTheory Set Filter Metric
open scoped Matrix NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The shear and the flattening map -/

/-- The coordinates `y ↦ (y_j)_{j ≠ i}` as a continuous linear map. -/
def coordsExceptCLM (i : Fin d) : Vec d →L[ℝ] ({j : Fin d // j ≠ i} → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.1

theorem coordsExceptCLM_apply (i : Fin d) (y : Vec d) :
    coordsExceptCLM i y = coordsExcept i y := rfl

theorem coordsExcept_single_self (i : Fin d) : coordsExcept i (Pi.single i (1 : ℝ)) = 0 := by
  ext j
  simp [coordsExcept, j.2]

/-- The shear `y ↦ y + γ(y') e_i`, with `y' = (y_j)_{j ≠ i}`. -/
def chartShear (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) : Vec d :=
  y + γ (coordsExcept i y) • Pi.single i 1

theorem coordsExcept_chartShear (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    coordsExcept i (chartShear i γ y) = coordsExcept i y :=
  coordsExcept_add_smul_single i y _

theorem chartShear_neg_chartShear (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    chartShear i (fun z => -γ z) (chartShear i γ y) = y := by
  simp only [chartShear, coordsExcept_add_smul_single]
  rw [neg_smul, add_neg_cancel_right]

theorem chartShear_chartShear_neg (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    chartShear i γ (chartShear i (fun z => -γ z) y) = y := by
  simp only [chartShear, coordsExcept_add_smul_single]
  rw [neg_smul, neg_add_cancel_right]

/-- **The flattening map** `Φ(x) = Qx - γ((Qx)') e_i` of a chart `(Q, i, γ)`. -/
def chartFlatten (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (x : Vec d) :
    Vec d :=
  chartShear i (fun z => -γ z) (Q *ᵥ x)

/-- **The inverse of the flattening map**, `Ψ(y) = Qᵀ(y + γ(y') e_i)`. -/
def chartUnflatten (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    Vec d :=
  Qᵀ *ᵥ chartShear i γ y

/-- The flat side `{y | y' ∈ W}` of a chart. -/
def chartFlatDomain (i : Fin d) (W : Set ({j : Fin d // j ≠ i} → ℝ)) : Set (Vec d) :=
  {y | coordsExcept i y ∈ W}

/-- The physical side `{x | (Qx)' ∈ W}` of a chart. -/
def chartDomain (Q : Mat d) (i : Fin d) (W : Set ({j : Fin d // j ≠ i} → ℝ)) : Set (Vec d) :=
  {x | coordsExcept i (Q *ᵥ x) ∈ W}

section Orthogonal

variable {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
include hQ

theorem orthogonal_transpose_mulVec_mulVec (v : Vec d) : Qᵀ *ᵥ (Q *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.one_mulVec]

theorem abs_det_of_mem_orthogonalGroup : |Q.det| = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.1 h with h1 | h1 <;> simp [h1]

theorem det_ne_zero_of_mem_orthogonalGroup : Q.det ≠ 0 := by
  intro h
  have := abs_det_of_mem_orthogonalGroup hQ
  rw [h, abs_zero] at this
  exact zero_ne_one this

variable (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)

theorem chartFlatten_chartUnflatten (y : Vec d) :
    chartFlatten Q i γ (chartUnflatten Q i γ y) = y := by
  rw [chartFlatten, chartUnflatten, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ,
    chartShear_neg_chartShear]

theorem chartUnflatten_chartFlatten (x : Vec d) :
    chartUnflatten Q i γ (chartFlatten Q i γ x) = x := by
  rw [chartUnflatten, chartFlatten, chartShear_chartShear_neg,
    orthogonal_transpose_mulVec_mulVec hQ]

theorem coordsExcept_mulVec_chartUnflatten (y : Vec d) :
    coordsExcept i (Q *ᵥ chartUnflatten Q i γ y) = coordsExcept i y := by
  rw [chartUnflatten, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, coordsExcept_chartShear]

/-- `Φ(S) = Ψ⁻¹(S)`. -/
theorem chartFlatten_image_eq_preimage (S : Set (Vec d)) :
    chartFlatten Q i γ '' S = chartUnflatten Q i γ ⁻¹' S :=
  congrFun (Set.image_eq_preimage_of_inverse (chartUnflatten_chartFlatten hQ i γ)
    (chartFlatten_chartUnflatten hQ i γ)) S

theorem chartUnflatten_image_preimage (S : Set (Vec d)) :
    chartUnflatten Q i γ '' (chartUnflatten Q i γ ⁻¹' S) = S :=
  image_preimage_eq_of_subset fun x _ => ⟨chartFlatten Q i γ x, chartUnflatten_chartFlatten hQ i γ x⟩

theorem mapsTo_chartUnflatten (W : Set ({j : Fin d // j ≠ i} → ℝ)) :
    MapsTo (chartUnflatten Q i γ) (chartFlatDomain i W) (chartDomain Q i W) := fun y hy => by
  show coordsExcept i (Q *ᵥ _) ∈ W
  rw [coordsExcept_mulVec_chartUnflatten hQ]
  exact hy

end Orthogonal

theorem coordsExcept_chartFlatten (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (x : Vec d) : coordsExcept i (chartFlatten Q i γ x) = coordsExcept i (Q *ᵥ x) :=
  coordsExcept_chartShear _ _ _

/-- The `i`-th coordinate of `Φ(x)` is the height `(Qx)_i - γ((Qx)')` above the graph. -/
theorem chartFlatten_apply_self (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (x : Vec d) : chartFlatten Q i γ x i = (Q *ᵥ x) i - γ (coordsExcept i (Q *ᵥ x)) := by
  simp [chartFlatten, chartShear, sub_eq_add_neg]

theorem mapsTo_chartFlatten (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (W : Set ({j : Fin d // j ≠ i} → ℝ)) :
    MapsTo (chartFlatten Q i γ) (chartDomain Q i W) (chartFlatDomain i W) := fun x hx => by
  show coordsExcept i _ ∈ W
  rw [coordsExcept_chartFlatten]
  exact hx

theorem isOpen_chartFlatDomain (i : Fin d) {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W) :
    IsOpen (chartFlatDomain i W) :=
  hW.preimage (continuous_coordsExcept i)

theorem isOpen_chartDomain (Q : Mat d) (i : Fin d) {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW : IsOpen W) : IsOpen (chartDomain Q i W) :=
  hW.preimage ((continuous_coordsExcept i).comp (continuous_const.matrix_mulVec continuous_id))

/-- **`Φ` maps `U ∩ N` onto the half-space part of `Φ(N)`.** -/
theorem chartFlatten_image_inter {U N : Set (Vec d)} {Q : Mat d} {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hUN : U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) :
    chartFlatten Q i γ '' (U ∩ N) = chartFlatten Q i γ '' N ∩ {y | 0 < y i} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hUN] at hx
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    show 0 < chartFlatten Q i γ x i
    rw [chartFlatten_apply_self]
    linarith [hx.2]
  · rintro ⟨⟨x, hxN, rfl⟩, hpos⟩
    refine ⟨x, ?_, rfl⟩
    rw [hUN]
    have : 0 < chartFlatten Q i γ x i := hpos
    rw [chartFlatten_apply_self] at this
    exact ⟨hxN, by linarith⟩

/-- **`Φ` maps `∂U ∩ N` onto the flat part `{y_i = 0}` of `Φ(N)`.** -/
theorem chartFlatten_image_frontier_inter {U N : Set (Vec d)} (hUo : IsOpen U) (hNo : IsOpen N)
    {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hγ : ContinuousOn γ W) (hNW : MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W)
    (hUN : U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) :
    chartFlatten Q i γ '' (frontier U ∩ N) = chartFlatten Q i γ '' N ∩ {y | y i = 0} := by
  rw [frontier_inter_eq_graph_of_continuousOn hUo hNo hQ hγ hNW hUN]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    show chartFlatten Q i γ x i = 0
    rw [chartFlatten_apply_self, hx.2, sub_self]
  · rintro ⟨⟨x, hxN, rfl⟩, h0⟩
    have : chartFlatten Q i γ x i = 0 := h0
    rw [chartFlatten_apply_self] at this
    exact ⟨x, ⟨hxN, by linarith⟩, rfl⟩

/-! ## Continuity and derivatives -/

theorem continuousOn_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : ContinuousOn γ W) :
    ContinuousOn (chartShear i γ) (chartFlatDomain i W) :=
  continuousOn_id.add ((hγ.comp (continuous_coordsExcept i).continuousOn fun _ hy => hy).smul
    continuousOn_const)

theorem continuousOn_chartFlatten (Q : Mat d) {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : ContinuousOn γ W) :
    ContinuousOn (chartFlatten Q i γ) (chartDomain Q i W) :=
  (continuousOn_chartShear hγ.neg).comp
    (continuous_const.matrix_mulVec continuous_id).continuousOn fun _ hx => hx

theorem continuousOn_chartUnflatten (Q : Mat d) {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : ContinuousOn γ W) :
    ContinuousOn (chartUnflatten Q i γ) (chartFlatDomain i W) :=
  (continuous_const.matrix_mulVec continuous_id).comp_continuousOn (continuousOn_chartShear hγ)

/-- The matrix `1 + e_i ⊗ (ℓ ∘ (·)')` of a shear, for a linear form `ℓ` of `y'`. -/
def shearMatrixOf (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) : Mat d :=
  1 + Matrix.of fun a b => if a = i then ℓ (coordsExcept i (Pi.single b 1)) else 0

/-- **The Jacobian matrix of `chartShear i γ` at `y`.** -/
def shearMatrix (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) : Mat d :=
  shearMatrixOf i (fderiv ℝ γ (coordsExcept i y))

theorem shearMatrixOf_mulVec (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) (v : Vec d) :
    shearMatrixOf i ℓ *ᵥ v = v + ℓ (coordsExcept i v) • Pi.single i 1 := by
  rw [shearMatrixOf, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  funext a
  have hℓ : ℓ (coordsExcept i v) = ∑ b, v b * ℓ (coordsExcept i (Pi.single b 1)) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [← coordsExceptCLM_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (Pi.single b (v b) : Vec d) = v b • Pi.single b 1 by
      ext c; by_cases hc : c = b
      · subst hc; simp
      · simp [hc], map_smul, map_smul, smul_eq_mul,
      coordsExceptCLM_apply]
  by_cases ha : a = i
  · subst ha
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, hℓ]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  · simp [Matrix.mulVec, dotProduct, ha]

theorem shearMatrixOf_transpose_mulVec_apply (i : Fin d)
    (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) (w : Vec d) (k : Fin d) :
    ((shearMatrixOf i ℓ)ᵀ *ᵥ w) k = w k + ℓ (coordsExcept i (Pi.single k 1)) * w i := by
  simp [shearMatrixOf, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.one_apply,
    add_mul, Finset.sum_add_distrib]

theorem det_shearMatrixOf (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) :
    (shearMatrixOf i ℓ).det = 1 := by
  have h : (Matrix.of fun a b => if a = i then ℓ (coordsExcept i (Pi.single b 1)) else 0 :
      Mat d) = Matrix.replicateCol (Fin 1) (Pi.single i (1 : ℝ) : Vec d) *
        Matrix.replicateRow (Fin 1) (fun b => ℓ (coordsExcept i (Pi.single b 1))) := by
    ext a b
    by_cases ha : a = i
    · subst ha; simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, ha]
  rw [shearMatrixOf, h, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp [Matrix.mul_apply, Pi.single_apply, coordsExcept_single_self]

/-- **The Jacobian determinant of a shear is `1`.** -/
theorem det_shearMatrix (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    (shearMatrix i γ y).det = 1 :=
  det_shearMatrixOf i _

theorem shearMatrixOf_mulVec_neg (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ)
    (v : Vec d) : shearMatrixOf i ℓ *ᵥ (shearMatrixOf i (-ℓ) *ᵥ v) = v := by
  rw [shearMatrixOf_mulVec, shearMatrixOf_mulVec, coordsExcept_add_smul_single]
  simp

theorem shearMatrixOf_mul_neg (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) :
    shearMatrixOf i ℓ * shearMatrixOf i (-ℓ) = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    shearMatrixOf_mulVec_neg, Matrix.toLin'_one, LinearMap.id_apply]

theorem shearMatrixOf_neg_mul (i : Fin d) (ℓ : ({j : Fin d // j ≠ i} → ℝ) →L[ℝ] ℝ) :
    shearMatrixOf i (-ℓ) * shearMatrixOf i ℓ = 1 := by
  simpa using shearMatrixOf_mul_neg i (-ℓ)

/-- The Jacobian of the shear by `-γ` is the inverse of that of the shear by `γ`. -/
theorem shearMatrix_neg (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    shearMatrix i (fun z => -γ z) y = shearMatrixOf i (-fderiv ℝ γ (coordsExcept i y)) := by
  rw [shearMatrix, show fderiv ℝ (fun z => -γ z) (coordsExcept i y) =
    -fderiv ℝ γ (coordsExcept i y) from fderiv_neg]

theorem shearMatrix_chartShear (i : Fin d) (γ γ' : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (y : Vec d) : shearMatrix i γ (chartShear i γ' y) = shearMatrix i γ y := by
  rw [shearMatrix, shearMatrix, coordsExcept_chartShear]

theorem det_toLin'_toContinuousLinearMap (M : Mat d) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).det = M.det := by
  simp [ContinuousLinearMap.det, LinearMap.det_toLin']

theorem hasFDerivAt_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {y : Vec d}
    (hγ : DifferentiableAt ℝ γ (coordsExcept i y)) :
    HasFDerivAt (chartShear i γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (shearMatrix i γ y))) y := by
  have h1 : HasFDerivAt (fun y => γ (coordsExcept i y))
      ((fderiv ℝ γ (coordsExcept i y)).comp (coordsExceptCLM i)) y :=
    hγ.hasFDerivAt.comp y (coordsExceptCLM i).hasFDerivAt
  have h2 := (hasFDerivAt_id y).add (h1.smul_const (Pi.single i (1 : ℝ)))
  refine h2.congr_fderiv ?_
  ext1 v
  simp [shearMatrix, shearMatrixOf_mulVec, coordsExceptCLM_apply]

theorem contDiffAt_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {y : Vec d}
    (hγ : ContDiffAt ℝ 1 γ (coordsExcept i y)) : ContDiffAt ℝ 1 (chartShear i γ) y :=
  contDiffAt_id.add ((hγ.comp y (coordsExceptCLM i).contDiff.contDiffAt).smul contDiffAt_const)

theorem hasFDerivAt_chartUnflatten (Q : Mat d) {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {y : Vec d} (hγ : DifferentiableAt ℝ γ (coordsExcept i y)) :
    HasFDerivAt (chartUnflatten Q i γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Qᵀ * shearMatrix i γ y))) y := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toLin' Qᵀ)).hasFDerivAt.comp y
    (hasFDerivAt_chartShear hγ)
  refine h.congr_fderiv ?_
  ext1 v
  simp [Matrix.mulVec_mulVec]

theorem hasFDerivAt_chartFlatten (Q : Mat d) {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {x : Vec d} (hγ : DifferentiableAt ℝ γ (coordsExcept i (Q *ᵥ x))) :
    HasFDerivAt (chartFlatten Q i γ)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (shearMatrix i (fun z => -γ z) (Q *ᵥ x) * Q))) x := by
  have h := (hasFDerivAt_chartShear hγ.neg).comp x
    (LinearMap.toContinuousLinearMap (Matrix.toLin' Q)).hasFDerivAt
  refine h.congr_fderiv ?_
  ext1 v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  rfl

theorem contDiffAt_chartFlatten (Q : Mat d) {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {x : Vec d} (hγ : ContDiffAt ℝ 1 γ (coordsExcept i (Q *ᵥ x))) :
    ContDiffAt ℝ 1 (chartFlatten Q i γ) x :=
  (contDiffAt_chartShear hγ.neg).comp x
    (LinearMap.toContinuousLinearMap (Matrix.toLin' Q)).contDiff.contDiffAt

/-- **The derivative of the shear is Lipschitz** (`∇γ` is Lipschitz on `W`): every entry of the
Jacobian matrix is `C`-Lipschitz on `{y' ∈ W}`. -/
theorem exists_abs_shearMatrix_sub_le {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hγ : IsCkAlphaOn 1 1 γ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ chartFlatDomain i W, ∀ z ∈ chartFlatDomain i W, ∀ a b : Fin d,
      |shearMatrix i γ y a b - shearMatrix i γ z a b| ≤ C * ‖y - z‖ := by
  obtain ⟨-, C, hC⟩ := hγ
  have hL : LipschitzOnWith C (iteratedFDeriv ℝ 1 γ) W := holderOnWith_one.1 hC
  refine ⟨C, C.2, fun y hy z hz a b => ?_⟩
  set v : {j : Fin d // j ≠ i} → ℝ := coordsExcept i (Pi.single b 1)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [v, coordsExcept, Pi.single_apply]
    split_ifs <;> simp
  have hyz : dist (coordsExcept i y) (coordsExcept i z) ≤ ‖y - z‖ := by
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (y - z) j.1
  have hdiff : |fderiv ℝ γ (coordsExcept i y) v - fderiv ℝ γ (coordsExcept i z) v| ≤
      C * ‖y - z‖ := by
    have h1 := (iteratedFDeriv ℝ 1 γ (coordsExcept i y) -
      iteratedFDeriv ℝ 1 γ (coordsExcept i z)).le_opNorm (fun _ => v)
    have h2 : ‖iteratedFDeriv ℝ 1 γ (coordsExcept i y) - iteratedFDeriv ℝ 1 γ (coordsExcept i z)‖
        ≤ C * dist (coordsExcept i y) (coordsExcept i z) := by
      rw [← dist_eq_norm]; exact hL.dist_le_mul _ hy _ hz
    simp only [sub_apply, iteratedFDeriv_one_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Real.norm_eq_abs] at h1
    calc _ ≤ _ := h1
      _ ≤ (C * ‖y - z‖) * 1 := mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hyz C.2)) hv
          (norm_nonneg _) (by positivity)
      _ = C * ‖y - z‖ := mul_one _
  by_cases ha : a = i
  · subst ha
    simpa [shearMatrix, shearMatrixOf, v] using hdiff
  · simp [shearMatrix, shearMatrixOf, ha]
    positivity

theorem continuousOn_shearMatrix_apply {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W) (hγ : ContDiffOn ℝ 1 γ W) (a b : Fin d) :
    ContinuousOn (fun y => shearMatrix i γ y a b) (chartFlatDomain i W) := by
  have hc : ContinuousOn (fun y => fderiv ℝ γ (coordsExcept i y) (coordsExcept i (Pi.single b 1)))
      (chartFlatDomain i W) :=
    ((hγ.continuousOn_fderiv_of_isOpen hW le_rfl).comp (continuous_coordsExcept i).continuousOn
      fun _ hy => hy).clm_apply continuousOn_const
  by_cases ha : a = i
  · subst ha
    have e : (fun y => shearMatrix a γ y a b) = fun y => (1 : Mat d) a b +
        fderiv ℝ γ (coordsExcept a y) (coordsExcept a (Pi.single b 1)) :=
      funext fun y => by simp [shearMatrix, shearMatrixOf]
    rw [e]
    exact continuousOn_const.add hc
  · have e : (fun y => shearMatrix i γ y a b) = fun _ => (1 : Mat d) a b :=
      funext fun y => by simp [shearMatrix, shearMatrixOf, ha]
    rw [e]
    exact continuousOn_const

/-! ## Change of variables -/

theorem setIntegral_image_of_abs_det_eq_one {f : Vec d → Vec d} {M : Vec d → Mat d}
    {s : Set (Vec d)} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' (M x))) x)
    (hinj : InjOn f s) (hM : ∀ x ∈ s, |(M x).det| = 1) (g : Vec d → ℝ) :
    ∫ x in f '' s, g x = ∫ x in s, g (f x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (hf x hx).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hs fun x hx => ?_
  simp [hM x hx]

theorem integrableOn_image_iff_of_abs_det_eq_one {f : Vec d → Vec d} {M : Vec d → Mat d}
    {s : Set (Vec d)} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' (M x))) x)
    (hinj : InjOn f s) (hM : ∀ x ∈ s, |(M x).det| = 1) (g : Vec d → ℝ) :
    IntegrableOn g (f '' s) ↔ IntegrableOn (fun x => g (f x)) s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x hx => (hf x hx).hasFDerivWithinAt) hinj]
  refine integrableOn_congr_fun (fun x hx => ?_) hs
  simp [hM x hx]

theorem map_restrict_of_abs_det_eq_one {f : Vec d → Vec d} {M : Vec d → Mat d}
    {s : Set (Vec d)} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' (M x))) x)
    (hinj : InjOn f s) (hM : ∀ x ∈ s, |(M x).det| = 1) :
    Measure.map f (volume.restrict s) = volume.restrict (f '' s) := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet
    (fun x hx => (hf x hx).hasFDerivWithinAt) hinj
  have h1 : (volume.restrict s).withDensity (fun x => ENNReal.ofReal
      |(LinearMap.toContinuousLinearMap (Matrix.toLin' (M x))).det|) = volume.restrict s := by
    conv_rhs => rw [← withDensity_one (μ := volume.restrict s)]
    refine withDensity_congr_ae (ae_restrict_of_forall_mem hs fun x hx => ?_)
    simp [hM x hx]
  rwa [h1] at h

section ChartChangeOfVariables

variable {Q : Mat d} {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
  {W : Set ({j : Fin d // j ≠ i} → ℝ)}

theorem abs_det_chartUnflatten_jacobian (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (y : Vec d) : |(Qᵀ * shearMatrix i γ y).det| = 1 := by
  rw [Matrix.det_mul, det_shearMatrix, mul_one, Matrix.det_transpose,
    abs_det_of_mem_orthogonalGroup hQ]

theorem chartUnflatten_injective (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Function.Injective (chartUnflatten Q i γ) :=
  Function.LeftInverse.injective (chartFlatten_chartUnflatten hQ i γ)

theorem chartFlatten_injective (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Function.Injective (chartFlatten Q i γ) :=
  Function.LeftInverse.injective (chartUnflatten_chartFlatten hQ i γ)

theorem preimage_chartUnflatten_subset (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {V : Set (Vec d)} (hVW : V ⊆ chartDomain Q i W) :
    chartUnflatten Q i γ ⁻¹' V ⊆ chartFlatDomain i W := fun y hy => by
  have : coordsExcept i (Q *ᵥ chartUnflatten Q i γ y) ∈ W := hVW hy
  rwa [coordsExcept_mulVec_chartUnflatten hQ] at this

theorem hasFDerivAt_chartUnflatten_of_mem (hW : IsOpen W) (hγ : DifferentiableOn ℝ γ W)
    {y : Vec d} (hy : y ∈ chartFlatDomain i W) :
    HasFDerivAt (chartUnflatten Q i γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Qᵀ * shearMatrix i γ y))) y :=
  hasFDerivAt_chartUnflatten Q ((hγ _ hy).differentiableAt (hW.mem_nhds hy))

theorem measurableSet_preimage_chartUnflatten (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hW : IsOpen W) (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) : MeasurableSet (chartUnflatten Q i γ ⁻¹' V) := by
  rw [← chartFlatten_image_eq_preimage hQ]
  exact measurable_image_of_fderivWithin hV (fun x hx => (hasFDerivAt_chartFlatten Q
    ((hγ _ (hVW hx)).differentiableAt (hW.mem_nhds (hVW hx)))).hasFDerivWithinAt)
    (chartFlatten_injective hQ).injOn

/-- **Change of variables `x = Ψ(y)`** (the Jacobian determinant is `±1`):
`∫_{Φ(V)} g ∘ Ψ = ∫_V g`. -/
theorem setIntegral_preimage_chartUnflatten (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hW : IsOpen W) (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) (g : Vec d → ℝ) :
    ∫ y in chartUnflatten Q i γ ⁻¹' V, g (chartUnflatten Q i γ y) = ∫ x in V, g x := by
  have h := setIntegral_image_of_abs_det_eq_one
    (measurableSet_preimage_chartUnflatten hQ hW hγ hV hVW)
    (fun y hy => hasFDerivAt_chartUnflatten_of_mem hW hγ (preimage_chartUnflatten_subset hQ hVW hy))
    (chartUnflatten_injective hQ).injOn (fun y _ => abs_det_chartUnflatten_jacobian hQ y) g
  rw [chartUnflatten_image_preimage hQ] at h
  exact h.symm

theorem integrableOn_preimage_chartUnflatten_iff (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hW : IsOpen W) (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) (g : Vec d → ℝ) :
    IntegrableOn (fun y => g (chartUnflatten Q i γ y)) (chartUnflatten Q i γ ⁻¹' V) ↔
      IntegrableOn g V := by
  have h := integrableOn_image_iff_of_abs_det_eq_one
    (measurableSet_preimage_chartUnflatten hQ hW hγ hV hVW)
    (fun y hy => hasFDerivAt_chartUnflatten_of_mem hW hγ (preimage_chartUnflatten_subset hQ hVW hy))
    (chartUnflatten_injective hQ).injOn (fun y _ => abs_det_chartUnflatten_jacobian hQ y) g
  rw [chartUnflatten_image_preimage hQ] at h
  exact h.symm

/-- **`Ψ` is measure preserving** from `Φ(V)` onto `V`. -/
theorem map_restrict_preimage_chartUnflatten (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hW : IsOpen W) (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) :
    Measure.map (chartUnflatten Q i γ) (volume.restrict (chartUnflatten Q i γ ⁻¹' V)) =
      volume.restrict V := by
  have h := map_restrict_of_abs_det_eq_one
    (measurableSet_preimage_chartUnflatten hQ hW hγ hV hVW)
    (fun y hy => hasFDerivAt_chartUnflatten_of_mem hW hγ (preimage_chartUnflatten_subset hQ hVW hy))
    (chartUnflatten_injective hQ).injOn (fun y _ => abs_det_chartUnflatten_jacobian hQ y)
  rwa [chartUnflatten_image_preimage hQ] at h

theorem aemeasurable_chartUnflatten (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hW : IsOpen W) (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : MeasurableSet V)
    (hVW : V ⊆ chartDomain Q i W) :
    AEMeasurable (chartUnflatten Q i γ) (volume.restrict (chartUnflatten Q i γ ⁻¹' V)) :=
  ((continuousOn_chartUnflatten Q hγ.continuousOn).mono
    (preimage_chartUnflatten_subset hQ hVW)).aemeasurable
    (measurableSet_preimage_chartUnflatten hQ hW hγ hV hVW)

end ChartChangeOfVariables


/-! ## `C¹` test functions -/

private theorem abs_setIntegral_mul_le_of_abs_le {K : Set (Vec d)} (hK : MeasurableSet K)
    {w h : Vec d → ℝ} (hw : IntegrableOn w K) {ε : ℝ} (hh : ∀ x ∈ K, |h x| ≤ ε) :
    |∫ x in K, w x * h x| ≤ ε * ∫ x in K, |w x| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.abs.const_mul ε)
    (ae_restrict_of_forall_mem hK fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |w x| * |h x| ≤ |w x| * ε := mul_le_mul_of_nonneg_left (hh x hx) (abs_nonneg _)
    _ = ε * |w x| := mul_comm _ _

private theorem eq_zero_of_forall_abs_le_mul {E M : ℝ} (h : ∀ ε > 0, |E| ≤ ε * M) : E = 0 := by
  have hM : 0 ≤ M := by
    have := h 1 one_pos
    linarith [abs_nonneg E]
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := h (ε / (M + 1)) (by positivity)
  have h2 : ε / (M + 1) * M ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem integrableOn_mul_of_isCompact {V K : Set (Vec d)} (hV : MeasurableSet V)
    {w h : Vec d → ℝ} (hw : LocallyIntegrableOn w V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hh : ContinuousOn h K) (h0 : ∀ x ∉ K, h x = 0) : IntegrableOn (fun x => w x * h x) V :=
  ((hw.integrableOn_compact_subset hKV hK).mul_continuousOn hh hK).of_forall_sdiff_eq_zero hV
    fun x hx => by rw [h0 x hx.2, mul_zero]

/-- A `C¹` function with compact support is uniformly approximated, with its first derivatives,
by smooth functions supported in a fixed neighborhood of its support (mollification). -/
theorem exists_contDiff_near_of_contDiff_one {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ ζ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ cthickening δ (tsupport χ) ∧ (∀ x, |ζ x - χ x| ≤ ε) ∧
      ∀ k x, |coordinateDerivative k ζ x - coordinateDerivative k χ x| ≤ ε := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hD : ∀ k : Fin d, Continuous (fun x => coordinateDerivative k χ x) :=
    fun k => continuous_coordinateDerivative hχ k
  have hDc : ∀ k : Fin d, HasCompactSupport (fun x => coordinateDerivative k χ x) := fun k =>
    hc.mono' fun x hx => by
      by_contra h
      exact hx (coordinateDerivative_eq_zero_of_notMem_tsupport h k)
  have hev : ∀ {h : Vec d → ℝ}, Continuous h → HasCompactSupport h →
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, dist (PDE.wholeSpaceMollify a h x) (h x) ≤ ε := by
    intro h hh hhc
    obtain ⟨a₀, ha₀, ha⟩ := PDE.exists_forall_dist_wholeSpaceMollify_le hh hhc hε
    filter_upwards [Ioc_mem_nhdsGT ha₀] with a ha' using ha a ha'.1 ha'.2
  obtain ⟨a, ⟨h0, hk⟩, ha⟩ := (((hev hχ.continuous hc).and
    (eventually_all.2 fun k => hev (hD k) (hDc k))).and (Ioo_mem_nhdsGT hδ)).exists
  have hsupp : Function.support (PDE.wholeSpaceMollify a χ) ⊆ cthickening a (tsupport χ) :=
    PDE.Ch4Infra.support_wholeSpaceMollify_subset_cthickening ha.1
  refine ⟨PDE.wholeSpaceMollify a χ,
    PDE.Parabolic.Energy.moll_contDiff ha.1 hχ.continuous.locallyIntegrable,
    HasCompactSupport.of_support_subset_isCompact (hc.isCompact.cthickening (r := a)) hsupp,
    closure_minimal (hsupp.trans (cthickening_mono ha.2.le _)) isClosed_cthickening,
    fun x => ?_, fun k x => ?_⟩
  · have := h0 x
    rwa [Real.dist_eq] at this
  · have hder : coordinateDerivative k (PDE.wholeSpaceMollify a χ) x =
        PDE.wholeSpaceMollify a (fun x => coordinateDerivative k χ x) x :=
      congrFun (PDE.euclideanCoordDeriv_convolution_eq_of_hasWeakPartialDerivOn
        (PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport ha.1)
        (PDE.contDiff_scaledConvexApproxKernel hρ _) hχ.continuous.locallyIntegrable
        (PDE.HasWeakPartialDerivOn.of_contDiff (U := Set.univ) (i := k) hχ)) x
    rw [hder]
    have := hk k x
    rwa [Real.dist_eq] at this

/-- **The weak divergence identity for `C¹` test functions.** -/
theorem HasWeakDivergence.integral_of_contDiff_one {V : Set (Vec d)} (hV : IsOpen V)
    {F : Vec d → Vec d} {f : Vec d → ℝ} (h : HasWeakDivergence V F f) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V) :
    ∫ x in V, dot (F x) (gradient χ x) = -∫ x in V, f x * χ x := by
  obtain ⟨δ, hδ, hδV⟩ := hc.isCompact.exists_cthickening_subset_open hV hχV
  set K := cthickening δ (tsupport χ) with hKdef
  have hKc : IsCompact K := hc.isCompact.cthickening
  have hKm : MeasurableSet K := isClosed_cthickening.measurableSet
  have hFK : ∀ k, IntegrableOn (fun x => F x k) K := fun k =>
    (h.1 k).integrableOn_compact_subset hδV hKc
  have hfK : IntegrableOn f K := h.2.1.integrableOn_compact_subset hδV hKc
  have hcut : ∀ g : Vec d → ℝ, (∀ x ∉ K, g x = 0) → ∫ x in V, g x = ∫ x in K, g x :=
    fun g hg => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hδV
      fun x hx => hg x hx.2
  -- the functional `ψ ↦ ∫_K F·∇ψ + ∫_K f ψ` for `C¹` functions vanishing off `K`
  have hsplit : ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in K, dot (F x) (gradient ψ x) =
        ∑ k, ∫ x in K, F x k * coordinateDerivative k ψ x := fun ψ hψ => by
    rw [← integral_finsetSum _ fun k _ => (hFK k).mul_continuousOn
      (continuous_coordinateDerivative hψ k).continuousOn hKc]
    rfl
  have hvan : ∀ ψ : Vec d → ℝ, tsupport ψ ⊆ K →
      (∀ x ∉ K, dot (F x) (gradient ψ x) = 0) ∧ ∀ x ∉ K, f x * ψ x = 0 := fun ψ hψ =>
    ⟨fun x hx => by
      simp only [dot, gradient, coordinateDerivative_eq_zero_of_notMem_tsupport
        (fun h => hx (hψ h)), mul_zero, Finset.sum_const_zero],
     fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ h), mul_zero]⟩
  have hχK : tsupport χ ⊆ K := self_subset_cthickening _
  rw [hcut _ (hvan χ hχK).1, hcut _ (hvan χ hχK).2, hsplit χ hχ, ← sub_eq_zero,
    sub_neg_eq_add]
  refine eq_zero_of_forall_abs_le_mul
    (M := (∑ k, ∫ x in K, |F x k|) + ∫ x in K, |f x|) fun ε hε => ?_
  obtain ⟨ζ, hζs, hζc, hζK, hζ0, hζ1⟩ := exists_contDiff_near_of_contDiff_one hχ hc hδ hε
  have hζ1' : ContDiff ℝ 1 ζ := hζs.of_le (by exact_mod_cast le_top)
  have hid := h.2.2 ζ ⟨hζs, hζc, hζK.trans hδV⟩
  rw [hcut _ (hvan ζ hζK).1, hcut _ (hvan ζ hζK).2, hsplit ζ hζ1'] at hid
  have e : (∑ k, ∫ x in K, F x k * coordinateDerivative k χ x) + ∫ x in K, f x * χ x =
      (∑ k, ∫ x in K, F x k * (coordinateDerivative k χ x - coordinateDerivative k ζ x)) +
        ∫ x in K, f x * (χ x - ζ x) := by
    have hA : ∀ k, ∫ x in K, F x k * (coordinateDerivative k χ x - coordinateDerivative k ζ x) =
        (∫ x in K, F x k * coordinateDerivative k χ x) -
          ∫ x in K, F x k * coordinateDerivative k ζ x := fun k => by
      simp_rw [mul_sub]
      exact integral_sub ((hFK k).mul_continuousOn
        (continuous_coordinateDerivative hχ k).continuousOn hKc)
        ((hFK k).mul_continuousOn (continuous_coordinateDerivative hζ1' k).continuousOn hKc)
    have hB : ∫ x in K, f x * (χ x - ζ x) = (∫ x in K, f x * χ x) - ∫ x in K, f x * ζ x := by
      simp_rw [mul_sub]
      exact integral_sub (hfK.mul_continuousOn hχ.continuous.continuousOn hKc)
        (hfK.mul_continuousOn hζs.continuous.continuousOn hKc)
    rw [Finset.sum_congr rfl fun k _ => hA k, hB, Finset.sum_sub_distrib]
    linarith [hid]
  rw [e]
  calc _ ≤ |∑ k, ∫ x in K, F x k * (coordinateDerivative k χ x - coordinateDerivative k ζ x)| +
        |∫ x in K, f x * (χ x - ζ x)| := abs_add_le _ _
    _ ≤ (∑ k, ε * ∫ x in K, |F x k|) + ε * ∫ x in K, |f x| := by
        gcongr
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine abs_setIntegral_mul_le_of_abs_le hKm (hFK k) fun x _ => ?_
          rw [abs_sub_comm]; exact hζ1 k x
        · refine abs_setIntegral_mul_le_of_abs_le hKm hfK fun x _ => ?_
          rw [abs_sub_comm]; exact hζ0 x
    _ = ε * ((∑ k, ∫ x in K, |F x k|) + ∫ x in K, |f x|) := by rw [mul_add, Finset.mul_sum]

/-- **The weak derivative identity for `C¹` test functions.** -/
theorem HasWeakPartialDerivative.integral_of_contDiff_one {V : Set (Vec d)} (hV : IsOpen V)
    {i : Fin d} {u g : Vec d → ℝ} (h : HasWeakPartialDerivative V i u g) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V) :
    ∫ x in V, u x * coordinateDerivative i χ x = -∫ x in V, g x * χ x := by
  have hdot : ∀ ψ : Vec d → ℝ, ∀ x,
      dot (u x • Pi.single i 1) (gradient ψ x) = u x * coordinateDerivative i ψ x := by
    intro ψ x
    simp [dot, gradient, Pi.single_apply]
  have hdiv : HasWeakDivergence V (fun x => u x • Pi.single i 1) g := by
    refine ⟨fun k => ?_, h.2.1, fun φ hφ => ?_⟩
    · by_cases hk : k = i
      · subst hk
        simpa using h.1
      · simpa [hk] using (locallyIntegrableOn_zero : LocallyIntegrableOn (fun _ : Vec d => (0 : ℝ))
          V volume)
    · simp only [hdot]
      exact h.2.2 φ hφ
  have := hdiv.integral_of_contDiff_one hV hχ hc hχV
  simpa only [hdot] using this

/-- **The weak derivative `∂_i` against `c(x') ∂_i χ`**, for `c` continuous near the support of
the `C¹` test `χ`: `∂_i` does not see `x'`, and `c` is approximated uniformly by smooth
functions. -/
theorem HasWeakPartialDerivative.integral_mul_comp_coordsExcept {V : Set (Vec d)}
    (hV : IsOpen V) {i : Fin d} {u g : Vec d → ℝ} (h : HasWeakPartialDerivative V i u g)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V)
    {c : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W' : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW' : IsOpen W') (hcW : ContinuousOn c W') (hχW : ∀ x ∈ tsupport χ, coordsExcept i x ∈ W') :
    ∫ x in V, u x * (c (coordsExcept i x) * coordinateDerivative i χ x) =
      -∫ x in V, g x * (c (coordsExcept i x) * χ x) := by
  set T := tsupport χ with hTdef
  have hTc : IsCompact T := hc.isCompact
  have hTm : MeasurableSet T := (isClosed_tsupport χ).measurableSet
  set P := coordsExcept i '' T with hPdef
  have hPc : IsCompact P := hTc.image (continuous_coordsExcept i)
  have hPW : P ⊆ W' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hχW x hx
  obtain ⟨r, hr, hrW⟩ := hPc.exists_cthickening_subset_open hW' hPW
  set P' := cthickening r P with hP'def
  have hP'c : IsCompact P' := hPc.cthickening
  have hcP' : ContinuousOn c P' := hcW.mono hrW
  have huT : IntegrableOn u T := h.1.integrableOn_compact_subset hχV hTc
  have hgT : IntegrableOn g T := h.2.1.integrableOn_compact_subset hχV hTc
  have hcut : ∀ G : Vec d → ℝ, (∀ x ∉ T, G x = 0) → ∫ x in V, G x = ∫ x in T, G x :=
    fun G hG => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hχV
      fun x hx => hG x hx.2
  have hχ0 : ∀ x ∉ T, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hDχ0 : ∀ x ∉ T, coordinateDerivative i χ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx i
  have hDc : Continuous fun x => coordinateDerivative i χ x := continuous_coordinateDerivative hχ i
  obtain ⟨Bχ, hBχ⟩ := hχ.continuous.bounded_above_of_compact_support hc
  obtain ⟨BD, hBD⟩ := hDc.bounded_above_of_compact_support
    (HasCompactSupport.mono' hc fun x hx => by by_contra h'; exact hx (hDχ0 x h'))
  -- the smooth case
  have hsmooth : ∀ c' : ({j : Fin d // j ≠ i} → ℝ) → ℝ, ContDiff ℝ 1 c' →
      (∫ x in T, u x * (c' (coordsExcept i x) * coordinateDerivative i χ x)) +
        ∫ x in T, g x * (c' (coordsExcept i x) * χ x) = 0 := by
    intro c' hc'
    have hcc : ContDiff ℝ 1 (fun x => c' (coordsExcept i x)) :=
      hc'.comp (coordsExceptCLM i).contDiff
    have hζ : ContDiff ℝ 1 (fun x => c' (coordsExcept i x) * χ x) := hcc.mul hχ
    have hder : ∀ x, coordinateDerivative i (fun x => c' (coordsExcept i x) * χ x) x =
        c' (coordsExcept i x) * coordinateDerivative i χ x := fun x => by
      have hd : HasFDerivAt (fun x => c' (coordsExcept i x))
          ((fderiv ℝ c' (coordsExcept i x)).comp (coordsExceptCLM i)) x :=
        ((hc'.differentiable one_ne_zero) _).hasFDerivAt.comp x (coordsExceptCLM i).hasFDerivAt
      have hm := hd.mul ((hχ.differentiable one_ne_zero) x).hasFDerivAt
      rw [coordinateDerivative, show (fun x => c' (coordsExcept i x) * χ x) =
        (fun x => c' (coordsExcept i x)) * χ from rfl, hm.fderiv]
      simp [coordsExceptCLM_apply, unitVector, coordsExcept_single_self, coordinateDerivative]
    have hid := h.integral_of_contDiff_one hV hζ hc.mul_left
      ((tsupport_mul_subset_right).trans hχV)
    simp only [hder] at hid
    rw [hcut _ (fun x hx => by rw [hDχ0 x hx, mul_zero, mul_zero]),
      hcut _ (fun x hx => by rw [hχ0 x hx, mul_zero, mul_zero])] at hid
    rw [hid, neg_add_cancel]
  have hcT : ContinuousOn (fun x => c (coordsExcept i x)) T :=
    hcW.comp (continuous_coordsExcept i).continuousOn fun x hx => hχW x hx
  rw [hcut _ (fun x hx => by rw [hDχ0 x hx, mul_zero, mul_zero]),
    hcut _ (fun x hx => by rw [hχ0 x hx, mul_zero, mul_zero]), ← sub_eq_zero, sub_neg_eq_add]
  refine eq_zero_of_forall_abs_le_mul (M := BD * (∫ x in T, |u x|) + Bχ * ∫ x in T, |g x|)
    fun ε hε => ?_
  obtain ⟨η, hη, hηc⟩ := Metric.uniformContinuousOn_iff.1
    (hP'c.uniformContinuousOn_of_continuous hcP') ε hε
  have hcind : LocallyIntegrable (P'.indicator c) volume :=
    ((hcP'.integrableOn_compact hP'c).integrable_indicator
      isClosed_cthickening.measurableSet).locallyIntegrable
  obtain ⟨c', hc's, hc'⟩ :=
    hcind.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (F := ℝ) (lt_min hr hη)
  have happrox : ∀ x ∈ T, |c (coordsExcept i x) - c' (coordsExcept i x)| ≤ ε := fun x hx => by
    have hp : coordsExcept i x ∈ P := ⟨x, hx, rfl⟩
    have hpP' : coordsExcept i x ∈ P' := self_subset_cthickening _ hp
    have := hc' (coordsExcept i x) ε fun z hz => by
      have hz' := mem_ball.1 hz
      have hzP' : z ∈ P' := mem_cthickening_of_dist_le z _ r P hp
        (hz'.le.trans (min_le_left _ _))
      rw [indicator_of_mem hzP', indicator_of_mem hpP']
      exact (hηc z hzP' _ hpP' (hz'.trans_le (min_le_right _ _))).le
    rw [indicator_of_mem hpP', Real.dist_eq, abs_sub_comm] at this
    exact this
  have hc'1 : ContDiff ℝ 1 c' := hc's.of_le (by exact_mod_cast le_top)
  have hc'T : ContinuousOn (fun x => c' (coordsExcept i x)) T :=
    (hc'1.continuous.comp (continuous_coordsExcept i)).continuousOn
  have h0 := hsmooth c' hc'1
  have I1 : IntegrableOn (fun x => u x * (c (coordsExcept i x) * coordinateDerivative i χ x)) T :=
    huT.mul_continuousOn (hcT.mul hDc.continuousOn) hTc
  have I2 : IntegrableOn (fun x => g x * (c (coordsExcept i x) * χ x)) T :=
    hgT.mul_continuousOn (hcT.mul hχ.continuous.continuousOn) hTc
  have I3 : IntegrableOn (fun x => u x * (c' (coordsExcept i x) * coordinateDerivative i χ x)) T :=
    huT.mul_continuousOn (hc'T.mul hDc.continuousOn) hTc
  have I4 : IntegrableOn (fun x => g x * (c' (coordsExcept i x) * χ x)) T :=
    hgT.mul_continuousOn (hc'T.mul hχ.continuous.continuousOn) hTc
  have e : (∫ x in T, u x * (c (coordsExcept i x) * coordinateDerivative i χ x)) +
      ∫ x in T, g x * (c (coordsExcept i x) * χ x) =
      (∫ x in T, u x * ((c (coordsExcept i x) - c' (coordsExcept i x)) *
          coordinateDerivative i χ x)) +
        ∫ x in T, g x * ((c (coordsExcept i x) - c' (coordsExcept i x)) * χ x) := by
    have hA : ∫ x in T, u x * ((c (coordsExcept i x) - c' (coordsExcept i x)) *
        coordinateDerivative i χ x) = (∫ x in T, u x * (c (coordsExcept i x) *
          coordinateDerivative i χ x)) - ∫ x in T, u x * (c' (coordsExcept i x) *
          coordinateDerivative i χ x) := by
      rw [← integral_sub I1 I3]; congr 1; funext x; ring
    have hB : ∫ x in T, g x * ((c (coordsExcept i x) - c' (coordsExcept i x)) * χ x) =
        (∫ x in T, g x * (c (coordsExcept i x) * χ x)) -
          ∫ x in T, g x * (c' (coordsExcept i x) * χ x) := by
      rw [← integral_sub I2 I4]; congr 1; funext x; ring
    rw [hA, hB]
    linarith [h0]
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (ε * BD) * (∫ x in T, |u x|) + (ε * Bχ) * ∫ x in T, |g x| := by
        gcongr
        · refine abs_setIntegral_mul_le_of_abs_le hTm huT fun x hx => ?_
          rw [abs_mul]
          exact mul_le_mul (happrox x hx) (by simpa using hBD x) (abs_nonneg _) hε.le
        · refine abs_setIntegral_mul_le_of_abs_le hTm hgT fun x hx => ?_
          rw [abs_mul]
          exact mul_le_mul (happrox x hx) (by simpa using hBχ x) (abs_nonneg _) hε.le
    _ = ε * (BD * (∫ x in T, |u x|) + Bχ * ∫ x in T, |g x|) := by ring

/-! ## Transport of weak derivatives -/

/-- The chain rule `∇(χ ∘ f)(y) = Mᵀ ∇χ(f y)` for `Df(y) = M`. -/
theorem gradient_comp_of_hasFDerivAt {χ : Vec d → ℝ} {f : Vec d → Vec d} {M : Mat d}
    {y : Vec d} (hχ : DifferentiableAt ℝ χ (f y))
    (hf : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) y) :
    gradient (fun x => χ (f x)) y = Mᵀ *ᵥ gradient χ (f y) := by
  funext k
  show fderiv ℝ (χ ∘ f) y (unitVector k) = _
  rw [(hχ.hasFDerivAt.comp y hf).fderiv, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    fderiv_apply_eq_sum_coordinateDerivative]
  simp [unitVector, Matrix.mulVec, dotProduct, Matrix.transpose_apply, gradient, Pi.single_apply]

/-- `φ ∘ f` is a `C¹` test function with support in `g(supp φ)` when `g ∘ f = id` and `f` is
`C¹` near `g(supp φ)`. -/
theorem contDiff_comp_of_leftInverse {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {f g : Vec d → Vec d} (hgf : ∀ x, g (f x) = x)
    {E : Set (Vec d)} (hgc : ContinuousOn g E) (hφE : tsupport φ ⊆ E)
    (hf : ∀ x ∈ g '' tsupport φ, ContDiffAt ℝ 1 f x) :
    ContDiff ℝ 1 (fun x => φ (f x)) ∧ HasCompactSupport (fun x => φ (f x)) ∧
      tsupport (fun x => φ (f x)) ⊆ g '' tsupport φ := by
  have hK : IsCompact (g '' tsupport φ) := hφc.isCompact.image_of_continuousOn (hgc.mono hφE)
  have h0 : ∀ x, x ∉ g '' tsupport φ → φ (f x) = 0 := fun x hx => by
    by_contra hne
    exact hx ⟨f x, subset_tsupport _ hne, hgf x⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, HasCompactSupport.intro hK h0,
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) hK.isClosed⟩
  by_cases hx : x ∈ g '' tsupport φ
  · exact hφ.contDiffAt.comp x (hf x hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun x' hx' => h0 x' hx')

/-- The slope `∂γ/∂y_k (p)` (zero for `k = i`), the entry of row `i` of the shear Jacobian. -/
def shearSlope (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (k : Fin d)
    (p : {j : Fin d // j ≠ i} → ℝ) : ℝ :=
  fderiv ℝ γ p (coordsExcept i (Pi.single k 1))

theorem shearMatrix_transpose_mulVec_apply (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (y w : Vec d) (k : Fin d) :
    ((shearMatrix i γ y)ᵀ *ᵥ w) k = w k + shearSlope i γ k (coordsExcept i y) * w i :=
  shearMatrixOf_transpose_mulVec_apply i _ w k

/-- **Weak gradients under the shear**: if `∇u = g` weakly on an open `V ⊆ {y' ∈ W}`, then
`u ∘ S` has weak gradient `DSᵀ (g ∘ S)` on `S⁻¹(V)`, `S = chartShear i γ`. -/
theorem HasWeakGradient.comp_chartShear {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W) (hγ : ContDiffOn ℝ 1 γ W)
    {V : Set (Vec d)} (hV : IsOpen V) (hVW : V ⊆ chartFlatDomain i W) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : HasWeakGradient V u g) :
    HasWeakGradient (chartShear i γ ⁻¹' V) (fun y => u (chartShear i γ y))
      (fun y => (shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) := by
  set O := chartShear i γ ⁻¹' V with hOdef
  have hdiff : ∀ p ∈ W, DifferentiableAt ℝ γ p := fun p hp =>
    (hγ.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have hflat : IsOpen (chartFlatDomain i W) := isOpen_chartFlatDomain i hW
  have hOflat : O ⊆ chartFlatDomain i W := fun y hy => by
    have : coordsExcept i (chartShear i γ y) ∈ W := hVW hy
    rwa [coordsExcept_chartShear] at this
  have hOo : IsOpen O := by
    have := (continuousOn_chartShear hγ.continuousOn).isOpen_inter_preimage hflat hV
    rwa [inter_eq_right.2 hOflat] at this
  have hSO : chartShear i γ '' O = V := image_preimage_eq_of_subset fun x _ =>
    ⟨chartShear i (fun z => -γ z) x, chartShear_chartShear_neg i γ x⟩
  have hderS : ∀ y ∈ chartFlatDomain i W, HasFDerivAt (chartShear i γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (shearMatrix i γ y))) y :=
    fun y hy => hasFDerivAt_chartShear (hdiff _ hy)
  have hinj : Function.Injective (chartShear i γ) :=
    Function.LeftInverse.injective (chartShear_neg_chartShear i γ)
  have hcv : ∀ G : Vec d → ℝ, ∫ y in O, G (chartShear i γ y) = ∫ x in V, G x := fun G => by
    have h := setIntegral_image_of_abs_det_eq_one hOo.measurableSet
      (fun y hy => hderS y (hOflat hy)) hinj.injOn
      (fun y _ => by rw [det_shearMatrix, abs_one]) G
    rw [hSO] at h
    exact h.symm
  have hli : ∀ {f : Vec d → ℝ}, LocallyIntegrableOn f V →
      LocallyIntegrableOn (fun y => f (chartShear i γ y)) O := by
    intro f hf
    rw [locallyIntegrableOn_iff hOo.isLocallyClosed]
    intro K hKO hKc
    have hSK : IsCompact (chartShear i γ '' K) := hKc.image_of_continuousOn
      ((continuousOn_chartShear hγ.continuousOn).mono (hKO.trans hOflat))
    have hSKV : chartShear i γ '' K ⊆ V := by
      rw [← hSO]
      exact image_mono hKO
    exact (integrableOn_image_iff_of_abs_det_eq_one hKc.isClosed.measurableSet
      (fun y hy => hderS y (hOflat (hKO hy))) hinj.injOn
      (fun y _ => by rw [det_shearMatrix, abs_one]) f).1
      (hf.integrableOn_compact_subset hSKV hSK)
  have hcW : ∀ k, ContinuousOn (shearSlope i γ k) W := fun k =>
    (hγ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have hcflat : ∀ k, ContinuousOn (fun y => shearSlope i γ k (coordsExcept i y))
      (chartFlatDomain i W) :=
    fun k => (hcW k).comp (continuous_coordsExcept i).continuousOn fun _ hy => hy
  intro k
  refine ⟨hli (hu k).1, ?_, fun φ hφ => ?_⟩
  · have h := (hli (hu k).2.1).add ((hli (hu i).2.1).continuousOn_mul ((hcflat k).mono hOflat)
      hOo.isLocallyClosed)
    have e : (fun y => ((shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) k) =
        (fun y => g (chartShear i γ y) k) +
          fun x => shearSlope i γ k (coordsExcept i x) * g (chartShear i γ x) i :=
      funext fun y => shearMatrix_transpose_mulVec_apply i γ y _ k
    show LocallyIntegrableOn (fun y => ((shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) k) O volume
    rw [e]
    exact h
  -- the test function `χ = φ ∘ S⁻¹`, only `C¹`
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  obtain ⟨hχ1, hχc, hχsupp⟩ := contDiff_comp_of_leftInverse hφ1 hφ.2.1
    (f := chartShear i (fun z => -γ z)) (g := chartShear i γ) (chartShear_chartShear_neg i γ)
    (continuousOn_chartShear hγ.continuousOn) (hφ.2.2.trans hOflat) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      have hyW : coordsExcept i (chartShear i γ y) ∈ W := by
        rw [coordsExcept_chartShear]; exact hOflat (hφ.2.2 hy)
      exact contDiffAt_chartShear ((hγ.contDiffAt (hW.mem_nhds hyW)).neg))
  set χ := fun x => φ (chartShear i (fun z => -γ z) x) with hχdef
  have hχV : tsupport χ ⊆ V := hχsupp.trans (by rw [← hSO]; exact image_mono hφ.2.2)
  have hχW : ∀ x ∈ tsupport χ, coordsExcept i x ∈ W := fun x hx => hVW (hχV hx)
  have hφχ : ∀ y, φ y = χ (chartShear i γ y) := fun y => by
    show φ y = φ (chartShear i (fun z => -γ z) (chartShear i γ y))
    rw [chartShear_neg_chartShear]
  have hchain : ∀ y ∈ O, coordinateDerivative k φ y =
      coordinateDerivative k χ (chartShear i γ y) +
        shearSlope i γ k (coordsExcept i (chartShear i γ y)) *
          coordinateDerivative i χ (chartShear i γ y) := fun y hy => by
    have h := congrFun (gradient_comp_of_hasFDerivAt
      ((hχ1.differentiable one_ne_zero) (chartShear i γ y)) (hderS y (hOflat hy))) k
    have hfun : (fun x => χ (chartShear i γ x)) = φ := funext fun x => (hφχ x).symm
    rw [hfun, shearMatrix_transpose_mulVec_apply] at h
    rw [coordsExcept_chartShear]
    exact h
  have hTc : IsCompact (tsupport χ) := hχc.isCompact
  have hcT : ContinuousOn (fun x => shearSlope i γ k (coordsExcept i x)) (tsupport χ) :=
    (hcflat k).mono fun x hx => hχW x hx
  have hz : ∀ (ψ : Vec d → ℝ), (∀ x ∉ tsupport χ, ψ x = 0) →
      ∀ x ∉ tsupport χ, shearSlope i γ k (coordsExcept i x) * ψ x = 0 := fun ψ hψ x hx => by
    rw [hψ x hx, mul_zero]
  have hDχ0 : ∀ j, ∀ x ∉ tsupport χ, coordinateDerivative j χ x = 0 := fun j x hx =>
    coordinateDerivative_eq_zero_of_notMem_tsupport hx j
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have I1 := integrableOn_mul_of_isCompact hV.measurableSet (hu k).1 hTc hχV
    (continuous_coordinateDerivative hχ1 k).continuousOn (hDχ0 k)
  have I2 : IntegrableOn
      (fun x => u x * (shearSlope i γ k (coordsExcept i x) * coordinateDerivative i χ x)) V :=
    integrableOn_mul_of_isCompact hV.measurableSet (hu k).1 hTc hχV
    (hcT.mul (continuous_coordinateDerivative hχ1 i).continuousOn) (hz _ (hDχ0 i))
  have I3 := integrableOn_mul_of_isCompact hV.measurableSet (hu k).2.1 hTc hχV
    hχ1.continuous.continuousOn hχ0
  have I4 : IntegrableOn (fun x => g x i * (shearSlope i γ k (coordsExcept i x) * χ x)) V :=
    integrableOn_mul_of_isCompact hV.measurableSet (hu i).2.1 hTc hχV
    (hcT.mul hχ1.continuous.continuousOn) (hz _ hχ0)
  have hp1 := (hu k).integral_of_contDiff_one hV hχ1 hχc hχV
  have hp2 := (hu i).integral_mul_comp_coordsExcept hV hχ1 hχc hχV hW (hcW k) hχW
  beta_reduce at hp1 hp2
  have hLHS : ∫ y in O, u (chartShear i γ y) * coordinateDerivative k φ y =
      (∫ x in V, u x * coordinateDerivative k χ x) +
        ∫ x in V, u x * (shearSlope i γ k (coordsExcept i x) * coordinateDerivative i χ x) := by
    have h1 := hcv (fun x => u x * coordinateDerivative k χ x +
      u x * (shearSlope i γ k (coordsExcept i x) * coordinateDerivative i χ x))
    rw [← integral_add I1 I2, ← h1]
    refine setIntegral_congr_fun hOo.measurableSet fun y hy => ?_
    rw [hchain y hy]
    ring
  have hRHS : ∫ y in O, ((shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) k * φ y =
      (∫ x in V, g x k * χ x) +
        ∫ x in V, g x i * (shearSlope i γ k (coordsExcept i x) * χ x) := by
    have h1 := hcv (fun x => g x k * χ x + g x i * (shearSlope i γ k (coordsExcept i x) * χ x))
    rw [← integral_add I3 I4, ← h1]
    refine setIntegral_congr_fun hOo.measurableSet fun y _ => ?_
    rw [shearMatrix_transpose_mulVec_apply, hφχ y, coordsExcept_chartShear]
    ring
  show ∫ y in O, u (chartShear i γ y) * coordinateDerivative k φ y =
    -∫ y in O, ((shearMatrix i γ y)ᵀ *ᵥ g (chartShear i γ y)) k * φ y
  rw [hLHS, hRHS, hp1, hp2]
  ring

/-- **Transport of weak gradients by the flattening** (H5b): if `∇u = Du` weakly on an open
`V ⊆ {(Qx)' ∈ W}`, then `u ∘ Ψ` has weak gradient `DΨᵀ (Du ∘ Ψ)` on `Φ(V) = Ψ⁻¹(V)`, with
`DΨ(y) = Qᵀ DS(y)`. -/
theorem HasWeakGradient.comp_chartUnflatten {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContDiffOn ℝ 1 γ W) {V : Set (Vec d)} (hV : IsOpen V) (hVW : V ⊆ chartDomain Q i W)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : HasWeakGradient V u Du) :
    HasWeakGradient (chartUnflatten Q i γ ⁻¹' V) (fun y => u (chartUnflatten Q i γ y))
      (fun y => (Qᵀ * shearMatrix i γ y)ᵀ *ᵥ Du (chartUnflatten Q i γ y)) := by
  set V₁ : Set (Vec d) := {z | Qᵀ *ᵥ z ∈ V} with hV₁def
  have hV₁ : IsOpen V₁ := hV.preimage (continuous_const.matrix_mulVec continuous_id)
  have hdetT : Qᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_ne_zero_of_mem_orthogonalGroup hQ
  have himg : Matrix.toLin' Qᵀ '' V₁ = V := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      refine ⟨Q *ᵥ x, ?_, ?_⟩
      · show Qᵀ *ᵥ (Q *ᵥ x) ∈ V
        rwa [orthogonal_transpose_mulVec_mulVec hQ]
      · rw [Matrix.toLin'_apply, orthogonal_transpose_mulVec_mulVec hQ]
  have h1 := TwoScale.HasWeakGradient.comp_linearImage hdetT hV₁ (by rw [himg]; exact hu)
  simp only [Matrix.transpose_transpose] at h1
  have hV₁W : V₁ ⊆ chartFlatDomain i W := fun z hz => by
    have : coordsExcept i (Q *ᵥ (Qᵀ *ᵥ z)) ∈ W := hVW hz
    rwa [mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ] at this
  have h2 := h1.comp_chartShear hW hγ hV₁ hV₁W
  have e : (fun y => (Qᵀ * shearMatrix i γ y)ᵀ *ᵥ Du (chartUnflatten Q i γ y)) =
      fun y => (shearMatrix i γ y)ᵀ *ᵥ (Q *ᵥ Du (Qᵀ *ᵥ chartShear i γ y)) := funext fun y => by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    rfl
  rw [e]
  exact h2


/-! ## Transport of the equation -/

/-- `DΦ` at `Ψ(y)`: the matrix `S_{-γ}'(y) Q`. -/
def chartFlattenJacobian (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (y : Vec d) : Mat d :=
  shearMatrix i (fun z => -γ z) y * Q

/-- `DΨ(y) = Qᵀ S'(y)`. -/
def chartUnflattenJacobian (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (y : Vec d) : Mat d :=
  Qᵀ * shearMatrix i γ y

/-- **The flattened coefficient field** `B = (DΦ A DΦᵀ) ∘ Ψ`. -/
def flattenedCoefficient (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
    (A : Vec d → Mat d) (y : Vec d) : Mat d :=
  chartFlattenJacobian Q i γ y * A (chartUnflatten Q i γ y) * (chartFlattenJacobian Q i γ y)ᵀ

theorem chartFlattenJacobian_eq {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    shearMatrix i (fun z => -γ z) (Q *ᵥ chartUnflatten Q i γ y) * Q =
      chartFlattenJacobian Q i γ y := by
  rw [chartUnflatten, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, shearMatrix_chartShear,
    chartFlattenJacobian]

theorem chartUnflattenJacobian_mul_chartFlattenJacobian {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d)
    (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    chartUnflattenJacobian Q i γ y * chartFlattenJacobian Q i γ y = 1 := by
  rw [chartUnflattenJacobian, chartFlattenJacobian, shearMatrix_neg, shearMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (shearMatrixOf _ _), shearMatrixOf_mul_neg, Matrix.one_mul,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ]

theorem chartFlattenJacobian_mul_chartUnflattenJacobian {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d)
    (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (y : Vec d) :
    chartFlattenJacobian Q i γ y * chartUnflattenJacobian Q i γ y = 1 := by
  rw [chartUnflattenJacobian, chartFlattenJacobian, shearMatrix_neg, shearMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ, Matrix.one_mul,
    shearMatrixOf_neg_mul]

theorem flattenedCoefficient_mulVec {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (A : Vec d → Mat d) (y w : Vec d) :
    flattenedCoefficient Q i γ A y *ᵥ ((chartUnflattenJacobian Q i γ y)ᵀ *ᵥ w) =
      chartFlattenJacobian Q i γ y *ᵥ (A (chartUnflatten Q i γ y) *ᵥ w) := by
  rw [flattenedCoefficient, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
    chartUnflattenJacobian_mul_chartFlattenJacobian hQ, Matrix.transpose_one, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

/-- **`B` is symmetric when `A` is.** -/
theorem flattenedCoefficient_transpose {Q : Mat d} (i : Fin d)
    (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) {A : Vec d → Mat d} (hA : ∀ x, (A x)ᵀ = A x)
    (y : Vec d) : (flattenedCoefficient Q i γ A y)ᵀ = flattenedCoefficient Q i γ A y := by
  simp only [flattenedCoefficient, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
    Matrix.mul_assoc]

theorem continuousOn_chartFlattenJacobian_apply {Q : Mat d} {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContDiffOn ℝ 1 γ W) (a b : Fin d) :
    ContinuousOn (fun y => chartFlattenJacobian Q i γ y a b) (chartFlatDomain i W) := by
  simp only [chartFlattenJacobian, Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun m _ =>
    (continuousOn_shearMatrix_apply hW hγ.neg a m).mul continuousOn_const

theorem isOpen_preimage_chartUnflatten {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)}
    (hW : IsOpen W) (hγ : ContinuousOn γ W) {V : Set (Vec d)} (hV : IsOpen V)
    (hVW : V ⊆ chartDomain Q i W) : IsOpen (chartUnflatten Q i γ ⁻¹' V) := by
  have := (continuousOn_chartUnflatten Q hγ).isOpen_inter_preimage
    (isOpen_chartFlatDomain i hW) hV
  rwa [inter_eq_right.2 (preimage_chartUnflatten_subset hQ hVW)] at this

/-- Local integrability is transported by `Ψ`. -/
theorem LocallyIntegrableOn.comp_chartUnflatten {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : DifferentiableOn ℝ γ W) {V : Set (Vec d)} (hV : IsOpen V)
    (hVW : V ⊆ chartDomain Q i W) {g : Vec d → ℝ} (hg : LocallyIntegrableOn g V) :
    LocallyIntegrableOn (fun y => g (chartUnflatten Q i γ y)) (chartUnflatten Q i γ ⁻¹' V) := by
  have hOflat := preimage_chartUnflatten_subset (γ := γ) hQ hVW
  rw [locallyIntegrableOn_iff
    (isOpen_preimage_chartUnflatten hQ hW hγ.continuousOn hV hVW).isLocallyClosed]
  intro K hKO hKc
  have hΨK : IsCompact (chartUnflatten Q i γ '' K) := hKc.image_of_continuousOn
    ((continuousOn_chartUnflatten Q hγ.continuousOn).mono (hKO.trans hOflat))
  have hΨKV : chartUnflatten Q i γ '' K ⊆ V := by
    rw [← chartUnflatten_image_preimage hQ i γ V]
    exact image_mono hKO
  exact (integrableOn_image_iff_of_abs_det_eq_one hKc.isClosed.measurableSet
    (fun y hy => hasFDerivAt_chartUnflatten_of_mem hW hγ (hOflat (hKO hy)))
    (chartUnflatten_injective hQ).injOn (fun y _ => abs_det_chartUnflatten_jacobian hQ y) g).1
    (hg.integrableOn_compact_subset hΨKV hΨK)

/-- **Transport of a weak divergence by the flattening** (the Piola transform, Jacobian `±1`):
if `div F = f` weakly on `V`, then `div (DΦ(Ψ) F ∘ Ψ) = f ∘ Ψ` weakly on `Φ(V)`. -/
theorem HasWeakDivergence.comp_chartUnflatten {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContDiffOn ℝ 1 γ W) {V : Set (Vec d)} (hV : IsOpen V) (hVW : V ⊆ chartDomain Q i W)
    {F : Vec d → Vec d} {f : Vec d → ℝ} (hF : HasWeakDivergence V F f) :
    HasWeakDivergence (chartUnflatten Q i γ ⁻¹' V)
      (fun y => chartFlattenJacobian Q i γ y *ᵥ F (chartUnflatten Q i γ y))
      (fun y => f (chartUnflatten Q i γ y)) := by
  have hγd : DifferentiableOn ℝ γ W := hγ.differentiableOn one_ne_zero
  set O := chartUnflatten Q i γ ⁻¹' V with hOdef
  have hOflat : O ⊆ chartFlatDomain i W := preimage_chartUnflatten_subset hQ hVW
  have hOo : IsOpen O := isOpen_preimage_chartUnflatten hQ hW hγ.continuousOn hV hVW
  have hΨO : chartUnflatten Q i γ '' O = V := chartUnflatten_image_preimage hQ i γ V
  have hcv : ∀ G : Vec d → ℝ, ∫ y in O, G (chartUnflatten Q i γ y) = ∫ x in V, G x :=
    setIntegral_preimage_chartUnflatten hQ hW hγd hV.measurableSet hVW
  refine ⟨fun a => ?_, LocallyIntegrableOn.comp_chartUnflatten hQ hW hγd hV hVW hF.2.1,
    fun φ hφ => ?_⟩
  · rw [locallyIntegrableOn_iff hOo.isLocallyClosed]
    intro K hKO hKc
    show IntegrableOn (fun y => ∑ b, chartFlattenJacobian Q i γ y a b *
      F (chartUnflatten Q i γ y) b) K
    exact integrable_finsetSum _ fun b _ => ((LocallyIntegrableOn.comp_chartUnflatten hQ hW hγd
      hV hVW (hF.1 b)).continuousOn_mul ((continuousOn_chartFlattenJacobian_apply hW hγ a b).mono hOflat)
      hOo.isLocallyClosed).integrableOn_compact_subset hKO hKc
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  obtain ⟨hχ1, hχc, hχsupp⟩ := contDiff_comp_of_leftInverse hφ1 hφ.2.1
    (f := chartFlatten Q i γ) (g := chartUnflatten Q i γ) (chartUnflatten_chartFlatten hQ i γ)
    (continuousOn_chartUnflatten Q hγ.continuousOn) (hφ.2.2.trans hOflat) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      have hyW : coordsExcept i (Q *ᵥ chartUnflatten Q i γ y) ∈ W := by
        rw [coordsExcept_mulVec_chartUnflatten hQ]
        exact hOflat (hφ.2.2 hy)
      exact contDiffAt_chartFlatten Q (hγ.contDiffAt (hW.mem_nhds hyW)))
  set χ := fun x => φ (chartFlatten Q i γ x) with hχdef
  have hχV : tsupport χ ⊆ V := hχsupp.trans (by rw [← hΨO]; exact image_mono hφ.2.2)
  have hφχ : ∀ y, φ y = χ (chartUnflatten Q i γ y) := fun y => by
    show φ y = φ (chartFlatten Q i γ (chartUnflatten Q i γ y))
    rw [chartFlatten_chartUnflatten hQ]
  have hpt : ∀ y ∈ O, dot (chartFlattenJacobian Q i γ y *ᵥ F (chartUnflatten Q i γ y))
      (gradient φ y) = dot (F (chartUnflatten Q i γ y)) (gradient χ (chartUnflatten Q i γ y)) :=
    fun y hy => by
      have h := gradient_comp_of_hasFDerivAt
        ((hχ1.differentiable one_ne_zero) (chartUnflatten Q i γ y))
        (hasFDerivAt_chartUnflatten_of_mem hW hγd (hOflat hy))
      have hfun : (fun x => χ (chartUnflatten Q i γ x)) = φ := funext fun x => (hφχ x).symm
      rw [hfun] at h
      rw [h]
      change dotProduct _ _ = dotProduct _ _
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      rw [show Qᵀ * shearMatrix i γ y = chartUnflattenJacobian Q i γ y from rfl,
        chartUnflattenJacobian_mul_chartFlattenJacobian hQ,
        Matrix.one_mulVec]
  have hid := hF.integral_of_contDiff_one hV hχ1 hχc hχV
  have h1 := hcv (fun x => dot (F x) (gradient χ x))
  have h2 := hcv (fun x => f x * χ x)
  show ∫ y in O, dot (chartFlattenJacobian Q i γ y *ᵥ F (chartUnflatten Q i γ y))
      (gradient φ y) = -∫ y in O, f (chartUnflatten Q i γ y) * φ y
  rw [setIntegral_congr_fun hOo.measurableSet hpt, h1, hid, ← h2]
  simp only [← hφχ]

/-- **Transport of the equation** `-∇·(A∇u) = h` (H5b): with `v = u ∘ Ψ` and
`∇v = DΨᵀ (∇u ∘ Ψ)`, the equation becomes `-∇·(B∇v) = h ∘ Ψ` on `Φ(V)`,
`B = (DΦ A DΦᵀ) ∘ Ψ` (`flattenedCoefficient`). Stated with `f = -h`. -/
theorem HasWeakDivergence.comp_chartUnflatten_mulVec {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContDiffOn ℝ 1 γ W) {V : Set (Vec d)} (hV : IsOpen V) (hVW : V ⊆ chartDomain Q i W)
    {A : Vec d → Mat d} {Du : Vec d → Vec d} {f : Vec d → ℝ}
    (hF : HasWeakDivergence V (fun x => A x *ᵥ Du x) f) :
    HasWeakDivergence (chartUnflatten Q i γ ⁻¹' V)
      (fun y => flattenedCoefficient Q i γ A y *ᵥ
        ((chartUnflattenJacobian Q i γ y)ᵀ *ᵥ Du (chartUnflatten Q i γ y)))
      (fun y => f (chartUnflatten Q i γ y)) := by
  simp only [flattenedCoefficient_mulVec hQ]
  exact hF.comp_chartUnflatten hQ hW hγ hV hVW

end QSH
