import QuantitativeStochasticHomogenization.AppB.KadlecIdentity
import QuantitativeStochasticHomogenization.AppB.SmoothConvexApprox
import QuantitativeStochasticHomogenization.AppB.BoundaryCoarea
import QuantitativeStochasticHomogenization.Ch03.Sec03.SkewHessian
import QuantitativeStochasticHomogenization.AppB.C11ChartCover
import QuantitativeStochasticHomogenization.AppB.C11Flattening

/-!
# The sign of Kadlec's identity on a smooth convex domain

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on convex domains (AKM 28572-28586, which
cite Grisvard 3.1.2.1). Plan row K2, continued: the identity of `KadlecIdentity.lean` on one flat
chart is moved to the charts of a smooth convex domain (`IsSmoothConvexDomain`, row K1) and summed
over a partition of unity. The output is the hypothesis of row K3 in its integral form: for `φ ∈ C³`
vanishing on `∂U`, `∫_U |∇²φ|² ≤ ∫_U (Δφ)²`.

Filled gap (AKM 28572-28586 cite the result without proof; route per `RULING-B18-B14.md`).

* `kadlecFieldVec φ = ∇φ Δφ - ∇²φ ∇φ` in the coordinates of `ℝ^d`, with divergence
  `(Δφ)² - |∇²φ|²` (`sum_coordinateDerivative_kadlecFieldVec`).
* **Change of coordinates.** For a linear map `M : ℝⁿ × ℝ → ℝ^{n+1}` whose matrix is orthogonal,
  the flat partial derivatives of `φ ∘ M`, its Laplacian, its Kadlec field and the divergence of a
  field are those of `φ` in the new basis (`kadlecField_comp_clm`, `sum_kadlecPartial_comp_clm`).
-/

open MeasureTheory Filter Topology Set
open scoped Matrix

noncomputable section

namespace QSH

/-! ## Derivative rules in the coordinates of `ℝ^d` -/

section VecRules

variable {d : ℕ}

private theorem fderiv_apply_eq_sum_kad {χ : Vec d → ℝ} (x v : Vec d) :
    fderiv ℝ χ x v = ∑ k, v k * coordinateDerivative k χ x := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : Pi.single k (v k) = v k • unitVector k := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]
  rw [h, map_smul, smul_eq_mul]
  rfl

theorem contDiff_coordinateDerivative_of_succ {m : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (j : Fin d) : ContDiff ℝ m (coordinateDerivative j f) :=
  (hf.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem coordinateDerivative_fun_mul_apply {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordinateDerivative j (fun y => f y * g y) x =
      coordinateDerivative j f x * g x + f x * coordinateDerivative j g x := by
  unfold coordinateDerivative
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem coordinateDerivative_const_mul_apply {f : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (j : Fin d) :
    coordinateDerivative j (fun y => c * f y) x = c * coordinateDerivative j f x := by
  unfold coordinateDerivative
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  rfl

theorem coordinateDerivative_fun_sub_apply {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordinateDerivative j (fun y => f y - g y) x =
      coordinateDerivative j f x - coordinateDerivative j g x := by
  unfold coordinateDerivative
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

theorem coordinateDerivative_fun_sum_apply {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    {x : Vec d} (hf : ∀ l ∈ s, DifferentiableAt ℝ (f l) x) (j : Fin d) :
    coordinateDerivative j (fun y => ∑ l ∈ s, f l y) x =
      ∑ l ∈ s, coordinateDerivative j (f l) x := by
  unfold coordinateDerivative
  rw [(HasFDerivAt.fun_sum fun l hl => (hf l hl).hasFDerivAt).fderiv]
  simp

end VecRules

/-! ## The Kadlec field in the coordinates of `ℝ^d` -/

section VecField

variable {d : ℕ}

/-- The Kadlec field `V = ∇φ Δφ - ∇²φ ∇φ` in the coordinates of `ℝ^d`:
`V_k = ∂_k φ ∑_l ∂_l ∂_l φ - ∑_l ∂_l ∂_k φ ∂_l φ`. -/
def kadlecFieldVec (φ : Vec d → ℝ) (x : Vec d) : Vec d := fun k =>
  coordinateDerivative k φ x * ∑ l, coordinateDerivative l (coordinateDerivative l φ) x -
    ∑ l, coordinateDerivative l (coordinateDerivative k φ) x * coordinateDerivative l φ x

theorem contDiff_kadlecFieldVec_apply {φ : Vec d → ℝ} (hφ : ContDiff ℝ 3 φ) (k : Fin d) :
    ContDiff ℝ 1 fun x => kadlecFieldVec φ x k := by
  have h2 : ∀ k, ContDiff ℝ 2 (coordinateDerivative k φ) := fun k =>
    contDiff_coordinateDerivative_of_succ (m := 2) hφ k
  have h1 : ∀ k l, ContDiff ℝ 1 (coordinateDerivative l (coordinateDerivative k φ)) :=
    fun k l => contDiff_coordinateDerivative_of_succ (m := 1) (h2 k) l
  exact (((h2 k).of_le (by norm_num)).mul (ContDiff.sum fun l _ => h1 l l)).sub
    (ContDiff.sum fun l _ => (h1 k l).mul ((h2 l).of_le (by norm_num)))

/-- **The divergence of the Kadlec field**: `div V = (Δφ)² - |∇²φ|²` for `φ ∈ C³`. -/
theorem sum_coordinateDerivative_kadlecFieldVec {φ : Vec d → ℝ} (hφ : ContDiff ℝ 3 φ)
    (x : Vec d) :
    ∑ k, coordinateDerivative k (fun y => kadlecFieldVec φ y k) x =
      (∑ l, coordinateDerivative l (coordinateDerivative l φ) x) ^ 2 -
        ∑ k, ∑ l, coordinateDerivative l (coordinateDerivative k φ) x ^ 2 := by
  have h2 : ∀ k, ContDiff ℝ 2 (coordinateDerivative k φ) := fun k =>
    contDiff_coordinateDerivative_of_succ (m := 2) hφ k
  have h1 : ∀ k l, ContDiff ℝ 1 (coordinateDerivative l (coordinateDerivative k φ)) :=
    fun k l => contDiff_coordinateDerivative_of_succ (m := 1) (h2 k) l
  have d0 : ∀ k, DifferentiableAt ℝ (coordinateDerivative k φ) x := fun k =>
    (h2 k).differentiable two_ne_zero x
  have d1 : ∀ k l, DifferentiableAt ℝ (coordinateDerivative l (coordinateDerivative k φ)) x :=
    fun k l => (h1 k l).differentiable one_ne_zero x
  have dS : DifferentiableAt ℝ
      (fun y => ∑ l, coordinateDerivative l (coordinateDerivative l φ) y) x :=
    DifferentiableAt.fun_sum fun l _ => d1 l l
  have dT : ∀ k, DifferentiableAt ℝ (fun y => ∑ l, coordinateDerivative l
      (coordinateDerivative k φ) y * coordinateDerivative l φ y) x := fun k =>
    DifferentiableAt.fun_sum fun l _ => (d1 k l).fun_mul (d0 l)
  have hsym : ∀ k l, coordinateDerivative l (coordinateDerivative k φ) x =
      coordinateDerivative k (coordinateDerivative l φ) x := fun k l =>
    coordinateDerivative_comm_of_contDiff_two (hφ.of_le (by norm_num)) l k x
  have hsym3 : ∀ k l,
      coordinateDerivative k (coordinateDerivative l (coordinateDerivative l φ)) x =
        coordinateDerivative l (coordinateDerivative k (coordinateDerivative l φ)) x :=
    fun k l => coordinateDerivative_comm_of_contDiff_two (h2 l) k l x
  have hk : ∀ k, coordinateDerivative k (fun y => kadlecFieldVec φ y k) x =
      coordinateDerivative k (coordinateDerivative k φ) x *
          ∑ l, coordinateDerivative l (coordinateDerivative l φ) x +
        coordinateDerivative k φ x *
          ∑ l, coordinateDerivative l (coordinateDerivative k (coordinateDerivative l φ)) x -
        ∑ l, (coordinateDerivative k (coordinateDerivative l (coordinateDerivative k φ)) x *
            coordinateDerivative l φ x +
          coordinateDerivative l (coordinateDerivative k φ) x ^ 2) := by
    intro k
    simp only [kadlecFieldVec]
    rw [coordinateDerivative_fun_sub_apply ((d0 k).fun_mul dS) (dT k),
      coordinateDerivative_fun_mul_apply (d0 k) dS,
      coordinateDerivative_fun_sum_apply _ (fun l _ => d1 l l),
      coordinateDerivative_fun_sum_apply _ (fun l _ => (d1 k l).fun_mul (d0 l))]
    rw [Finset.sum_congr rfl fun l _ => hsym3 k l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coordinateDerivative_fun_mul_apply (d1 k l) (d0 l), hsym l k]
    ring
  simp only [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, sq]
  rw [Finset.sum_comm (f := fun k l => coordinateDerivative k (coordinateDerivative l
    (coordinateDerivative k φ)) x * coordinateDerivative l φ x)]
  simp only [Finset.sum_mul]
  have e : ∀ k l, coordinateDerivative k φ x *
      coordinateDerivative l (coordinateDerivative k (coordinateDerivative l φ)) x =
      coordinateDerivative l (coordinateDerivative k (coordinateDerivative l φ)) x *
        coordinateDerivative k φ x := fun k l => mul_comm _ _
  simp only [e]
  rw [Finset.sum_comm (f := fun (a b : Fin d) =>
    coordinateDerivative b (coordinateDerivative b φ) x *
      coordinateDerivative a (coordinateDerivative a φ) x)]
  ring

end VecField

/-! ## Orthogonal changes of coordinates `ℝⁿ × ℝ → ℝ^{n+1}` -/

section Covariance

variable {n : ℕ}

/-- The orthogonality of a matrix `c_{ak}` (rows indexed by the flat directions `a`):
`∑_a c_{ak} c_{aj} = δ_{kj}`. -/
def KadlecOrthCols (c : Option (Fin n) → Fin (n + 1) → ℝ) : Prop :=
  ∀ k j, ∑ a, c a k * c a j = if k = j then 1 else 0

theorem KadlecOrthCols.sum_sum_sum {c : Option (Fin n) → Fin (n + 1) → ℝ}
    (hO : KadlecOrthCols c) (F : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ a, ∑ j, ∑ k, c a j * c a k * F j k = ∑ k, F k k := by
  calc ∑ a, ∑ j, ∑ k, c a j * c a k * F j k = ∑ j, ∑ k, (∑ a, c a j * c a k) * F j k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = ∑ k, F k k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [hO]
          simp
        · intro k _ hkj
          rw [hO]
          simp [Ne.symm hkj]
        · intro h
          exact absurd (Finset.mem_univ j) h

/-- The coefficient `c_{ak} = (M e_a)_k` of a linear map `M : ℝⁿ × ℝ → ℝ^{n+1}`. -/
def kadlecCoeff (M : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1)) (a : Option (Fin n))
    (k : Fin (n + 1)) : ℝ :=
  M (kadlecDir a) k

/-- **The chain rule for a linear change of coordinates**: `∂_a (f ∘ M) = ∑_k c_{ak} ∂_k f ∘ M`. -/
theorem kadlecPartial_comp_clm {f : Vec (n + 1) → ℝ}
    (M : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1)) {z : (Fin n → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f (M z)) (a : Option (Fin n)) :
    kadlecPartial (fun z => f (M z)) a z =
      ∑ k, kadlecCoeff M a k * coordinateDerivative k f (M z) := by
  unfold kadlecPartial
  have h := hf.hasFDerivAt.comp z M.hasFDerivAt
  change fderiv ℝ (f ∘ M) z (kadlecDir a) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_kad]
  rfl

/-- The second flat derivatives of `φ ∘ M`:
`∂_a ∂_b (φ ∘ M) = ∑_{j,k} c_{aj} c_{bk} ∂_j ∂_k φ ∘ M`. -/
theorem kadlecHess_comp_clm {φ : Vec (n + 1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (M : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1)) (a b : Option (Fin n))
    (z : (Fin n → ℝ) × ℝ) :
    kadlecHess (fun z => φ (M z)) a b z =
      ∑ j, ∑ k, kadlecCoeff M a j * kadlecCoeff M b k *
        coordinateDerivative j (coordinateDerivative k φ) (M z) := by
  have h1 : ∀ k, ContDiff ℝ 1 (coordinateDerivative k φ) := fun k =>
    contDiff_coordinateDerivative_of_succ (m := 1) hφ k
  have e : kadlecPartial (fun z => φ (M z)) b = fun z =>
      (fun x => ∑ k, kadlecCoeff M b k * coordinateDerivative k φ x) (M z) := by
    funext z
    exact kadlecPartial_comp_clm M ((hφ.differentiable two_ne_zero) _) b
  have hg : DifferentiableAt ℝ (fun x => ∑ k, kadlecCoeff M b k * coordinateDerivative k φ x)
      (M z) := DifferentiableAt.fun_sum fun k _ =>
    ((h1 k).differentiable one_ne_zero _).const_mul _
  rw [kadlecHess, e, kadlecPartial_comp_clm M hg a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordinateDerivative_fun_sum_apply _ fun k _ =>
    ((h1 k).differentiable one_ne_zero _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinateDerivative_const_mul_apply ((h1 k).differentiable one_ne_zero _)]
  ring

/-- The flat Laplacian of `φ ∘ M` is the Laplacian of `φ`, for an orthogonal `M`. -/
theorem kadlecLaplacian_comp_clm {φ : Vec (n + 1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1)} (hO : KadlecOrthCols (kadlecCoeff M))
    (z : (Fin n → ℝ) × ℝ) :
    kadlecLaplacian (fun z => φ (M z)) z =
      ∑ k, coordinateDerivative k (coordinateDerivative k φ) (M z) := by
  simp only [kadlecLaplacian, kadlecHess_comp_clm hφ M]
  exact hO.sum_sum_sum fun j k => coordinateDerivative j (coordinateDerivative k φ) (M z)

/-- **The Kadlec field of `φ ∘ M`** is the Kadlec field of `φ` in the new basis:
`V_a(φ ∘ M) = ∑_k c_{ak} V_k(φ) ∘ M`, for an orthogonal `M`. -/
theorem kadlecField_comp_clm {φ : Vec (n + 1) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1)} (hO : KadlecOrthCols (kadlecCoeff M))
    (a : Option (Fin n)) (z : (Fin n → ℝ) × ℝ) :
    kadlecField (fun z => φ (M z)) a z =
      ∑ k, kadlecCoeff M a k * kadlecFieldVec φ (M z) k := by
  set c := kadlecCoeff M
  set x := M z
  set D : Fin (n + 1) → ℝ := fun k => coordinateDerivative k φ x
  set H : Fin (n + 1) → Fin (n + 1) → ℝ := fun j k =>
    coordinateDerivative j (coordinateDerivative k φ) x
  have hsym : ∀ j k, H j k = H k j := fun j k =>
    coordinateDerivative_comm_of_contDiff_two hφ j k x
  have hP : ∀ b, kadlecPartial (fun z => φ (M z)) b z = ∑ l, c b l * D l := fun b =>
    kadlecPartial_comp_clm M ((hφ.differentiable two_ne_zero) _) b
  have hL := kadlecLaplacian_comp_clm hφ hO z
  have hH : ∀ b, kadlecHess (fun z => φ (M z)) a b z = ∑ j, ∑ k, c a j * c b k * H j k :=
    fun b => kadlecHess_comp_clm hφ M a b z
  have h2 : ∑ b, (∑ l, c b l * D l) * (∑ j, ∑ k, c a j * c b k * H j k) =
      ∑ j, c a j * ∑ k, H j k * D k := by
    have e : ∀ b, (∑ l, c b l * D l) * (∑ j, ∑ k, c a j * c b k * H j k) =
        ∑ l, ∑ k, c b l * c b k * (D l * ∑ j, c a j * H j k) := fun b => by
      have e1 : ∑ j, ∑ k, c a j * c b k * H j k = ∑ k, c b k * ∑ j, c a j * H j k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [hO.sum_sum_sum fun l k => D l * ∑ j, c a j * H j k]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  unfold kadlecField
  rw [hP, hL]
  simp only [hH, hP]
  rw [h2]
  simp only [kadlecFieldVec, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hjk : ∀ k, c a j * (H j k * D k) = c a j *
        (coordinateDerivative k (coordinateDerivative j φ) x * coordinateDerivative k φ x) :=
      fun k => by rw [hsym j k]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hjk k

/-- **The divergence in the new basis.** For a field `W` on `ℝ^{n+1}` with `C¹` components and
`W̃_a = ∑_k c_{ak} W_k ∘ M` (`M` orthogonal), `∑_a ∂_a W̃_a = (div W) ∘ M`. -/
theorem sum_kadlecPartial_comp_clm {W : Vec (n + 1) → Vec (n + 1)}
    (hW : ∀ k, Differentiable ℝ fun x => W x k)
    {M : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1)} (hO : KadlecOrthCols (kadlecCoeff M))
    (z : (Fin n → ℝ) × ℝ) :
    ∑ a, kadlecPartial (fun z => ∑ k, kadlecCoeff M a k * W (M z) k) a z =
      ∑ k, coordinateDerivative k (fun x => W x k) (M z) := by
  have e : ∀ a, kadlecPartial (fun z => ∑ k, kadlecCoeff M a k * W (M z) k) a z =
      ∑ j, ∑ k, kadlecCoeff M a j * kadlecCoeff M a k *
        coordinateDerivative j (fun x => W x k) (M z) := fun a => by
    have hf : DifferentiableAt ℝ (fun x => ∑ k, kadlecCoeff M a k * W x k) (M z) :=
      DifferentiableAt.fun_sum fun k _ => ((hW k) _).const_mul _
    rw [kadlecPartial_comp_clm M hf a]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordinateDerivative_fun_sum_apply _ fun k _ => ((hW k) _).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coordinateDerivative_const_mul_apply ((hW k) _)]
    ring
  simp only [e]
  exact hO.sum_sum_sum fun j k => coordinateDerivative j (fun x => W x k) (M z)

end Covariance

/-! ## The sign of the boundary term for a function convex near the point -/

/-- **The Hessian of a function convex on an open set is positive semidefinite there**:
`D²γ(y)(v, v) ≥ 0` for `γ ∈ C²` convex on an open `S ∋ y`. As in
`fderiv_fderiv_nonneg_of_convexOn`, on the part of the line `s ↦ y + s v` inside `S`. -/
theorem fderiv_fderiv_nonneg_of_convexOn_isOpen {n : ℕ} {γ : (Fin n → ℝ) → ℝ}
    (hγ : ContDiff ℝ 2 γ) {S : Set (Fin n → ℝ)} (hS : IsOpen S) (hc : ConvexOn ℝ S γ)
    {y : Fin n → ℝ} (hy : y ∈ S) (v : Fin n → ℝ) : 0 ≤ fderiv ℝ (fderiv ℝ γ) y v v := by
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγ2 : Differentiable ℝ (fderiv ℝ γ) :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set ℓ : ℝ → (Fin n → ℝ) := fun s => y + s • v with hℓ
  have hℓd : ∀ s, HasDerivAt ℓ v s := fun s => by
    simpa [hℓ] using ((hasDerivAt_id s).smul_const v).const_add y
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  set I : Set ℝ := ℓ ⁻¹' S with hI
  have hIo : IsOpen I := hS.preimage hℓc
  have hI0 : (0 : ℝ) ∈ I := by simpa [hI, hℓ] using hy
  have hφc : ConvexOn ℝ I (γ ∘ ℓ) := by
    have h := hc.comp_affineMap (AffineMap.lineMap y (y + v))
    have e : (γ ∘ ⇑(AffineMap.lineMap y (y + v) : ℝ →ᵃ[ℝ] (Fin n → ℝ))) = γ ∘ ℓ := by
      funext s
      simp [hℓ, AffineMap.lineMap_apply_module', add_comm]
    have e' : (⇑(AffineMap.lineMap y (y + v) : ℝ →ᵃ[ℝ] (Fin n → ℝ))) ⁻¹' S = I := by
      ext s
      simp [hI, hℓ, AffineMap.lineMap_apply_module', add_comm]
    rw [e', e] at h
    exact h
  have hφd : ∀ s, HasDerivAt (γ ∘ ℓ) (fderiv ℝ γ (ℓ s) v) s := fun s =>
    (hγd (ℓ s)).hasFDerivAt.comp_hasDerivAt s (hℓd s)
  have hderiv : deriv (γ ∘ ℓ) = fun s => fderiv ℝ γ (ℓ s) v := funext fun s => (hφd s).deriv
  have hmono : MonotoneOn (deriv (γ ∘ ℓ)) I :=
    hφc.monotoneOn_deriv fun s _ => (hφd s).differentiableAt
  rw [hderiv] at hmono
  have hφ2 : HasDerivAt (fun s => fderiv ℝ γ (ℓ s) v) (fderiv ℝ (fderiv ℝ γ) y v v) 0 := by
    have h1 : HasDerivAt (fun s => fderiv ℝ γ (ℓ s)) (fderiv ℝ (fderiv ℝ γ) (ℓ 0) v) 0 :=
      (hγ2 (ℓ 0)).hasFDerivAt.comp_hasDerivAt 0 (hℓd 0)
    have hℓ0 : ℓ 0 = y := by simp [hℓ]
    rw [hℓ0] at h1
    simpa using h1.clm_apply (hasDerivAt_const 0 v)
  have hlim := hφ2.tendsto_slope_zero_right
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hIo.mem_nhds hI0)] with s
    (hs : 0 < s) hsI
  have hle := hmono hI0 hsI hs.le
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (by simpa using hle))

/-- **The sign of Kadlec's boundary term where the chart is convex**: for `γ ∈ C²` convex on an
open `S ∋ y`, `(1 + |∇γ|²) tr ∇²γ - ∇γ · ∇²γ ∇γ ≥ 0` at `y`. -/
theorem kadlec_boundary_sign_of_isOpen {n : ℕ} {γ : (Fin n → ℝ) → ℝ} (hγ : ContDiff ℝ 2 γ)
    {S : Set (Fin n → ℝ)} (hS : IsOpen S) (hc : ConvexOn ℝ S γ) {y : Fin n → ℝ} (hy : y ∈ S) :
    0 ≤ (1 + ∑ k, kadlecPartial' γ k y ^ 2) * ∑ k, kadlecHess' γ k k y -
      ∑ i, ∑ j, kadlecPartial' γ i y * kadlecPartial' γ j y * kadlecHess' γ j i y := by
  have hγ2 : DifferentiableAt ℝ (fderiv ℝ γ) y :=
    ((hγ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  exact trace_P_mul_nonneg (fun k => kadlecPartial' γ k y) (fun i j => kadlecHess' γ j i y)
    fun v => by
      rw [kadlecBilin_hess_eq hγ2]
      exact fderiv_fderiv_nonneg_of_convexOn_isOpen hγ hS hc hy v

/-! ## The chart map `z ↦ Qᵀ ι_i(z)` -/

section ChartMap

variable {n : ℕ}

/-- Insert `t` at the coordinate `i`: `(v, t) ↦ ι_i(v, t)`, as a continuous linear map. -/
def kadlecInsertCLM (i : Fin (n + 1)) : ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Fin.insertNth i z.2 z.1
      map_add' := fun z w => by
        ext k
        rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
        · simp
        · simp [Fin.insertNth_apply_succAbove]
      map_smul' := fun c z => by
        ext k
        rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
        · simp
        · simp [Fin.insertNth_apply_succAbove] }

theorem kadlecInsertCLM_apply (i : Fin (n + 1)) (z : (Fin n → ℝ) × ℝ) :
    kadlecInsertCLM i z = Fin.insertNth i z.2 z.1 := rfl

/-- The chart map `M z = Qᵀ ι_i(z)` from flat coordinates to `ℝ^{n+1}`. -/
def kadlecChartCLM (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    ((Fin n → ℝ) × ℝ) →L[ℝ] Vec (n + 1) :=
  (LinearMap.toContinuousLinearMap (Matrix.toLin' Qᵀ)).comp (kadlecInsertCLM i)

theorem kadlecChartCLM_apply (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (z : (Fin n → ℝ) × ℝ) : kadlecChartCLM Q i z = Qᵀ *ᵥ Fin.insertNth i z.2 z.1 := by
  simp [kadlecChartCLM, kadlecInsertCLM_apply, Matrix.toLin'_apply]

/-- The inverse of the chart map, `x ↦ ((Q x)', (Q x)_i)`. -/
def kadlecChartInv (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (x : Vec (n + 1)) : (Fin n → ℝ) × ℝ :=
  (Fin.removeNth i (Q *ᵥ x), (Q *ᵥ x) i)

theorem continuous_kadlecChartInv (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : Continuous (kadlecChartInv Q i) := by
  have hQ : Continuous fun x : Vec (n + 1) => Q *ᵥ x := Continuous.matrix_mulVec
    continuous_const continuous_id
  exact (continuous_pi fun m => (continuous_apply (i.succAbove m)).comp hQ).prodMk
    ((continuous_apply i).comp hQ)

variable {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

theorem kadlecChartInv_kadlecChartCLM (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (z : (Fin n → ℝ) × ℝ) :
    kadlecChartInv Q i (kadlecChartCLM Q i z) = z := by
  rw [kadlecChartCLM_apply, kadlecChartInv, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ,
    Fin.removeNth_insertNth, Fin.insertNth_apply_same]

theorem kadlecChartCLM_kadlecChartInv (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (x : Vec (n + 1)) :
    kadlecChartCLM Q i (kadlecChartInv Q i x) = x := by
  rw [kadlecChartCLM_apply, kadlecChartInv, Fin.insertNth_self_removeNth,
    orthogonal_transpose_mulVec_mulVec hQ]

/-- The chart map as a measurable equivalence. -/
def kadlecChartEquiv (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ Vec (n + 1) where
  toFun := kadlecChartCLM Q i
  invFun := kadlecChartInv Q i
  left_inv := kadlecChartInv_kadlecChartCLM hQ i
  right_inv := kadlecChartCLM_kadlecChartInv hQ i
  measurable_toFun := (kadlecChartCLM Q i).continuous.measurable
  measurable_invFun := (continuous_kadlecChartInv Q i).measurable

/-- **The chart map preserves the measure.** -/
theorem measurePreserving_kadlecChartCLM (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : MeasurePreserving (kadlecChartCLM Q i) volume volume := by
  have hs : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ)) volume volume := by
    simpa only [← Measure.volume_eq_prod] using
      Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
        (ν := (volume : Measure ℝ))
  have hins : MeasurePreserving (kadlecInsertCLM i) volume volume := by
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.comp hs
    convert h using 1
    funext z
    rfl
  have hdet : Qᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_ne_zero_of_mem_orthogonalGroup hQ
  have hQt : MeasurePreserving (Matrix.toLin' Qᵀ) volume volume := by
    refine ⟨(LinearMap.toContinuousLinearMap (Matrix.toLin' Qᵀ)).continuous.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Matrix.det_transpose, abs_inv,
      abs_det_of_mem_orthogonalGroup hQ, inv_one, ENNReal.ofReal_one, one_smul]
  exact hQt.comp hins

/-- `∫ f = ∫ f ∘ M` over the whole space. -/
theorem integral_comp_kadlecChartCLM (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (f : Vec (n + 1) → ℝ) :
    ∫ z, f (kadlecChartCLM Q i z) = ∫ x, f x :=
  (show MeasurePreserving (kadlecChartEquiv hQ i) volume volume from
    measurePreserving_kadlecChartCLM hQ i).integral_comp' f

/-- The flat directions `a` and the coordinates of `ℝ^{n+1}`: `none ↦ i`, `some m ↦ σ(m)`. -/
def kadlecDirIndex (i : Fin (n + 1)) : Option (Fin n) → Fin (n + 1)
  | none => i
  | some m => i.succAbove m

theorem kadlecInsertCLM_kadlecDir (i : Fin (n + 1)) (a : Option (Fin n)) :
    kadlecInsertCLM i (kadlecDir a) = Pi.single (kadlecDirIndex i a) 1 := by
  rw [kadlecInsertCLM_apply]
  ext k
  cases a with
  | none =>
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
    · simp [kadlecDir, kadlecDirIndex]
    · simp [kadlecDir, kadlecDirIndex, Fin.insertNth_apply_succAbove]
  | some m =>
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    · simp [kadlecDir, kadlecDirIndex]
    · simp [kadlecDir, kadlecDirIndex, Fin.insertNth_apply_succAbove, Pi.single_apply,
        (Fin.succAbove_right_injective (p := i)).eq_iff]

theorem kadlecCoeff_kadlecChartCLM (i : Fin (n + 1)) (a : Option (Fin n)) (k : Fin (n + 1)) :
    kadlecCoeff (kadlecChartCLM Q i) a k = Q (kadlecDirIndex i a) k := by
  unfold kadlecCoeff
  rw [show kadlecChartCLM Q i (kadlecDir a) = Qᵀ *ᵥ kadlecInsertCLM i (kadlecDir a) by
    rw [kadlecChartCLM_apply, kadlecInsertCLM_apply], kadlecInsertCLM_kadlecDir]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The chart map is orthogonal.** -/
theorem kadlecOrthCols_kadlecChartCLM (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : KadlecOrthCols (kadlecCoeff (kadlecChartCLM Q i)) := by
  intro k j
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 hQ
  have h := congrFun (congrFun hQQ k) j
  rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ i] at h
  simp only [Matrix.transpose_apply, Matrix.one_apply] at h
  simp only [kadlecCoeff_kadlecChartCLM, Fintype.sum_option, kadlecDirIndex]
  exact h

end ChartMap

/-! ## Local dependence of the flat derivatives -/

section Local

variable {n : ℕ} {f g : (Fin n → ℝ) × ℝ → ℝ} {z : (Fin n → ℝ) × ℝ}

theorem kadlecPartial_congr_of_eventuallyEq (h : f =ᶠ[𝓝 z] g) (a : Option (Fin n)) :
    kadlecPartial f a z = kadlecPartial g a z := by
  unfold kadlecPartial
  rw [h.fderiv_eq]

theorem kadlecPartial_eventuallyEq (h : f =ᶠ[𝓝 z] g) (a : Option (Fin n)) :
    kadlecPartial f a =ᶠ[𝓝 z] kadlecPartial g a :=
  h.eventuallyEq_nhds.mono fun _ hy => kadlecPartial_congr_of_eventuallyEq hy a

/-- The Kadlec field at `z` depends only on the germ at `z`. -/
theorem kadlecField_congr_of_eventuallyEq (h : f =ᶠ[𝓝 z] g) (a : Option (Fin n)) :
    kadlecField f a z = kadlecField g a z := by
  simp only [kadlecField, kadlecLaplacian, kadlecHess, kadlecPartial_congr_of_eventuallyEq h,
    fun b c => kadlecPartial_congr_of_eventuallyEq (kadlecPartial_eventuallyEq h b) c]

theorem kadlecPartial_eq_zero_of_notMem_tsupport (hz : z ∉ tsupport f) (a : Option (Fin n)) :
    kadlecPartial f a z = 0 := by
  unfold kadlecPartial
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
  rfl

end Local

/-! ## One chart of a convex domain -/

section ChartPiece

variable {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- `ζ ∘ M` has compact support. -/
theorem hasCompactSupport_comp_kadlecChartCLM
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    {ζ : Vec (n + 1) → ℝ} (hζc : HasCompactSupport ζ) :
    HasCompactSupport fun z => ζ (kadlecChartCLM Q i z) := by
  refine HasCompactSupport.intro (hζc.isCompact.image (continuous_kadlecChartInv Q i))
    fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, ?_⟩
  exact kadlecChartInv_kadlecChartCLM hQ i z

/-- **Kadlec's identity on one chart of a convex domain, with the sign.** Let `M` be the chart map
of `Q`, `i`, let `ζ ≥ 0` be `C¹` with compact support, and let `B` be an open set of flat
coordinates containing `M⁻¹(supp ζ)`, on which the domain is the region above the graph of a `C³`
function `γ`, `φ` vanishes on that graph, and `γ` is convex near each point of the projection of
`B`.
Then `∫_U div(ζ V) ≥ 0` for the Kadlec field `V` of `φ ∈ C³`. In the flat coordinates
`ψ = φ ∘ M` coincides on `B` with `ũ(z) = ψ(z) - ψ(z', γ(z'))`, which vanishes on the whole graph;
the divergence theorem `kadlec_flat_divergence`, the boundary term `kadlec_boundary_term` and its
sign `kadlec_boundary_sign_of_isOpen` give the claim. -/
theorem integral_div_kadlecFieldVec_chart_nonneg
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    {U : Set (Vec (n + 1))} (hUm : MeasurableSet U) {φ : Vec (n + 1) → ℝ}
    (hφ : ContDiff ℝ 3 φ) {ζ : Vec (n + 1) → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζ0 : ∀ x, 0 ≤ ζ x) {γ : (Fin n → ℝ) → ℝ}
    (hγ : ContDiff ℝ 3 γ) {B : Set ((Fin n → ℝ) × ℝ)} (hBo : IsOpen B)
    (hsupp : ∀ x ∈ tsupport ζ, kadlecChartInv Q i x ∈ B)
    (hU : ∀ z ∈ B, (kadlecChartCLM Q i z ∈ U ↔ γ z.1 < z.2))
    (h0 : ∀ z ∈ B, φ (kadlecChartCLM Q i (z.1, γ z.1)) = 0)
    (hconv : ∀ z ∈ B, ∃ S : Set (Fin n → ℝ), IsOpen S ∧ z.1 ∈ S ∧ ConvexOn ℝ S γ) :
    0 ≤ ∫ x in U, ∑ k, coordinateDerivative k (fun x => ζ x * kadlecFieldVec φ x k) x := by
  set M := kadlecChartCLM Q i with hMdef
  have hO := kadlecOrthCols_kadlecChartCLM hQ i
  have hMM : ∀ z, kadlecChartInv Q i (M z) = z := kadlecChartInv_kadlecChartCLM hQ i
  set ψ : (Fin n → ℝ) × ℝ → ℝ := fun z => φ (M z) with hψ
  set ζ' : (Fin n → ℝ) × ℝ → ℝ := fun z => ζ (M z) with hζ'
  set u : (Fin n → ℝ) × ℝ → ℝ := fun z => ψ z - ψ (z.1, γ z.1) with hu
  have hψd : ContDiff ℝ 3 ψ := hφ.comp M.contDiff
  have hud : ContDiff ℝ 3 u :=
    hψd.sub (hψd.comp (contDiff_fst.prodMk (hγ.comp contDiff_fst)))
  have hu0 : ∀ y, u (y, γ y) = 0 := fun y => by simp [hu]
  have huψ : ∀ z ∈ B, u =ᶠ[𝓝 z] ψ := fun z hz =>
    Filter.eventually_of_mem (hBo.mem_nhds hz) fun w hw => by
      show ψ w - ψ (w.1, γ w.1) = ψ w
      rw [show ψ (w.1, γ w.1) = 0 from h0 w hw, sub_zero]
  set W : Vec (n + 1) → Vec (n + 1) := fun x k => ζ x * kadlecFieldVec φ x k with hWdef
  have hWd : ∀ k, ContDiff ℝ 1 fun x => W x k := fun k =>
    hζ.mul (contDiff_kadlecFieldVec_apply hφ k)
  set W' : Option (Fin n) → (Fin n → ℝ) × ℝ → ℝ := fun a z => ζ' z * kadlecField u a z
    with hW'def
  have hW'd : ∀ a, ContDiff ℝ 1 (W' a) := fun a =>
    (hζ.comp M.contDiff).mul (contDiff_kadlecField hud a)
  have hζ'c : HasCompactSupport ζ' := hasCompactSupport_comp_kadlecChartCLM hQ i hζc
  have hW'c : ∀ a, HasCompactSupport (W' a) := fun a =>
    HasCompactSupport.mul_right (f' := kadlecField u a) hζ'c
  -- the divergence in flat coordinates
  have hdiv : ∀ z, U.indicator (fun x => ∑ k, coordinateDerivative k (fun x => W x k) x) (M z) =
      {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}.indicator
        (fun z => ∑ a, kadlecPartial (W' a) a z) z := by
    intro z
    by_cases hz : M z ∈ tsupport ζ
    · have hzB : z ∈ B := by simpa [hMM] using hsupp _ hz
      have hW : ∀ a, (fun z => ∑ k, kadlecCoeff M a k * W (M z) k) =ᶠ[𝓝 z] W' a := fun a =>
        Filter.eventually_of_mem (hBo.mem_nhds hzB) fun w hw => by
          simp only [hWdef, hW'def]
          rw [kadlecField_congr_of_eventuallyEq (huψ w hw),
            kadlecField_comp_clm (hφ.of_le (by norm_num)) hO, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      have hsum := sum_kadlecPartial_comp_clm (W := W)
        (fun k => (hWd k).differentiable one_ne_zero) hO z
      simp only [Set.indicator, Set.mem_ofPred_eq, hU z hzB]
      split_ifs
      · rw [← hsum]
        exact Finset.sum_congr rfl fun a _ => kadlecPartial_congr_of_eventuallyEq (hW a) a
      · rfl
    · have h1 : ∀ k, M z ∉ tsupport fun x => W x k := fun k hk =>
        hz (tsupport_mul_subset_left hk)
      have hζ'sub : tsupport ζ' ⊆ M ⁻¹' tsupport ζ :=
        closure_minimal (fun w hw => subset_tsupport ζ hw)
          ((isClosed_tsupport ζ).preimage M.continuous)
      have h2 : ∀ a, z ∉ tsupport (W' a) := fun a ha =>
        hz (hζ'sub (tsupport_mul_subset_left ha))
      simp only [Set.indicator]
      split_ifs <;> simp [coordinateDerivative_eq_zero_of_notMem_tsupport (h1 _),
        kadlecPartial_eq_zero_of_notMem_tsupport (h2 _)]
  have hint : ∫ x in U, ∑ k, coordinateDerivative k (fun x => W x k) x =
      ∫ z in {z : (Fin n → ℝ) × ℝ | γ z.1 < z.2}, ∑ a, kadlecPartial (W' a) a z := by
    rw [← integral_indicator hUm, ← integral_comp_kadlecChartCLM hQ i, ← integral_indicator]
    · exact integral_congr_ae (Eventually.of_forall hdiv)
    · exact measurableSet_lt (hγ.continuous.measurable.comp measurable_fst) measurable_snd
  rw [hint, kadlec_flat_divergence (hγ.of_le (by norm_num)) hW'd hW'c]
  refine integral_nonneg fun y => ?_
  simp only [Pi.zero_apply]
  have hb := kadlec_boundary_term hud (hγ.of_le (by norm_num)) hu0 y
  have e : (∑ m, kadlecPartial' γ m y * W' (some m) (y, γ y)) - W' none (y, γ y) =
      ζ' (y, γ y) * ((∑ m, kadlecPartial' γ m y * kadlecField u (some m) (y, γ y)) -
        kadlecField u none (y, γ y)) := by
    simp only [hW'def, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, hb]
  by_cases hy : ζ' (y, γ y) = 0
  · rw [hy, zero_mul]
  · have hyB : (y, γ y) ∈ B := by
      have := hsupp _ (subset_tsupport _ hy)
      simpa [hMM] using this
    obtain ⟨S, hSo, hyS, hSc⟩ := hconv _ hyB
    exact mul_nonneg (hζ0 _) (mul_nonneg (sq_nonneg _)
      (kadlec_boundary_sign_of_isOpen (hγ.of_le (by norm_num)) hSo hSc hyS))

end ChartPiece

/-! ## The charts of a smooth convex domain in flat coordinates -/

section Boxes

variable {n : ℕ}

/-- The coordinates other than `i` from a point of `ℝⁿ` (`coordsFin`), as a continuous linear
map. -/
def coordsFinCLM (i : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] ({k : Fin (n + 1) // k ≠ i} → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (Classical.choose (Fin.exists_succAbove_eq j.2))

theorem coordsFinCLM_apply (i : Fin (n + 1)) (v : Fin n → ℝ) :
    coordsFinCLM i v = coordsFin i v := rfl

variable {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

theorem mulVec_kadlecChartCLM (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (z : (Fin n → ℝ) × ℝ) :
    Q *ᵥ kadlecChartCLM Q i z = Fin.insertNth i z.2 z.1 := by
  rw [kadlecChartCLM_apply, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ]

/-- **A box chart at a boundary point.** At every `x₀ ∈ ∂U` of a smooth convex domain there are a
chart map `M` (of `Q`, `i`), a `C³` function `γ` and an open box `B ∋ M⁻¹ x₀` of flat coordinates
such that on `B` the domain is `{γ(z') < z_i}`, the graph points over `B` lie on `∂U`, and `γ` is
convex near each point of the projection of `B`. The chart function of `U` is extended from a ball
to `ℝⁿ` by a bump function. -/
theorem exists_kadlecChartBox {U : Set (Vec (n + 1))} (hU : IsSmoothConvexDomain U)
    {x₀ : Vec (n + 1)} (hx₀ : x₀ ∈ frontier U) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ, ∃ (i : Fin (n + 1)) (γ : (Fin n → ℝ) → ℝ)
      (B : Set ((Fin n → ℝ) × ℝ)), ContDiff ℝ 3 γ ∧ IsOpen B ∧ kadlecChartInv Q i x₀ ∈ B ∧
      (∀ z ∈ B, (kadlecChartCLM Q i z ∈ U ↔ γ z.1 < z.2)) ∧
      (∀ z ∈ B, kadlecChartCLM Q i (z.1, γ z.1) ∈ frontier U) ∧
      (∀ z ∈ B, ∃ S : Set (Fin n → ℝ), IsOpen S ∧ z.1 ∈ S ∧ ConvexOn ℝ S γ) := by
  obtain ⟨hUo, -, -, hch⟩ := hU
  obtain ⟨N, hNo, hx₀N, Q, hQ, i, γ, W, hWo, -, hmaps, hγs, -, hγc, hUN⟩ := hch x₀ hx₀
  set M := kadlecChartCLM Q i with hMdef
  set L := coordsFinCLM i with hLdef
  set g : (Fin n → ℝ) → ℝ := fun v => γ (L v) with hg
  set W' := L ⁻¹' W with hW'def
  have hW'o : IsOpen W' := hWo.preimage L.continuous
  have hgs : ContDiffOn ℝ 3 g W' :=
    (contDiffOn_infty.1 hγs 3).comp L.contDiff.contDiffOn fun v hv => hv
  have hgc : ConvexOn ℝ W' g := hγc.comp_linearMap (L : (Fin n → ℝ) →ₗ[ℝ] _)
  have hgcont : ∀ v ∈ W', ContinuousAt g v := fun v hv =>
    hgs.continuousOn.continuousAt (hW'o.mem_nhds hv)
  have hcoords : ∀ z : (Fin n → ℝ) × ℝ, coordsExcept i (Q *ᵥ M z) = L z.1 := fun z => by
    rw [mulVec_kadlecChartCLM hQ, coordsExcept_insertNth, coordsFinCLM_apply]
  have hmem : ∀ z, M z ∈ N → (M z ∈ U ↔ g z.1 < z.2) := fun z hz => by
    have h := Set.ext_iff.1 hUN (M z)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hz, and_true, true_and] at h
    rw [h, hcoords, mulVec_kadlecChartCLM hQ, Fin.insertNth_apply_same]
  have hW'M : ∀ z, M z ∈ N → z.1 ∈ W' := fun z hz => by
    have := hmaps hz
    simp only at this
    rw [hcoords] at this
    exact this
  have hfr : frontier U = closure U \ U := hUo.frontier_eq
  set z₀ := kadlecChartInv Q i x₀ with hz₀def
  have hz₀ : M z₀ = x₀ := kadlecChartCLM_kadlecChartInv hQ i x₀
  have hz₀N : M z₀ ∈ N := hz₀ ▸ hx₀N
  have hv₀ : z₀.1 ∈ W' := hW'M z₀ hz₀N
  have hx₀' : x₀ ∈ closure U \ U := hfr ▸ hx₀
  -- the boundary point is on the graph
  have ht₀ : z₀.2 = g z₀.1 := by
    refine le_antisymm (not_lt.1 fun h => hx₀'.2 (hz₀ ▸ (hmem z₀ hz₀N).2 h)) ?_
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ z in 𝓝 z₀, M z ∈ N ∧ z.2 < g z.1 :=
      (show ∀ᶠ z in 𝓝 z₀, M z ∈ N from
        M.continuous.continuousAt.preimage_mem_nhds (hNo.mem_nhds hz₀N)).and
        (ContinuousAt.eventually_lt continuous_snd.continuousAt
          ((hgcont _ hv₀).comp continuous_fst.continuousAt) hlt)
    have hev' := (continuous_kadlecChartInv Q i).continuousAt.eventually hev
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff_nhds.1 hx₀'.1 _ hev'
    have hxx : M (kadlecChartInv Q i x) = x := kadlecChartCLM_kadlecChartInv hQ i x
    have h1 : M (kadlecChartInv Q i x) ∈ U := hxx.symm ▸ hxU
    exact lt_asymm hx.2 ((hmem _ hx.1).1 h1)
  -- the radii
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 (hNo.preimage M.continuous) z₀ hz₀N
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW'o _ hv₀
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 (hgcont _ hv₀) (r / 2) (by positivity)
  set ε := min r (min (ρ / 3) δ) with hεdef
  have hε0 : 0 < ε := lt_min hr (lt_min (by positivity) hδ)
  have hεr : ε ≤ r := min_le_left _ _
  have hερ : ε ≤ ρ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  let χ : ContDiffBump z₀.1 := ⟨ε, 2 * ε, hε0, by linarith⟩
  set γ' : (Fin n → ℝ) → ℝ := fun v => χ v * g v with hγ'def
  have hcb : Metric.closedBall z₀.1 (2 * ε) ⊆ W' :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρW
  have hγ'eq : ∀ v ∈ Metric.ball z₀.1 ε, γ' v = g v := fun v hv => by
    simp only [hγ'def]
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hv), one_mul]
  have hγ' : ContDiff ℝ 3 γ' := by
    refine contDiff_iff_contDiffAt.2 fun v => ?_
    by_cases hv : v ∈ W'
    · exact χ.contDiff.contDiffAt.mul (hgs.contDiffAt (hW'o.mem_nhds hv))
    · have hvt : v ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hv (hcb h)
      have he : γ' =ᶠ[𝓝 v] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 hvt).mono fun w hw => by
          simp only [hγ'def]
          rw [hw, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  set B : Set ((Fin n → ℝ) × ℝ) := Metric.ball z₀.1 ε ×ˢ Metric.ball z₀.2 r with hBdef
  have hBN : ∀ z ∈ B, M z ∈ N := fun z hz => by
    refine hrN ?_
    rw [← ball_prod_same]
    exact ⟨Metric.ball_subset_ball hεr hz.1, hz.2⟩
  have hgr : ∀ v ∈ Metric.ball z₀.1 ε, dist (g v) z₀.2 < r / 2 := fun v hv => by
    rw [ht₀]
    exact hδg (lt_of_lt_of_le hv hεδ)
  have hBU : ∀ z ∈ B, (M z ∈ U ↔ γ' z.1 < z.2) := fun z hz => by
    rw [hγ'eq _ hz.1]
    exact hmem z (hBN z hz)
  refine ⟨Q, hQ, i, γ', B, hγ', Metric.isOpen_ball.prod Metric.isOpen_ball,
    ⟨Metric.mem_ball_self hε0, Metric.mem_ball_self hr⟩, hBU, fun z hz => ?_, fun z hz => ?_⟩
  · -- the graph points are boundary points
    set v := z.1
    have hv : v ∈ Metric.ball z₀.1 ε := hz.1
    rw [hγ'eq v hv, hfr]
    have hsB : ∀ s : ℝ, 0 ≤ s → s < r / 2 → (v, g v + s) ∈ B := fun s hs0 hs1 => by
      refine ⟨hv, ?_⟩
      have h1 := hgr v hv
      rw [Real.dist_eq] at h1
      show dist (g v + s) z₀.2 < r
      rw [Real.dist_eq]
      calc |g v + s - z₀.2| ≤ |g v - z₀.2| + |s| := by
            rw [show g v + s - z₀.2 = (g v - z₀.2) + s by ring]
            exact abs_add_le _ _
        _ < r := by rw [abs_of_nonneg hs0]; linarith
    have hgB : (v, g v) ∈ B := by simpa using hsB 0 le_rfl (by positivity)
    refine ⟨?_, fun h => lt_irrefl (g v) ((hmem _ (hBN _ hgB)).1 h)⟩
    have ht : Tendsto (fun s : ℝ => M (v, g v + s)) (𝓝[>] 0) (𝓝 (M (v, g v))) := by
      have hc : Continuous fun s : ℝ => M (v, g v + s) :=
        M.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 2)] with s hs
    exact (hmem _ (hBN _ (hsB s hs.1.le hs.2))).2 (by simpa using hs.1)
  · refine ⟨Metric.ball z₀.1 ε, Metric.isOpen_ball, hz.1, ?_⟩
    exact (hgc.subset ((Metric.ball_subset_ball (by linarith : ε ≤ ρ)).trans hρW)
      (convex_ball _ _)).congr fun v hv => (hγ'eq v hv).symm

end Boxes

/-! ## The sum over a partition of unity -/

section Assembly

variable {d : ℕ}

/-- The integral of a coordinate derivative of a `C¹` function with compact support vanishes. -/
theorem integral_coordinateDerivative_eq_zero_of_hasCompactSupport {F : Vec d → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (k : Fin d) :
    ∫ x, coordinateDerivative k F x = 0 := by
  have hint : Integrable (coordinateDerivative k F) :=
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hFc.fderiv_apply ℝ (unitVector k))
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := unitVector k)
    (f := F) (f' := coordinateDerivative k F) (g := fun _ => (1 : ℝ)) (g' := fun _ => (0 : ℝ))
    (by simpa using hint) (by simp)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hFc)
    (fun x _ => ((hF.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt _)
    (fun _ _ => hasDerivAt_const _ _)
  simp only [ContinuousLinearMap.mul_apply', mul_zero, mul_one, integral_zero] at key
  linarith

/-- **The sign of Kadlec's identity on a smooth convex domain** (the integral form of row K2, the
hypothesis `KadlecIdentitySign U` of row K3): for a bounded smooth convex domain `U` and `φ ∈ C³`
with `φ = 0` on `∂U`, `∫_U ∑_{k,j} (∂_j ∂_k φ)² ≤ ∫_U (Δφ)²`. With a partition of unity
`∑_o ζ_o = 1` near `\bar U`, subordinate to an interior set and to finitely many box charts
(`exists_kadlecChartBox`), `∫_U (Δφ)² - |∇²φ|² = ∑_o ∫_U div(ζ_o V)`; the interior term is `0` and
each chart term is `≥ 0` (`integral_div_kadlecFieldVec_chart_nonneg`). -/
theorem integral_sum_sq_hess_le_of_isSmoothConvexDomain {U : Set (Vec d)}
    (hU : IsSmoothConvexDomain U) (hb : Bornology.IsBounded U) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 3 φ) (h0 : ∀ x ∈ frontier U, φ x = 0) :
    ∫ x in U, ∑ k, ∑ j, coordinateDerivative j (coordinateDerivative k φ) x ^ 2 ≤
      ∫ x in U, (∑ k, coordinateDerivative k (coordinateDerivative k φ) x) ^ 2 := by
  cases d with
  | zero => simp
  | succ n =>
  have hUo : IsOpen U := hU.1
  have hcl : IsCompact (closure U) := hb.isCompact_closure
  have h2 : ∀ k, ContDiff ℝ 2 (coordinateDerivative k φ) := fun k =>
    contDiff_coordinateDerivative_of_succ (m := 2) hφ k
  have hH : ∀ k j, Continuous (coordinateDerivative j (coordinateDerivative k φ)) := fun k j =>
    (contDiff_coordinateDerivative_of_succ (m := 1) (h2 k) j).continuous
  have hI1 : IntegrableOn
      (fun x => ∑ k, ∑ j, coordinateDerivative j (coordinateDerivative k φ) x ^ 2) U :=
    ((continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
      (hH k j).pow 2).continuousOn.integrableOn_compact hcl).mono_set subset_closure
  have hI2 : IntegrableOn
      (fun x => (∑ k, coordinateDerivative k (coordinateDerivative k φ) x) ^ 2) U :=
    (((continuous_finsetSum _ fun k _ => hH k k).pow 2).continuousOn.integrableOn_compact
      hcl).mono_set subset_closure
  rw [← sub_nonneg, ← integral_sub hI2 hI1]
  simp only [← sum_coordinateDerivative_kadlecFieldVec hφ]
  -- the box charts and the partition of unity
  have hbox : ∀ x : frontier U, ∃ Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      ∃ (i : Fin (n + 1)) (γ : (Fin n → ℝ) → ℝ) (B : Set ((Fin n → ℝ) × ℝ)),
      ContDiff ℝ 3 γ ∧ IsOpen B ∧ kadlecChartInv Q i x ∈ B ∧
      (∀ z ∈ B, (kadlecChartCLM Q i z ∈ U ↔ γ z.1 < z.2)) ∧
      (∀ z ∈ B, kadlecChartCLM Q i (z.1, γ z.1) ∈ frontier U) ∧
      (∀ z ∈ B, ∃ S : Set (Fin n → ℝ), IsOpen S ∧ z.1 ∈ S ∧ ConvexOn ℝ S γ) := fun x =>
    exists_kadlecChartBox hU x.2
  choose Q hQ i γ B hγ hBo hxB hBU hBfr hBc using hbox
  set V' : frontier U → Set (Vec (n + 1)) := fun x => kadlecChartInv (Q x) (i x) ⁻¹' B x
  have hV'o : ∀ x, IsOpen (V' x) := fun x => (hBo x).preimage (continuous_kadlecChartInv _ _)
  have hfrc : IsCompact (frontier U) :=
    hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hfrc.elim_finite_subcover V' hV'o fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, hxB ⟨y, hy⟩⟩
  obtain ⟨U₀, hU₀o, hU₀cl, -, hUU₀⟩ := exists_isOpen_isCompact_closure_subset hUo hb
    (isOpen_biUnion fun x _ => hV'o x) ht
  obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : Vec (n + 1))
  set Vι : Option t → Set (Vec (n + 1)) := fun o =>
    (o.elim U₀ fun x => V' x.1) ∩ Metric.ball 0 R
  have hVo : ∀ o, IsOpen (Vι o) := fun o => by
    cases o with
    | none => exact hU₀o.inter Metric.isOpen_ball
    | some x => exact (hV'o x.1).inter Metric.isOpen_ball
  have hcov : closure U ⊆ ⋃ o, Vι o := fun y hy => by
    by_cases hyU : y ∈ U
    · rcases hUU₀ hyU with h | h
      · exact mem_iUnion.2 ⟨none, h, hR hy⟩
      · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 h
        exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx, hR hy⟩
    · have hyf : y ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨hy, hyU⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hyf)
      exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx, hR hy⟩
  obtain ⟨ζ, δ, hδ, hζs, hζsupp, hζI, hζ1⟩ :=
    exists_smooth_partition_of_isCompact hcl Vι hVo hcov
  have hsum1 : ∀ y ∈ U, ∑ o, ζ o y = 1 := fun y hy =>
    hζ1 y (Metric.self_subset_thickening hδ _ (subset_closure hy))
  have hζc : ∀ o, HasCompactSupport (ζ o) := fun o =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (Metric.isBounded_ball.subset ((hζsupp o).trans inter_subset_right))
  have hζ1d : ∀ o, ContDiff ℝ 1 (ζ o) := fun o => (hζs o).of_le (by exact_mod_cast le_top)
  have hVk : ∀ k, ContDiff ℝ 1 fun x => kadlecFieldVec φ x k := contDiff_kadlecFieldVec_apply hφ
  have hWd : ∀ o k, ContDiff ℝ 1 fun x => ζ o x * kadlecFieldVec φ x k := fun o k =>
    (hζ1d o).mul (hVk k)
  have hWc : ∀ o k, HasCompactSupport fun x => ζ o x * kadlecFieldVec φ x k := fun o k =>
    HasCompactSupport.mul_right (f' := fun x => kadlecFieldVec φ x k) (hζc o)
  have hWi : ∀ o k, Integrable (coordinateDerivative k fun x => ζ o x * kadlecFieldVec φ x k) :=
    fun o k => (((hWd o k).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hWc o k).fderiv_apply ℝ _)
  -- `div V = ∑_o div(ζ_o V)` on `U`
  have hdiv : ∀ x ∈ U, ∑ k, coordinateDerivative k (fun y => kadlecFieldVec φ y k) x =
      ∑ o, ∑ k, coordinateDerivative k (fun y => ζ o y * kadlecFieldVec φ y k) x := by
    intro x hx
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : (fun y => kadlecFieldVec φ y k) =ᶠ[𝓝 x]
        fun y => ∑ o, ζ o y * kadlecFieldVec φ y k :=
      Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy => by
        simp only
        rw [← Finset.sum_mul, hsum1 y hy, one_mul]
    unfold coordinateDerivative
    rw [hev.fderiv_eq]
    exact coordinateDerivative_fun_sum_apply _
      (fun o _ => (hWd o k).differentiable one_ne_zero x) k
  rw [setIntegral_congr_fun hUo.measurableSet hdiv,
    integral_finsetSum _ fun o _ => (integrable_finsetSum _ fun k _ => hWi o k).integrableOn]
  refine Finset.sum_nonneg fun o _ => ?_
  cases o with
  | none =>
    have hsub : tsupport (ζ none) ⊆ U := (hζsupp none).trans
      (inter_subset_left.trans (subset_closure.trans hU₀cl))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      integral_finsetSum _ fun k _ => hWi none k]
    · exact (Finset.sum_eq_zero fun k _ =>
        integral_coordinateDerivative_eq_zero_of_hasCompactSupport (hWd none k)
          (hWc none k) k).ge
    · exact Finset.sum_eq_zero fun k _ => coordinateDerivative_eq_zero_of_notMem_tsupport
        (fun h => hx (hsub (tsupport_mul_subset_left h))) k
  | some x =>
    exact integral_div_kadlecFieldVec_chart_nonneg (hQ x.1) (i x.1) hUo.measurableSet hφ
      (hζ1d _) (hζc _) (fun y => (hζI _ y).1) (hγ x.1) (hBo x.1)
      (fun y hy => ((hζsupp _) hy).1) (hBU x.1) (fun z hz => h0 _ (hBfr x.1 z hz))
      (hBc x.1)

end Assembly

end QSH
