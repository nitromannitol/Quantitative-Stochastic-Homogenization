import QuantitativeStochasticHomogenization.AppB.LemmaB19
import QuantitativeStochasticHomogenization.AppB.PropositionB18ConvexMatrix
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation

/-!
# Lemma B.19, step P1: translation and scaling

Armstrong–Kuusi–Mourrat, Appendix B, proof of Lemma B.19 (AKM 28603): "By translation and
scaling, we may assume that □ := (0, 1)^d." For `b ∈ ℝ^d` and `s > 0` the affine map
`y ↦ b + s y` carries `{y | b + s y ∈ U}` onto `U`, and

* `IsW1p.comp_affine`: `u ∈ H¹(U)` with gradient `g` gives `u(b + s ·) ∈ H¹` of the preimage,
  with gradient `s g(b + s ·)`;
* `MemLp.comp_affine`: square integrability is transported;
* `setIntegral_comp_affine`: `∫_{preimage} F(b + s y) dy = s^{-d} ∫_U F`.

`preimage_affine_cube` and `preimage_affine_unitCube` identify the preimages of the cubes used in
the reduction: `y ↦ z + R (y - (1/2, …, 1/2))` maps `(0, 1)^d` onto `cube z R`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem det_smul_one_ne_zero {s : ℝ} (hs : s ≠ 0) : (s • (1 : Mat d)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hs

private theorem smul_one_mulVec (s : ℝ) (y : Vec d) : (s • (1 : Mat d)).mulVec y = s • y := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem linearImage_affine_preimage {s : ℝ} (hs : s ≠ 0) (b : Vec d) (U : Set (Vec d)) :
    Matrix.toLin' (s • (1 : Mat d)) '' {y | b + s • y ∈ U} = {x | x - -b ∈ U} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.toLin'_apply, smul_one_mulVec,
    sub_neg_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_comm]
  · intro hx
    refine ⟨s⁻¹ • x, ?_, ?_⟩
    · rwa [smul_inv_smul₀ hs, add_comm]
    · exact smul_inv_smul₀ hs x

/-- **Change of variables under `y ↦ b + s y`**: `∫_{b + s y ∈ U} F(b + s y) dy = s^{-d} ∫_U F`. -/
theorem setIntegral_comp_affine {s : ℝ} (hs : 0 < s) (b : Vec d) (U : Set (Vec d))
    (F : Vec d → ℝ) :
    ∫ y in {y | b + s • y ∈ U}, F (b + s • y) = (s ^ d)⁻¹ * ∫ x in U, F x := by
  have hdet := det_smul_one_ne_zero (d := d) hs.ne'
  have h := TwoScale.setIntegral_linearImage hdet {y | b + s • y ∈ U} (fun x => F (x - -b))
  rw [linearImage_affine_preimage hs.ne', setIntegral_preimage_sub (-b) U F, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, abs_of_pos (pow_pos hs d)] at h
  simp only [smul_one_mulVec, sub_neg_eq_add, add_comm _ b] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- Square integrability under `y ↦ b + s y`. -/
theorem MemLp.comp_affine {s : ℝ} (hs : 0 < s) (b : Vec d) {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun y => f (b + s • y)) 2 (volume.restrict {y | b + s • y ∈ U}) := by
  have hdet := det_smul_one_ne_zero (d := d) hs.ne'
  have h1 := memLp_comp_sub_restrict (-b) hf
  rw [← linearImage_affine_preimage hs.ne', TwoScale.linearImage_eq_image hdet] at h1
  have h2 := MemLp.comp_matrixEllipsoid hdet h1
  simp only [smul_one_mulVec, sub_neg_eq_add, add_comm _ b] at h2
  exact h2

/-- **`H¹` under `y ↦ b + s y`** (`s > 0`): `u ∈ H¹(U)` with gradient `g` gives
`u(b + s ·) ∈ H¹({y | b + s y ∈ U})` with gradient `s g(b + s ·)`. -/
theorem IsW1p.comp_affine {s : ℝ} (hs : 0 < s) (b : Vec d) {U : Set (Vec d)} (hU : IsOpen U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : IsW1p U 2 u g) :
    IsW1p {y | b + s • y ∈ U} 2 (fun y => u (b + s • y)) (fun y => s • g (b + s • y)) := by
  have hdet := det_smul_one_ne_zero (d := d) hs.ne'
  have h1 : IsW1p {x | x - -b ∈ U} 2 (fun x => u (x - -b)) (fun x => g (x - -b)) :=
    H1.comp_sub_of_isOpen (-b) hU hu
  rw [← linearImage_affine_preimage hs.ne'] at h1
  have hS : IsOpen {y : Vec d | b + s • y ∈ U} :=
    hU.preimage (show Continuous fun y : Vec d => b + s • y by fun_prop)
  have h2 := IsW1p.comp_linearImage hdet hS h1
  simp only [smul_one_mulVec, sub_neg_eq_add, add_comm _ b, Matrix.transpose_smul,
    Matrix.transpose_one] at h2
  exact h2

/-- **`H²` under `y ↦ b + s y`** (`s > 0`): the gradient is `s ∇u(b + s ·)` and the second
derivatives are `s² ∇²u(b + s ·)`. -/
theorem IsW2p.comp_affine {s : ℝ} (hs : 0 < s) (b : Vec d) {U : Set (Vec d)} (hU : IsOpen U)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p U 2 u Du D2u) :
    IsW2p {y | b + s • y ∈ U} 2 (fun y => u (b + s • y)) (fun y => s • Du (b + s • y))
      (fun k y => s • s • D2u k (b + s • y)) :=
  ⟨hu.1.comp_affine hs b hU, fun k => ((hu.2 k).comp_affine hs b hU).const_mul s⟩

namespace LemmaB19

/-- The center `(1/2, …, 1/2)` of the unit cube `(0, 1)^d = cube (1/2, …, 1/2) 1`. -/
def halfVec (d : ℕ) : Vec d := fun _ => 1 / 2

/-- `y ↦ (z - R (1/2, …, 1/2)) + R y` maps `(0, 1)^d` onto `cube z R`. -/
theorem preimage_affine_cube (z : Vec d) {R : ℝ} (hR : 0 < R) :
    {y | (z - R • halfVec d) + R • y ∈ cube z R} = cube (halfVec d) 1 := by
  ext y
  simp only [cube, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    halfVec]
  refine forall_congr' fun i => ?_
  rw [show z i - R * (1 / 2) + R * y i - z i = R * (y i - 1 / 2) by ring, abs_mul,
    abs_of_pos hR, show R / 2 = R * (1 / 2) by ring]
  constructor
  · intro h
    have := lt_of_mul_lt_mul_left h hR.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (by linarith) hR

/-- The inverse map `x ↦ ((1/2, …, 1/2) - R⁻¹ z) + R⁻¹ x` maps `cube z R` onto `(0, 1)^d`. -/
theorem preimage_affine_unitCube (z : Vec d) {R : ℝ} (hR : 0 < R) :
    {x | (halfVec d - R⁻¹ • z) + R⁻¹ • x ∈ cube (halfVec d) 1} = cube z R := by
  ext x
  simp only [cube, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    halfVec]
  refine forall_congr' fun i => ?_
  rw [show 1 / 2 - R⁻¹ * z i + R⁻¹ * x i - 1 / 2 = R⁻¹ * (x i - z i) by ring, abs_mul,
    abs_of_pos (inv_pos.2 hR)]
  rw [inv_mul_lt_iff₀ hR]
  constructor <;> intro h <;> linarith

/-- The two affine maps are inverse to each other. -/
theorem affine_unitCube_cancel (z : Vec d) {R : ℝ} (hR : 0 < R) (y : Vec d) :
    (halfVec d - R⁻¹ • z) + R⁻¹ • ((z - R • halfVec d) + R • y) = y := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The two affine maps are inverse to each other. -/
theorem affine_cube_cancel (z : Vec d) {R : ℝ} (hR : 0 < R) (x : Vec d) :
    (z - R • halfVec d) + R • ((halfVec d - R⁻¹ • z) + R⁻¹ • x) = x := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end LemmaB19

end QSH
