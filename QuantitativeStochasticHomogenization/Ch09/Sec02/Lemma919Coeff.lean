import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Setup

/-!
# Lemma 9.19, setup (second part): `K̄` and the coefficients of `K` and `K̄`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23705-23712: "To define K̃, we first modify
K close to terminal time t + s by defining, for each z ∈ Rd,
K̄(z) = Q(t + s, x, y) + ∇x Q(t + s, x, y) · (z − x) + ∑_{k=1}^d (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t + s, ·))(y)) ∂_{x_k}Q(t + s, x, y)."

Contents:
* `terminalExpansion` (the book's `K̄`, with `T = t + s`) and its coefficients in the two-scale
  class `a₀ + ∑_k b₀_k φ_{e_k}`: `terminalCoeffA` (`Q + ∇ₓQ · (z − x) − ∑_k (φ_{e_k} ∗ Φ(T, ·))(y) ∂_{x_k}Q`,
  affine in `z`) and `terminalCoeffB` (`∂_{x_k}Q`, constant), `terminalExpansion_eq_twoScaleClass`;
* `terminalExpansion_self`: `K̄(x) = K(T, x, y)`, the terminal value used in (9.84)-(9.85);
* `terminalCoeff_hyps`: the hypotheses on `a₀, b₀_k` of `isTwoScaleCoefficients_combo` (`C¹`,
  linear growth of the function and its gradient);
* the coefficients of `K` (9.59): `kernelCoeffA` (`Q − ∑_k (φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{x_k}Q`) and
  `kernelCoeffB` (`∂_{x_k}Q`), with `twoScaleClass = twoScaleFirstMoment` (`kernel_eq_twoScaleClass`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `|v · w| ≤ |v||w|` (Cauchy–Schwarz for `dot`). -/
theorem abs_dot_le (v w : Vec d) : |dot v w| ≤ euclideanNorm v * euclideanNorm w := by
  have h : dot v w ^ 2 ≤ euclideanSq v * euclideanSq w :=
    calc dot v w ^ 2 = (∑ i, v i * w i) ^ 2 := rfl
      _ ≤ (∑ i, v i ^ 2) * ∑ i, w i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = euclideanSq v * euclideanSq w := by simp only [euclideanSq, dot, sq]
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (euclideanSq_nonneg v)]
  exact Real.abs_le_sqrt h

theorem euclidNorm_nonneg (v : Vec d) : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _

theorem euclidNorm_sub_le (z x : Vec d) : euclideanNorm (z - x) ≤ euclideanNorm z + euclideanNorm x := by
  have h := euclideanNorm_add_le z (-x)
  have hn : euclideanNorm (-x) = euclideanNorm x := by
    simp [euclideanNorm, euclideanSq, dot]
  rwa [← sub_eq_add_neg, hn] at h

/-- The affine function `z ↦ c + v · (z − x)` has derivative `w ↦ v · w`. -/
theorem hasFDerivAt_affine (c : ℝ) (v x z : Vec d) :
    HasFDerivAt (fun w : Vec d => c + dot v (w - x))
      (∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) z := by
  have h := HasFDerivAt.sum (u := Finset.univ)
    (fun i _ => ((hasFDerivAt_apply (𝕜 := ℝ) i z).sub_const (x i)).const_mul (v i))
  have h' := h.const_add c
  convert h' using 1
  funext w
  simp [dot, Finset.sum_apply]

/-- `∇(c + v · (z − x)) = v`. -/
theorem gradient_affine (c : ℝ) (v x z : Vec d) :
    gradient (fun w : Vec d => c + dot v (w - x)) z = v := by
  funext j
  simp only [gradient, coordinateDerivative]
  rw [(hasFDerivAt_affine c v x z).fderiv]
  simp [unitVector, Pi.single_apply]

theorem contDiff_affine (c : ℝ) (v x : Vec d) :
    ContDiff ℝ 1 (fun w : Vec d => c + dot v (w - x)) := by
  refine contDiff_const.add ?_
  unfold dot
  exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)

/-! ## `K̄` -/

/-- **The book's `K̄`**, AKM.txt 23705-23709, with terminal time `T = t + s`:
`K̄(z) = Q(T, x, y) + ∇ₓQ(T, x, y) · (z − x) + ∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(T, ·))(y)) ∂_{x_k}Q(T, x, y)`. -/
def terminalExpansion (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (T : ℝ) (x y z : Vec d) : ℝ :=
  firstMomentHeatKernel A G T x y +
    dot (gradient (fun x' => firstMomentHeatKernel A G T x' y) x) (z - x) +
    ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) T y) *
      coordinateDerivative k (fun x' => firstMomentHeatKernel A G T x' y) x

/-- **The coefficient `b₀_k` of `K̄`**: `∂_{x_k}Q(T, x, y)`, constant in `z`. -/
def terminalCoeffB (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (T : ℝ) (x y : Vec d) (k : Fin d)
    (_z : Vec d) : ℝ :=
  coordinateDerivative k (fun x' => firstMomentHeatKernel A G T x' y) x

/-- **The coefficient `a₀` of `K̄`**:
`Q(T, x, y) − ∑_k (φ_{e_k} ∗ Φ(T, ·))(y) ∂_{x_k}Q(T, x, y) + ∇ₓQ(T, x, y) · (z − x)`. -/
def terminalCoeffA (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (T : ℝ) (x y z : Vec d) : ℝ :=
  (firstMomentHeatKernel A G T x y -
      ∑ k : Fin d, correctorHeatAverage (φ k) T y * terminalCoeffB A G T x y k z) +
    dot (gradient (fun x' => firstMomentHeatKernel A G T x' y) x) (z - x)

theorem terminalExpansion_eq_twoScaleClass (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (T : ℝ) (x y : Vec d) (t' : ℝ) (z : Vec d) :
    terminalExpansion A G φ T x y z =
      twoScaleClass (fun _ => terminalCoeffA A G φ T x y)
        (fun k _ => terminalCoeffB A G T x y k) φ t' z := by
  simp only [terminalExpansion, twoScaleClass, terminalCoeffA, terminalCoeffB]
  have hs : ∀ (u h c : Fin d → ℝ), ∑ k, (u k - h k) * c k = ∑ k, c k * u k - ∑ k, h k * c k :=
    fun u h c => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  ring

/-- **`K̄(x) = K(T, x, y)`**: the terminal value of `K̃` in (9.84). -/
theorem terminalExpansion_self (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (T : ℝ) (x y : Vec d) :
    terminalExpansion A G φ T x y x = twoScaleFirstMoment A G φ T x y := by
  unfold terminalExpansion twoScaleFirstMoment
  rw [sub_self]
  simp [dot]

/-- **The hypotheses on the coefficients of `K̄` in `isTwoScaleCoefficients_combo`**: `C¹` and
linear growth of the function and its gradient. -/
theorem terminalCoeff_hyps (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ)
    (T : ℝ) (x y : Vec d) :
    ContDiff ℝ 1 (terminalCoeffA A G φ T x y) ∧
      (∀ k, ContDiff ℝ 1 (terminalCoeffB A G T x y k)) ∧
      ∃ M : ℝ, ∃ N : ℕ, ∀ z, |terminalCoeffA A G φ T x y z| +
          euclideanNorm (gradient (terminalCoeffA A G φ T x y) z) ≤
          M * (1 + euclideanNorm z) ^ N ∧
        ∀ k, |terminalCoeffB A G T x y k z| +
          euclideanNorm (gradient (terminalCoeffB A G T x y k) z) ≤
          M * (1 + euclideanNorm z) ^ N := by
  set c := firstMomentHeatKernel A G T x y -
    ∑ k : Fin d, correctorHeatAverage (φ k) T y * terminalCoeffB A G T x y k x with hc
  set v := gradient (fun x' => firstMomentHeatKernel A G T x' y) x with hv
  have hA : terminalCoeffA A G φ T x y = fun w => c + dot v (w - x) := by
    funext w
    rfl
  have hB : ∀ k, terminalCoeffB A G T x y k = fun _ => terminalCoeffB A G T x y k x :=
    fun k => funext fun _ => rfl
  have hgB : ∀ k z, gradient (terminalCoeffB A G T x y k) z = 0 := by
    intro k z
    rw [hB k]
    funext j
    simp [gradient, coordinateDerivative]
  refine ⟨by rw [hA]; exact contDiff_affine c v x, fun k => by rw [hB k]; exact contDiff_const, ?_⟩
  refine ⟨|c| + euclideanNorm v * (1 + euclideanNorm x) + euclideanNorm v +
    ∑ k, |terminalCoeffB A G T x y k x|, 1, fun z => ⟨?_, fun k => ?_⟩⟩
  · rw [hA, gradient_affine]
    have hn := euclidNorm_nonneg z
    have hvn := euclidNorm_nonneg v
    have hxn := euclidNorm_nonneg x
    have hd : |dot v (z - x)| ≤ euclideanNorm v * (euclideanNorm z + euclideanNorm x) :=
      (abs_dot_le v (z - x)).trans
        (mul_le_mul_of_nonneg_left (euclidNorm_sub_le z x) hvn)
    have hsum : 0 ≤ ∑ k, |terminalCoeffB A G T x y k x| :=
      Finset.sum_nonneg fun k _ => abs_nonneg _
    have habs : |c + dot v (z - x)| ≤ |c| + |dot v (z - x)| := abs_add_le _ _
    rw [pow_one]
    nlinarith [abs_nonneg c, mul_nonneg hvn hn, mul_nonneg hvn hxn,
      mul_nonneg (abs_nonneg c) hn, mul_nonneg hsum hn, mul_nonneg (mul_nonneg hvn hxn) hn]
  · rw [hgB k z]
    have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [h0, add_zero, pow_one]
    have hn := euclidNorm_nonneg z
    have hle : |terminalCoeffB A G T x y k z| ≤ ∑ k, |terminalCoeffB A G T x y k x| :=
      Finset.single_le_sum (f := fun k => |terminalCoeffB A G T x y k x|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have hsum : 0 ≤ ∑ k, |terminalCoeffB A G T x y k x| :=
      Finset.sum_nonneg fun k _ => abs_nonneg _
    have hvn := euclidNorm_nonneg v
    have hxn := euclidNorm_nonneg x
    nlinarith [abs_nonneg c, mul_nonneg hvn hn, mul_nonneg hvn hxn,
      mul_nonneg (abs_nonneg c) hn, mul_nonneg hsum hn, mul_nonneg (mul_nonneg hvn hxn) hn]

/-! ## The coefficients of `K` -/

/-- **The coefficient `B_k` of `K`** (9.59): `∂_{x_k}Q(t′, z, y)`. -/
def kernelCoeffB (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (k : Fin d) (t' : ℝ)
    (z : Vec d) : ℝ :=
  coordinateDerivative k (fun x' => firstMomentHeatKernel A G t' x' y) z

/-- **The coefficient `A` of `K`** (9.59): `Q(t′, z, y) − ∑_k (φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{x_k}Q(t′, z, y)`. -/
def kernelCoeffA (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ) (y : Vec d)
    (t' : ℝ) (z : Vec d) : ℝ :=
  firstMomentHeatKernel A G t' z y -
    ∑ k : Fin d, correctorHeatAverage (φ k) t' y * kernelCoeffB A G y k t' z

/-- `K` (9.59) is the two-scale function of its coefficients. -/
theorem kernel_eq_twoScaleClass (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (y : Vec d) (t' : ℝ) (z : Vec d) :
    twoScaleFirstMoment A G φ t' z y =
      twoScaleClass (kernelCoeffA A G φ y) (fun k => kernelCoeffB A G y k) φ t' z := by
  simp only [twoScaleFirstMoment, twoScaleClass, kernelCoeffA, kernelCoeffB]
  have hs : ∀ (u h c : Fin d → ℝ), ∑ k, (u k - h k) * c k = ∑ k, c k * u k - ∑ k, h k * c k :=
    fun u h c => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  ring

end Lemma919

end QSH
