import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display93
import QuantitativeStochasticHomogenization.Ch06.Sec01.KernelConvolutionHessian

/-!
# Lemma 9.19, Step 1: the expansion (9.92) of `∂ₜ(K − P̄)`, with the term of erratum E-9.92-m

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23836-23845:

"We next estimate the third integral in (9.87). Expanding the time derivative appearing in (9.87)
as ∂t(K(t′, z, y) − P̄(t′, z − y)) = −∂t m(t′, y) · ∇P̄(t′, z − y) + ∂t(∑_{k=1}^d (φ_{e_k}(x) −
(φ_{e_k} ∗ Φ(t′, ·))(y)) ∂_{z_k}Q(t′, z, y)). (9.92)"

Erratum E-9.92-m (approved by lc-coord2, 11 Dec 2026, RULING c95h): since
`K − P̄ = −m(t′, y) · ∇P̄(t′, z − y) + ∑_k (φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)) ∂_{z_k}Q`, the time
derivative has the further term `−m(t′, y) · ∂ₜ∇P̄(t′, z − y)`, missing from the print. By the heat
equation (8.46) and the symmetry of second derivatives it equals `−∇·ā∇²P̄(t′, z − y)m(t′, y)`
(`heatW`), the integrand of the second term of (9.87), so its convolution with `P(t + s − t′, x, ·)`
is bounded by (9.91). (The print's `φ_{e_k}(x)` reads `φ_{e_k}(z)`, a slip recorded in
CORRESPONDENCE.)

* `hasDerivAt_slice_time`, `sliceT_sliceD_comm`: the time derivative of a function smooth on
  `(0, ∞) × ℝ^d`, and its commutation with a spatial derivative (Schwarz).
* `sliceT_sliceD_kernelST`: `∂ₜ∂_lP̄ = ∑_{k,j} ā_{kj}∂_k∂_j∂_lP̄`.
* `dot_dtGrad_eq_heatW`: **the identity of E-9.92-m**, `m · ∂ₜ∇P̄(t′, z − y) = heatW`.
* `deriv_twoScaleFirstMoment_sub_heatT`: **(9.92) with the term of E-9.92-m**:
  `∂ₜK − ∂ₜP̄ = −∂ₜm · ∇P̄ − heatW + ∑_k (φ_{e_k}(z) − h_k(t′)) ∂ₜ∂_kQ − ∑_k h′_k(t′) ∂_kQ`, where
  `h_k(t′) = (φ_{e_k} ∗ Φ(t′, ·))(y)`; the last two sums are the book's
  `∂ₜ(∑_k (φ_{e_k}(z) − h_k) ∂_{z_k}Q)`, the second and third terms of (9.92) estimated in (9.95) and
  (9.96).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- The time derivative of a function smooth on `(0, ∞) × ℝ^d`, at a positive time. -/
theorem hasDerivAt_slice_time {H : ℝ × Vec d → ℝ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) (w : Vec d) :
    HasDerivAt (fun τ => H (τ, w)) (sliceT H (t, w)) t := by
  have hmem : ((t, w) : ℝ × Vec d) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d)) := ⟨ht, mem_univ _⟩
  have hd : DifferentiableAt ℝ H (t, w) :=
    (hH.differentiableOn (by simp) _ hmem).differentiableAt (isOpen_posTime.mem_nhds hmem)
  exact (deriv_slice hd).differentiableAt.hasDerivAt

/-- **Schwarz in space-time**: `∂ₜ∂_iF = ∂_i∂ₜF` for `F` smooth on `(0, ∞) × ℝ^d`. -/
theorem sliceT_sliceD_comm {F : ℝ × Vec d → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi (0 : ℝ) ×ˢ univ)) {p : ℝ × Vec d} (hp : 0 < p.1)
    (i : Fin d) : sliceT (sliceD i F) p = sliceD i (sliceT F) p := by
  have hU := isOpen_posTime (d := d)
  have hpU : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d)) := ⟨hp, mem_univ _⟩
  have hn : Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d)) ∈ 𝓝 p := hU.mem_nhds hpU
  have hFa : ContDiffAt ℝ (⊤ : ℕ∞) F p := hF.contDiffAt hn
  have hsym := hFa.isSymmSndFDerivAt (by simp)
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hFa.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hdq : ∀ q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d)), DifferentiableAt ℝ F q := fun q hq =>
    (hF.differentiableOn (by simp) q hq).differentiableAt (hU.mem_nhds hq)
  have eD : sliceD i F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (0, unitVector i) := by
    filter_upwards [hn] with q hq
    exact coordinateDerivative_slice (hdq q hq) i
  have eT : sliceT F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (1, 0) := by
    filter_upwards [hn] with q hq
    exact (deriv_slice (hdq q hq)).deriv
  have hHD : DifferentiableAt ℝ (fun q => fderiv ℝ F q (0, unitVector i)) p :=
    hdF.clm_apply (differentiableAt_const _)
  have hHT : DifferentiableAt ℝ (fun q => fderiv ℝ F q (1, 0)) p :=
    hdF.clm_apply (differentiableAt_const _)
  have key : ∀ v w : ℝ × Vec d,
      fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := fun v w => by
    rw [fderiv_clm_apply hdF (differentiableAt_const _)]
    simp
  have hL : sliceT (sliceD i F) p = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, unitVector i) := by
    have e1 : (fun τ => sliceD i F (τ, p.2)) =ᶠ[𝓝 p.1]
        fun τ => fderiv ℝ F (τ, p.2) (0, unitVector i) :=
      eD.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto' p.1 p (by simp))
    show deriv (fun τ => sliceD i F (τ, p.2)) p.1 = _
    rw [e1.deriv_eq, (deriv_slice hHD).deriv, key]
  have hR : sliceD i (sliceT F) p = fderiv ℝ (fderiv ℝ F) p (0, unitVector i) (1, 0) := by
    have e1 : (fun x' => sliceT F (p.1, x')) =ᶠ[𝓝 p.2] fun x' => fderiv ℝ F (p.1, x') (1, 0) :=
      eT.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto' p.2 p (by simp))
    show coordinateDerivative i (fun x' => sliceT F (p.1, x')) p.2 = _
    rw [coordinateDerivative, e1.fderiv_eq]
    rw [← coordinateDerivative, coordinateDerivative_slice hHT i, key]
  rw [hL, hR, hsym]

/-- **`∂ₜ∂_lP̄ = ∑_{k,j} ā_{kj}∂_k∂_j∂_lP̄`**, by the heat equation (8.46) and Schwarz. -/
theorem sliceT_sliceD_kernelST {A : Mat d} (hsymm : A.transpose = A) (hdet : IsUnit A.det)
    {t : ℝ} (ht : 0 < t) (w : Vec d) (l : Fin d) :
    sliceT (sliceD l (kernelST A)) (t, w) =
      ∑ k : Fin d, ∑ j : Fin d, A k j * coordinateDerivative k (coordinateDerivative j
        (coordinateDerivative l (homogenizedHeatKernel A t))) w := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A t) :=
    (contDiff_homogenizedHeatKernel A t).of_le le_top
  have hD1 : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative j (homogenizedHeatKernel A t)) :=
    fun j => contDiff_top_coordinateDerivative hP j
  have hD2 : ∀ k j, ContDiff ℝ (⊤ : ℕ∞)
      (coordinateDerivative k (coordinateDerivative j (homogenizedHeatKernel A t))) :=
    fun k j => contDiff_top_coordinateDerivative (hD1 j) k
  rw [sliceT_sliceD_comm (F := kernelST A) (contDiffOn_homogenizedHeatKernel_joint A)
    (p := (t, w)) ht l]
  have e : (fun x' => sliceT (kernelST A) (t, x')) = fun x' =>
      ∑ k : Fin d, ∑ j : Fin d, A k j *
        coordinateDerivative k (coordinateDerivative j (homogenizedHeatKernel A t)) x' := by
    funext x'
    exact (hasDerivAt_homogenizedHeatKernel_heat hsymm hdet ht x').deriv
  show coordinateDerivative l (fun x' => sliceT (kernelST A) (t, x')) w = _
  rw [e]
  have e2 : (fun x' => ∑ k : Fin d, ∑ j : Fin d, A k j *
        coordinateDerivative k (coordinateDerivative j (homogenizedHeatKernel A t)) x') =
      fun x' => ∑ k ∈ Finset.univ, (1 : ℝ) * ∑ j : Fin d, A k j *
        coordinateDerivative k (coordinateDerivative j (homogenizedHeatKernel A t)) x' := by
    funext x'
    simp
  rw [e2, coordinateDerivative_sum_const_mul Finset.univ (fun _ => (1 : ℝ))
    (G := fun k x' => ∑ j : Fin d, A k j *
      coordinateDerivative k (coordinateDerivative j (homogenizedHeatKernel A t)) x')
    (fun k => by
      refine Differentiable.fun_sum fun j _ => ?_
      exact ((hD2 k j).differentiable (by simp)).const_mul _) l w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_mul, coordinateDerivative_sum_const_mul Finset.univ (A k)
    (G := fun j => coordinateDerivative k (coordinateDerivative j (homogenizedHeatKernel A t)))
    (fun j => (hD2 k j).differentiable (by simp)) l w]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [coordinateDerivative_comm_top (hD1 j) l k, coordinateDerivative_comm_top hP l j]

/-- **The identity of erratum E-9.92-m**: `m(t′, y) · ∂ₜ∇P̄(t′, z − y) = ∇·ā∇²P̄(t′, z − y)m(t′, y)`
(`heatW`), so the term missing from the printed (9.92) is minus the integrand of the second term of
(9.87). -/
theorem dot_dtGrad_eq_heatW {A : Mat d} (hsymm : A.transpose = A) (hdet : IsUnit A.det)
    (G : ℝ → Vec d → Vec d → ℝ) {t' : ℝ} (ht' : 0 < t') (y z : Vec d) :
    ∑ l : Fin d, greenFirstMoment G t' y l * sliceT (sliceD l (kernelST A)) (t', z - y) =
      heatW A G t' y z := by
  rw [heatW_eq]
  simp_rw [sliceT_sliceD_kernelST hsymm hdet ht' (z - y), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **The time derivative of `K`, term by term** (AKM.txt 23836-23845): at `t′ > 0`,
`∂ₜK = ∂ₜP̄ − ∑_j (∂ₜm_j ∂_jP̄ + m_j ∂ₜ∂_jP̄) + ∑_k ((φ_{e_k}(z) − h_k)∂ₜ∂_kQ − h′_k ∂_kQ)`. -/
theorem hasDerivAt_twoScaleFirstMoment_terms (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (y : Vec d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t' : ℝ} (ht' : 0 < t') (z : Vec d) :
    HasDerivAt (fun τ => twoScaleFirstMoment A G φ τ z y)
      (heatT A t' y z -
        ∑ j : Fin d, (deriv (fun τ => greenFirstMoment G τ y) t' j *
            coordinateDerivative j (homogenizedHeatKernel A t') (z - y) +
          greenFirstMoment G t' y j * sliceT (sliceD j (kernelST A)) (t', z - y)) +
        ∑ k : Fin d, ((0 - h' k t') * kernelCoeffB A G y k t' z +
          (φ k z - heatAvg φ y k t') * kernelCoeffBTime A G y k t' z)) t' := by
  have hP : HasDerivAt (fun τ => homogenizedHeatKernel A τ (z - y)) (heatT A t' y z) t' :=
    (hasDerivAt_homogenizedHeatKernel_time A ht' (z - y)).differentiableAt.hasDerivAt
  have hD : ∀ j, HasDerivAt (fun τ => coordinateDerivative j (homogenizedHeatKernel A τ) (z - y))
      (sliceT (sliceD j (kernelST A)) (t', z - y)) t' := fun j =>
    hasDerivAt_slice_time (contDiffOn_qFun A (some j)) ht' (z - y)
  have hmj : ∀ j, HasDerivAt (fun τ => greenFirstMoment G τ y j)
      (deriv (fun τ => greenFirstMoment G τ y) t' j) t' := fun j =>
    hasDerivAt_pi.1 (hm t' ht').hasDerivAt j
  have hQ := hP.sub (HasDerivAt.sum (u := Finset.univ) fun j _ => (hmj j).mul (hD j))
  have hK := hQ.add (HasDerivAt.sum (u := Finset.univ) fun k _ =>
    ((hasDerivAt_const t' (φ k z)).sub (hh k t' ht')).mul
      (hasDerivAt_kernelCoeffB A hm k ht' z))
  convert hK using 1
  funext τ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, heatAvg]
  rfl

/-- **(9.92) with the term of erratum E-9.92-m** (AKM.txt 23836-23845): at `t′ > 0`,
`∂ₜK(t′, z, y) − ∂ₜP̄(t′, z − y) = −∂ₜm(t′, y) · ∇P̄(t′, z − y) − ∇·ā∇²P̄(t′, z − y)m(t′, y)
  + ∑_k (φ_{e_k}(z) − h_k(t′))∂ₜ∂_{z_k}Q(t′, z, y) − ∑_k h′_k(t′)∂_{z_k}Q(t′, z, y)`,
with `h_k(t′) = (φ_{e_k} ∗ Φ(t′, ·))(y)`. Erratum E-9.92-m (marked on the (9.97) lemma): the second
term on the right is missing from the printed (9.92) (AKM.txt 23842-23845); it is `−m · ∂ₜ∇P̄`
(`dot_dtGrad_eq_heatW`). -/
theorem deriv_twoScaleFirstMoment_sub_heatT {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (y : Vec d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t' : ℝ} (ht' : 0 < t') (z : Vec d) :
    deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' - heatT A t' y z =
      -dot (deriv (fun τ => greenFirstMoment G τ y) t')
          (gradient (homogenizedHeatKernel A t') (z - y)) -
        heatW A G t' y z +
        ∑ k : Fin d, (φ k z - correctorHeatAverage (φ k) t' y) * kernelCoeffBTime A G y k t' z -
        ∑ k : Fin d, h' k t' * kernelCoeffB A G y k t' z := by
  rw [(hasDerivAt_twoScaleFirstMoment_terms A G φ y hm hh ht' z).deriv,
    ← dot_dtGrad_eq_heatW hsymm (isUnit_det_of_bounds hsymm hA) G ht' y z]
  simp only [dot, gradient, heatAvg, Finset.sum_add_distrib, zero_sub, neg_mul,
    Finset.sum_neg_distrib]
  ring

end Lemma919

end QSH
