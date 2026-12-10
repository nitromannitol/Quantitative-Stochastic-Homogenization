import QuantitativeStochasticHomogenization.AppB.PropositionB18Convex
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch01.Sec05.LinearImage
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import Mathlib.Analysis.Matrix.Order

/-!
# Proposition B.18 for `-∇·A∇` on bounded convex domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.18 (global `H²` estimate), in the matrix form
`proposition_B_18_matrix_statement` (one constant `C(U, d, Λ)` for every constant symmetric `A`
with ellipticity `[1, Λ]`), on bounded convex domains. The book cites Grisvard 3.1.2.1 and states
B.18 for the Laplacian; the route is plan row K5 of `plans/qsh-appB-18-14-plan.md` (ruling
`RULING-B18-B14.md`, §1 for the matrix form): the change of variables `x ↦ A^{1/2} x`.

Filled gap / cited proof (AKM.txt 28572–28586 cites Grisvard; route per `RULING-B18-B14.md` §2).

Let `R = A^{1/2}` (`CFC.sqrt A`, symmetric, `R R = A`) and `W = R⁻¹ U`, a bounded convex open set
with `R W = U`. For `ψ ∈ H¹₀(U)` with `-∇·(A∇ψ) = h`:

* `v = ψ(R ·) ∈ H¹₀(W)` with gradient `R ∇ψ(R ·)` (`H01.comp_linearImage`), and
  `-Δv = h(R ·)` in `W` (`HasWeakDivergence.comp_linearImage_source`, since `R Rᵀ = A`);
* the Laplacian case on the convex domain `W` (`exists_isW2p_hessian_le_of_kadlec`, plan row K4)
  gives `v ∈ H²(W)` with `∫_W |∇²v|² ≤ ∫_W h(R ·)²`;
* back on `U`, `∇ψ = R⁻¹ ∇v(R⁻¹ ·)`, so `∂_k ψ = ∑_l (R⁻¹)_{kl} (∂_l v)(R⁻¹ ·) ∈ H¹(U)`
  (`IsW1p.comp_linearImage`, `IsW1p.finsetSum`), and the entries of `R⁻¹` are at most `1`
  (`abs_inv_sqrt_entry_le_one`, from `A ≥ 1`); the Jacobians `|det R|` and `|det R⁻¹|` of the two
  changes of variables cancel, so each entry of `∇²ψ` has `L²(U)` norm at most `d² ‖h‖_{L²(U)}`;
* the lower-order terms by the energy bound (`exists_w1pNorm_le_of_H01`).

The constant is uniform in `A` because the Laplacian estimate on convex domains has constant `1`
(Kadlec's inequality), whatever the convex domain `W`. Kadlec's inequality on bounded smooth convex
domains (plan rows K2, K3) is a hypothesis, as in `PropositionB18Convex.lean`. With the `C^{1,1}`
case (`proposition_B_18_matrix_c11`) this gives `proposition_B_18_matrix_statement`
(`proposition_B_18_matrix_of_kadlec`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixOrder

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The square root of `A` -/

/-- A symmetric matrix with `|ξ|² ≤ ξ·Aξ` is positive semidefinite. -/
theorem posSemidef_of_euclideanSq_le {A : Mat d} (hsymm : A.transpose = A)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · change A.conjTranspose = A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  · rw [star_trivial]
    exact (euclideanSq_nonneg x).trans (hell x)

/-- A matrix with `|ξ|² ≤ ξ·Aξ` is invertible. -/
theorem det_ne_zero_of_euclideanSq_le {A : Mat d}
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) : A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have h1 : euclideanSq v ≤ 0 := by
    have := hell v
    rwa [hAv, show dot v 0 = 0 by simp [dot]] at this
  funext i
  have hi : v i ^ 2 ≤ euclideanSq v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i) |>.trans_eq' (sq (v i)).symm
  have : v i ^ 2 = 0 := le_antisymm (hi.trans h1) (sq_nonneg _)
  simpa using this

/-- The square root `R = A^{1/2}` of a symmetric `A` with `|ξ|² ≤ ξ·Aξ`: `R R = A`, `Rᵀ = R`
and `det R ≠ 0`. -/
theorem sqrt_mul_self_transpose_det {A : Mat d} (hsymm : A.transpose = A)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) :
    CFC.sqrt A * CFC.sqrt A = A ∧ (CFC.sqrt A).transpose = CFC.sqrt A ∧
      (CFC.sqrt A).det ≠ 0 := by
  have hA := posSemidef_of_euclideanSq_le hsymm hell
  refine ⟨CFC.sqrt_mul_sqrt_self A hA.nonneg, ?_, ?_⟩
  · have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
    change (CFC.sqrt A).conjTranspose = CFC.sqrt A at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have hdet : (CFC.sqrt A).det = Real.sqrt A.det := by simpa using hA.det_sqrt
    rw [hdet]
    exact (Real.sqrt_pos.mpr (lt_of_le_of_ne hA.det_nonneg
      (det_ne_zero_of_euclideanSq_le hell).symm)).ne'

/-- If `R` is symmetric and `R R = A` with `|ξ|² ≤ ξ·Aξ`, the entries of `R⁻¹` are at most `1`:
the column `c = R⁻¹ e_j` has `|c|² = ξ_j` with `ξ = A⁻¹ e_j`, and `|ξ|² ≤ ξ·Aξ = ξ_j`. -/
theorem abs_inv_sqrt_entry_le_one {A R : Mat d} (hRR : R * R = A) (hRt : R.transpose = R)
    (hdetR : R.det ≠ 0) (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) (k j : Fin d) :
    |R⁻¹ k j| ≤ 1 := by
  set N := R⁻¹ with hN
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 hdetR
  have hRN : R * N = 1 := Matrix.mul_nonsing_inv R hu
  have hNt : N.transpose = N := by rw [hN, Matrix.transpose_nonsing_inv, hRt]
  set e : Vec d := Pi.single j 1 with he
  set c : Vec d := N.mulVec e with hc
  set ξ : Vec d := N.mulVec c with hξ
  -- `A ξ = e`
  have hANN : A * N * N = 1 := by
    rw [← hRR, Matrix.mul_assoc R R N, hRN, Matrix.mul_one, hRN]
  have hAξ : A.mulVec ξ = e := by
    rw [hξ, hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hANN, Matrix.one_mulVec]
  have hdote : ∀ w : Vec d, dot w e = w j := fun w => by
    change w ⬝ᵥ Pi.single j 1 = w j
    rw [dotProduct_single, mul_one]
  -- `|c|² = ξ_j`
  have hcc : euclideanSq c = ξ j := by
    change c ⬝ᵥ (N.mulVec e) = ξ j
    rw [Matrix.dotProduct_mulVec, ← hNt, Matrix.vecMul_transpose]
    exact hdote ξ
  have hξj : euclideanSq ξ ≤ ξ j := by
    have := hell ξ
    rwa [hAξ, hdote] at this
  have hsq : ∀ (w : Vec d) (i : Fin d), w i ^ 2 ≤ euclideanSq w := fun w i =>
    (Finset.single_le_sum (f := fun l => w l * w l) (fun l _ => mul_self_nonneg (w l))
      (Finset.mem_univ i)).trans_eq' (sq (w i)).symm
  have hξ1 : ξ j ≤ 1 := by
    have h1 := (hsq ξ j).trans hξj
    nlinarith [sq_nonneg (ξ j)]
  have hck : c k ^ 2 ≤ 1 := ((hsq c k).trans hcc.le).trans hξ1
  have hck' : c k = N k j := by
    rw [hc, he]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hck', ← sq_le_one_iff_abs_le_one]
  exact hck

/-! ## Changes of variables `y ↦ M y` -/

/-- Tests on `M S` give tests on `S` by composition with `y ↦ M y`. -/
theorem isSpatialTest_comp_mulVec {M : Mat d} (hdet : M.det ≠ 0) {S : Set (Vec d)}
    {χ : Vec d → ℝ} (hχ : IsSpatialTest (Matrix.toLin' M '' S) χ) :
    IsSpatialTest S (fun y => χ (M.mulVec y)) := by
  let L := matrixCLE M hdet
  have hfun : (fun y => χ (M.mulVec y)) = χ ∘ L := rfl
  rw [hfun]
  refine ⟨hχ.1.comp L.contDiff, hχ.2.1.comp_homeomorph L.toHomeomorph, ?_⟩
  change tsupport (χ ∘ L.toHomeomorph) ⊆ S
  rw [tsupport_comp_eq_preimage]
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hχ.2.2 hy
  rw [Matrix.toLin'_apply] at hxy
  have : x = y := L.injective hxy
  exact this ▸ hx

/-- `|Mᵀ w|² ≤ (∑_{k,i} M_{ki}²) |w|²` (Cauchy–Schwarz on each entry). -/
theorem euclideanSq_transpose_mulVec_le_sum_sq (M : Mat d) (w : Vec d) :
    euclideanSq (M.transpose.mulVec w) ≤ (∑ i, ∑ k, M k i ^ 2) * euclideanSq w := by
  have hw : euclideanSq w = ∑ k, w k ^ 2 := by
    simp only [euclideanSq, dot, sq]
  change ∑ i, (M.transpose.mulVec w) i * (M.transpose.mulVec w) i ≤ _
  rw [hw, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (M.transpose.mulVec w) i = ∑ k, M k i * w k := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc (M.transpose.mulVec w) i * (M.transpose.mulVec w) i = (∑ k, M k i * w k) ^ 2 := by
        rw [e, sq]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- **`W^{1,2}` under `y ↦ M y`**: `u ∈ H¹(M S)` with gradient `g` gives `u(M ·) ∈ H¹(S)` with
gradient `Mᵀ g(M ·)`. -/
theorem IsW1p.comp_linearImage {M : Mat d} (hdet : M.det ≠ 0) {S : Set (Vec d)} (hS : IsOpen S)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : IsW1p (Matrix.toLin' M '' S) 2 u g) :
    IsW1p S 2 (fun y => u (M.mulVec y)) (fun y => M.transpose.mulVec (g (M.mulVec y))) := by
  obtain ⟨hu2, hg2, hw⟩ := hu
  refine ⟨MemLp.comp_matrixEllipsoid hdet hu2,
    memLp_pi_iff.2 fun i => TwoScale.memLp_const_mulVec M.transpose
      (fun k => MemLp.comp_matrixEllipsoid hdet (hg2.eval k)) i,
    TwoScale.HasWeakGradient.comp_linearImage hdet hS hw⟩

/-- **`H¹₀` under `y ↦ M y`**: `u ∈ H¹₀(M S)` with gradient `g` gives `u(M ·) ∈ H¹₀(S)` with
gradient `Mᵀ g(M ·)`; the approximating tests are composed with `y ↦ M y`. -/
theorem H01.comp_linearImage {M : Mat d} (hdet : M.det ≠ 0) {S : Set (Vec d)} (hS : IsOpen S)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H01 (Matrix.toLin' M '' S) u g) :
    H01 S (fun y => u (M.mulVec y)) (fun y => M.transpose.mulVec (g (M.mulVec y))) := by
  obtain ⟨h1, h2, h3⟩ := IsW1p.comp_linearImage hdet hS ⟨hu.1, hu.2.1, hu.2.2.1⟩
  obtain ⟨-, hg2, -, v, hv, hvu, hvg⟩ := hu
  have hdet0 : 0 < |M.det| := abs_pos.2 hdet
  have hcv : ∀ G : Vec d → ℝ, ∫ y in S, G (M.mulVec y) =
      (|M.det|)⁻¹ * ∫ x in Matrix.toLin' M '' S, G x := fun G => by
    rw [TwoScale.setIntegral_linearImage hdet S G, ← mul_assoc, inv_mul_cancel₀ hdet0.ne',
      one_mul]
  refine ⟨h1, h2, h3, fun n y => v n (M.mulVec y), fun n => isSpatialTest_comp_mulVec hdet (hv n),
    ?_, ?_⟩
  · have e : ∀ n, ∫ y in S, (v n (M.mulVec y) - u (M.mulVec y)) ^ 2 =
        (|M.det|)⁻¹ * ∫ x in Matrix.toLin' M '' S, (v n x - u x) ^ 2 := fun n =>
      hcv fun x => (v n x - u x) ^ 2
    simpa only [e, mul_zero] using hvu.const_mul (|M.det|)⁻¹
  · set K : ℝ := ∑ i, ∑ k, M k i ^ 2 with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    have hle : ∀ n, ∫ y in S, euclideanSq
          (gradient (fun y => v n (M.mulVec y)) y - M.transpose.mulVec (g (M.mulVec y))) ≤
        K * ((|M.det|)⁻¹ * ∫ x in Matrix.toLin' M '' S, euclideanSq (gradient (v n) x - g x)) := by
      intro n
      have hint : Integrable (fun x => euclideanSq (gradient (v n) x - g x))
          (volume.restrict (Matrix.toLin' M '' S)) :=
        integrable_euclideanSq_of_memLp (((hv n).memLp_gradient _).sub hg2)
      have hintS : IntegrableOn (fun y => euclideanSq (gradient (v n) (M.mulVec y) -
          g (M.mulVec y))) S :=
        IntegrableOn.comp_matrixEllipsoid hdet hint
      have e3 : ∫ y in S, euclideanSq (gradient (v n) (M.mulVec y) - g (M.mulVec y)) =
          (|M.det|)⁻¹ * ∫ x in Matrix.toLin' M '' S, euclideanSq (gradient (v n) x - g x) :=
        hcv fun x => euclideanSq (gradient (v n) x - g x)
      rw [← e3, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => euclideanSq_nonneg _)
        (hintS.const_mul K) (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [gradient_comp_mulVec hdet, ← Matrix.mulVec_sub]
      exact euclideanSq_transpose_mulVec_le_sum_sq M _
    have hlim : Tendsto (fun n => K * ((|M.det|)⁻¹ *
        ∫ x in Matrix.toLin' M '' S, euclideanSq (gradient (v n) x - g x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hvg.const_mul (|M.det|)⁻¹).const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => integral_nonneg fun y => euclideanSq_nonneg _) hle

/-- **The weak equation under `y ↦ M y`**: if `∇·(M Mᵀ g) = f` weakly in `M S`, then
`∇·(Mᵀ g(M ·)) = f(M ·)` weakly in `S`. -/
theorem HasWeakDivergence.comp_linearImage_source {M : Mat d} (hdet : M.det ≠ 0)
    {S : Set (Vec d)} (hS : IsOpen S) {g : Vec d → Vec d} {f : Vec d → ℝ}
    (hg : ∀ k, LocallyIntegrableOn (fun x => g x k) (Matrix.toLin' M '' S) volume)
    (hh : HasWeakDivergence (Matrix.toLin' M '' S) (fun x => (M * M.transpose).mulVec (g x)) f) :
    HasWeakDivergence S (fun y => M.transpose.mulVec (g (M.mulVec y)))
      (fun y => f (M.mulVec y)) := by
  refine ⟨fun i => ?_, TwoScale.LocallyIntegrableOn.comp_linearImage hdet hS hh.2.1,
    fun ψ hψ => ?_⟩
  · have hcomp : (fun y => (M.transpose.mulVec (g (M.mulVec y))) i) =
        fun y => ∑ k, M k i * g (M.mulVec y) k := by
      funext y
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcomp]
    exact TwoScale.locallyIntegrableOn_sum_mul_linearImage hdet hS hg _
  set L := matrixCLE M hdet
  set χ := ψ ∘ L.symm with hχdef
  have hχ := TwoScale.isSpatialTest_comp_symm_linearImage hdet hψ
  have hsy : ∀ y, χ (M.mulVec y) = ψ y := fun y => by
    rw [hχdef, Function.comp_apply]
    exact congrArg ψ (L.symm_apply_apply y)
  have hψeq : ψ = fun y => χ (M.mulVec y) := funext fun y => (hsy y).symm
  have hdet0 : |M.det| ≠ 0 := abs_ne_zero.2 hdet
  have hcv : ∀ G : Vec d → ℝ, ∫ y in S, G (M.mulVec y) =
      (|M.det|)⁻¹ * ∫ x in Matrix.toLin' M '' S, G x := fun G => by
    rw [TwoScale.setIntegral_linearImage hdet S G, ← mul_assoc, inv_mul_cancel₀ hdet0, one_mul]
  have h0 := hh.2.2 χ hχ
  have e1 : (fun y => dot (M.transpose.mulVec (g (M.mulVec y))) (gradient ψ y)) = fun y =>
      (fun x => dot ((M * M.transpose).mulVec (g x)) (gradient χ x)) (M.mulVec y) := by
    funext y
    rw [hψeq, gradient_comp_mulVec hdet]
    change dotProduct _ _ = dotProduct _ _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  have e2 : (fun y => f (M.mulVec y) * ψ y) = fun y => (fun x => f x * χ x) (M.mulVec y) := by
    funext y
    change _ = f (M.mulVec y) * χ (M.mulVec y)
    rw [hsy]
  rw [e1, e2, hcv (fun x => dot ((M * M.transpose).mulVec (g x)) (gradient χ x)),
    hcv (fun x => f x * χ x), h0, mul_neg]

/-! ## Linear combinations in `W^{1,2}(U)` -/

/-- A finite linear combination of functions of `W^{1,2}(U)`. -/
theorem IsW1p.finsetSum {U : Set (Vec d)} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Vec d → ℝ} {g : ι → Vec d → Vec d} (c : ι → ℝ)
    (h : ∀ i ∈ s, IsW1p U 2 (f i) (g i)) :
    IsW1p U 2 (fun x => ∑ i ∈ s, c i * f i x) (fun x => ∑ i ∈ s, c i • g i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨MemLp.zero, MemLp.zero, fun i => ⟨locallyIntegrableOn_zero, ?_, fun φ _ => ?_⟩⟩
    · exact locallyIntegrableOn_zero
    · simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).const_mul (c a)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## The Hessian on `U` from the Laplacian case on `R⁻¹ U` -/

private theorem k5_abs_entry_le {N : Mat d} (hN : ∀ k j, |N k j| ≤ 1)
    (X : Fin d → Fin d → ℝ) (k j : Fin d) :
    |∑ l, N k l * ∑ m, N.transpose j m * X l m| ≤ ∑ l, ∑ m, |X l m| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  have hin : |∑ m, N.transpose j m * X l m| ≤ ∑ m, |X l m| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, Matrix.transpose_apply]
    exact mul_le_of_le_one_left (abs_nonneg _) (hN m j)
  calc |N k l| * |∑ m, N.transpose j m * X l m| ≤ 1 * ∑ m, |X l m| :=
        mul_le_mul (hN k l) hin (abs_nonneg _) zero_le_one
    _ = ∑ m, |X l m| := one_mul _

private theorem k5_integrable_sum_sq {V : Set (Vec d)} {D2 : Fin d → Vec d → Vec d}
    (hD2 : ∀ k, MemLp (D2 k) 2 (volume.restrict V)) :
    Integrable (fun x => ∑ k : Fin d, ∑ j : Fin d, D2 k x j ^ 2) (volume.restrict V) :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
    ((hD2 k).eval j).integrable_sq

/-- **The Hessian bound for `-∇·A∇` on a bounded convex domain, from Kadlec's inequality.** For
`ψ ∈ H¹₀(U)` with `-∇·(A∇ψ) = h`, `ψ ∈ H²(U)` and each entry of `∇²ψ` has `L²(U)` norm at
most `d² ‖h‖_{L²(U)}`. -/
theorem exists_isW2p_entry_le_of_kadlec_matrix (hd : 2 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : U.Nonempty) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hK : ∀ W : Set (Vec d), IsSmoothConvexDomain W → Bornology.IsBounded W → KadlecInequality W)
    {A : Mat d} (hsymm : A.transpose = A)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict U)) {ψ : Vec d → ℝ} {Dψ : Vec d → Vec d}
    (hψ : H01 U ψ Dψ) (hdiv : HasWeakDivergence U (fun x => A.mulVec (Dψ x)) (fun x => -h x)) :
    ∃ D2ψ : Fin d → Vec d → Vec d, IsW2p U 2 ψ Dψ D2ψ ∧ ∀ k j : Fin d,
      eLpNorm (fun x => D2ψ k x j) 2 (volume.restrict U) ≤
        ENNReal.ofReal ((d : ℝ) * d) * eLpNorm h 2 (volume.restrict U) := by
  obtain ⟨hRR, hRt, hdetR⟩ := sqrt_mul_self_transpose_det hsymm hell
  set R := CFC.sqrt A with hR
  have hNent := abs_inv_sqrt_entry_le_one hRR hRt hdetR hell
  set N := R⁻¹ with hN
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 hdetR
  have hRN : R * N = 1 := Matrix.mul_nonsing_inv R hu
  have hNR : N * R = 1 := Matrix.nonsing_inv_mul R hu
  have hdetNR : N.det * R.det = 1 := by rw [← Matrix.det_mul, hNR, Matrix.det_one]
  have hdetN : N.det ≠ 0 := left_ne_zero_of_mul_eq_one hdetNR
  -- the domain `W = R⁻¹ U`
  set W := Matrix.toLin' N '' U with hW
  have hRW : Matrix.toLin' R '' W = U := by
    rw [hW, Set.image_image]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hRN, Matrix.one_mulVec, Set.image_id']
  have hWpre : W = (Matrix.toLin' R) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hRN,
        Matrix.one_mulVec] using hx
    · intro hy
      refine ⟨R.mulVec y, hy, ?_⟩
      simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hNR, Matrix.one_mulVec]
  have hWo : IsOpen W := by
    rw [hWpre]
    exact hUo.preimage (Matrix.toLin' R).continuous_of_finiteDimensional
  have hWc : Convex ℝ W := by
    rw [hWpre]
    exact hc.linear_preimage (Matrix.toLin' R)
  have hWb : Bornology.IsBounded W := by
    have := (LinearMap.toContinuousLinearMap (Matrix.toLin' N)).lipschitzWith.isBounded_image hb
    simpa only [LinearMap.coe_toContinuousLinearMap'] using this
  have hWne : W.Nonempty := hne.image _
  -- forward: `v = ψ(R ·)` solves `-Δv = h(R ·)` in `H¹₀(W)`
  have hψ' : H01 (Matrix.toLin' R '' W) ψ Dψ := by rw [hRW]; exact hψ
  have hv := H01.comp_linearImage hdetR hWo hψ'
  have hA' : R * R.transpose = A := by rw [hRt, hRR]
  have hdiv' : HasWeakDivergence (Matrix.toLin' R '' W)
      (fun x => (R * R.transpose).mulVec (Dψ x)) (fun x => -h x) := by
    rw [hA', hRW]; exact hdiv
  have hdivW := HasWeakDivergence.comp_linearImage_source hdetR hWo
    (fun k => (hψ'.2.2.1 k).2.1) hdiv'
  have hhW : MemLp (fun y => h (R.mulVec y)) 2 (volume.restrict W) := by
    have hh' : MemLp h 2 (volume.restrict (Matrix.toLin' R '' W)) := by rw [hRW]; exact hh
    exact MemLp.comp_matrixEllipsoid hdetR hh'
  obtain ⟨D2v, hD2v, hbd⟩ := exists_isW2p_hessian_le_of_kadlec hd hWo hWne hWc hWb hK hhW hv
    hdivW
  -- back on `U`: `∇ψ = N ∇v(N ·)`
  set Dv : Vec d → Vec d := fun y => R.transpose.mulVec (Dψ (R.mulVec y)) with hDv
  have hDψ : ∀ x k, Dψ x k = ∑ l, N k l * Dv (N.mulVec x) l := by
    intro x k
    have e : Dv (N.mulVec x) = R.mulVec (Dψ x) := by
      simp only [hDv, hRt, Matrix.mulVec_mulVec, hRN, Matrix.one_mulVec]
    rw [e]
    change Dψ x k = (N.mulVec (R.mulVec (Dψ x))) k
    rw [Matrix.mulVec_mulVec, hNR, Matrix.one_mulVec]
  have hcomp : ∀ l, IsW1p U 2 (fun x => Dv (N.mulVec x) l)
      (fun x => N.transpose.mulVec (D2v l (N.mulVec x))) := fun l =>
    IsW1p.comp_linearImage hdetN hUo (hD2v.2 l)
  refine ⟨fun k x => ∑ l, N k l • N.transpose.mulVec (D2v l (N.mulVec x)),
    ⟨⟨hψ.1, hψ.2.1, hψ.2.2.1⟩, fun k => ?_⟩, fun k j => ?_⟩
  · have hfun : (fun x => Dψ x k) = fun x => ∑ l, N k l * Dv (N.mulVec x) l :=
      funext fun x => hDψ x k
    rw [hfun]
    exact IsW1p.finsetSum Finset.univ (fun l => N k l) fun l _ => hcomp l
  -- the entries: `|∂_j ∂_k ψ| ≤ ∑_{l,m} |∂_m ∂_l v|(N ·)`
  have hD2m : ∀ l m, MemLp (fun x => D2v l (N.mulVec x) m) 2 (volume.restrict U) := fun l m =>
    MemLp.comp_matrixEllipsoid hdetN (((hD2v.2 l).2.1).eval m)
  -- each `∂_m ∂_l v (N ·)` has `L²(U)` norm at most `‖h‖_{L²(U)}`
  have hterm : ∀ l m, eLpNorm (fun x => D2v l (N.mulVec x) m) 2 (volume.restrict U) ≤
      eLpNorm h 2 (volume.restrict U) := by
    intro l m
    have hI1 : ∫ y in W, D2v l y m ^ 2 =
        |N.det| * ∫ x in U, D2v l (N.mulVec x) m ^ 2 :=
      TwoScale.setIntegral_linearImage hdetN U (fun y => D2v l y m ^ 2)
    have hI2 : ∫ x in U, h x ^ 2 = |R.det| * ∫ y in W, h (R.mulVec y) ^ 2 := by
      have := TwoScale.setIntegral_linearImage hdetR W (fun x => h x ^ 2)
      rwa [hRW] at this
    have hent : ∫ y in W, D2v l y m ^ 2 ≤ ∫ y in W, h (R.mulVec y) ^ 2 := by
      refine le_trans (integral_mono (((hD2v.2 l).2.1.eval m).integrable_sq)
        (k5_integrable_sum_sq fun k => (hD2v.2 k).2.1) fun y => ?_) hbd
      exact (Finset.single_le_sum (f := fun j => D2v l y j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ m)).trans (Finset.single_le_sum
          (f := fun k => ∑ j : Fin d, D2v k y j ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l))
    have hpos : 0 < |N.det| := abs_pos.2 hdetN
    have hNRabs : |N.det| * |R.det| = 1 := by rw [← abs_mul, hdetNR, abs_one]
    have hkey : ∫ x in U, D2v l (N.mulVec x) m ^ 2 ≤ ∫ x in U, h x ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hpos
      rw [← hI1, hI2, ← mul_assoc, hNRabs, one_mul]
      exact hent
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq (hD2m l m),
      eLpNorm_two_eq_ofReal_sqrt_integral_sq hh]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hkey)
  have hpt : ∀ x, ‖(fun x => ∑ l, N k l • N.transpose.mulVec (D2v l (N.mulVec x))) x j‖ ≤
      (∑ p : Fin d × Fin d, fun x => ‖D2v p.1 (N.mulVec x) p.2‖) x := by
    intro x
    have e : (∑ l, N k l • N.transpose.mulVec (D2v l (N.mulVec x))) j =
        ∑ l, N k l * ∑ m, N.transpose j m * D2v l (N.mulVec x) m := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have e2 : (∑ p : Fin d × Fin d, fun x => ‖D2v p.1 (N.mulVec x) p.2‖) x =
        ∑ l, ∑ m, |D2v l (N.mulVec x) m| := by
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Real.norm_eq_abs]
    beta_reduce
    rw [e2, Real.norm_eq_abs, e]
    exact k5_abs_entry_le hNent (fun l m => D2v l (N.mulVec x) m) k j
  have hmeas : AEStronglyMeasurable
      (fun x => (∑ l, N k l • N.transpose.mulVec (D2v l (N.mulVec x))) j)
      (volume.restrict U) := by
    have hmem := ((IsW1p.finsetSum (U := U) Finset.univ (fun l => N k l)
      fun l _ => hcomp l).2.1).eval j
    exact hmem.aestronglyMeasurable
  calc eLpNorm (fun x => (∑ l, N k l • N.transpose.mulVec (D2v l (N.mulVec x))) j) 2
        (volume.restrict U)
      ≤ eLpNorm (∑ p : Fin d × Fin d, fun x => ‖D2v p.1 (N.mulVec x) p.2‖) 2
          (volume.restrict U) := eLpNorm_mono_real hmeas hpt
    _ ≤ ∑ p : Fin d × Fin d, eLpNorm (fun x => ‖D2v p.1 (N.mulVec x) p.2‖) 2
          (volume.restrict U) := eLpNorm_sum_le one_le_two
    _ = ∑ p : Fin d × Fin d, eLpNorm (fun x => D2v p.1 (N.mulVec x) p.2) 2
          (volume.restrict U) :=
        Finset.sum_congr rfl fun p _ => eLpNorm_norm _ (hD2m p.1 p.2).aestronglyMeasurable
    _ ≤ ∑ _p : Fin d × Fin d, eLpNorm h 2 (volume.restrict U) :=
        Finset.sum_le_sum fun p _ => hterm p.1 p.2
    _ = ENNReal.ofReal ((d : ℝ) * d) * eLpNorm h 2 (volume.restrict U) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg d),
          ENNReal.ofReal_natCast]

/-! ## Proposition B.18 for `-∇·A∇` -/

/-- **Proposition B.18 for `-∇·A∇`, convex case, from Kadlec's inequality** (plan row K5), in the
form of `proposition_B_18_matrix_statement`: one constant `C(U, d, Λ)` for every constant symmetric
`A` with ellipticity `[1, Λ]`; the Hessian by the change of variables `x ↦ A^{1/2} x`
(`exists_isW2p_entry_le_of_kadlec_matrix`), the lower-order terms by the energy bound
(`exists_w1pNorm_le_of_H01`). -/
theorem proposition_B_18_matrix_convex_of_kadlec (hd : 2 ≤ d) (Λ : ℝ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hne : U.Nonempty) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hK : ∀ W : Set (Vec d), IsSmoothConvexDomain W → Bornology.IsBounded W → KadlecInequality W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict U) →
      ∀ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d), H01 U ψ Dψ →
        HasWeakDivergence U (fun x => A.mulVec (Dψ x)) (fun x => -h x) →
        ∃ D2ψ : Fin d → Vec d → Vec d, IsW2p U 2 ψ Dψ D2ψ ∧
          w2pNorm U 2 ψ Dψ D2ψ ≤ ENNReal.ofReal C * eLpNorm h 2 (volume.restrict U) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, H₁⟩ := exists_w1pNorm_le_of_H01 hb
  refine ⟨C₁ + d * d * (d * d), by positivity, fun A hsymm hell h hh ψ Dψ hψ hdiv => ?_⟩
  -- `1 ≤ Λ`, from a unit vector
  have hΛ : 1 ≤ Λ := by
    have he : euclideanSq (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = 1 := by
      simp [euclideanSq, dot, Pi.single_apply]
    have := (hell (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))).1.trans
      (hell (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))).2
    rwa [he, mul_one] at this
  have hfield := IsSymmetricEllipticField.of_const hΛ hsymm hell
  have hw1 := H₁ hfield hh hψ hdiv
  obtain ⟨D2ψ, hD2ψ, hent⟩ := exists_isW2p_entry_le_of_kadlec_matrix hd hUo hne hc hb hK hsymm
    (fun ξ => (hell ξ).1) hh hψ hdiv
  refine ⟨D2ψ, hD2ψ, ?_⟩
  have hsplit : w2pNorm U 2 ψ Dψ D2ψ = w1pNorm U 2 ψ Dψ +
      ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2ψ k x j) 2 (volume.restrict U) := rfl
  have hhess : ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2ψ k x j) 2 (volume.restrict U) ≤
      ENNReal.ofReal ((d : ℝ) * d * (d * d)) * eLpNorm h 2 (volume.restrict U) := by
    calc ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2ψ k x j) 2 (volume.restrict U)
        ≤ ∑ _k : Fin d, ∑ _j : Fin d,
            ENNReal.ofReal ((d : ℝ) * d) * eLpNorm h 2 (volume.restrict U) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hent k j
      _ = ENNReal.ofReal ((d : ℝ) * d * (d * d)) * eLpNorm h 2 (volume.restrict U) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) * d),
            ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
          ring
  rw [hsplit, ENNReal.ofReal_add hC₁ (by positivity), add_mul]
  exact add_le_add hw1 hhess

/-- **Proposition B.18 for `-∇·A∇` from Kadlec's inequality**: `proposition_B_18_matrix_statement`
holds once Kadlec's inequality holds on bounded smooth convex domains (plan rows K2, K3). The
convex case is `proposition_B_18_matrix_convex_of_kadlec`, the `C^{1,1}` case is
`proposition_B_18_matrix_c11`. -/
theorem proposition_B_18_matrix_of_kadlec
    (hK : ∀ (d : ℕ) (W : Set (Vec d)), IsSmoothConvexDomain W → Bornology.IsBounded W →
      KadlecInequality W) :
    proposition_B_18_matrix_statement := by
  intro d hd Λ U hb hU
  rcases hU with ⟨hUo, hne, hc⟩ | hU
  · exact proposition_B_18_matrix_convex_of_kadlec hd Λ hUo hne hc hb (hK d)
  · exact proposition_B_18_matrix_c11 hd Λ U hb hU

end QSH
