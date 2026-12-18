import QuantitativeStochasticHomogenization.Ch10.Sec02.QuantitiesBridge
import QuantitativeStochasticHomogenization.Ch10.Sec02.HodgeSet
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity

/-!
# Lemma 10.9: `S(U)` in terms of solutions of the equation and of its adjoint

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2. With `A(U)` the solutions of
`-∇·(a∇u) = 0` and `A*(U)` the solutions of the adjoint equation `-∇·(aᵗ∇u*) = 0` (10.36),
Lemma 10.9 states `S(U) = {(∇u + ∇u*, a∇u - aᵗ∇u*) : u ∈ A(U), u* ∈ A*(U)}` (10.37).

`A(U)` and `A*(U)` are `IsSolutionOn (fun x => a x) U` and `IsSolutionOn (fun x => (a x)ᵀ) U`:
`u ∈ H¹(U)` with `∫_U ∇w·M∇u = 0` for every `w ∈ H¹₀(U)` (for `M = aᵗ` this is the book's
`∫_U ∇u*·a∇w = 0`). The elements of `S(U)` are pairs of fields up to null sets, so (10.37) is
stated with a.e. equalities. The proof is the printed one, (10.38)-(10.39), on a set `U` with
`L²_sol,0(U)^⊥ ⊆ L²_pot(U)` (`IsL2HodgeSet`, `lemma_10_9_of_isL2HodgeSet`); the statement on a
bounded open convex domain (`lemma_10_9`) is its instance. This file also gives the passage between
`H¹₀(U)` of this library (`H01`) and that of the coarse-graining library
(`Homogenization.H10Function`), and between the solutions of the two libraries.
-/

open MeasureTheory Filter
open scoped Topology Matrix

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `u ∈ H¹(U)` with gradient `G` solves `-∇·(M∇u) = 0` in `U`: `∫_U ∇w·M∇u = 0` for every
`w ∈ H¹₀(U)`. -/
def IsSolutionOn (M : Vec d → Mat d) (U : Set (Vec d)) (u : Vec d → ℝ) (G : Vec d → Vec d) : Prop :=
  H1 U u G ∧ IsNegDivergenceOn U (fun x => (M x).mulVec (G x)) (fun _ _ => 0)

/-! ### `H¹₀(U)` in the two libraries -/

/-- The `H¹₀(U)` function of the coarse-graining library given by `H01` data. -/
noncomputable def H01.toCGH10Function {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : H01 U u g) : _root_.Homogenization.H10Function U where
  toH1Function := H1.toH1Function' ⟨h.1, h.2.1, h.2.2.1⟩
  approx := Classical.choose h.2.2.2
  approx_smooth n := ((Classical.choose_spec h.2.2.2).1 n).1
  approx_hasCompactSupport n := ((Classical.choose_spec h.2.2.2).1 n).2.1
  approx_support_subset n := ((Classical.choose_spec h.2.2.2).1 n).2.2
  tendsto_approx := by
    obtain ⟨hv, hconv, -⟩ := Classical.choose_spec h.2.2.2
    exact tendsto_eLpNorm_two_of_tendsto_integral_sq
      (fun n => ((hv n).memLp_two _).sub h.1) hconv
  tendsto_approx_grad := by
    intro i
    obtain ⟨hv, -, hgconv⟩ := Classical.choose_spec h.2.2.2
    refine tendsto_eLpNorm_two_of_tendsto_integral_sq
      (fun n => (MemLp.eval ((hv n).memLp_gradient _) i).sub (MemLp.eval h.2.1 i)) ?_
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hgconv
    refine integral_mono
      ((MemLp.eval (((hv n).memLp_gradient _).sub h.2.1) i).integrable_sq) ?_ fun x => ?_
    · exact integrable_euclideanSq_of_memLp (((hv n).memLp_gradient _).sub h.2.1)
    · change (coordinateDerivative i (Classical.choose h.2.2.2 n) x - g x i) ^ 2 ≤ _
      have e : coordinateDerivative i (Classical.choose h.2.2.2 n) x - g x i =
          (gradient (Classical.choose h.2.2.2 n) x - g x) i := rfl
      rw [e]
      exact sq_apply_le_vecNormSq _ i

@[simp] theorem H01.toCGH10Function_grad {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : H01 U u g) : h.toCGH10Function.toH1Function.grad = g := rfl

/-- An `H¹₀(U)` function of the coarse-graining library, on a set of finite measure, is in `H¹₀(U)`. -/
theorem H01.ofCGH10Function {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (φ : _root_.Homogenization.H10Function U) :
    H01 U φ.toH1Function.toFun φ.toH1Function.grad := by
  have hH1 := H1.ofH1Function hU φ.toH1Function
  have hv : ∀ n, IsSpatialTest U (φ.approx n) := fun n =>
    ⟨φ.approx_smooth n, φ.approx_hasCompactSupport n, φ.approx_support_subset n⟩
  refine ⟨hH1.1, hH1.2.1, hH1.2.2, φ.approx, hv, ?_, ?_⟩
  · exact tendsto_integral_sq_of_eLpNorm (fun n => ((hv n).memLp_two _).sub hH1.1) φ.tendsto_approx
  · have hcoord : ∀ i : Fin d, Tendsto (fun n => ∫ x in U,
        (coordinateDerivative i (φ.approx n) x - φ.toH1Function.grad x i) ^ 2) atTop (𝓝 0) :=
      fun i => tendsto_integral_sq_of_eLpNorm
        (fun n => (MemLp.eval ((hv n).memLp_gradient _) i).sub (MemLp.eval hH1.2.1 i))
        (φ.tendsto_approx_grad i)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hcoord i
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun n => ?_
    have hint : ∀ i : Fin d, Integrable (fun x =>
        (coordinateDerivative i (φ.approx n) x - φ.toH1Function.grad x i) ^ 2) (volume.restrict U) :=
      fun i => (MemLp.eval (((hv n).memLp_gradient _).sub hH1.2.1) i).integrable_sq
    rw [← integral_finsetSum _ fun i _ => hint i]
    congr 1
    funext x
    simp only [euclideanSq, dot, gradient, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => sq _

/-! ### Solutions in the two libraries -/

theorem volume_ne_top_of_domain (D : _root_.Homogenization.Book.Ch02.Domain d) :
    volume (D : Set (Vec d)) ≠ ⊤ := by
  have h := measure_lt_top (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) Set.univ
  rw [_root_.Homogenization.volumeMeasureOn, Measure.restrict_apply_univ] at h
  exact h.ne

/-- A solution of the coarse-graining library solves the equation in the sense of `IsSolutionOn`. -/
theorem isSolutionOn_of_aHarmonic {D : _root_.Homogenization.Book.Ch02.Domain d}
    {b : _root_.Homogenization.CoeffField d}
    (v : _root_.Homogenization.AHarmonicFunction b (D : Set (Vec d))) :
    IsSolutionOn b D v.toH1.toFun v.toH1.grad := by
  refine ⟨H1.ofH1Function (volume_ne_top_of_domain D) v.toH1, fun φ Φ hφ => ?_⟩
  show ∫ x in (D : Set (Vec d)), dot (Φ x) ((b x).mulVec (v.toH1.grad x)) = 0
  have h := v.isHarmonic.2 hφ.toCGH10Function
  rw [H01.toCGH10Function_grad] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change dot (Φ x) ((b x).mulVec (v.toH1.grad x)) =
    _root_.Homogenization.vecDot (_root_.Homogenization.matVecMul (b x) (v.toH1.grad x)) (Φ x)
  exact dotProduct_comm _ _

/-- A solution in the sense of `IsSolutionOn` is a solution of the coarse-graining library. -/
noncomputable def IsSolutionOn.toAHarmonic {D : _root_.Homogenization.Book.Ch02.Domain d}
    {b : _root_.Homogenization.CoeffField d} {u : Vec d → ℝ} {G : Vec d → Vec d}
    (h : IsSolutionOn b D u G) : _root_.Homogenization.AHarmonicFunction b (D : Set (Vec d)) where
  toH1 := H1.toH1Function' h.1
  isHarmonic := by
    refine ⟨⟨H1.toH1Function' h.1, rfl⟩, fun φ => ?_⟩
    have h2 : ∫ x in (D : Set (Vec d)), dot (φ.toH1Function.grad x) ((b x).mulVec (G x)) = 0 :=
      h.2 _ _ (H01.ofCGH10Function (volume_ne_top_of_domain D) φ)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h2
    change _root_.Homogenization.vecDot (_root_.Homogenization.matVecMul (b x) (G x))
      (φ.toH1Function.grad x) = dot (φ.toH1Function.grad x) ((b x).mulVec (G x))
    exact dotProduct_comm _ _

@[simp] theorem IsSolutionOn.toAHarmonic_grad {D : _root_.Homogenization.Book.Ch02.Domain d}
    {b : _root_.Homogenization.CoeffField d} {u : Vec d → ℝ} {G : Vec d → Vec d}
    (h : IsSolutionOn b D u G) : h.toAHarmonic.toH1.grad = G := rfl

/-! ### Pointwise algebra for (10.38)-(10.39) -/

private theorem dot_eq_dotProduct (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

private theorem integrable_dot_of_memLp {U : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    Integrable (fun x => dot (F x) (G x)) (volume.restrict U) := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

/-- A field of matrices with a.e. strongly measurable entries bounded by `C` maps `L²(U)` to
`L²(U)`. -/
private theorem memLp_mulVec_of_abs_le {U : Set (Vec d)} {M : Vec d → Mat d} {C : ℝ}
    (hM : ∀ i j, AEStronglyMeasurable (fun x => M x i j) (volume.restrict U))
    (hC : ∀ x i j, |M x i j| ≤ C) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (M x).mulVec (G x)) 2 (volume.restrict U) := by
  refine memLp_pi_iff.2 fun i => ?_
  have hmeas : AEStronglyMeasurable (fun x => (M x).mulVec (G x) i) (volume.restrict U) :=
    (aemeasurable_pi_iff.1 (aestronglyMeasurable_mulVec_of_entries hM
      hG.aestronglyMeasurable).aemeasurable i).aestronglyMeasurable
  have hg : MemLp (fun x => C * ∑ j, ‖G x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hG.eval j).norm).const_mul C
  refine hg.of_le hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x i i)
  have hn : 0 ≤ C * ∑ j, ‖G x j‖ :=
    mul_nonneg hC0 (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x i j) (abs_nonneg _)

/-- `A = s + m`. -/
private theorem mulVec_eq_symmetricPart_add (A : Mat d) (v : Vec d) :
    A *ᵥ v = symmetricPart A *ᵥ v + antisymmetricPart A *ᵥ v := by
  simp only [symmetricPart, antisymmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.sub_mulVec]
  module

/-- `Aᵗ = s - m`. -/
private theorem transpose_mulVec_eq_symmetricPart_sub (A : Mat d) (v : Vec d) :
    A.transpose *ᵥ v = symmetricPart A *ᵥ v - antisymmetricPart A *ᵥ v := by
  simp only [symmetricPart, antisymmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.sub_mulVec]
  module

/-- `mᵗ = -m`: `(m u)·v = -u·(m v)`. -/
private theorem dot_antisymmetricPart_mulVec (A : Mat d) (u v : Vec d) :
    dot (antisymmetricPart A *ᵥ u) v = -dot u (antisymmetricPart A *ᵥ v) := by
  have ht : (antisymmetricPart A).transpose = -antisymmetricPart A := by
    unfold antisymmetricPart
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
      neg_sub]
  rw [dot_eq_dotProduct, dot_eq_dotProduct, ← dotProduct_mulVec_transpose, ht, Matrix.neg_mulVec,
    dotProduct_neg]

/-- With `F = s⁻¹(q - m p)`, the field `a(p + F)/2` tested against `Φ` is
`½ A(Φ, 0; p, q) + ½ Φ·q`. -/
private theorem dot_mulVec_half_add (A : Mat d) (hs : IsUnit (symmetricPart A).det)
    (Φ p q : Vec d) :
    dot Φ (A *ᵥ ((1 / 2 : ℝ) • (p + (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p)))) =
      (1 / 2 : ℝ) * representativePairing A Φ 0 p q + (1 / 2 : ℝ) * dot Φ q := by
  unfold representativePairing
  have hF : symmetricPart A *ᵥ ((symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p)) =
      q - antisymmetricPart A *ᵥ p := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hs, Matrix.one_mulVec]
  generalize (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p) = F at hF ⊢
  rw [mulVec_eq_symmetricPart_add A, zero_sub]
  have hm : (antisymmetricPart A *ᵥ Φ) ⬝ᵥ F = -(Φ ⬝ᵥ (antisymmetricPart A *ᵥ F)) :=
    dot_antisymmetricPart_mulVec A Φ F
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, hF]
  simp only [dot_eq_dotProduct, neg_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  linear_combination (1 / 2 : ℝ) * hm

/-- With `F = s⁻¹(q - m p)`, the field `aᵗ(p - F)/2` tested against `Φ` is
`½ A(Φ, 0; p, q) - ½ Φ·q`. -/
private theorem dot_transpose_mulVec_half_sub (A : Mat d) (hs : IsUnit (symmetricPart A).det)
    (Φ p q : Vec d) :
    dot Φ (A.transpose *ᵥ
        ((1 / 2 : ℝ) • (p - (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p)))) =
      (1 / 2 : ℝ) * representativePairing A Φ 0 p q - (1 / 2 : ℝ) * dot Φ q := by
  unfold representativePairing
  have hF : symmetricPart A *ᵥ ((symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p)) =
      q - antisymmetricPart A *ᵥ p := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hs, Matrix.one_mulVec]
  generalize (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p) = F at hF ⊢
  rw [transpose_mulVec_eq_symmetricPart_sub A, zero_sub]
  have hm : (antisymmetricPart A *ᵥ Φ) ⬝ᵥ F = -(Φ ⬝ᵥ (antisymmetricPart A *ᵥ F)) :=
    dot_antisymmetricPart_mulVec A Φ F
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, hF]
  simp only [dot_eq_dotProduct, neg_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  linear_combination (1 / 2 : ℝ) * hm

/-- With `F = s⁻¹(q - m p)`: `a(p + F)/2 - aᵗ(p - F)/2 = s F + m p = q`. -/
private theorem mulVec_half_add_sub_transpose_mulVec_half_sub (A : Mat d)
    (hs : IsUnit (symmetricPart A).det) (p q : Vec d) :
    A *ᵥ ((1 / 2 : ℝ) • (p + (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p))) -
        A.transpose *ᵥ
          ((1 / 2 : ℝ) • (p - (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p))) = q := by
  have hF : symmetricPart A *ᵥ ((symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p)) =
      q - antisymmetricPart A *ᵥ p := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hs, Matrix.one_mulVec]
  generalize (symmetricPart A)⁻¹ *ᵥ (q - antisymmetricPart A *ᵥ p) = F at hF ⊢
  rw [mulVec_eq_symmetricPart_add A, transpose_mulVec_eq_symmetricPart_sub A]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, hF]
  module

/-- (10.39) read backwards: `A(T₁, T₂; g + g', ag - aᵗg') = T₁·(ag + aᵗg') + T₂·(g - g')`, since
`ag - aᵗg' - m(g + g') = s(g - g')`. -/
private theorem representativePairing_add_sub_transpose (A : Mat d)
    (hs : IsUnit (symmetricPart A).det) (T₁ T₂ g g' : Vec d) :
    representativePairing A T₁ T₂ (g + g') (A *ᵥ g - A.transpose *ᵥ g') =
      dot T₁ (A *ᵥ g) + dot T₁ (A.transpose *ᵥ g') + dot T₂ g - dot T₂ g' := by
  unfold representativePairing
  have hq : A *ᵥ g - A.transpose *ᵥ g' - antisymmetricPart A *ᵥ (g + g') =
      symmetricPart A *ᵥ (g - g') := by
    rw [mulVec_eq_symmetricPart_add A, transpose_mulVec_eq_symmetricPart_sub A]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  rw [hq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs, Matrix.one_mulVec,
    mulVec_eq_symmetricPart_add A g, transpose_mulVec_eq_symmetricPart_sub A g']
  have hm := dot_antisymmetricPart_mulVec A T₁ (g - g')
  simp only [dot_eq_dotProduct, dotProduct_add, dotProduct_sub, sub_dotProduct, Matrix.mulVec_add,
    Matrix.mulVec_sub] at hm ⊢
  linear_combination (-1 : ℝ) * hm

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- The entries of `s(x)⁻¹`, the inverse of the symmetric part, are bounded by `1`: by polarization,
`4 u·s⁻¹v = (u+v)·s⁻¹(u+v) - (u-v)·s⁻¹(u-v)` with `0 ≤ ξ·s⁻¹ξ ≤ |ξ|²`. -/
theorem abs_inv_symmetricPart_apply_le (x : Vec d) (i j : Fin d) :
    |(symmetricPart (a x))⁻¹ i j| ≤ 1 := by
  set N := (symmetricPart (a x))⁻¹ with hN
  have hNt : N.transpose = N := by
    rw [hN, Matrix.transpose_nonsing_inv, symmetricPart_transpose]
  have hlow : ∀ ξ : Vec d, 0 ≤ dot ξ (N.mulVec ξ) := fun ξ =>
    (mul_nonneg (inv_nonneg.2 (le_trans zero_le_one (le_max_right _ _))) (euclideanSq_nonneg ξ)).trans
      (a.dot_inv_symmetricPart_bounds x ξ).1
  have hup : ∀ ξ : Vec d, dot ξ (N.mulVec ξ) ≤ euclideanSq ξ := fun ξ =>
    (a.dot_inv_symmetricPart_bounds x ξ).2
  set u : Vec d := unitVector i
  set v : Vec d := unitVector j
  have hs : dot u (N.mulVec v) = dot v (N.mulVec u) := by
    change u ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ (N *ᵥ u)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNt, dotProduct_comm]
  have he : dot u (N.mulVec v) = N i j := by
    simp [u, v, dot, unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hu1 : euclideanSq u = 1 := by
    simp [u, euclideanSq, dot, unitVector, Pi.single_apply]
  have hv1 : euclideanSq v = 1 := by
    simp [v, euclideanSq, dot, unitVector, Pi.single_apply]
  have ep : dot (u + v) (N.mulVec (u + v)) =
      dot u (N.mulVec u) + dot u (N.mulVec v) + dot v (N.mulVec u) + dot v (N.mulVec v) := by
    change (u + v) ⬝ᵥ (N *ᵥ (u + v)) = u ⬝ᵥ (N *ᵥ u) + u ⬝ᵥ (N *ᵥ v) + v ⬝ᵥ (N *ᵥ u) +
      v ⬝ᵥ (N *ᵥ v)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have em : dot (u - v) (N.mulVec (u - v)) =
      dot u (N.mulVec u) - dot u (N.mulVec v) - dot v (N.mulVec u) + dot v (N.mulVec v) := by
    change (u - v) ⬝ᵥ (N *ᵥ (u - v)) = u ⬝ᵥ (N *ᵥ u) - u ⬝ᵥ (N *ᵥ v) - v ⬝ᵥ (N *ᵥ u) +
      v ⬝ᵥ (N *ᵥ v)
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  have sp : euclideanSq (u + v) + euclideanSq (u - v) = 2 * euclideanSq u + 2 * euclideanSq v := by
    change (u + v) ⬝ᵥ (u + v) + (u - v) ⬝ᵥ (u - v) = 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v)
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]
    ring
  have h1 := hup (u + v)
  have h2 := hlow (u - v)
  have h3 := hlow (u + v)
  have h4 := hup (u - v)
  have n1 := euclideanSq_nonneg (u + v)
  have n2 := euclideanSq_nonneg (u - v)
  rw [← he, abs_le]
  constructor <;> nlinarith

/-- `s(x)⁻¹G ∈ L²(U)` for `G ∈ L²(U)`. -/
theorem memLp_inv_symmetricPart_mulVec {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (symmetricPart (a x))⁻¹.mulVec (G x)) 2 (volume.restrict U) := by
  have hac : volume.restrict U ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine memLp_pi_iff.2 fun i => ?_
  have hmeas : AEStronglyMeasurable (fun x => (symmetricPart (a x))⁻¹.mulVec (G x) i)
      (volume.restrict U) :=
    (aemeasurable_pi_iff.1 (aestronglyMeasurable_mulVec_of_entries
      (fun i j => a.aestronglyMeasurable_inv_symmetricPart_apply hac i j)
        hG.aestronglyMeasurable).aemeasurable i).aestronglyMeasurable
  have hg : MemLp (fun x => ∑ j, ‖G x j‖) 2 (volume.restrict U) :=
    memLp_finsetSum Finset.univ fun j _ => (hG.eval j).norm
  refine hg.of_le hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ ∑ j, ‖G x j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (a.abs_inv_symmetricPart_apply_le x i j)

/-- The flux `aᵗG` of a field `G ∈ L²(U)` is in `L²(U)`. -/
theorem memLp_transpose_mulVec {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (a x).transpose.mulVec (G x)) 2 (volume.restrict U) :=
  memLp_mulVec_of_abs_le (M := fun x => (a x).transpose) (C := Λ)
    (fun i j => a.aestronglyMeasurable_apply Measure.restrict_le_self.absolutelyContinuous j i)
    (fun x i j => a.abs_apply_le x j i) hG

/-- `m G ∈ L²(U)` for `G ∈ L²(U)`, with `m` the antisymmetric part of `a`. -/
theorem memLp_antisymmetricPart_mulVec {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (antisymmetricPart (a x)).mulVec (G x)) 2 (volume.restrict U) := by
  refine memLp_mulVec_of_abs_le (C := Λ)
    (a.aestronglyMeasurable_antisymmetricPart_apply Measure.restrict_le_self.absolutelyContinuous)
    (fun x i j => ?_) hG
  have e : antisymmetricPart (a x) i j = (1 / 2 : ℝ) * (a x i j - a x j i) := by
    simp [antisymmetricPart]
  have h1 := a.abs_apply_le x i j
  have h2 := a.abs_apply_le x j i
  rw [e]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **Lemma 10.9**, (10.37), on a set `U` with the Hodge property (`IsL2HodgeSet`), by the printed
proof (pp. 404–406): `S = (S₁, S₂) ∈ S(U)` if and only if `S = (∇u + ∇u*, a∇u - aᵗ∇u*)` a.e.
in `U` for some `u ∈ A(U)` and `u* ∈ A*(U)`. For `S ∈ S(U)`, testing (10.21) with `(0, f)`,
`f ∈ L²_sol,0(U)`, gives `s⁻¹(S₂ - mS₁) ⊥ L²_sol,0(U)`, so `s⁻¹(S₂ - mS₁) = ∇w` with `w ∈ H¹(U)`
(10.38); testing with `(∇φ, 0)` gives `∫ ∇φ·(s∇v + m∇w) = 0` (10.39) for `∇v = S₁`, and
`u = (v + w)/2`, `u* = (v - w)/2`. Conversely `S₂ - mS₁ = s(∇u - ∇u*)` and
`T·A S = T₁·(a∇u + aᵗ∇u*) + T₂·(∇u - ∇u*)`, which integrates to zero. -/
theorem lemma_10_9_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (S₁ S₂ : Vec d → Vec d) :
    a.IsResponseField U S₁ S₂ ↔
      ∃ (u : Vec d → ℝ) (G : Vec d → Vec d) (u' : Vec d → ℝ) (G' : Vec d → Vec d),
        IsSolutionOn (fun x => a x) U u G ∧ IsSolutionOn (fun x => (a x).transpose) U u' G' ∧
        S₁ =ᵐ[volume.restrict U] (fun x => G x + G' x) ∧
        S₂ =ᵐ[volume.restrict U] (fun x => (a x).mulVec (G x) - (a x).transpose.mulVec (G' x)) := by
  have hUf : volume U ≠ ⊤ := by
    have := hU.isFiniteMeasure
    have h := measure_lt_top (_root_.Homogenization.volumeMeasureOn U) Set.univ
    rw [_root_.Homogenization.volumeMeasureOn, Measure.restrict_apply_univ] at h
    exact h.ne
  have hs : ∀ x, IsUnit (symmetricPart (a x)).det := a.isUnit_det_symmetricPart'
  have hpot : ∀ {φ : Vec d → ℝ} {Φ : Vec d → Vec d}, H01 U φ Φ → IsL2Pot0On U Φ := fun hφ =>
    ⟨hφ.2.1, hφ.toCGH10Function, Filter.EventuallyEq.rfl⟩
  constructor
  · rintro ⟨⟨hS1m, v, hv⟩, ⟨hS2m, hS2⟩, horth⟩
    have hv' : S₁ =ᵐ[volume.restrict U] v.grad := hv
    have hFm := a.memLp_inv_symmetricPart_mulVec (hS2m.sub (a.memLp_antisymmetricPart_mulVec hS1m))
    have hpot0 : IsL2Pot0On U (0 : Vec d → Vec d) := by
      obtain ⟨u, hu⟩ := _root_.Homogenization.isPotentialZeroTraceOn_zero (U := U) (d := d)
      exact ⟨MemLp.zero', u, Filter.EventuallyEq.of_eq (by rw [hu])⟩
    have hsol0 : IsL2Sol0On U (0 : Vec d → Vec d) :=
      ⟨MemLp.zero', fun φ => _root_.Homogenization.isSolenoidalZeroNormalTraceOn_zero φ⟩
    obtain ⟨-, w, hw⟩ := hU.isL2PotOn_of_orthogonal _ hFm fun g hg => by
      rw [← horth 0 g hpot0 hg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [representativePairing, dot]
    have hw' : (fun x => (symmetricPart (a x))⁻¹.mulVec
        ((S₂ - fun x => (antisymmetricPart (a x)).mulVec (S₁ x)) x)) =ᵐ[volume.restrict U]
          w.grad := hw
    set V : _root_.Homogenization.H1Function U := (1 / 2 : ℝ) • (v + w) with hV
    set W : _root_.Homogenization.H1Function U := (1 / 2 : ℝ) • (v - w) with hW
    have hVg : ∀ x, V.grad x = (1 / 2 : ℝ) • (v.grad x + w.grad x) := fun x => by simp [hV]
    have hWg : ∀ x, W.grad x = (1 / 2 : ℝ) • (v.grad x - w.grad x) := fun x => by simp [hW]
    have hVm := (H1.ofH1Function hUf V).2.1
    have hWm := (H1.ofH1Function hUf W).2.1
    have hdiv : ∀ {φ : Vec d → ℝ} {Φ : Vec d → Vec d}, H01 U φ Φ →
        ∫ x in U, representativePairing (a x) (Φ x) 0 (S₁ x) (S₂ x) = 0 ∧
          ∫ x in U, dot (Φ x) (S₂ x) = 0 := fun {φ Φ} hφ => by
      refine ⟨by simpa using horth Φ 0 (hpot hφ) hsol0, ?_⟩
      rw [← hS2 hφ.toCGH10Function]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => dotProduct_comm _ _)
    refine ⟨V.toFun, V.grad, W.toFun, W.grad, ⟨H1.ofH1Function hUf V, fun φ Φ hφ => ?_⟩,
      ⟨H1.ofH1Function hUf W, fun φ Φ hφ => ?_⟩, ?_, ?_⟩
    · show ∫ x in U, dot (Φ x) ((a x).mulVec (V.grad x)) = 0
      obtain ⟨h1, h2⟩ := hdiv hφ
      have hae : (fun x => representativePairing (a x) (Φ x) 0 (S₁ x) (S₂ x)) =ᵐ[volume.restrict U]
          fun x => 2 * dot (Φ x) ((a x).mulVec (V.grad x)) - dot (Φ x) (S₂ x) := by
        filter_upwards [hv', hw'] with x h1x h2x
        simp only [Pi.sub_apply] at h2x
        rw [hVg x, ← h1x, ← h2x, dot_mulVec_half_add _ (hs x)]
        ring
      rw [integral_congr_ae hae, integral_sub ((integrable_dot_of_memLp hφ.2.1
        (a.memLp_mulVec hVm)).const_mul 2) (integrable_dot_of_memLp hφ.2.1 hS2m),
        integral_const_mul, h2] at h1
      linarith
    · show ∫ x in U, dot (Φ x) ((a x).transpose.mulVec (W.grad x)) = 0
      obtain ⟨h1, h2⟩ := hdiv hφ
      have hae : (fun x => representativePairing (a x) (Φ x) 0 (S₁ x) (S₂ x)) =ᵐ[volume.restrict U]
          fun x => 2 * dot (Φ x) ((a x).transpose.mulVec (W.grad x)) + dot (Φ x) (S₂ x) := by
        filter_upwards [hv', hw'] with x h1x h2x
        simp only [Pi.sub_apply] at h2x
        rw [hWg x, ← h1x, ← h2x, dot_transpose_mulVec_half_sub _ (hs x)]
        ring
      rw [integral_congr_ae hae, integral_add ((integrable_dot_of_memLp hφ.2.1
        (a.memLp_transpose_mulVec hWm)).const_mul 2) (integrable_dot_of_memLp hφ.2.1 hS2m),
        integral_const_mul, h2] at h1
      linarith
    · filter_upwards [hv'] with x hx
      rw [hx, hVg x, hWg x]
      module
    · filter_upwards [hv', hw'] with x h1x h2x
      simp only [Pi.sub_apply] at h2x
      rw [hVg x, hWg x, ← h1x, ← h2x, mulVec_half_add_sub_transpose_mulVec_half_sub _ (hs x)]
  · rintro ⟨u, G, u', G', hu, hu', h1, h2⟩
    have hGm := hu.1.2.1
    have hG'm := hu'.1.2.1
    have haG := a.memLp_mulVec hGm
    have haG' := a.memLp_transpose_mulVec hG'm
    have hA : ∀ {ψ : Vec d → ℝ} {Ψ : Vec d → Vec d}, H01 U ψ Ψ →
        ∫ x in U, dot (Ψ x) ((a x).mulVec (G x)) = 0 := fun hψ => hu.2 _ _ hψ
    have hA' : ∀ {ψ : Vec d → ℝ} {Ψ : Vec d → Vec d}, H01 U ψ Ψ →
        ∫ x in U, dot (Ψ x) ((a x).transpose.mulVec (G' x)) = 0 := fun hψ => hu'.2 _ _ hψ
    refine ⟨⟨(hGm.add hG'm).ae_eq h1.symm, H1.toH1Function' hu.1 + H1.toH1Function' hu'.1,
      h1.trans (Filter.Eventually.of_forall fun x => ?_)⟩,
      ⟨(haG.sub haG').ae_eq h2.symm, fun φ => ?_⟩, fun T₁ T₂ hT₁ hT₂ => ?_⟩
    · simp only [_root_.Homogenization.H1Function.add_grad]
      rfl
    · have hφ := H01.ofCGH10Function hUf φ
      have e : (fun x => _root_.Homogenization.vecDot (S₂ x) (φ.toH1Function.grad x))
          =ᵐ[volume.restrict U] fun x => dot (φ.toH1Function.grad x) ((a x).mulVec (G x)) -
            dot (φ.toH1Function.grad x) ((a x).transpose.mulVec (G' x)) := by
        filter_upwards [h2] with x hx
        rw [hx, dot_eq_dotProduct, dot_eq_dotProduct, ← dotProduct_sub]
        exact dotProduct_comm _ _
      rw [integral_congr_ae e, integral_sub (integrable_dot_of_memLp hφ.2.1 haG)
        (integrable_dot_of_memLp hφ.2.1 haG'), hA hφ, hA' hφ, sub_zero]
    · obtain ⟨hT1m, ψ, hψ⟩ := hT₁
      obtain ⟨hT2m, hT2⟩ := hT₂
      have hψ' := H01.ofCGH10Function hUf ψ
      have e3 : ∫ x in U, dot (T₂ x) (G x) = 0 := hT2 (H1.toH1Function' hu.1)
      have e4 : ∫ x in U, dot (T₂ x) (G' x) = 0 := hT2 (H1.toH1Function' hu'.1)
      have e : (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x))
          =ᵐ[volume.restrict U] fun x =>
            dot (ψ.toH1Function.grad x) ((a x).mulVec (G x)) +
              dot (ψ.toH1Function.grad x) ((a x).transpose.mulVec (G' x)) +
              dot (T₂ x) (G x) - dot (T₂ x) (G' x) := by
        filter_upwards [h1, h2, hψ] with x x1 x2 x3
        rw [x1, x2, x3]
        exact representativePairing_add_sub_transpose _ (hs x) _ _ _ _
      have i1 := integrable_dot_of_memLp hψ'.2.1 haG
      have i2 := integrable_dot_of_memLp hψ'.2.1 haG'
      have i3 := integrable_dot_of_memLp (U := U) hT2m hGm
      have i4 := integrable_dot_of_memLp (U := U) hT2m hG'm
      have i12 : Integrable (fun x => dot (ψ.toH1Function.grad x) ((a x).mulVec (G x)) +
          dot (ψ.toH1Function.grad x) ((a x).transpose.mulVec (G' x))) (volume.restrict U) :=
        i1.add i2
      have i123 : Integrable (fun x => dot (ψ.toH1Function.grad x) ((a x).mulVec (G x)) +
          dot (ψ.toH1Function.grad x) ((a x).transpose.mulVec (G' x)) + dot (T₂ x) (G x))
          (volume.restrict U) := i12.add i3
      rw [integral_congr_ae e, integral_sub i123 i4, integral_add i12 i3, integral_add i1 i2,
        hA hψ', hA' hψ', e3, e4]
      ring

/-- **Lemma 10.9**, (10.37): on a bounded open convex domain `D`, `S = (S₁, S₂) ∈ S(D)` if and only
if `S = (∇u + ∇u*, a∇u - aᵗ∇u*)` a.e. in `D` for some `u ∈ A(D)` and `u* ∈ A*(D)`. -/
theorem lemma_10_9 (D : _root_.Homogenization.Book.Ch02.Domain d) (S₁ S₂ : Vec d → Vec d) :
    a.IsResponseField D S₁ S₂ ↔
      ∃ (u : Vec d → ℝ) (G : Vec d → Vec d) (u' : Vec d → ℝ) (G' : Vec d → Vec d),
        IsSolutionOn (fun x => a x) D u G ∧ IsSolutionOn (fun x => (a x).transpose) D u' G' ∧
        S₁ =ᵐ[volume.restrict D] (fun x => G x + G' x) ∧
        S₂ =ᵐ[volume.restrict D] (fun x => (a x).mulVec (G x) - (a x).transpose.mulVec (G' x)) := by
  exact a.lemma_10_9_of_isL2HodgeSet (isL2HodgeSet_of_domain D) S₁ S₂

end GeneralCoefficientField

end QSH
