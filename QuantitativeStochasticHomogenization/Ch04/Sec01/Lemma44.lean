import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatFormula
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatSharpBound
import QuantitativeStochasticHomogenization.Ch04.Sec01.EnergyQuantityBounds
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec03.DimensionA1
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch01.Sec03.DirichletEnergyCorrectorBounds
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBoundsFromMeasurability

/-!
# Definition 4.2 and Lemma 4.4: basic properties of `J₁`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.1. For a mask `Ψ ≥ 0` with `∫ Ψ = 1` such that `∇A₁` is a `d`-dimensional subspace of
`L²(Ψ)` (`J1Mask`; this holds almost surely for the heat kernel masks `Φ_{z,r}`,
`ae_j1Mask_heatKernel`), almost surely the quantity `J₁(Ψ, p, q)` of (4.8) and its maximizers
`v(·, Ψ, p, q)` in `A₁` (`IsJ1Maximizer`) satisfy (`lemma_4_4`):

* a maximizer exists, it is characterized by the first variation (4.13), and its gradient is
  unique (`exists_isJ1Maximizer`, `isJ1Maximizer_iff_firstVariation`, `IsJ1Maximizer.grad_ae_eq`);
* (4.14) `J₁ = ∫_Ψ ½ ∇v·a∇v` (`IsJ1Maximizer.J1_eq_integral`);
* linearity of `∇v` in `(p, q)`, homogeneity of `J₁` and the bounds (4.15)
  (`IsJ1Maximizer.grad_add`, `IsJ1Maximizer.grad_smul`, `J1_smul_smul`, `IsJ1Maximizer.bounds`);
* the polarization (4.16) (`IsJ1Maximizer.J1_add_add`);
* the uniform convexity (4.17)–(4.18) when `J₁` is nondegenerate at `Ψ` in the sense of
  Definition 4.2 (`J1Nondegenerate`, `uniformConvexity_left`, `uniformConvexity_right`);
* the second variation (4.19) (`IsJ1Maximizer.secondVariation`);
* the derivatives (4.20)–(4.21) (`IsJ1Maximizer.hasFDerivAt_left`,
  `IsJ1Maximizer.hasFDerivAt_right`).

The maximizer exists because `∇A₁` is a `d`-dimensional subspace of `L²(Ψ)` (Theorem 3.8, the
remark after Definition 4.2). Almost surely `A₁` is the set of corrected affine functions
`ℓ_c + φ_c` (the first-order Liouville theorem `firstOrderLiouville`, `J1Structure`), and that
`∇A₁` is `d`-dimensional in `L²(Ψ)` is the invertibility of the Gram matrix
`M_{ij} = ∫ Ψ Wᵢ·a Wⱼ`, `Wᵢ = eᵢ + ∇φ_{eᵢ}`; the maximizers are the elements of `A₁` of slope
`M⁻¹ b`, `bᵢ = ∫ Ψ (-p·a Wᵢ + q·Wᵢ)` (`J1Slope`, `exists_isJ1Maximizer`).

The proof of Lemma 4.4 follows the printed proof: (4.13) by testing (4.8) with `w = v + t u`,
dividing by `t` and sending `t → 0` (`isJ1Maximizer_iff_firstVariation`); (4.19) from (4.13) and
the same display with `t = 1` (`IsJ1Maximizer.secondVariation`), which also gives the
characterization by (4.13) and the uniqueness; the linearity of `(p, q) ↦ ∇v` and (4.14) from
(4.13); (4.22) by Young's inequality (`J1_le`) and hence (4.15); (4.23) and (4.16) from (4.13)
and (4.14); (4.20)–(4.21) from (4.16) and (4.22); (4.17)–(4.18) from (4.23), linearity, (4.9)
and (4.22).

In the left inequality of (4.15) the book has `‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q)`; it holds with the
factor `½`, `½ ‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q)`, which follows from (4.14) and `a ≥ 1` (for `a = 1`
the elements of `A₁` are the affine functions, `J₁(Ψ, p, q) = ½ |q - p|²` and `∇v = q - p`).
-/

open MeasureTheory Filter Set Asymptotics
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent


section Algebra

/-- The completed square of the slope quadratic: for `M` symmetric and invertible,
`b·c - ½ c·Mc = ½ b·M⁻¹b - ½ (c - M⁻¹b)·M(c - M⁻¹b)`. -/
theorem slopeQuadratic_eq (M : Mat d) (hsym : M.transpose = M) (hunit : IsUnit M) (b c : Vec d) :
    dot b c - (1 / 2 : ℝ) * dot c (M.mulVec c) = (1 / 2 : ℝ) * dot b (M⁻¹.mulVec b) -
      (1 / 2 : ℝ) * dot (c - M⁻¹.mulVec b) (M.mulVec (c - M⁻¹.mulVec b)) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hMM : M.mulVec (M⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hs := dot_mulVec_comm_of_symm hsym (M⁻¹.mulVec b) c
  rw [hMM] at hs
  simp only [dot_eq_dotProduct] at hs
  simp only [dot_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hMM]
  have e1 : c ⬝ᵥ b = b ⬝ᵥ c := dotProduct_comm _ _
  have e2 : (M⁻¹.mulVec b) ⬝ᵥ b = b ⬝ᵥ (M⁻¹.mulVec b) := dotProduct_comm _ _
  linarith

/-- At the maximum, `Mc = b`. -/
theorem mulVec_eq_of_slopeQuadratic_eq (M : Mat d) (hsym : M.transpose = M)
    (hpsd : ∀ c, 0 ≤ dot c (M.mulVec c)) (hunit : IsUnit M) {b c : Vec d}
    (h : dot b c - (1 / 2 : ℝ) * dot c (M.mulVec c) = (1 / 2 : ℝ) * dot b (M⁻¹.mulVec b)) :
    M.mulVec c = b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  rw [slopeQuadratic_eq M hsym hunit b c] at h
  set e := c - M⁻¹.mulVec b with he
  have h0 : dot e (M.mulVec e) = 0 := by linarith
  have hz : M.mulVec e = 0 := by
    funext i
    have hcs := sq_dot_mulVec_le hsym hpsd e (unitVector i)
    rw [h0, mul_zero] at hcs
    have : dot (unitVector i) (M.mulVec e) = 0 := by
      nlinarith [sq_nonneg (dot (unitVector i) (M.mulVec e))]
    simpa [dot, unitVector, Pi.single_apply] using this
  have hMM : M.mulVec (M⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have : M.mulVec c = M.mulVec e + M.mulVec (M⁻¹.mulVec b) := by
    rw [← Matrix.mulVec_add, he, sub_add_cancel]
  rw [this, hz, hMM, zero_add]

end Algebra

section Basic

variable {P : Measure (CoefficientField d Λ)}

/-- The almost sure description of `A₁` used for `J₁`: every element of `A₁` has, up to a null
set, the gradient of a corrected affine function, and the corrected affine functions belong to
`A₁`. -/
structure J1Structure (S : HomogenizationData P) (a : CoefficientField d Λ) : Prop where
  liouville : ∀ w : HarmonicA1 a, ∃ c : Vec d,
    ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = correctedAffineGrad S a c x
  exists_affine : ∀ c : Vec d, ∃ w : HarmonicA1 a, w.grad = correctedAffineGrad S a c

/-- The description of `A₁` holds almost surely (Theorem 3.8 for `k = 1`). -/
theorem ae_j1Structure (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) : ∀ᵐ a ∂P, J1Structure S a := by
  filter_upwards [firstOrderLiouville d hd Λ hΛ P hP S, ae_exists_harmonicA1_correctedAffine S]
    with a hL hex
  refine ⟨fun w => ?_, fun c => ?_⟩
  · obtain ⟨-, c, -, hc⟩ := hL w
    exact ⟨c, hc⟩
  · obtain ⟨w, -, hw⟩ := hex c
    exact ⟨w, hw⟩

/-- A mask of (4.8): `Ψ ≥ 0`, `Ψ ∈ L¹`, `∫ Ψ = 1`, and `∇A₁` is a `d`-dimensional subspace of
`L²(Ψ)`: the corrector columns `Wᵢ = eᵢ + ∇φ_{eᵢ}` belong to `L²(Ψ)` and their Gram matrix
`∫ Ψ Wᵢ·a Wⱼ` is invertible. -/
structure J1Mask (S : HomogenizationData P) (a : CoefficientField d Λ) (Ψ : Vec d → ℝ) :
    Prop where
  nonneg : ∀ x, 0 ≤ Ψ x
  integrable : Integrable Ψ
  integral_eq_one : ∫ x, Ψ x = 1
  energy : ∀ i : Fin d, Integrable (fun x => Ψ x * euclideanSq (correctorColumn S a i x))
  gram_isUnit : IsUnit (J1Gram S a Ψ)

/-- Almost surely, every heat kernel mask `Φ_{z,r}` is a mask of (4.8). -/
theorem ae_j1Mask_heatKernel (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ (z : Vec d) (r : ℝ), 0 < r → J1Mask S a (heatKernel z r) := by
  filter_upwards [ae_integrable_heatKernel_mul_euclideanSq_correctorColumn hd hΛ hP S,
    ae_J1Heat_eq_half_dot_inv firstOrderLiouville hd hΛ hP S] with a hW hJ
  intro z r hr
  refine ⟨fun x => euclideanHeatKernel_nonneg (sq_nonneg r) (x - z),
    (integrable_euclideanHeatKernel (sq_pos_of_pos hr)).comp_sub_right z, ?_,
    fun i => hW i z r hr, (hJ z r hr 0 0).1⟩
  unfold heatKernel
  rw [integral_sub_right_eq_self, integral_euclideanHeatKernel (sq_pos_of_pos hr)]

/-- `v ∈ A₁` is a maximizer of `J₁(Ψ, p, q)`: the objective of (4.8) at `∇v` is `J₁(Ψ, p, q)`. -/
def IsJ1Maximizer (a : CoefficientField d Λ) (Ψ : Vec d → ℝ) (p q : Vec d) (v : HarmonicA1 a) :
    Prop :=
  j1Functional a Ψ p q v.grad = J1 a Ψ p q

/-- Definition 4.2: `J₁` is nondegenerate at `Ψ` if `J₁(Ψ, p, 0) ≥ ¼ p·āp` and
`J₁(Ψ, 0, q) ≥ ¼ q·ā⁻¹q` for all `p, q`. -/
def J1Nondegenerate (S : HomogenizationData P) (a : CoefficientField d Λ) (Ψ : Vec d → ℝ) :
    Prop :=
  ∀ p q : Vec d, (1 / 4 : ℝ) * dot p (S.homogenized.mulVec p) ≤ J1 a Ψ p 0 ∧
    (1 / 4 : ℝ) * dot q (S.homogenized⁻¹.mulVec q) ≤ J1 a Ψ 0 q

/-- The slope `M⁻¹ b` of the maximizers of `J₁(Ψ, p, q)`. -/
def J1Slope (S : HomogenizationData P) (a : CoefficientField d Λ) (Ψ : Vec d → ℝ) (p q : Vec d) :
    Vec d :=
  (J1Gram S a Ψ)⁻¹.mulVec (J1Load S a Ψ p q)

/-- The linear form `h ↦ g·h`. -/
def dotContinuousLinearMap (g : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

theorem dotContinuousLinearMap_apply (g h : Vec d) : dotContinuousLinearMap g h = dot g h := by
  simp [dotContinuousLinearMap, dot]

end Basic

section CorrectedAffine

variable {P : Measure (CoefficientField d Λ)}

theorem correctedAffineGrad_add (S : HomogenizationData P) (a : CoefficientField d Λ)
    (c c' x : Vec d) :
    correctedAffineGrad S a (c + c') x =
      correctedAffineGrad S a c x + correctedAffineGrad S a c' x := by
  simp only [correctedAffineGrad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem measurable_correctedAffineGrad (S : HomogenizationData P) (a : CoefficientField d Λ)
    (c : Vec d) : Measurable (correctedAffineGrad S a c) := by
  have e : correctedAffineGrad S a c = fun x => ∑ i, c i • correctorColumn S a i x :=
    funext fun x => correctedAffineGrad_eq_sum S a c x
  rw [e]
  exact Finset.measurable_sum _ fun i _ => (measurable_correctorColumn S a i).const_smul (c i)

theorem integral_sub_sub_of_integrable {f g h : Vec d → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) : ∫ x, (f x - g x - h x) = (∫ x, f x) - (∫ x, g x) - ∫ x, h x := by
  have hfg : Integrable (fun x => f x - g x) := hf.sub hg
  rw [integral_sub hfg hh, integral_sub hf hg]

theorem correctedAffineGrad_smul (S : HomogenizationData P) (a : CoefficientField d Λ) (t : ℝ)
    (c x : Vec d) : correctedAffineGrad S a (t • c) x = t • correctedAffineGrad S a c x := by
  simp only [correctedAffineGrad, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum,
    mul_smul]

end CorrectedAffine

section Mask

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P} {a : CoefficientField d Λ}
  {Ψ : Vec d → ℝ}

theorem J1Mask.integrable_gram (hΨ : J1Mask S a Ψ) (i j : Fin d) :
    Integrable (fun x => Ψ x *
      dot (correctorColumn S a i x) ((a x).mulVec (correctorColumn S a j x))) := by
  have hWm := measurable_correctorColumn S a
  refine (((hΨ.energy i).add (hΨ.energy j)).const_mul Λ).mono'
    (hΨ.integrable.aestronglyMeasurable.mul
      (aestronglyMeasurable_dot_mulVec_of_measurable a (hWm i) (hWm j)))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΨ.nonneg x)]
  calc Ψ x * |dot (correctorColumn S a i x) ((a x).mulVec (correctorColumn S a j x))|
      ≤ Ψ x * (Λ * (euclideanSq (correctorColumn S a i x) +
          euclideanSq (correctorColumn S a j x))) :=
        mul_le_mul_of_nonneg_left (abs_dot_mulVec_le_mul_euclideanSq_add a x _ _) (hΨ.nonneg x)
    _ = Λ * (Ψ x * euclideanSq (correctorColumn S a i x) +
          Ψ x * euclideanSq (correctorColumn S a j x)) := by ring

theorem J1Mask.integrable_load (hΨ : J1Mask S a Ψ) (p q : Vec d) (i : Fin d) :
    Integrable (fun x => Ψ x *
      (-dot p ((a x).mulVec (correctorColumn S a i x)) + dot q (correctorColumn S a i x))) := by
  have hWm := measurable_correctorColumn S a
  have hconst : Integrable (fun x => Ψ x * (Λ * euclideanSq p + euclideanSq q)) :=
    hΨ.integrable.mul_const _
  have hdotq : AEStronglyMeasurable (fun x => dot q (correctorColumn S a i x)) volume := by
    have hc : Continuous fun v : Vec d => dot q v := by unfold dot; fun_prop
    exact (hc.measurable.comp (hWm i)).aestronglyMeasurable
  have hdotp := aestronglyMeasurable_dot_mulVec_of_measurable a (u := fun _ => p)
    measurable_const (hWm i)
  refine (hconst.add ((hΨ.energy i).const_mul (Λ + 1))).mono'
    (hΨ.integrable.aestronglyMeasurable.mul (hdotp.neg.add hdotq))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΨ.nonneg x)]
  have h1 := abs_dot_mulVec_le_mul_euclideanSq_add a x p (correctorColumn S a i x)
  have h2 := abs_dot_le_euclideanSq_add q (correctorColumn S a i x)
  have h3 : |(-dot p ((a x).mulVec (correctorColumn S a i x)) +
      dot q (correctorColumn S a i x))| ≤
      Λ * euclideanSq p + euclideanSq q + (Λ + 1) * euclideanSq (correctorColumn S a i x) := by
    calc _ ≤ |dot p ((a x).mulVec (correctorColumn S a i x))| +
          |dot q (correctorColumn S a i x)| := by
          simpa using abs_add_le (-dot p ((a x).mulVec (correctorColumn S a i x)))
            (dot q (correctorColumn S a i x))
      _ ≤ _ := by linarith [h1, h2]
  calc Ψ x * |(-dot p ((a x).mulVec (correctorColumn S a i x)) +
        dot q (correctorColumn S a i x))|
      ≤ Ψ x * (Λ * euclideanSq p + euclideanSq q +
          (Λ + 1) * euclideanSq (correctorColumn S a i x)) :=
        mul_le_mul_of_nonneg_left h3 (hΨ.nonneg x)
    _ = Ψ x * (Λ * euclideanSq p + euclideanSq q) +
          (Λ + 1) * (Ψ x * euclideanSq (correctorColumn S a i x)) := by ring

/-- **The bilinear form of the Gram matrix**: `∫ Ψ W_{c'}·a W_c = c'·Mc`. -/
theorem J1Mask.integral_dot_eq (hΨ : J1Mask S a Ψ) (c c' : Vec d) :
    Integrable (fun x => Ψ x * dot (correctedAffineGrad S a c' x)
      ((a x).mulVec (correctedAffineGrad S a c x))) ∧
    ∫ x, Ψ x * dot (correctedAffineGrad S a c' x) ((a x).mulVec (correctedAffineGrad S a c x)) =
      dot c' ((J1Gram S a Ψ).mulVec c) := by
  have hM := hΨ.integrable_gram
  obtain ⟨i1, e1⟩ := dot_J1Gram_mulVec_eq_integral S a _ hM c
  obtain ⟨i2, e2⟩ := dot_J1Gram_mulVec_eq_integral S a _ hM c'
  obtain ⟨i3, e3⟩ := dot_J1Gram_mulVec_eq_integral S a _ hM (c' + c)
  have hpt : ∀ x, Ψ x * dot (correctedAffineGrad S a c' x)
      ((a x).mulVec (correctedAffineGrad S a c x)) =
      (1 / 2 : ℝ) * (Ψ x * dot (correctedAffineGrad S a (c' + c) x)
        ((a x).mulVec (correctedAffineGrad S a (c' + c) x)) -
        Ψ x * dot (correctedAffineGrad S a c x) ((a x).mulVec (correctedAffineGrad S a c x)) -
        Ψ x * dot (correctedAffineGrad S a c' x)
          ((a x).mulVec (correctedAffineGrad S a c' x))) := fun x => by
    have hs := dot_mulVec_comm_of_symm (a.symmetric x) (correctedAffineGrad S a c x)
      (correctedAffineGrad S a c' x)
    rw [correctedAffineGrad_add]
    simp only [dot_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hs ⊢
    change correctedAffineGrad S a c x ⬝ᵥ (a x).mulVec (correctedAffineGrad S a c' x) =
      correctedAffineGrad S a c' x ⬝ᵥ (a x).mulVec (correctedAffineGrad S a c x) at hs
    rw [hs]
    ring
  have hint : Integrable (fun x => (1 / 2 : ℝ) * (Ψ x * dot (correctedAffineGrad S a (c' + c) x)
        ((a x).mulVec (correctedAffineGrad S a (c' + c) x)) -
        Ψ x * dot (correctedAffineGrad S a c x) ((a x).mulVec (correctedAffineGrad S a c x)) -
        Ψ x * dot (correctedAffineGrad S a c' x)
          ((a x).mulVec (correctedAffineGrad S a c' x)))) := ((i3.sub i1).sub i2).const_mul _
  refine ⟨(funext hpt) ▸ hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_sub_sub_of_integrable i3 i1 i2, ← e1, ← e2, ← e3]
  have hs := dot_mulVec_comm_of_symm (J1Gram_transpose S a Ψ) c c'
  simp only [dot_eq_dotProduct] at hs
  simp only [dot_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  linarith

/-- **The load**: `∫ Ψ (-p·a W_c + q·W_c) = b·c`. -/
theorem J1Mask.integral_load_eq (hΨ : J1Mask S a Ψ) (p q c : Vec d) :
    Integrable (fun x => Ψ x * (-dot p ((a x).mulVec (correctedAffineGrad S a c x)) +
      dot q (correctedAffineGrad S a c x))) ∧
    ∫ x, Ψ x * (-dot p ((a x).mulVec (correctedAffineGrad S a c x)) +
      dot q (correctedAffineGrad S a c x)) = dot (J1Load S a Ψ p q) c := by
  have hb := hΨ.integrable_load p q
  have hpt : ∀ x, Ψ x * (-dot p ((a x).mulVec (correctedAffineGrad S a c x)) +
      dot q (correctedAffineGrad S a c x)) = ∑ i, c i * (Ψ x *
        (-dot p ((a x).mulVec (correctorColumn S a i x)) + dot q (correctorColumn S a i x))) := by
    intro x
    rw [correctedAffineGrad_eq_sum]
    simp only [dot_eq_dotProduct, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
      dotProduct_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint : Integrable (fun x => ∑ i, c i * (Ψ x *
      (-dot p ((a x).mulVec (correctorColumn S a i x)) + dot q (correctorColumn S a i x)))) :=
    integrable_finsetSum _ fun i _ => (hb i).const_mul _
  refine ⟨(funext hpt) ▸ hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => (hb i).const_mul _]
  simp only [integral_const_mul]
  simp only [dot, J1Load]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∫ Ψ g·a g' = c·Mc'` for fields `g, g'` equal almost everywhere to the corrected affine
gradients of slopes `c, c'`. -/
theorem J1Mask.integral_grad_dot_eq (hΨ : J1Mask S a Ψ) {g g' : Vec d → Vec d} {c c' : Vec d}
    (hg : ∀ᵐ x ∂(volume : Measure (Vec d)), g x = correctedAffineGrad S a c x)
    (hg' : ∀ᵐ x ∂(volume : Measure (Vec d)), g' x = correctedAffineGrad S a c' x) :
    Integrable (fun x => Ψ x * dot (g x) ((a x).mulVec (g' x))) ∧
    ∫ x, Ψ x * dot (g x) ((a x).mulVec (g' x)) = dot c ((J1Gram S a Ψ).mulVec c') := by
  obtain ⟨hi, he⟩ := hΨ.integral_dot_eq c' c
  have hae : (fun x => Ψ x * dot (g x) ((a x).mulVec (g' x))) =ᵐ[volume]
      fun x => Ψ x * dot (correctedAffineGrad S a c x)
        ((a x).mulVec (correctedAffineGrad S a c' x)) := by
    filter_upwards [hg, hg'] with x hx hy
    rw [hx, hy]
  exact ⟨hi.congr hae.symm, (integral_congr_ae hae).trans he⟩

/-- `∫ Ψ (-p·a g + q·g) = b·c` for a field `g` equal almost everywhere to the corrected affine
gradient of slope `c`. -/
theorem J1Mask.integral_load_grad_eq (hΨ : J1Mask S a Ψ) (p q : Vec d) {g : Vec d → Vec d}
    {c : Vec d} (hg : ∀ᵐ x ∂(volume : Measure (Vec d)), g x = correctedAffineGrad S a c x) :
    Integrable (fun x => Ψ x * (-dot p ((a x).mulVec (g x)) + dot q (g x))) ∧
    ∫ x, Ψ x * (-dot p ((a x).mulVec (g x)) + dot q (g x)) = dot (J1Load S a Ψ p q) c := by
  obtain ⟨hi, he⟩ := hΨ.integral_load_eq p q c
  have hae : (fun x => Ψ x * (-dot p ((a x).mulVec (g x)) + dot q (g x))) =ᵐ[volume]
      fun x => Ψ x * (-dot p ((a x).mulVec (correctedAffineGrad S a c x)) +
        dot q (correctedAffineGrad S a c x)) := by
    filter_upwards [hg] with x hx
    rw [hx]
  exact ⟨hi.congr hae.symm, (integral_congr_ae hae).trans he⟩

/-- The objective of (4.8) at a field equal almost everywhere to the corrected affine gradient of
slope `c` is integrable and equals `b·c - ½ c·Mc`. -/
theorem J1Mask.j1Functional_eq (hΨ : J1Mask S a Ψ) (p q : Vec d) {g : Vec d → Vec d}
    {c : Vec d} (hg : ∀ᵐ x ∂(volume : Measure (Vec d)), g x = correctedAffineGrad S a c x) :
    Integrable (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
      dot p ((a x).mulVec (g x)) + dot q (g x))) ∧
    j1Functional a Ψ p q g =
      dot (J1Load S a Ψ p q) c - (1 / 2 : ℝ) * dot c ((J1Gram S a Ψ).mulVec c) := by
  obtain ⟨i1, -⟩ := hΨ.integral_grad_dot_eq hg hg
  obtain ⟨i2, -⟩ := hΨ.integral_load_grad_eq p q hg
  have hpt : (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
      dot p ((a x).mulVec (g x)) + dot q (g x))) = fun x =>
      -(1 / 2 : ℝ) * (Ψ x * dot (g x) ((a x).mulVec (g x))) +
        Ψ x * (-dot p ((a x).mulVec (g x)) + dot q (g x)) := funext fun x => by ring
  refine ⟨hpt ▸ (i1.const_mul _).add i2, ?_⟩
  rw [j1Functional_congr_ae a _ p q hg,
    ← J1Objective_eq_quadratic S a _ p q hΨ.integrable_gram (hΨ.integrable_load p q) c]
  rfl

/-- `J₁(Ψ, p, q)` is the supremum over the slopes of `b·c - ½ c·Mc`. -/
theorem J1Structure.J1_eq_sSup (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (p q : Vec d) :
    J1 a Ψ p q = sSup (Set.range fun c : Vec d =>
      dot (J1Load S a Ψ p q) c - (1 / 2 : ℝ) * dot c ((J1Gram S a Ψ).mulVec c)) := by
  rw [J1_eq_sSup_j1Functional]
  congr 1
  ext e
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := hS.liouville w
    exact ⟨c, (hΨ.j1Functional_eq p q hc).2.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨w, hw⟩ := hS.exists_affine c
    exact ⟨w, (hΨ.j1Functional_eq p q (Eventually.of_forall fun x => by rw [hw])).2.symm⟩

theorem J1Mask.mulVec_J1Slope (hΨ : J1Mask S a Ψ) (p q : Vec d) :
    (J1Gram S a Ψ).mulVec (J1Slope S a Ψ p q) = J1Load S a Ψ p q := by
  have hdet : IsUnit (J1Gram S a Ψ).det := (Matrix.isUnit_iff_isUnit_det _).mp hΨ.gram_isUnit
  rw [J1Slope, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **`J₁(Ψ, p, q) = ½ b·M⁻¹ b`.** -/
theorem J1Structure.J1_eq_half_dot_slope (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p q : Vec d) :
    J1 a Ψ p q = (1 / 2 : ℝ) * dot (J1Load S a Ψ p q) (J1Slope S a Ψ p q) := by
  rw [hS.J1_eq_sSup hΨ p q]
  exact (isGreatest_quadratic _ _ _ (J1Gram_transpose S a _)
    (J1Gram_nonneg S a _ hΨ.nonneg hΨ.integrable_gram) (hΨ.mulVec_J1Slope p q)).csSup_eq

/-- The load is linear in `(p, q)`. -/
theorem J1Mask.J1Load_add_smul (hΨ : J1Mask S a Ψ) (s t : ℝ) (p q p' q' : Vec d) :
    J1Load S a Ψ (s • p + t • p') (s • q + t • q') =
      s • J1Load S a Ψ p q + t • J1Load S a Ψ p' q' := by
  funext i
  have hpt : (fun x => Ψ x * (-dot (s • p + t • p') ((a x).mulVec (correctorColumn S a i x)) +
      dot (s • q + t • q') (correctorColumn S a i x))) = fun x =>
      s * (Ψ x * (-dot p ((a x).mulVec (correctorColumn S a i x)) +
        dot q (correctorColumn S a i x))) +
      t * (Ψ x * (-dot p' ((a x).mulVec (correctorColumn S a i x)) +
        dot q' (correctorColumn S a i x))) := by
    funext x
    simp only [dot_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  simp only [J1Load, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpt, integral_add ((hΨ.integrable_load p q i).const_mul s)
    ((hΨ.integrable_load p' q' i).const_mul t), integral_const_mul, integral_const_mul]

theorem J1Mask.J1Load_add (hΨ : J1Mask S a Ψ) (p q p' q' : Vec d) :
    J1Load S a Ψ (p + p') (q + q') = J1Load S a Ψ p q + J1Load S a Ψ p' q' := by
  simpa using hΨ.J1Load_add_smul 1 1 p q p' q'

theorem J1Mask.J1Load_smul (hΨ : J1Mask S a Ψ) (t : ℝ) (p q : Vec d) :
    J1Load S a Ψ (t • p) (t • q) = t • J1Load S a Ψ p q := by
  simpa using hΨ.J1Load_add_smul t 0 p q 0 0

theorem J1Mask.J1Slope_add_smul (hΨ : J1Mask S a Ψ) (s t : ℝ) (p q p' q' : Vec d) :
    J1Slope S a Ψ (s • p + t • p') (s • q + t • q') =
      s • J1Slope S a Ψ p q + t • J1Slope S a Ψ p' q' := by
  rw [J1Slope, hΨ.J1Load_add_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

theorem J1Gram_inv_transpose (S : HomogenizationData P) (a : CoefficientField d Λ)
    (Ψ : Vec d → ℝ) : ((J1Gram S a Ψ)⁻¹).transpose = (J1Gram S a Ψ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, J1Gram_transpose]

end Mask

section Maximizer

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P} {a : CoefficientField d Λ}
  {Ψ : Vec d → ℝ}

/-- **The maximizers** of `J₁(Ψ, p, q)` are the elements of `A₁` of slope `M⁻¹ b`. -/
theorem J1Structure.isJ1Maximizer_iff (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) {p q : Vec d}
    {v : HarmonicA1 a} {c : Vec d}
    (hv : ∀ᵐ x ∂(volume : Measure (Vec d)), v.grad x = correctedAffineGrad S a c x) :
    IsJ1Maximizer a Ψ p q v ↔ c = J1Slope S a Ψ p q := by
  have hdet : IsUnit (J1Gram S a Ψ).det := (Matrix.isUnit_iff_isUnit_det _).mp hΨ.gram_isUnit
  unfold IsJ1Maximizer
  rw [(hΨ.j1Functional_eq p q hv).2, hS.J1_eq_half_dot_slope hΨ p q, J1Slope]
  constructor
  · intro h
    have hM := mulVec_eq_of_slopeQuadratic_eq _ (J1Gram_transpose S a Ψ)
      (J1Gram_nonneg S a _ hΨ.nonneg hΨ.integrable_gram) hΨ.gram_isUnit h
    rw [← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [slopeQuadratic_eq _ (J1Gram_transpose S a Ψ) hΨ.gram_isUnit, sub_self,
      Matrix.mulVec_zero]
    simp [dot]

/-- **Existence of the maximizer** `v(·, Ψ, p, q)`. -/
theorem J1Structure.exists_isJ1Maximizer (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p q : Vec d) :
    ∃ v : HarmonicA1 a, IsJ1Maximizer a Ψ p q v ∧
      v.grad = correctedAffineGrad S a (J1Slope S a Ψ p q) := by
  obtain ⟨v, hv⟩ := hS.exists_affine (J1Slope S a Ψ p q)
  exact ⟨v, (hS.isJ1Maximizer_iff hΨ (Eventually.of_forall fun x => by rw [hv])).mpr rfl, hv⟩

/-- The gradient of a maximizer is the corrected affine gradient of slope `M⁻¹ b`. -/
theorem IsJ1Maximizer.grad_ae_eq {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      v.grad x = correctedAffineGrad S a (J1Slope S a Ψ p q) x := by
  obtain ⟨c, hc⟩ := hS.liouville v
  have h := (hS.isJ1Maximizer_iff hΨ hc).mp hv
  subst h
  exact hc

/-! ### The variation `v + t u` (proof of Lemma 4.4) -/

/-- `A₁` is a vector space: for `v, u ∈ A₁` and `s, t ∈ ℝ` some `w ∈ A₁` has `∇w = s∇v + t∇u`
(the elements of `A₁` are the corrected affine functions). -/
private theorem J1Structure.exists_grad_comb (hS : J1Structure S a) (v u : HarmonicA1 a)
    (s t : ℝ) : ∃ w : HarmonicA1 a,
      ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = s • v.grad x + t • u.grad x := by
  obtain ⟨cv, hv⟩ := hS.liouville v
  obtain ⟨cu, hu⟩ := hS.liouville u
  obtain ⟨w, hw⟩ := hS.exists_affine (s • cv + t • cu)
  refine ⟨w, ?_⟩
  filter_upwards [hv, hu] with x h1 h2
  rw [hw, correctedAffineGrad_add, correctedAffineGrad_smul, correctedAffineGrad_smul, h1, h2]

/-- `∇A₁ ⊆ L²(Ψ)`: `Ψ ∇u·a∇w` is integrable for `u, w ∈ A₁`. -/
private theorem J1Structure.integrable_dot (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (u w : HarmonicA1 a) :
    Integrable (fun x => Ψ x * dot (u.grad x) ((a x).mulVec (w.grad x))) := by
  obtain ⟨cu, hu⟩ := hS.liouville u
  obtain ⟨cw, hw⟩ := hS.liouville w
  exact (hΨ.integral_grad_dot_eq hu hw).1

private theorem J1Structure.integrable_load (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p q : Vec d) (u : HarmonicA1 a) :
    Integrable (fun x => Ψ x * (-dot p ((a x).mulVec (u.grad x)) + dot q (u.grad x))) := by
  obtain ⟨cu, hu⟩ := hS.liouville u
  exact (hΨ.integral_load_grad_eq p q hu).1

private theorem J1Structure.integrable_j1Integrand (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p q : Vec d) (w : HarmonicA1 a) :
    Integrable (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
      dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) := by
  have e : (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
      dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) = fun x =>
      -(1 / 2 : ℝ) * (Ψ x * dot (w.grad x) ((a x).mulVec (w.grad x))) +
        Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)) := funext fun x => by ring
  rw [e]
  exact ((hS.integrable_dot hΨ w w).const_mul _).add (hS.integrable_load hΨ p q w)

/-- The objective of (4.8) at `g + t h`, pointwise. -/
private theorem j1Integrand_add_smul {A : Mat d} (hA : A.transpose = A) (ψ : ℝ) (p q g h : Vec d)
    (t : ℝ) :
    ψ * (-(1 / 2 : ℝ) * dot (g + t • h) (A.mulVec (g + t • h)) - dot p (A.mulVec (g + t • h)) +
      dot q (g + t • h)) =
      ψ * (-(1 / 2 : ℝ) * dot g (A.mulVec g) - dot p (A.mulVec g) + dot q g) +
        t * (ψ * (-dot p (A.mulVec h) + dot q h)) - t * (ψ * dot h (A.mulVec g)) -
          t ^ 2 / 2 * (ψ * dot h (A.mulVec h)) := by
  have hs := dot_mulVec_comm_of_symm hA g h
  simp only [dot_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hs ⊢
  linear_combination (-(1 / 2 : ℝ) * ψ * t) * hs

/-- The objective of (4.8) at `w = v + t u`:
`∫ Ψ (-½∇w·a∇w - p·a∇w + q·∇w) = ∫ Ψ (-½∇v·a∇v - p·a∇v + q·∇v)
  + t ∫ Ψ (-a∇v - a p + q)·∇u - (t²/2) ∫ Ψ ∇u·a∇u`. -/
private theorem J1Structure.j1Functional_variation (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p q : Vec d) {v u w : HarmonicA1 a} {t : ℝ}
    (hw : ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = v.grad x + t • u.grad x) :
    j1Functional a Ψ p q w.grad = j1Functional a Ψ p q v.grad +
      t * ((∫ x, Ψ x * (-dot p ((a x).mulVec (u.grad x)) + dot q (u.grad x))) -
        ∫ x, Ψ x * dot (u.grad x) ((a x).mulVec (v.grad x))) -
      t ^ 2 / 2 * ∫ x, Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x)) := by
  have iV := hS.integrable_j1Integrand hΨ p q v
  have iA := (hS.integrable_load hΨ p q u).const_mul t
  have iB := (hS.integrable_dot hΨ u v).const_mul t
  have iQ := (hS.integrable_dot hΨ u u).const_mul (t ^ 2 / 2)
  unfold j1Functional
  have hpt : (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
      dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) =ᵐ[volume] fun x =>
      Ψ x * (-(1 / 2 : ℝ) * dot (v.grad x) ((a x).mulVec (v.grad x)) -
        dot p ((a x).mulVec (v.grad x)) + dot q (v.grad x)) +
      t * (Ψ x * (-dot p ((a x).mulVec (u.grad x)) + dot q (u.grad x))) -
      t * (Ψ x * dot (u.grad x) ((a x).mulVec (v.grad x))) -
      t ^ 2 / 2 * (Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x))) := by
    filter_upwards [hw] with x hx
    rw [hx]
    exact j1Integrand_add_smul (a.symmetric x) (Ψ x) p q _ _ t
  rw [integral_congr_ae hpt, integral_sub, integral_sub, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul]
  · ring
  all_goals first | exact iV | exact iA | exact iB | exact iQ | exact iV.add iA |
    exact (iV.add iA).sub iB

/-- Every competitor of (4.8) is at most `J₁(Ψ, p, q)`. -/
private theorem J1Mask.j1Functional_le_J1 (hΨ : J1Mask S a Ψ) (p q : Vec d) (w : HarmonicA1 a) :
    j1Functional a Ψ p q w.grad ≤ J1 a Ψ p q := by
  rw [J1_eq_sSup_j1Functional]
  refine le_csSup ⟨Λ * euclideanSq p + euclideanSq q, ?_⟩ ⟨w, rfl⟩
  rintro e ⟨w', rfl⟩
  exact j1Functional_le a hΨ.nonneg hΨ.integrable hΨ.integral_eq_one.le p q w'.grad

private theorem J1Mask.integral_dot_self_nonneg (hΨ : J1Mask S a Ψ) (u : HarmonicA1 a) :
    0 ≤ ∫ x, Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x)) :=
  integral_nonneg fun x =>
    mul_nonneg (hΨ.nonneg x) ((BaseExponent.euclideanSq_nonneg _).trans (a.elliptic x _).1)

/-- `∇A₁` is a `d`-dimensional subspace of `L²(Ψ)`: `c·Mc = 0` forces `c = 0`. -/
private theorem J1Mask.eq_zero_of_dot_mulVec_eq_zero (hΨ : J1Mask S a Ψ) {c : Vec d}
    (h : dot c ((J1Gram S a Ψ).mulVec c) = 0) : c = 0 := by
  have hdet : IsUnit (J1Gram S a Ψ).det := (Matrix.isUnit_iff_isUnit_det _).mp hΨ.gram_isUnit
  have hz : (J1Gram S a Ψ).mulVec c = 0 := by
    funext i
    have hcs := sq_dot_mulVec_le (J1Gram_transpose S a Ψ)
      (J1Gram_nonneg S a _ hΨ.nonneg hΨ.integrable_gram) c (unitVector i)
    rw [h, mul_zero] at hcs
    have : dot (unitVector i) ((J1Gram S a Ψ).mulVec c) = 0 := by
      nlinarith [sq_nonneg (dot (unitVector i) ((J1Gram S a Ψ).mulVec c))]
    simpa [dot, unitVector, Pi.single_apply] using this
  rw [← Matrix.one_mulVec c, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, hz,
    Matrix.mulVec_zero]

/-- **First variation (4.13)**, as printed: `v ∈ A₁` maximizes `J₁(Ψ, p, q)` if and only if
`∫ Ψ ∇w·a∇v = ∫ Ψ (-p·a∇w + q·∇w)` for every `w ∈ A₁`; both integrands are integrable. For a
maximizer `v` and `u ∈ A₁`, testing (4.8) with `w = v + t u` gives
`0 ≤ J₁ - ∫ Ψ (-½∇w·a∇w - p·a∇w + q·∇w) = -t ∫ Ψ (-a∇v - a p + q)·∇u + (t²/2) ∫ Ψ ∇u·a∇u`;
dividing by `t` and sending `t → 0` gives (4.13). Conversely, under (4.13) the same display with
`t = 1` and `u = w - v` gives `∫ Ψ (-½∇w·a∇w - p·a∇w + q·∇w) ≤ ∫ Ψ (-½∇v·a∇v - p·a∇v + q·∇v)`. -/
theorem J1Structure.isJ1Maximizer_iff_firstVariation (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p q : Vec d) (v : HarmonicA1 a) :
    (∀ w : HarmonicA1 a, Integrable (fun x => Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x))) ∧
      Integrable (fun x => Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)))) ∧
    (IsJ1Maximizer a Ψ p q v ↔ ∀ w : HarmonicA1 a,
      ∫ x, Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x)) =
        ∫ x, Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) := by
  refine ⟨fun w => ⟨hS.integrable_dot hΨ w v, hS.integrable_load hΨ p q w⟩, ⟨fun hv u => ?_, ?_⟩⟩
  · set A := ∫ x, Ψ x * (-dot p ((a x).mulVec (u.grad x)) + dot q (u.grad x)) with hA
    set B := ∫ x, Ψ x * dot (u.grad x) ((a x).mulVec (v.grad x)) with hB
    set Q := ∫ x, Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x)) with hQ
    -- test `J₁(Ψ, p, q)` with `w = v + t u`
    have key : ∀ t : ℝ, t * (A - B) ≤ t * (t / 2 * Q) := by
      intro t
      obtain ⟨w, hw⟩ := hS.exists_grad_comb v u 1 t
      have hw' : ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = v.grad x + t • u.grad x := by
        filter_upwards [hw] with x hx
        rw [hx, one_smul]
      have h1 := hS.j1Functional_variation hΨ p q hw'
      have h2 := hΨ.j1Functional_le_J1 p q w
      unfold IsJ1Maximizer at hv
      rw [h1, hv] at h2
      linarith
    -- divide by `t` and send `t → 0`
    have hlim : Tendsto (fun t : ℝ => t / 2 * Q) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => t / 2 * Q := by fun_prop
      simpa using hc.tendsto 0
    have hle : A - B ≤ 0 := ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi 0) =>
        le_of_mul_le_mul_left (key t) ht)
    have hge : 0 ≤ A - B := le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Iio 0) => by
        have h := key t
        have ht' : t < 0 := ht
        nlinarith)
    linarith
  · intro h
    unfold IsJ1Maximizer
    refine le_antisymm (hΨ.j1Functional_le_J1 p q v) ?_
    rw [J1_eq_sSup_j1Functional]
    refine csSup_le ⟨_, v, rfl⟩ ?_
    rintro e ⟨w, rfl⟩
    -- the display with `t = 1` and `u = w - v`
    obtain ⟨u, hu⟩ := hS.exists_grad_comb w v 1 (-1)
    have hw : ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = v.grad x + (1 : ℝ) • u.grad x := by
      filter_upwards [hu] with x hx
      rw [hx, one_smul, one_smul, neg_one_smul]
      abel
    rw [hS.j1Functional_variation hΨ p q hw, h u]
    have := hΨ.integral_dot_self_nonneg u
    linarith

/-- **Second variation (4.19)**: for every `w ∈ A₁`,
`½ ∫ Ψ (∇w - ∇v)·a(∇w - ∇v) = J₁(Ψ, p, q) - ∫ Ψ (-½ ∇w·a∇w - p·a∇w + q·∇w)`; as printed, from
(4.13) and the display of the first variation with `t = 1`. -/
theorem IsJ1Maximizer.secondVariation {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (w : HarmonicA1 a) :
    Integrable (fun x => Ψ x * dot (w.grad x - v.grad x) ((a x).mulVec (w.grad x - v.grad x))) ∧
    Integrable (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
      dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) ∧
    (1 / 2 : ℝ) * ∫ x, Ψ x * dot (w.grad x - v.grad x) ((a x).mulVec (w.grad x - v.grad x)) =
      J1 a Ψ p q - j1Functional a Ψ p q w.grad := by
  have h13 := (hS.isJ1Maximizer_iff_firstVariation hΨ p q v).2.mp hv
  obtain ⟨u, hu⟩ := hS.exists_grad_comb w v 1 (-1)
  have hu' : ∀ᵐ x ∂(volume : Measure (Vec d)), u.grad x = w.grad x - v.grad x := by
    filter_upwards [hu] with x hx
    rw [hx, one_smul, neg_one_smul, sub_eq_add_neg]
  have hw : ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = v.grad x + (1 : ℝ) • u.grad x := by
    filter_upwards [hu'] with x hx
    rw [hx, one_smul]
    abel
  have hQ : (fun x => Ψ x * dot (w.grad x - v.grad x) ((a x).mulVec (w.grad x - v.grad x)))
      =ᵐ[volume]
      fun x => Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x)) := by
    filter_upwards [hu'] with x hx
    rw [hx]
  refine ⟨(hS.integrable_dot hΨ u u).congr hQ.symm, hS.integrable_j1Integrand hΨ p q w, ?_⟩
  rw [integral_congr_ae hQ, hS.j1Functional_variation hΨ p q hw, h13 u]
  unfold IsJ1Maximizer at hv
  rw [hv]
  ring

/-- **Uniqueness of the maximizer**: two maximizers have the same gradient. By (4.19) with
`w = v'`, `∇v' - ∇v` vanishes in `L²(Ψ)`, and `∇A₁` is a `d`-dimensional subspace of `L²(Ψ)`. -/
theorem IsJ1Maximizer.grad_ae_eq_of_isJ1Maximizer {p q : Vec d} {v v' : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hv' : IsJ1Maximizer a Ψ p q v') (hS : J1Structure S a)
    (hΨ : J1Mask S a Ψ) : v.grad =ᵐ[volume] v'.grad := by
  have h2 := (hv.secondVariation hS hΨ v').2.2
  unfold IsJ1Maximizer at hv'
  rw [hv', sub_self] at h2
  obtain ⟨u, hu⟩ := hS.exists_grad_comb v' v 1 (-1)
  have hu' : ∀ᵐ x ∂(volume : Measure (Vec d)), u.grad x = v'.grad x - v.grad x := by
    filter_upwards [hu] with x hx
    rw [hx, one_smul, neg_one_smul, sub_eq_add_neg]
  obtain ⟨c, hc⟩ := hS.liouville u
  have hQ : ∫ x, Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x)) = 0 := by
    have e : (fun x => Ψ x * dot (u.grad x) ((a x).mulVec (u.grad x))) =ᵐ[volume]
        fun x => Ψ x * dot (v'.grad x - v.grad x) ((a x).mulVec (v'.grad x - v.grad x)) := by
      filter_upwards [hu'] with x hx
      rw [hx]
    rw [integral_congr_ae e]
    linarith
  rw [(hΨ.integral_grad_dot_eq hc hc).2] at hQ
  have hc0 := hΨ.eq_zero_of_dot_mulVec_eq_zero hQ
  subst hc0
  filter_upwards [hu', hc] with x h1 h2
  have h0 : correctedAffineGrad S a 0 x = 0 := by
    simpa using correctedAffineGrad_smul S a 0 0 x
  rw [h2, h0] at h1
  exact (sub_eq_zero.mp h1.symm).symm

/-- **(4.14)**: `J₁(Ψ, p, q) = ½ ∫ Ψ ∇v·a∇v` at a maximizer, from (4.13) with `w = v`. -/
theorem IsJ1Maximizer.J1_eq_integral {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    Integrable (fun x => Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) ∧
    J1 a Ψ p q = (1 / 2 : ℝ) * ∫ x, Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x)) := by
  have h13 := (hS.isJ1Maximizer_iff_firstVariation hΨ p q v).2.mp hv v
  have i1 := hS.integrable_dot hΨ v v
  have i2 := hS.integrable_load hΨ p q v
  refine ⟨i1, ?_⟩
  unfold IsJ1Maximizer j1Functional at hv
  rw [← hv]
  have e : (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (v.grad x) ((a x).mulVec (v.grad x)) -
      dot p ((a x).mulVec (v.grad x)) + dot q (v.grad x))) = fun x =>
      -(1 / 2 : ℝ) * (Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) +
        Ψ x * (-dot p ((a x).mulVec (v.grad x)) + dot q (v.grad x)) := funext fun x => by ring
  rw [e, integral_add (i1.const_mul _) i2, integral_const_mul, ← h13]
  ring

/-- **(4.15)**: `½ ‖∇v‖²_{L²(Ψ)} ≤ J₁(Ψ, p, q) ≤ Λ |p|² + |q|²` at a maximizer: the left side from
(4.14) and `a ≥ 1`, the right side from Young's inequality (4.22).

ROUTE DEVIATION (erratum E-4.15-half): AKM 8499-8503 prints ‖∇v‖² ≤ J1; (4.14) with a ≥ Id
gives ½‖∇v‖² ≤ J1 (a = Id: J1 = ½|q−p|²). -/
theorem IsJ1Maximizer.bounds {p q : Vec d} {v : HarmonicA1 a} (hv : IsJ1Maximizer a Ψ p q v)
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    Integrable (fun x => Ψ x * euclideanSq (v.grad x)) ∧
    (1 / 2 : ℝ) * ∫ x, Ψ x * euclideanSq (v.grad x) ≤ J1 a Ψ p q ∧
    J1 a Ψ p q ≤ Λ * euclideanSq p + euclideanSq q := by
  obtain ⟨hi, hJ⟩ := hv.J1_eq_integral hS hΨ
  obtain ⟨c, hg⟩ := hS.liouville v
  have hc : Continuous fun u : Vec d => euclideanSq u := by unfold euclideanSq dot; fun_prop
  have hm : AEStronglyMeasurable (fun x => Ψ x * euclideanSq (v.grad x)) volume := by
    refine (hΨ.integrable.aestronglyMeasurable.mul
      (hc.measurable.comp (measurable_correctedAffineGrad S a c)).aestronglyMeasurable).congr ?_
    filter_upwards [hg] with x hx
    simp only [Pi.mul_apply, Function.comp_apply, hx]
  have hle : ∀ x, Ψ x * euclideanSq (v.grad x) ≤
      Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x)) :=
    fun x => mul_le_mul_of_nonneg_left (a.elliptic x (v.grad x)).1 (hΨ.nonneg x)
  have hnn : ∀ x, 0 ≤ Ψ x * euclideanSq (v.grad x) :=
    fun x => mul_nonneg (hΨ.nonneg x) (BaseExponent.euclideanSq_nonneg _)
  have hi2 : Integrable (fun x => Ψ x * euclideanSq (v.grad x)) :=
    hi.mono' hm (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      exact hle x)
  refine ⟨hi2, ?_, J1_le a hΨ.nonneg hΨ.integrable hΨ.integral_eq_one.le p q⟩
  rw [hJ]
  have := integral_mono hi2 hi hle
  linarith

/-- **Linearity of `∇v` in `(p, q)`**, from (4.13):
`∇v(·, Ψ, p + p', q + q') = ∇v(·, Ψ, p, q) + ∇v(·, Ψ, p', q')`. The sum of the right side
satisfies (4.13) for `(p + p', q + q')`. -/
theorem IsJ1Maximizer.grad_add {p q p' q' : Vec d} {v₁ v₂ v₃ : HarmonicA1 a}
    (hv₁ : IsJ1Maximizer a Ψ p q v₁) (hv₂ : IsJ1Maximizer a Ψ p' q' v₂)
    (hv₃ : IsJ1Maximizer a Ψ (p + p') (q + q') v₃) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), v₃.grad x = v₁.grad x + v₂.grad x := by
  have h1 := (hS.isJ1Maximizer_iff_firstVariation hΨ p q v₁).2.mp hv₁
  have h2 := (hS.isJ1Maximizer_iff_firstVariation hΨ p' q' v₂).2.mp hv₂
  obtain ⟨u, hu⟩ := hS.exists_grad_comb v₁ v₂ 1 1
  have hu' : ∀ᵐ x ∂(volume : Measure (Vec d)), u.grad x = v₁.grad x + v₂.grad x := by
    filter_upwards [hu] with x hx
    rw [hx, one_smul, one_smul]
  have hmax : IsJ1Maximizer a Ψ (p + p') (q + q') u := by
    refine (hS.isJ1Maximizer_iff_firstVariation hΨ (p + p') (q + q') u).2.mpr fun w => ?_
    have eL : (fun x => Ψ x * dot (w.grad x) ((a x).mulVec (u.grad x))) =ᵐ[volume] fun x =>
        Ψ x * dot (w.grad x) ((a x).mulVec (v₁.grad x)) +
          Ψ x * dot (w.grad x) ((a x).mulVec (v₂.grad x)) := by
      filter_upwards [hu'] with x hx
      rw [hx, Matrix.mulVec_add, dot_eq_dotProduct, dot_eq_dotProduct, dot_eq_dotProduct,
        dotProduct_add, mul_add]
    have eR : (fun x => Ψ x * (-dot (p + p') ((a x).mulVec (w.grad x)) +
        dot (q + q') (w.grad x))) = fun x =>
        Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)) +
          Ψ x * (-dot p' ((a x).mulVec (w.grad x)) + dot q' (w.grad x)) := by
      funext x
      simp only [dot_eq_dotProduct, add_dotProduct]
      ring
    rw [integral_congr_ae eL, eR, integral_add (hS.integrable_dot hΨ w v₁)
      (hS.integrable_dot hΨ w v₂), integral_add (hS.integrable_load hΨ p q w)
      (hS.integrable_load hΨ p' q' w), h1 w, h2 w]
  filter_upwards [hv₃.grad_ae_eq_of_isJ1Maximizer hmax hS hΨ, hu'] with x h3 hx
  rw [h3, hx]

/-- **Linearity of `∇v` in `(p, q)`**, from (4.13): `∇v(·, Ψ, t p, t q) = t ∇v(·, Ψ, p, q)`. -/
theorem IsJ1Maximizer.grad_smul {p q : Vec d} {t : ℝ} {v v' : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hv' : IsJ1Maximizer a Ψ (t • p) (t • q) v')
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), v'.grad x = t • v.grad x := by
  have h1 := (hS.isJ1Maximizer_iff_firstVariation hΨ p q v).2.mp hv
  obtain ⟨u, hu⟩ := hS.exists_grad_comb v v t 0
  have hu' : ∀ᵐ x ∂(volume : Measure (Vec d)), u.grad x = t • v.grad x := by
    filter_upwards [hu] with x hx
    rw [hx, zero_smul, add_zero]
  have hmax : IsJ1Maximizer a Ψ (t • p) (t • q) u := by
    refine (hS.isJ1Maximizer_iff_firstVariation hΨ (t • p) (t • q) u).2.mpr fun w => ?_
    have eL : (fun x => Ψ x * dot (w.grad x) ((a x).mulVec (u.grad x))) =ᵐ[volume] fun x =>
        t * (Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x))) := by
      filter_upwards [hu'] with x hx
      rw [hx, Matrix.mulVec_smul, dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    have eR : (fun x => Ψ x * (-dot (t • p) ((a x).mulVec (w.grad x)) +
        dot (t • q) (w.grad x))) = fun x =>
        t * (Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) := by
      funext x
      simp only [dot_eq_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    rw [integral_congr_ae eL, eR, integral_const_mul, integral_const_mul, h1 w]
  filter_upwards [hv'.grad_ae_eq_of_isJ1Maximizer hmax hS hΨ, hu'] with x h3 hx
  rw [h3, hx]

/-- **`J₁` is quadratic**: `J₁(Ψ, t p, t q) = t² J₁(Ψ, p, q)`, from (4.14) and the linearity of
`∇v`. -/
theorem J1Structure.J1_smul_smul (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (t : ℝ)
    (p q : Vec d) : J1 a Ψ (t • p) (t • q) = t ^ 2 * J1 a Ψ p q := by
  obtain ⟨v, hv, -⟩ := hS.exists_isJ1Maximizer hΨ p q
  obtain ⟨v', hv', -⟩ := hS.exists_isJ1Maximizer hΨ (t • p) (t • q)
  have hg := hv.grad_smul hv' hS hΨ
  have e : (fun x => Ψ x * dot (v'.grad x) ((a x).mulVec (v'.grad x))) =ᵐ[volume] fun x =>
      t ^ 2 * (Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) := by
    filter_upwards [hg] with x hx
    rw [hx, Matrix.mulVec_smul, dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [(hv'.J1_eq_integral hS hΨ).2, (hv.J1_eq_integral hS hΨ).2, integral_congr_ae e,
    integral_const_mul]
  ring

/-- `Ψ (-a p' + q')·∇w = Ψ (-p'·a∇w + q'·∇w)`. -/
private theorem cross_eq_load (p' q' g : Vec d) (A : Mat d) (hA : A.transpose = A) (ψ : ℝ) :
    ψ * dot (-A.mulVec p' + q') g = ψ * (-dot p' (A.mulVec g) + dot q' g) := by
  have hs := dot_mulVec_comm_of_symm hA p' g
  simp only [dot_eq_dotProduct] at hs ⊢
  rw [add_dotProduct, neg_dotProduct, dotProduct_comm (A.mulVec p'), ← hs]

/-- **Polarization (4.16)**, as printed through (4.23):
`J₁(Ψ, p + p', q + q') = J₁(Ψ, p, q) + J₁(Ψ, p', q') + ∫ Ψ (-a p' + q')·∇v(·, Ψ, p, q)`. By (4.14)
at `(p + p', q + q')` and the linearity of `∇v`, the left side is
`½ ∫ Ψ ∇v·a∇v + ½ ∫ Ψ ∇v'·a∇v' + ∫ Ψ ∇v·a∇v'`, and (4.13) for `v' = v(·, Ψ, p', q')` tested with
`w = v` turns the last term into `∫ Ψ (-a p' + q')·∇v`. -/
theorem IsJ1Maximizer.J1_add_add {p q : Vec d} {v : HarmonicA1 a} (hv : IsJ1Maximizer a Ψ p q v)
    (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (p' q' : Vec d) :
    Integrable (fun x => Ψ x * dot (-(a x).mulVec p' + q') (v.grad x)) ∧
    J1 a Ψ (p + p') (q + q') = J1 a Ψ p q + J1 a Ψ p' q' +
      ∫ x, Ψ x * dot (-(a x).mulVec p' + q') (v.grad x) := by
  have hpt : (fun x => Ψ x * dot (-(a x).mulVec p' + q') (v.grad x)) =
      fun x => Ψ x * (-dot p' ((a x).mulVec (v.grad x)) + dot q' (v.grad x)) :=
    funext fun x => cross_eq_load p' q' (v.grad x) (a x) (a.symmetric x) (Ψ x)
  rw [hpt]
  refine ⟨hS.integrable_load hΨ p' q' v, ?_⟩
  obtain ⟨v', hv', -⟩ := hS.exists_isJ1Maximizer hΨ p' q'
  obtain ⟨v₃, hv₃, -⟩ := hS.exists_isJ1Maximizer hΨ (p + p') (q + q')
  have hadd := hv.grad_add hv' hv₃ hS hΨ
  have e13 := (hS.isJ1Maximizer_iff_firstVariation hΨ p' q' v').2.mp hv' v
  have e : (fun x => Ψ x * dot (v₃.grad x) ((a x).mulVec (v₃.grad x))) =ᵐ[volume] fun x =>
      Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x)) +
        Ψ x * dot (v'.grad x) ((a x).mulVec (v'.grad x)) +
          2 * (Ψ x * dot (v.grad x) ((a x).mulVec (v'.grad x))) := by
    filter_upwards [hadd] with x hx
    rw [hx]
    have hs := dot_mulVec_comm_of_symm (a.symmetric x) (v.grad x) (v'.grad x)
    simp only [dot_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hs ⊢
    linear_combination (-Ψ x) * hs
  have i1 := hS.integrable_dot hΨ v v
  have i2 := hS.integrable_dot hΨ v' v'
  have i3 := (hS.integrable_dot hΨ v v').const_mul 2
  rw [(hv₃.J1_eq_integral hS hΨ).2, integral_congr_ae e, integral_add, integral_add,
    integral_const_mul, (hv.J1_eq_integral hS hΨ).2, (hv'.J1_eq_integral hS hΨ).2, e13]
  · ring
  all_goals first | exact i1 | exact i2 | exact i3 | exact i1.add i2

/-- `|h|² ≤ d ‖h‖²` for the sup norm. -/
private theorem euclideanSq_le_card_mul_sq_norm (u : Vec d) : euclideanSq u ≤ d * ‖u‖ ^ 2 := by
  unfold euclideanSq dot
  calc ∑ i, u i * u i ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm u i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (u i), abs_mul_abs_self (u i)]
    _ = d * ‖u‖ ^ 2 := by simp

/-- **(4.20)**: `D_p J₁(Ψ, p, q) = -∫ Ψ a∇v(·, Ψ, p, q)`. -/
theorem IsJ1Maximizer.hasFDerivAt_left {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) (hΛ : 0 ≤ Λ) :
    (∀ i, Integrable (fun x => Ψ x * ((a x).mulVec (v.grad x)) i)) ∧
    HasFDerivAt (fun p' => J1 a Ψ p' q)
      (dotContinuousLinearMap fun i => -∫ x, Ψ x * ((a x).mulVec (v.grad x)) i) p := by
  obtain ⟨c, hg⟩ := hS.liouville v
  have hint : ∀ i, Integrable (fun x => Ψ x * ((a x).mulVec (v.grad x)) i) := fun i => by
    have e : ∀ y z : Vec d, -dot (-unitVector i) y + dot 0 z = y i := fun y z => by
      have h1 : dot (unitVector i) y = y i := by
        unfold dot unitVector
        simp [Pi.single_apply]
      rw [dot_eq_dotProduct, dot_eq_dotProduct, neg_dotProduct, zero_dotProduct, neg_neg,
        add_zero, ← dot_eq_dotProduct, h1]
    refine (hΨ.integral_load_grad_eq (-unitVector i) 0 hg).1.congr
      (Eventually.of_forall fun x => ?_)
    simp only [e]
  refine ⟨hint, ?_⟩
  set g : Vec d := fun i => -∫ x, Ψ x * ((a x).mulVec (v.grad x)) i with hgdef
  have hpol : ∀ h : Vec d, J1 a Ψ (p + h) q = J1 a Ψ p q + J1 a Ψ h 0 + dot g h := by
    intro h
    obtain ⟨-, e⟩ := hv.J1_add_add hS hΨ h 0
    rw [add_zero] at e
    rw [e]
    congr 1
    have hpt : ∀ x, Ψ x * dot (-(a x).mulVec h + 0) (v.grad x) =
        ∑ i, h i * -(Ψ x * ((a x).mulVec (v.grad x)) i) := by
      intro x
      have hs := dot_mulVec_comm_of_symm (a.symmetric x) h (v.grad x)
      rw [add_zero]
      simp only [dot_eq_dotProduct] at hs ⊢
      rw [neg_dotProduct, dotProduct_comm ((a x).mulVec h), ← hs, dotProduct,
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum]
    · simp only [integral_const_mul, integral_neg, hgdef, dot]
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact fun i _ => ((hint i).neg).const_mul (h i)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h => J1 a Ψ (p + h) q - J1 a Ψ p q - dotContinuousLinearMap g h) =
      fun h => J1 a Ψ h 0 := by
    funext h
    rw [hpol h, dotContinuousLinearMap_apply]
    ring
  rw [hrem]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (Λ * d) (Eventually.of_forall fun h => ?_))
    (isLittleO_norm_pow_id one_lt_two)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (J1_nonneg a hΨ.nonneg hΨ.integrable hΨ.integral_eq_one.le h 0), norm_pow, norm_norm]
  have h1 := J1_le a hΨ.nonneg hΨ.integrable hΨ.integral_eq_one.le h 0
  have h0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  rw [h0, add_zero] at h1
  calc J1 a Ψ h 0 ≤ Λ * euclideanSq h := h1
    _ ≤ Λ * (d * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left (euclideanSq_le_card_mul_sq_norm h) hΛ
    _ = Λ * d * ‖h‖ ^ 2 := by ring

/-- **(4.21)**: `D_q J₁(Ψ, p, q) = ∫ Ψ ∇v(·, Ψ, p, q)`. -/
theorem IsJ1Maximizer.hasFDerivAt_right {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a Ψ p q v) (hS : J1Structure S a) (hΨ : J1Mask S a Ψ) :
    (∀ i, Integrable (fun x => Ψ x * v.grad x i)) ∧
    HasFDerivAt (fun q' => J1 a Ψ p q')
      (dotContinuousLinearMap fun i => ∫ x, Ψ x * v.grad x i) q := by
  obtain ⟨c, hg⟩ := hS.liouville v
  have hint : ∀ i, Integrable (fun x => Ψ x * v.grad x i) := fun i => by
    have e : ∀ y z : Vec d, -dot 0 y + dot (unitVector i) z = z i := fun y z => by
      have h1 : dot (unitVector i) z = z i := by
        unfold dot unitVector
        simp [Pi.single_apply]
      rw [h1, dot_eq_dotProduct, zero_dotProduct, neg_zero, zero_add]
    refine (hΨ.integral_load_grad_eq 0 (unitVector i) hg).1.congr
      (Eventually.of_forall fun x => ?_)
    simp only [e]
  refine ⟨hint, ?_⟩
  set g : Vec d := fun i => ∫ x, Ψ x * v.grad x i with hgdef
  have hpol : ∀ h : Vec d, J1 a Ψ p (q + h) = J1 a Ψ p q + J1 a Ψ 0 h + dot g h := by
    intro h
    obtain ⟨-, e⟩ := hv.J1_add_add hS hΨ 0 h
    rw [add_zero] at e
    rw [e]
    congr 1
    have hpt : ∀ x, Ψ x * dot (-(a x).mulVec 0 + h) (v.grad x) =
        ∑ i, h i * (Ψ x * v.grad x i) := by
      intro x
      rw [Matrix.mulVec_zero, neg_zero, zero_add, dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum]
    · simp only [integral_const_mul, hgdef, dot]
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact fun i _ => (hint i).const_mul (h i)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h => J1 a Ψ p (q + h) - J1 a Ψ p q - dotContinuousLinearMap g h) =
      fun h => J1 a Ψ 0 h := by
    funext h
    rw [hpol h, dotContinuousLinearMap_apply]
    ring
  rw [hrem]
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (d : ℝ) (Eventually.of_forall fun h => ?_))
    (isLittleO_norm_pow_id one_lt_two)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (J1_nonneg a hΨ.nonneg hΨ.integrable hΨ.integral_eq_one.le 0 h), norm_pow, norm_norm]
  have h1 := J1_le a hΨ.nonneg hΨ.integrable hΨ.integral_eq_one.le 0 h
  have h0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  rw [h0, mul_zero, zero_add] at h1
  exact h1.trans (euclideanSq_le_card_mul_sq_norm h)

/-- The cross term of (4.16) scales with `(p', q')`. -/
private theorem integral_cross_smul (v : HarmonicA1 a) (s : ℝ) (k l : Vec d) :
    ∫ x, Ψ x * dot (-(a x).mulVec (s • k) + s • l) (v.grad x) =
      s * ∫ x, Ψ x * dot (-(a x).mulVec k + l) (v.grad x) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Matrix.mulVec_smul, dot_eq_dotProduct, add_dotProduct, neg_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

/-- The midpoint identity of the quadratic `J₁`:
`½ J₁(Ψ, p₁, q₁) + ½ J₁(Ψ, p₂, q₂) - J₁(Ψ, ½(p₁ + p₂), ½(q₁ + q₂)) = ¼ J₁(Ψ, p₁ - p₂, q₁ - q₂)`.
As printed: (4.23) at `(p₁, q₁)` with `(p', q') = -½(p₁ - p₂, q₁ - q₂)` and at `(p₂, q₂)` with
`(p', q') = ½(p₁ - p₂, q₁ - q₂)`, the linearity of `∇v`, and the quadraticity of `J₁`. -/
theorem J1Structure.J1_midpoint (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (p₁ q₁ p₂ q₂ : Vec d) :
    (1 / 2 : ℝ) * J1 a Ψ p₁ q₁ + (1 / 2 : ℝ) * J1 a Ψ p₂ q₂ -
      J1 a Ψ ((1 / 2 : ℝ) • (p₁ + p₂)) ((1 / 2 : ℝ) • (q₁ + q₂)) =
      (1 / 4 : ℝ) * J1 a Ψ (p₁ - p₂) (q₁ - q₂) := by
  obtain ⟨v₁, hv₁, -⟩ := hS.exists_isJ1Maximizer hΨ p₁ q₁
  obtain ⟨v₂, hv₂, -⟩ := hS.exists_isJ1Maximizer hΨ p₂ q₂
  obtain ⟨vd, hvd, -⟩ := hS.exists_isJ1Maximizer hΨ (p₁ - p₂) (q₁ - q₂)
  set C : HarmonicA1 a → ℝ := fun w =>
    ∫ x, Ψ x * dot (-(a x).mulVec (p₁ - p₂) + (q₁ - q₂)) (w.grad x) with hC
  -- (4.23) at `(p₁, q₁)` and at `(p₂, q₂)`
  have e1 := (hv₁.J1_add_add hS hΨ ((-1 / 2 : ℝ) • (p₁ - p₂)) ((-1 / 2 : ℝ) • (q₁ - q₂))).2
  have e2 := (hv₂.J1_add_add hS hΨ ((1 / 2 : ℝ) • (p₁ - p₂)) ((1 / 2 : ℝ) • (q₁ - q₂))).2
  have m1 : ∀ u w : Vec d, u + (-1 / 2 : ℝ) • (u - w) = (1 / 2 : ℝ) • (u + w) := fun u w => by
    module
  have m2 : ∀ u w : Vec d, w + (1 / 2 : ℝ) • (u - w) = (1 / 2 : ℝ) • (u + w) := fun u w => by
    module
  rw [m1, m1, hS.J1_smul_smul hΨ (-1 / 2) (p₁ - p₂) (q₁ - q₂), integral_cross_smul] at e1
  rw [m2, m2, hS.J1_smul_smul hΨ (1 / 2) (p₁ - p₂) (q₁ - q₂), integral_cross_smul] at e2
  -- linearity: `∇v₁ = ∇v₂ + ∇v(·, Ψ, p₁ - p₂, q₁ - q₂)`
  have hv₁' : IsJ1Maximizer a Ψ (p₂ + (p₁ - p₂)) (q₂ + (q₁ - q₂)) v₁ := by
    rwa [add_sub_cancel, add_sub_cancel]
  have hlin := hv₂.grad_add hvd hv₁' hS hΨ
  have hC1 : C v₁ = C v₂ + C vd := by
    have i2 := (hv₂.J1_add_add hS hΨ (p₁ - p₂) (q₁ - q₂)).1
    have i3 := (hvd.J1_add_add hS hΨ (p₁ - p₂) (q₁ - q₂)).1
    simp only [hC]
    rw [← integral_add i2 i3]
    refine integral_congr_ae ?_
    filter_upwards [hlin] with x hx
    rw [hx, dot_eq_dotProduct, dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_add, mul_add]
  -- (4.16) at `(p₁ - p₂, q₁ - q₂)` with `(p', q') = -(p₁ - p₂, q₁ - q₂)`:
  -- `C vd = 2 J₁(Ψ, p₁ - p₂, q₁ - q₂)`
  have hCd : C vd = 2 * J1 a Ψ (p₁ - p₂) (q₁ - q₂) := by
    have e3 := (hvd.J1_add_add hS hΨ ((-1 : ℝ) • (p₁ - p₂)) ((-1 : ℝ) • (q₁ - q₂))).2
    rw [hS.J1_smul_smul hΨ (-1) (p₁ - p₂) (q₁ - q₂), integral_cross_smul, neg_one_smul,
      neg_one_smul, add_neg_cancel, add_neg_cancel] at e3
    have h0 : J1 a Ψ 0 0 = 0 := by simpa using hS.J1_smul_smul hΨ 0 p₁ q₁
    rw [h0] at e3
    simp only [hC]
    linarith
  simp only [hC] at hC1 hCd
  linarith

/-- `|q|² ≤ Λ q·A⁻¹q` for a symmetric matrix with `1 ≤ A ≤ Λ`. -/
theorem euclideanSq_le_mul_dot_inv_mulVec {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hsym : A.transpose = A) (hΛ : 0 ≤ Λ) (q : Vec d) :
    euclideanSq q ≤ Λ * dot q (A⁻¹.mulVec q) := by
  have hcoer : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) := fun ξ => (hA ξ).1
  have hy : A.mulVec (A⁻¹.mulVec q) = q := mulVec_inv_mulVec (isUnit_det_of_coercive hcoer) q
  have hpsd : ∀ u, 0 ≤ dot u (A.mulVec u) := fun u =>
    (BaseExponent.euclideanSq_nonneg u).trans (hcoer u)
  have hcs := sq_dot_mulVec_le hsym hpsd (A⁻¹.mulVec q) q
  rw [hy] at hcs
  have e1 : dot (A⁻¹.mulVec q) q = dot q (A⁻¹.mulVec q) := by
    rw [dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_comm]
  rw [e1] at hcs
  have hX := (dot_inv_mulVec_nonneg_le hcoer q).1
  have hE : 0 ≤ euclideanSq q := BaseExponent.euclideanSq_nonneg q
  have hup := (hA q).2
  change euclideanSq q ^ 2 ≤ _ at hcs
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hΛ hX
  · have h1 : euclideanSq q * euclideanSq q ≤ euclideanSq q * (Λ * dot q (A⁻¹.mulVec q)) := by
      nlinarith [mul_le_mul_of_nonneg_right hup hX]
    exact le_of_mul_le_mul_left h1 hpos

/-- **Uniform convexity in `p` (4.17)** for `J₁` nondegenerate at `Ψ`:
`(1/16) |p₁ - p₂|² ≤ ½ J₁(Ψ, p₁, q) + ½ J₁(Ψ, p₂, q) - J₁(Ψ, ½ p₁ + ½ p₂, q)`. -/
theorem J1Structure.uniformConvexity_left (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hnd : J1Nondegenerate S a Ψ)
    (p₁ p₂ q : Vec d) :
    (1 / 16 : ℝ) * euclideanSq (p₁ - p₂) ≤
      (1 / 2 : ℝ) * J1 a Ψ p₁ q + (1 / 2 : ℝ) * J1 a Ψ p₂ q -
        J1 a Ψ ((1 / 2 : ℝ) • (p₁ + p₂)) q := by
  have h := hS.J1_midpoint hΨ p₁ q p₂ q
  have hq : (1 / 2 : ℝ) • (q + q) = q := by
    rw [← two_smul ℝ q, smul_smul]
    norm_num
  rw [hq, sub_self] at h
  rw [h]
  have h1 := (hnd (p₁ - p₂) 0).1
  have h2 := (hA (p₁ - p₂)).1
  linarith

/-- **Uniform convexity in `q` (4.18)** for `J₁` nondegenerate at `Ψ`:
`(1/(16Λ)) |q₁ - q₂|² ≤ ½ J₁(Ψ, p, q₁) + ½ J₁(Ψ, p, q₂) - J₁(Ψ, p, ½ q₁ + ½ q₂)`. -/
theorem J1Structure.uniformConvexity_right (hS : J1Structure S a) (hΨ : J1Mask S a Ψ)
    (hΛ : 0 < Λ) (hA : HomogenizedMatrixBounds S.homogenized Λ) (hnd : J1Nondegenerate S a Ψ)
    (q₁ q₂ p : Vec d) :
    1 / (16 * Λ) * euclideanSq (q₁ - q₂) ≤
      (1 / 2 : ℝ) * J1 a Ψ p q₁ + (1 / 2 : ℝ) * J1 a Ψ p q₂ -
        J1 a Ψ p ((1 / 2 : ℝ) • (q₁ + q₂)) := by
  have h := hS.J1_midpoint hΨ p q₁ p q₂
  have hp : (1 / 2 : ℝ) • (p + p) = p := by
    rw [← two_smul ℝ p, smul_smul]
    norm_num
  rw [hp, sub_self] at h
  rw [h]
  have h1 := (hnd 0 (q₁ - q₂)).2
  have h2 := euclideanSq_le_mul_dot_inv_mulVec hA S.symmetric hΛ.le (q₁ - q₂)
  have h3 : 1 / (16 * Λ) * euclideanSq (q₁ - q₂) ≤
      1 / (16 * Λ) * (Λ * dot (q₁ - q₂) (S.homogenized⁻¹.mulVec (q₁ - q₂))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (16 * Λ) * (Λ * dot (q₁ - q₂) (S.homogenized⁻¹.mulVec (q₁ - q₂))) =
      1 / 16 * dot (q₁ - q₂) (S.homogenized⁻¹.mulVec (q₁ - q₂)) := by
    field_simp
  linarith

end Maximizer

section Lemma44

variable {P : Measure (CoefficientField d Λ)}

/-- **Lemma 4.4 (basic properties of `J₁`)**, following the printed proof (the variation
`v + t u` for (4.13), (4.19); (4.13)–(4.14) for linearity, (4.16), (4.23); (4.22) for (4.15),
(4.20)–(4.21); (4.23), (4.9) for (4.17)–(4.18)). Almost surely, for every mask `Ψ` of (4.8):
a maximizer `v(·, Ψ, p, q) ∈ A₁` exists and is characterized by the first variation (4.13), its
gradient is unique, (4.14), (4.15), the polarization (4.16), the second variation (4.19) and the
derivatives (4.20)–(4.21) hold at it, `(p, q) ↦ ∇v(·, Ψ, p, q)` is linear and `J₁` is quadratic,
and if `J₁` is nondegenerate at `Ψ` then the uniform convexity (4.17)–(4.18) holds with the
constants `16` and `16 Λ`. -/
theorem lemma_4_4 (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ Ψ : Vec d → ℝ, J1Mask S a Ψ →
      (∀ p q : Vec d, ∃ v : HarmonicA1 a, IsJ1Maximizer a Ψ p q v) ∧
      (∀ (p q : Vec d) (v : HarmonicA1 a),
        (∀ w : HarmonicA1 a,
          Integrable (fun x => Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x))) ∧
          Integrable (fun x => Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)))) ∧
        (IsJ1Maximizer a Ψ p q v ↔ ∀ w : HarmonicA1 a,
          ∫ x, Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x)) =
            ∫ x, Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)))) ∧
      (∀ (p q : Vec d) (v v' : HarmonicA1 a), IsJ1Maximizer a Ψ p q v →
        IsJ1Maximizer a Ψ p q v' → v.grad =ᵐ[volume] v'.grad) ∧
      (∀ (p q : Vec d) (v : HarmonicA1 a), IsJ1Maximizer a Ψ p q v →
        (Integrable (fun x => Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) ∧
          J1 a Ψ p q = (1 / 2 : ℝ) * ∫ x, Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) ∧
        (Integrable (fun x => Ψ x * euclideanSq (v.grad x)) ∧
          (1 / 2 : ℝ) * ∫ x, Ψ x * euclideanSq (v.grad x) ≤ J1 a Ψ p q ∧
          J1 a Ψ p q ≤ Λ * euclideanSq p + euclideanSq q) ∧
        (∀ p' q' : Vec d, Integrable (fun x => Ψ x * dot (-(a x).mulVec p' + q') (v.grad x)) ∧
          J1 a Ψ (p + p') (q + q') = J1 a Ψ p q + J1 a Ψ p' q' +
            ∫ x, Ψ x * dot (-(a x).mulVec p' + q') (v.grad x)) ∧
        (∀ w : HarmonicA1 a,
          Integrable (fun x => Ψ x * dot (w.grad x - v.grad x)
            ((a x).mulVec (w.grad x - v.grad x))) ∧
          Integrable (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
            dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) ∧
          (1 / 2 : ℝ) * ∫ x, Ψ x * dot (w.grad x - v.grad x)
            ((a x).mulVec (w.grad x - v.grad x)) = J1 a Ψ p q - j1Functional a Ψ p q w.grad) ∧
        ((∀ i, Integrable (fun x => Ψ x * ((a x).mulVec (v.grad x)) i)) ∧
          HasFDerivAt (fun p' => J1 a Ψ p' q)
            (dotContinuousLinearMap fun i => -∫ x, Ψ x * ((a x).mulVec (v.grad x)) i) p) ∧
        ((∀ i, Integrable (fun x => Ψ x * v.grad x i)) ∧
          HasFDerivAt (fun q' => J1 a Ψ p q')
            (dotContinuousLinearMap fun i => ∫ x, Ψ x * v.grad x i) q)) ∧
      (∀ (p q p' q' : Vec d) (v₁ v₂ v₃ : HarmonicA1 a), IsJ1Maximizer a Ψ p q v₁ →
        IsJ1Maximizer a Ψ p' q' v₂ → IsJ1Maximizer a Ψ (p + p') (q + q') v₃ →
        ∀ᵐ x ∂(volume : Measure (Vec d)), v₃.grad x = v₁.grad x + v₂.grad x) ∧
      (∀ (t : ℝ) (p q : Vec d) (v v' : HarmonicA1 a), IsJ1Maximizer a Ψ p q v →
        IsJ1Maximizer a Ψ (t • p) (t • q) v' →
        ∀ᵐ x ∂(volume : Measure (Vec d)), v'.grad x = t • v.grad x) ∧
      (∀ (t : ℝ) (p q : Vec d), J1 a Ψ (t • p) (t • q) = t ^ 2 * J1 a Ψ p q) ∧
      (J1Nondegenerate S a Ψ →
        (∀ p₁ p₂ q : Vec d, (1 / 16 : ℝ) * euclideanSq (p₁ - p₂) ≤
          (1 / 2 : ℝ) * J1 a Ψ p₁ q + (1 / 2 : ℝ) * J1 a Ψ p₂ q -
            J1 a Ψ ((1 / 2 : ℝ) • (p₁ + p₂)) q) ∧
        ∀ q₁ q₂ p : Vec d, 1 / (16 * Λ) * euclideanSq (q₁ - q₂) ≤
          (1 / 2 : ℝ) * J1 a Ψ p q₁ + (1 / 2 : ℝ) * J1 a Ψ p q₂ -
            J1 a Ψ p ((1 / 2 : ℝ) • (q₁ + q₂))) := by
  have hP1 : IsProbabilityMeasure P := hP.1
  have hA := S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
  filter_upwards [ae_j1Structure hd hΛ hP S] with a hS
  intro Ψ hΨ
  refine ⟨fun p q => ?_, fun p q v => hS.isJ1Maximizer_iff_firstVariation hΨ p q v,
    fun p q v v' hv hv' => hv.grad_ae_eq_of_isJ1Maximizer hv' hS hΨ,
    fun p q v hv => ⟨hv.J1_eq_integral hS hΨ, hv.bounds hS hΨ, hv.J1_add_add hS hΨ,
      hv.secondVariation hS hΨ, hv.hasFDerivAt_left hS hΨ (by linarith),
      hv.hasFDerivAt_right hS hΨ⟩,
    fun p q p' q' v₁ v₂ v₃ h1 h2 h3 => h1.grad_add h2 h3 hS hΨ,
    fun t p q v v' hv hv' => hv.grad_smul hv' hS hΨ,
    fun t p q => hS.J1_smul_smul hΨ t p q,
    fun hnd => ⟨hS.uniformConvexity_left hΨ hA hnd,
      hS.uniformConvexity_right hΨ (by linarith) hA hnd⟩⟩
  obtain ⟨v, hv, -⟩ := hS.exists_isJ1Maximizer hΨ p q
  exact ⟨v, hv⟩

end Lemma44

end QSH
