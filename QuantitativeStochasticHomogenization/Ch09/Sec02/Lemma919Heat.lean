import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Slice

/-!
# Lemma 9.19, Step 1: the heat equation of `Q` in (9.87)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23755-23771: the second term on the
right of (9.87) is `∫ ∇_z · ā∇²P̄(t′, z − y)m(t′, y) P(t + s − t′, x, z) dz`; it comes from the heat
equation of `P̄` and `Q = P̄ − m · ∇P̄` (9.57):
`∇·ā∇Q(t′, ·, y)(z) = ∂ₜP̄(t′, z − y) − ∇·ā∇²P̄(t′, z − y)m(t′, y)`.

Filled gap (c95j): this identity is among the "computations omitted for brevity" before (9.87). It is
proved here (`divMulVecGrad_firstMoment`) from the heat equation (8.46) of `P̄`
(`hasDerivAt_homogenizedHeatKernel_heat`) and the linearity of `∇·ā∇`; the book's
`∇·ā∇²P̄ m` is `heatW` (`∇²P̄ m = ∇(m · ∇P̄)`), and `∂ₜP̄(t′, z − y)` is `heatT`. Both are bounded at a
fixed time `t′ > 0`, so their products with `P(r, x, ·)` are integrable. `abs_integral_le_9_87_heat`
is `abs_integral_le_9_87_slice` with these three hypotheses discharged.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `∂ₜP̄(t′, z − y)`, the time derivative of the heat kernel of `ā`. -/
def heatT (A : Mat d) (t' : ℝ) (y z : Vec d) : ℝ :=
  deriv (fun τ => homogenizedHeatKernel A τ (z - y)) t'

/-- The book's `∇_z · ā∇²P̄(t′, z − y)m(t′, y)` of (9.87), written `∇·ā∇(m · ∇P̄)(t′, z − y)`. -/
def heatW (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (t' : ℝ) (y z : Vec d) : ℝ :=
  divMulVecGrad A (fun w => dot (greenFirstMoment G t' y) (gradient (homogenizedHeatKernel A t') w))
    (z - y)

/-- `∇f` of a difference of smooth functions. -/
theorem gradient_sub_919 {f g : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Vec d) :
    gradient (fun w => f w - g w) z = gradient f z - gradient g z := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.sub_apply]
  rw [fderiv_fun_sub ((hf.differentiable (by simp)) z) ((hg.differentiable (by simp)) z)]
  rfl

/-- **Linearity of `∇·ā∇`** on smooth functions. -/
theorem divMulVecGrad_sub (A : Mat d) {f g : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Vec d) :
    divMulVecGrad A (fun w => f w - g w) z = divMulVecGrad A f z - divMulVecGrad A g z := by
  unfold divMulVecGrad
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun z' => A.mulVec (gradient (fun w => f w - g w) z') k) =
      fun z' => A.mulVec (gradient f z') k - A.mulVec (gradient g z') k := by
    funext z'
    rw [gradient_sub_919 hf hg z', Matrix.mulVec_sub, Pi.sub_apply]
  rw [e]
  simp only [coordinateDerivative]
  rw [fderiv_fun_sub (((contDiff_mulVec_gradient A hf k).differentiable (by simp)) z)
    (((contDiff_mulVec_gradient A hg k).differentiable (by simp)) z)]
  rfl

/-- **`∇·ā∇` commutes with translations.** -/
theorem divMulVecGrad_comp_sub (A : Mat d) (f : Vec d → ℝ) (y z : Vec d) :
    divMulVecGrad A (fun w => f (w - y)) z = divMulVecGrad A f (z - y) := by
  have hg : ∀ z', gradient (fun w => f (w - y)) z' = gradient f (z' - y) := fun z' => by
    funext i
    simp only [gradient, coordinateDerivative, fderiv_comp_sub]
  unfold divMulVecGrad
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hg]
  simp only [coordinateDerivative, fderiv_comp_sub (f := fun z' => A.mulVec (gradient f z') k)]

/-- `∇·ā∇f = ∑_{k,j} ā_{kj}∂_k∂_jf` for a smooth `f`. -/
theorem divMulVecGrad_eq_sum (A : Mat d) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (z : Vec d) :
    divMulVecGrad A f z =
      ∑ k : Fin d, ∑ j : Fin d, A k j * coordinateDerivative k (coordinateDerivative j f) z := by
  unfold divMulVecGrad
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : ∀ j, DifferentiableAt ℝ (coordinateDerivative j f) z := fun j =>
    ((contDiff_top_coordinateDerivative hf j).differentiable (by simp)) z
  have e : (fun z' => A.mulVec (gradient f z') k) =
      fun z' => ∑ j : Fin d, A k j * coordinateDerivative j f z' := by
    funext z'
    rfl
  rw [e]
  show (fderiv ℝ (fun z' => ∑ j : Fin d, A k j * coordinateDerivative j f z') z) (unitVector k) =
    ∑ j : Fin d, A k j * (fderiv ℝ (coordinateDerivative j f) z) (unitVector k)
  rw [fderiv_fun_sum fun j _ => ((hd j).const_mul (A k j))]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_const_mul (hd j)]
  rfl

/-- `ā` is invertible under the bounds of the homogenized matrix. -/
theorem isUnit_det_of_bounds {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) : IsUnit A.det := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have := one_le_det_of_frame hlam hdet
  exact isUnit_iff_ne_zero.2 (by linarith)

/-- **The heat equation of `P̄` in the form `∂ₜP̄ = ∇·ā∇P̄`.** -/
theorem heatT_eq {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {t' : ℝ} (ht' : 0 < t') (y z : Vec d) :
    heatT A t' y z = divMulVecGrad A (homogenizedHeatKernel A t') (z - y) := by
  rw [divMulVecGrad_eq_sum A ((contDiff_homogenizedHeatKernel A t').of_le le_top)]
  exact (hasDerivAt_homogenizedHeatKernel_heat hsymm (isUnit_det_of_bounds hsymm hA) ht'
    (z - y)).deriv

/-- **The heat equation of `Q`** (9.57), behind the second term of (9.87):
`∇·ā∇Q(t′, ·, y)(z) = ∂ₜP̄(t′, z − y) − ∇·ā∇²P̄(t′, z − y)m(t′, y)`. Filled gap (c95j). -/
theorem divMulVecGrad_firstMoment {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (G : ℝ → Vec d → Vec d → ℝ) {t' : ℝ} (ht' : 0 < t')
    (y z : Vec d) :
    divMulVecGrad A (fun x' => firstMomentHeatKernel A G t' x' y) z =
      heatT A t' y z - heatW A G t' y z := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A t') :=
    (contDiff_homogenizedHeatKernel A t').of_le le_top
  have hM : ContDiff ℝ (⊤ : ℕ∞)
      (fun w => dot (greenFirstMoment G t' y) (gradient (homogenizedHeatKernel A t') w)) := by
    simp only [dot, gradient]
    exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_top_coordinateDerivative hP j)
  have e : (fun x' => firstMomentHeatKernel A G t' x' y) = fun x' =>
      homogenizedHeatKernel A t' (x' - y) -
        dot (greenFirstMoment G t' y) (gradient (homogenizedHeatKernel A t') (x' - y)) := rfl
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w => homogenizedHeatKernel A t' (w - y)) :=
    hP.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w => dot (greenFirstMoment G t' y)
      (gradient (homogenizedHeatKernel A t') (w - y))) :=
    hM.comp (contDiff_id.sub contDiff_const)
  rw [e, divMulVecGrad_sub A h1 h2 z,
    divMulVecGrad_comp_sub A _ y z,
    divMulVecGrad_comp_sub A (fun w => dot (greenFirstMoment G t' y)
      (gradient (homogenizedHeatKernel A t') w)) y z, heatT_eq hsymm hA ht']
  rfl

/-- `∂ₜP̄(t′, · − y)` is bounded and continuous at a fixed time `t′ > 0`. -/
theorem heatT_bounded {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {t' : ℝ} (ht' : 0 < t') (y : Vec d) :
    Continuous (heatT A t' y) ∧ ∃ M : ℝ, ∀ z, |heatT A t' y z| ≤ M := by
  have e : heatT A t' y = fun z => sliceT (kernelST A) (t', z - y) := rfl
  obtain ⟨M, hM0, hM⟩ := (gaussClass_kernelST A).sliceT.decay hsymm hA hΛ ht'
  refine ⟨?_, M, fun z => ?_⟩
  · rw [e]
    exact (contDiff_slice_sub (contDiffOn_sliceT (contDiffOn_homogenizedHeatKernel_joint A))
      ht' y).continuous
  · rw [e]
    refine (hM (z - y)).trans ?_
    refine mul_le_of_le_one_right hM0 ?_
    rw [Real.exp_le_one_iff]
    have := euclideanSq_nonneg_hk (z - y)
    have : 0 ≤ Λ⁻¹ / (16 * t') := by positivity
    nlinarith

/-- `∇·ā∇Q(t′, ·, y)` is bounded and continuous at a fixed time `t′ > 0`. -/
theorem divMulVecGrad_firstMoment_bounded {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ) {t' : ℝ}
    (ht' : 0 < t') (y : Vec d) :
    Continuous (divMulVecGrad A (fun x' => firstMomentHeatKernel A G t' x' y)) ∧
      ∃ M : ℝ, ∀ z, |divMulVecGrad A (fun x' => firstMomentHeatKernel A G t' x' y) z| ≤ M := by
  obtain ⟨M, -, -, hQ3⟩ := firstMoment_bounds hsymm hA hΛ G y ht'
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun x' => firstMomentHeatKernel A G t' x' y) := by
    have e : (fun x' => firstMomentHeatKernel A G t' x' y) = combFun (qCoeff G y) (qFun A) y t' :=
      funext fun x' => firstMomentHeatKernel_eq_combFun A G t' x' y
    rw [e]
    exact contDiff_combFun (contDiffOn_qFun A) ht' y
  refine ⟨?_, d * M, fun z => ?_⟩
  · unfold divMulVecGrad
    exact continuous_finsetSum _ fun k _ =>
      (contDiff_top_coordinateDerivative (contDiff_mulVec_gradient A hQ k) k).continuous
  · unfold divMulVecGrad
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hQ3 k z).trans ?_
    simp

/-- **(9.87) at one time slice, with the heat equation of `Q` built in**: `abs_integral_le_9_87_slice`
with `hheat`, the time derivative `∂ₜP̄(t′, z − y)` (`heatT`) and the book's `∇·ā∇²P̄ m` (`heatW`)
against `P(r, x, ·)` discharged. Filled gap (c95j). -/
theorem abs_integral_le_9_87_heat {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ)
    {A : Mat d} (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ τ : ℝ, 0 < τ → ∀ x : Vec d, HasWeakGradient univ (G τ x) (DyG τ x))
    (φv : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (hφ : ∀ k (y : Vec d) (β : ℝ), 0 < β → WeightedL2 (gaussWeight y β) (φv k) ∧
      ∀ j, WeightedL2 (gaussWeight y β) (fun z => Dφ k z j))
    (S : Fin d → Vec d → Mat d) (cS : Fin d → Mat d)
    (hS : ∀ k i j (y : Vec d) (β : ℝ), 0 < β → WeightedL2 (gaussWeight y β) (fun z => S k z i j))
    (hrow : ∀ k i, HasWeakDivergence univ (fun z m => S k z i m)
      (fun z => (a z).mulVec (unitVector k + Dφ k z) i - A.mulVec (unitVector k) i))
    (hsym : ∀ k i j, ∃ C : ℝ, ∀ᵐ z ∂(volume : Measure (Vec d)), S k z i j + S k z j i = C)
    (x y : Vec d) {t' r : ℝ} (ht' : 0 < t') (hr : 0 < r)
    (hg2 : ∀ i, MemLp (fun z => DyG r x z i) 2 volume)
    (τK : Vec d → ℝ) (hτK : Integrable fun z => τK z * G r x z) :
    ENNReal.ofReal |∫ z, (τK z * G r x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad A G φv Dφ t' z y)) (DyG r x z))| ≤
      (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            |a z i j * (φv k z - correctorHeatAverage (φv k) t' y)|) *
          hessianNorm (fun x' => firstMomentHeatKernel A G t' x' y) z *
          euclideanNorm (DyG r x z))) +
        ENNReal.ofReal |∫ z, heatW A G t' y z * G r x z| +
        ENNReal.ofReal |∫ z, (τK z - heatT A t' y z) * G r x z| := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hGi := SemigroupRegularity.integrable_green_snd hG hr x
  obtain ⟨hTc, MT, hMT⟩ := heatT_bounded hsymm hA hΛ0 ht' y
  obtain ⟨hDc, MD, hMD⟩ := divMulVecGrad_firstMoment_bounded hsymm hA hΛ0 G ht' y
  have hWe : heatW A G t' y = fun z =>
      heatT A t' y z - divMulVecGrad A (fun x' => firstMomentHeatKernel A G t' x' y) z := by
    funext z
    rw [divMulVecGrad_firstMoment hsymm hA G ht' y z]
    ring
  have hbT : ∀ᵐ z ∂(volume : Measure (Vec d)), ‖heatT A t' y z‖ ≤ MT :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hMT z
  have hτP : Integrable fun z => heatT A t' y z * G r x z :=
    hGi.bdd_mul hTc.aestronglyMeasurable hbT
  have hW : Integrable fun z => heatW A G t' y z * G r x z := by
    rw [hWe]
    have hb : ∀ᵐ z ∂(volume : Measure (Vec d)), ‖heatT A t' y z -
        divMulVecGrad A (fun x' => firstMomentHeatKernel A G t' x' y) z‖ ≤ MT + MD :=
      Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hMT z) (hMD z))
    exact hGi.bdd_mul (hTc.sub hDc).aestronglyMeasurable hb
  exact abs_integral_le_9_87_slice hΛ hE1 hsymm hA a hG hY φv Dφ hφ S cS hS hrow hsym x y ht' hr
    hg2 τK (heatT A t' y) (heatW A G t' y) (divMulVecGrad_firstMoment hsymm hA G ht' y) hτK hτP hW

end Lemma919

end QSH
