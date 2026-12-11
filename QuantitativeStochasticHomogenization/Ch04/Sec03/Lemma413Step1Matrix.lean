import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step1
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatFormula
import QuantitativeStochasticHomogenization.Ch04.Sec03.MatrixPerturbation
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Pieces
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# Lemma 4.13, Step 1: the matrix `a_{x,r}`, (4.35) and (4.36)

Armstrong–Kuusi–Mourrat, Section 4.3, proof of Lemma 4.13, Step 1 (AKM 8829-8848). By (4.28)
and the fact that `(p, q) ↦ E[J₁(Φ_{x,r}, p, q)]` is quadratic, the linear map
`q ↦ E[∫ Φ_{x,r} ∇v(·, Φ_{x,r}, 0, q)]` is invertible for `r ≥ r₀`; `ā_{x,r}` is the matrix of its
inverse, `b_{x,r}` the matrix of `q ↦ E[-D_p J₁(Φ_{x,r}, 0, q)]`, and `a_{x,r} := b_{x,r} ā_{x,r}`.
Then (4.35) `E[∫ Φ_{x,r} (a - a_{x,r}) ∇v(·, Φ_{x,r}, 0, q)] = 0` and (4.36)
`|ā - a_{x,r}| ≤ C r^{-ε}`.

The averages `∫ Φ ∇v(·, Φ, 0, q)` and `∫ Φ a∇v(·, Φ, 0, q) = -D_p J₁(Φ, 0, q)` are written, as in
the library, through the polarizations (4.16), (4.20) of a jointly measurable version `J` of `J₁`
(`polarizationVectorOf`, `fluxPolarizationVectorOf`).

* `ae_J1Heat_quadratic`: almost surely `J₁(Φ_{z,r}, p, q) = ½ (Vp + Uq)·M(Vp + Uq)` (from (4.8),
  `ae_J1Heat_eq_half_dot_inv`, and the linearity of the load); `J₁` is quadratic.
* `integral_polarizationVectorOf_eq_mulVec`, `integral_fluxPolarizationVectorOf_eq_mulVec`: the
  expectations are linear in `q`, with the matrices `expectedGradMatrix` (`ā_{x,r}⁻¹`) and
  `expectedFluxMatrix` (`b_{x,r}`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Algebra

theorem dot_eq_dotProduct_l413 (x y : Vec d) : dot x y = dotProduct x y := rfl

theorem mulVec_unitVector_apply_l413 (M : Mat d) (i j : Fin d) :
    (M.mulVec (unitVector j)) i = M i j := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem unitVector_dotProduct_mulVec_l413 (M : Mat d) (k l : Fin d) :
    dotProduct (unitVector k) (M.mulVec (unitVector l)) = M k l := by
  rw [show (unitVector k : Vec d) = Pi.single k 1 from rfl, single_dotProduct, one_mul,
    mulVec_unitVector_apply_l413]

theorem unitVector_dotProduct_unitVector_l413 (k l : Fin d) :
    dotProduct (unitVector k : Vec d) (unitVector l) = (1 : Mat d) k l := by
  rw [show (unitVector k : Vec d) = Pi.single k 1 from rfl, single_dotProduct, one_mul,
    Matrix.one_apply]
  simp [unitVector, Pi.single_apply]

theorem eq_zero_of_euclideanSq_eq_zero_l413 {v : Vec d} (hs : euclideanSq v = 0) : v = 0 := by
  funext k
  have h2 : ∑ l, v l * v l = 0 := hs
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (v l))).mp h2 k
    (Finset.mem_univ k)
  simpa using mul_self_eq_zero.mp h3

/-- An additive and homogeneous function of `q` is `∑ⱼ qⱼ f(eⱼ)`. -/
theorem eq_sum_mul_of_additive_l413 {f : Vec d → ℝ} (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x) (q : Vec d) :
    f q = ∑ j, q j * f (unitVector j) := by
  let L : Vec d →ₗ[ℝ] ℝ :=
    { toFun := f, map_add' := hadd, map_smul' := fun c x => by simpa using hsmul c x }
  have h : L q = ∑ j, q j * L (unitVector j) := by
    conv_lhs => rw [← sum_smul_unitVector_eq q]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  exact h

/-- `|v| ≤ √d η` when every entry of `v` is at most `η` in absolute value. -/
theorem euclideanNorm_le_of_abs_le_l413 {v : Vec d} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ i, |v i| ≤ η) : euclideanNorm v ≤ Real.sqrt d * η := by
  have hs : euclideanSq v ≤ d * η ^ 2 := by
    unfold euclideanSq dot
    calc ∑ i, v i * v i ≤ ∑ _i : Fin d, η ^ 2 := Finset.sum_le_sum fun i _ => by
          have := h i
          have h0 := abs_nonneg (v i)
          nlinarith [abs_mul_abs_self (v i)]
      _ = d * η ^ 2 := by simp
  unfold euclideanNorm
  calc Real.sqrt (euclideanSq v) ≤ Real.sqrt (d * η ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt d * η := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hη]

end Algebra

section Polarization

variable {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ} {a : CoefficientField d Λ}
  {z : Vec d} {r : ℝ} {V U M : Mat d}

/-- The gradient polarization of a quadratic `J₁` is the symmetric bilinear form at `(q, eᵢ)`. -/
theorem polarizationVectorOf_eq_of_quadratic_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (q : Vec d) (i : Fin d) :
    polarizationVectorOf J a z r 0 q i =
      1 / 2 * (dot (U.mulVec q) (M.mulVec (U.mulVec (unitVector i))) +
        dot (U.mulVec (unitVector i)) (M.mulVec (U.mulVec q))) := by
  simp only [polarizationVectorOf, hQ]
  simp only [smul_zero, Matrix.mulVec_zero, zero_add, Matrix.mulVec_smul, Matrix.mulVec_add,
    smul_add, dot_eq_dotProduct_l413, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- The flux polarization of a quadratic `J₁` is minus the bilinear form at `((eᵢ, 0), (0, q))`. -/
theorem fluxPolarizationVectorOf_eq_of_quadratic_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (q : Vec d) (i : Fin d) :
    fluxPolarizationVectorOf J a z r 0 q i =
      -(1 / 2) * (dot (V.mulVec (unitVector i)) (M.mulVec (U.mulVec q)) +
        dot (U.mulVec q) (M.mulVec (V.mulVec (unitVector i)))) := by
  simp only [fluxPolarizationVectorOf, hQ]
  simp only [smul_zero, Matrix.mulVec_zero, zero_add, add_zero, Matrix.mulVec_smul,
    Matrix.mulVec_add, dot_eq_dotProduct_l413, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem polarizationVectorOf_linear_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (q : Vec d) (i : Fin d) :
    polarizationVectorOf J a z r 0 q i =
      ∑ j, q j * polarizationVectorOf J a z r 0 (unitVector j) i := by
  simp only [polarizationVectorOf_eq_of_quadratic_l413 hQ]
  exact eq_sum_mul_of_additive_l413
    (f := fun q => 1 / 2 * (dot (U.mulVec q) (M.mulVec (U.mulVec (unitVector i))) +
      dot (U.mulVec (unitVector i)) (M.mulVec (U.mulVec q))))
    (fun x y => by
      simp only [Matrix.mulVec_add, dot_eq_dotProduct_l413, add_dotProduct, dotProduct_add]
      ring)
    (fun c x => by
      simp only [Matrix.mulVec_smul, dot_eq_dotProduct_l413, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring) q

theorem fluxPolarizationVectorOf_linear_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (q : Vec d) (i : Fin d) :
    fluxPolarizationVectorOf J a z r 0 q i =
      ∑ j, q j * fluxPolarizationVectorOf J a z r 0 (unitVector j) i := by
  simp only [fluxPolarizationVectorOf_eq_of_quadratic_l413 hQ]
  exact eq_sum_mul_of_additive_l413
    (f := fun q => -(1 / 2) * (dot (V.mulVec (unitVector i)) (M.mulVec (U.mulVec q)) +
      dot (U.mulVec q) (M.mulVec (V.mulVec (unitVector i)))))
    (fun x y => by
      simp only [Matrix.mulVec_add, dot_eq_dotProduct_l413, add_dotProduct, dotProduct_add]
      ring)
    (fun c x => by
      simp only [Matrix.mulVec_smul, dot_eq_dotProduct_l413, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring) q

/-- `q·(polarization at q) = 2 J₁(0, q)` for a quadratic `J₁`. -/
theorem sum_mul_polarizationVectorOf_l413
    (hQ : ∀ p q, J a z r p q =
      1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)))
    (q : Vec d) :
    ∑ i, q i * polarizationVectorOf J a z r 0 q i = 2 * J a z r 0 q := by
  simp only [polarizationVectorOf_eq_of_quadratic_l413 hQ]
  have h : 1 / 2 * (dot (U.mulVec q) (M.mulVec (U.mulVec q)) +
      dot (U.mulVec q) (M.mulVec (U.mulVec q))) =
      ∑ j, q j * (1 / 2 * (dot (U.mulVec q) (M.mulVec (U.mulVec (unitVector j))) +
        dot (U.mulVec (unitVector j)) (M.mulVec (U.mulVec q)))) :=
    eq_sum_mul_of_additive_l413
      (f := fun y => 1 / 2 * (dot (U.mulVec q) (M.mulVec (U.mulVec y)) +
        dot (U.mulVec y) (M.mulVec (U.mulVec q))))
      (fun x y => by
        simp only [Matrix.mulVec_add, dot_eq_dotProduct_l413, add_dotProduct, dotProduct_add]
        ring)
      (fun c x => by
        simp only [Matrix.mulVec_smul, dot_eq_dotProduct_l413, smul_dotProduct,
          dotProduct_smul, smul_eq_mul]
        ring) q
  rw [hQ]
  simp only [Matrix.mulVec_zero, zero_add]
  linarith

end Polarization

section Quadratic

/-- `J₁` is quadratic in the loads (the fact used in Step 1, AKM 8836): almost surely, for every
center and radius `r > 0`, `J₁(Φ_{z,r}, p, q) = ½ (Vp + Uq)·M(Vp + Uq)`, by (4.8)
(`ae_J1Heat_eq_half_dot_inv`) and the linearity of the load `bᵢ = ∫ Φ_{z,r}(-p·aWᵢ + q·Wᵢ)`. -/
theorem ae_J1Heat_quadratic (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ (z : Vec d) (r : ℝ), 0 < r → ∃ V U M : Mat d, ∀ p q : Vec d,
      J1Heat a z r p q =
        1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q)) := by
  filter_upwards [ae_J1Heat_eq_half_dot_inv firstOrderLiouville hd hΛ hP S,
    ae_integrable_heatKernel_mul_euclideanSq_correctorColumn hd hΛ hP S] with a hF hW
  intro z r hr
  have hb := fun p q => (integrable_heatKernel_gram_load S a z hr (fun i => hW i z r hr) p q).2
  have hadd : ∀ (p₁ q₁ p₂ q₂ : Vec d) (i : Fin d),
      J1Load S a (heatKernel z r) (p₁ + p₂) (q₁ + q₂) i =
        J1Load S a (heatKernel z r) p₁ q₁ i + J1Load S a (heatKernel z r) p₂ q₂ i := by
    intro p₁ q₁ p₂ q₂ i
    simp only [J1Load]
    rw [← integral_add (hb p₁ q₁ i) (hb p₂ q₂ i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot_eq_dotProduct_l413, add_dotProduct]
    ring
  have hsmul : ∀ (t : ℝ) (p q : Vec d) (i : Fin d),
      J1Load S a (heatKernel z r) (t • p) (t • q) i = t * J1Load S a (heatKernel z r) p q i := by
    intro t p q i
    simp only [J1Load]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot_eq_dotProduct_l413, smul_dotProduct, smul_eq_mul]
    ring
  have hq : ∀ (q : Vec d) (i : Fin d), J1Load S a (heatKernel z r) 0 q i =
      ∑ k, q k * J1Load S a (heatKernel z r) 0 (unitVector k) i := fun q i =>
    eq_sum_mul_of_additive_l413 (f := fun q => J1Load S a (heatKernel z r) 0 q i)
      (fun x y => by simpa using hadd 0 x 0 y i) (fun c x => by simpa using hsmul c 0 x i) q
  have hp : ∀ (p : Vec d) (i : Fin d), J1Load S a (heatKernel z r) p 0 i =
      ∑ k, p k * J1Load S a (heatKernel z r) (unitVector k) 0 i := fun p i =>
    eq_sum_mul_of_additive_l413 (f := fun p => J1Load S a (heatKernel z r) p 0 i)
      (fun x y => by simpa using hadd x 0 y 0 i) (fun c x => by simpa using hsmul c x 0 i) p
  have hsplit : ∀ (p q : Vec d) (i : Fin d), J1Load S a (heatKernel z r) p q i =
      J1Load S a (heatKernel z r) p 0 i + J1Load S a (heatKernel z r) 0 q i := fun p q i => by
    simpa using hadd p 0 0 q i
  have hload : ∀ p q : Vec d, J1Load S a (heatKernel z r) p q =
      Matrix.mulVec (fun i k => J1Load S a (heatKernel z r) (unitVector k) 0 i) p +
        Matrix.mulVec (fun i k => J1Load S a (heatKernel z r) 0 (unitVector k) i) q := by
    intro p q
    funext i
    rw [hsplit, hp, hq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨fun i k => J1Load S a (heatKernel z r) (unitVector k) 0 i,
    fun i k => J1Load S a (heatKernel z r) 0 (unitVector k) i,
    (J1Gram S a (heatKernel z r))⁻¹, fun p q => ?_⟩
  rw [(hF z r hr p q).2, hload p q]

/-- A version `J` of `J₁` that is almost surely quadratic in the loads at every center and radius
`r > 0`. -/
def IsQuadraticInLoads (P : Measure (CoefficientField d Λ))
    (J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ) : Prop :=
  ∀ᵐ a ∂P, ∀ (z : Vec d) (r : ℝ), 0 < r → ∃ V U M : Mat d, ∀ p q : Vec d,
    J a z r p q = 1 / 2 * dot (V.mulVec p + U.mulVec q) (M.mulVec (V.mulVec p + U.mulVec q))

theorem isQuadraticInLoads_of_lawHypotheses (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}
    (hJ : IsBoundedJointVersion P J) : IsQuadraticInLoads P J := by
  filter_upwards [ae_J1Heat_quadratic hd hΛ hP S, hJ.2.2] with a ha hJa
  intro z r hr
  obtain ⟨V, U, M, h⟩ := ha z r hr
  exact ⟨V, U, M, fun p q => by rw [hJa]; exact h p q⟩

end Quadratic

section Expectations

variable {P : Measure (CoefficientField d Λ)}
  {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}

theorem integrable_of_boundedJointVersion_l413 [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (z : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) :
    Integrable (fun a => J a z r p q) P := by
  have hg : Measurable fun a : CoefficientField d Λ =>
      ((a, (z, r, p, q)) : CoefficientField d Λ × HeatObservationIndex d) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable fun a => J a z r p q := hJ.1.comp hg
  have hb : ∀ᵐ a ∂P, |J a z r p q| ≤ |Λ| * euclideanSq p + euclideanSq q := by
    filter_upwards [hJ.2.2] with a hJa
    rw [hJa z r p q]
    obtain ⟨h0, h1⟩ := J1Heat_nonneg_le a z hr p q
    rw [abs_of_nonneg h0]
    nlinarith [le_abs_self Λ, BaseExponent.euclideanSq_nonneg p]
  exact Integrable.of_bound hm.aestronglyMeasurable (|Λ| * euclideanSq p + euclideanSq q)
    (by filter_upwards [hb] with a ha; rwa [Real.norm_eq_abs])

theorem integrable_polarizationVectorOf_l413 [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (z : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) (i : Fin d) :
    Integrable (fun a => polarizationVectorOf J a z r p q i) P := by
  have hI := fun p q => integrable_of_boundedJointVersion_l413 hJ z hr p q
  simp only [polarizationVectorOf]
  exact (((hI _ _).sub (hI _ _)).sub (hI _ _)).const_mul 4

theorem integrable_fluxPolarizationVectorOf_l413 [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (z : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) (i : Fin d) :
    Integrable (fun a => fluxPolarizationVectorOf J a z r p q i) P := by
  have hI := fun p q => integrable_of_boundedJointVersion_l413 hJ z hr p q
  simp only [fluxPolarizationVectorOf]
  exact (((hI _ _).sub (hI _ _)).sub (hI _ _)).const_mul (-4)

/-- The matrix of `q ↦ E[∫ Φ_{z,r} ∇v(·, Φ_{z,r}, 0, q)]` (AKM 8838-8843), in the polarization
form (4.20): its columns are `E[polarizationVectorOf J · z r 0 eⱼ]`. Its inverse is `ā_{z,r}`. -/
def expectedGradMatrix (P : Measure (CoefficientField d Λ))
    (J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ) (z : Vec d) (r : ℝ) : Mat d :=
  fun i j => ∫ a, polarizationVectorOf J a z r 0 (unitVector j) i ∂P

/-- The matrix `b_{z,r}` of `q ↦ E[-D_p J₁(Φ_{z,r}, 0, q)]` (AKM 8843-8844), in the polarization
form (4.16): its columns are `E[fluxPolarizationVectorOf J · z r 0 eⱼ]`. -/
def expectedFluxMatrix (P : Measure (CoefficientField d Λ))
    (J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ) (z : Vec d) (r : ℝ) : Mat d :=
  fun i j => ∫ a, fluxPolarizationVectorOf J a z r 0 (unitVector j) i ∂P

/-- The matrix `a_{z,r} := b_{z,r} ā_{z,r}` of Step 1 (AKM 8845). -/
def lemma413Matrix (P : Measure (CoefficientField d Λ))
    (J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ) (z : Vec d) (r : ℝ) : Mat d :=
  expectedFluxMatrix P J z r * (expectedGradMatrix P J z r)⁻¹

theorem integral_polarizationVectorOf_eq_mulVec [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (q : Vec d) :
    (fun i => ∫ a, polarizationVectorOf J a z r 0 q i ∂P) =
      (expectedGradMatrix P J z r).mulVec q := by
  funext i
  have hlin : ∀ᵐ a ∂P, polarizationVectorOf J a z r 0 q i =
      ∑ j, q j * polarizationVectorOf J a z r 0 (unitVector j) i := by
    filter_upwards [hQ] with a ha
    obtain ⟨V, U, M, hVUM⟩ := ha z r hr
    exact polarizationVectorOf_linear_l413 hVUM q i
  rw [integral_congr_ae hlin, integral_finsetSum _ fun j _ =>
    (integrable_polarizationVectorOf_l413 hJ z hr 0 (unitVector j) i).const_mul _]
  simp only [integral_const_mul, Matrix.mulVec, dotProduct, expectedGradMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem integral_fluxPolarizationVectorOf_eq_mulVec [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (q : Vec d) :
    (fun i => ∫ a, fluxPolarizationVectorOf J a z r 0 q i ∂P) =
      (expectedFluxMatrix P J z r).mulVec q := by
  funext i
  have hlin : ∀ᵐ a ∂P, fluxPolarizationVectorOf J a z r 0 q i =
      ∑ j, q j * fluxPolarizationVectorOf J a z r 0 (unitVector j) i := by
    filter_upwards [hQ] with a ha
    obtain ⟨V, U, M, hVUM⟩ := ha z r hr
    exact fluxPolarizationVectorOf_linear_l413 hVUM q i
  rw [integral_congr_ae hlin, integral_finsetSum _ fun j _ =>
    (integrable_fluxPolarizationVectorOf_l413 hJ z hr 0 (unitVector j) i).const_mul _]
  simp only [integral_const_mul, Matrix.mulVec, dotProduct, expectedFluxMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- `q·ā_{z,r}⁻¹q = 2 E[J₁(Φ_{z,r}, 0, q)]`: the quadratic form of the expected gradient matrix. -/
theorem dot_expectedGradMatrix_mulVec [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (q : Vec d) :
    dot q ((expectedGradMatrix P J z r).mulVec q) = 2 * ∫ a, J a z r 0 q ∂P := by
  rw [← integral_polarizationVectorOf_eq_mulVec hJ hQ z hr q]
  have hae : ∀ᵐ a ∂P, ∑ i, q i * polarizationVectorOf J a z r 0 q i = 2 * J a z r 0 q := by
    filter_upwards [hQ] with a ha
    obtain ⟨V, U, M, hVUM⟩ := ha z r hr
    exact sum_mul_polarizationVectorOf_l413 hVUM q
  calc dot q (fun i => ∫ a, polarizationVectorOf J a z r 0 q i ∂P)
      = ∫ a, ∑ i, q i * polarizationVectorOf J a z r 0 q i ∂P := by
        rw [integral_finsetSum _ fun i _ =>
          (integrable_polarizationVectorOf_l413 hJ z hr 0 q i).const_mul _]
        simp only [dot, integral_const_mul]
    _ = ∫ a, 2 * J a z r 0 q ∂P := integral_congr_ae hae
    _ = 2 * ∫ a, J a z r 0 q ∂P := integral_const_mul _ _

/-- **Invertibility** (AKM 8836-8840): if `E[J₁(Φ_{z,r}, 0, q)] ≥ ¼ q·ā⁻¹q` (4.28), the matrix
of `q ↦ E[∫ Φ_{z,r} ∇v(·, Φ_{z,r}, 0, q)]` is invertible, and its inverse `ā_{z,r}` has norm at
most `2Λ`, since `q·ā_{z,r}⁻¹q = 2 E[J₁(Φ_{z,r}, 0, q)] ≥ |q|²/(2Λ)`. -/
theorem isUnit_det_expectedGradMatrix [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) {A : Mat d}
    (hA : HomogenizedMatrixBounds A Λ) (hsym : A.transpose = A) (hΛ : 0 < Λ) (z : Vec d)
    {r : ℝ} (hr : 0 < r)
    (h428 : ∀ q : Vec d, 1 / 4 * dot q (A⁻¹.mulVec q) ≤ ∫ a, J a z r 0 q ∂P) :
    IsUnit (expectedGradMatrix P J z r).det ∧ ∀ v : Vec d,
      euclideanNorm ((expectedGradMatrix P J z r)⁻¹.mulVec v) ≤ 2 * Λ * euclideanNorm v := by
  have hco : ∀ q : Vec d, (2 * Λ)⁻¹ * euclideanSq q ≤
      dot q ((expectedGradMatrix P J z r).mulVec q) := by
    intro q
    rw [dot_expectedGradMatrix_mulVec hJ hQ z hr q, inv_mul_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (h428 q) hΛ.le
    have h2 := euclideanSq_le_mul_dot_inv_mulVec hA hsym hΛ.le q
    nlinarith
  have hpos : 0 < (2 * Λ)⁻¹ := by positivity
  have hinj : Function.Injective (expectedGradMatrix P J z r).mulVec := by
    intro x y hxy
    have h0 : (expectedGradMatrix P J z r).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have h1 := hco (x - y)
    have hz : dot (x - y) (0 : Vec d) = 0 := by simp [dot]
    rw [h0, hz, ← mul_zero (2 * Λ)⁻¹] at h1
    have hs : euclideanSq (x - y) = 0 :=
      le_antisymm (le_of_mul_le_mul_left h1 hpos) (BaseExponent.euclideanSq_nonneg _)
    exact sub_eq_zero.mp (eq_zero_of_euclideanSq_eq_zero_l413 hs)
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj),
    fun v => ?_⟩
  have := euclideanNorm_inv_mulVec_le_of_coercive hpos hco v
  rwa [inv_inv] at this

/-- **(4.35)** (AKM 8829-8846): when the expected gradient matrix is invertible,
`E[∫ Φ_{z,r} a∇v(·, Φ_{z,r}, 0, q)] = a_{z,r} E[∫ Φ_{z,r} ∇v(·, Φ_{z,r}, 0, q)]` for every `q`,
that is `E[∫ Φ_{z,r}(a - a_{z,r})∇v(·, Φ_{z,r}, 0, q)] = 0`, the averages in the polarization
forms (4.16), (4.20). -/
theorem integral_flux_eq_lemma413Matrix_mulVec [IsProbabilityMeasure P]
    (hJ : IsBoundedJointVersion P J) (hQ : IsQuadraticInLoads P J) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (hdet : IsUnit (expectedGradMatrix P J z r).det) (q : Vec d) :
    (fun i => ∫ a, fluxPolarizationVectorOf J a z r 0 q i ∂P) =
      (lemma413Matrix P J z r).mulVec (fun i => ∫ a, polarizationVectorOf J a z r 0 q i ∂P) := by
  rw [integral_fluxPolarizationVectorOf_eq_mulVec hJ hQ z hr q,
    integral_polarizationVectorOf_eq_mulVec hJ hQ z hr q, lemma413Matrix, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

end Expectations

section Estimate436

theorem euclideanSq_smul_l413 (c : ℝ) (x : Vec d) :
    euclideanSq (c • x) = c ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot_eq_dotProduct_l413, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem euclideanSq_zero_l413 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]

theorem euclideanSq_add_le_l413 (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  have h := BaseExponent.euclideanSq_nonneg (x - y)
  simp only [euclideanSq, dot_eq_dotProduct_l413, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub] at h ⊢
  linarith

variable {P : Measure (CoefficientField d Λ)}
  {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}

/-- The entries of `ā_{z,r}⁻¹` are within `12E` of those of `ā⁻¹` when `E[J₁]` is within
`E(|p|² + |q|²)` of `½ p·āp + ½ q·ā⁻¹q - p·q` (fill: polarization of that bound). -/
theorem abs_expectedGradMatrix_sub_le [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    {A : Mat d} (hsym : A.transpose = A) (z : Vec d) {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (herr : ∀ p q : Vec d, |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤
      E * (euclideanSq p + euclideanSq q)) (i j : Fin d) :
    |expectedGradMatrix P J z r i j - A⁻¹ i j| ≤ 12 * E := by
  have hI := fun p q => integrable_of_boundedJointVersion_l413 hJ z hr p q
  have hsplit : expectedGradMatrix P J z r i j =
      4 * (∫ a, J a z r ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • (unitVector j + unitVector i)) ∂P -
        ∫ a, J a z r ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • unitVector j) ∂P -
        ∫ a, J a z r 0 ((1 / 2 : ℝ) • unitVector i) ∂P) := by
    simp only [expectedGradMatrix, polarizationVectorOf]
    rw [integral_const_mul, integral_sub, integral_sub]
    all_goals first | exact hI _ _ | exact (hI _ _).sub (hI _ _)
  have hAinv : A⁻¹ j i = A⁻¹ i j := by
    have h := congrFun (congrFun
      (show A⁻¹.transpose = A⁻¹ by rw [Matrix.transpose_nonsing_inv, hsym]) i) j
    simp only [Matrix.transpose_apply] at h
    exact h
  have htarget : A⁻¹ i j =
      4 * (homogenizedJ1 A ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • (unitVector j + unitVector i)) -
        homogenizedJ1 A ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • unitVector j) -
        homogenizedJ1 A 0 ((1 / 2 : ℝ) • unitVector i)) := by
    simp only [homogenizedJ1, smul_zero, Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_add,
      dot_eq_dotProduct_l413, zero_dotProduct, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, unitVector_dotProduct_mulVec_l413]
    rw [hAinv]
    ring
  have hE1 : ∀ p q : Vec d, euclideanSq p + euclideanSq q ≤ 1 →
      |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤ E :=
    fun p q h => (herr p q).trans (mul_le_of_le_one_right hE h)
  have e1 := hE1 ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • (unitVector j + unitVector i)) (by
    rw [smul_zero, euclideanSq_zero_l413, euclideanSq_smul_l413]
    have := euclideanSq_add_le_l413 (unitVector j : Vec d) (unitVector i)
    rw [euclideanSq_unitVector, euclideanSq_unitVector] at this
    nlinarith)
  have e2 := hE1 ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • unitVector j) (by
    rw [smul_zero, euclideanSq_zero_l413, euclideanSq_smul_l413, euclideanSq_unitVector]
    norm_num)
  have e3 := hE1 0 ((1 / 2 : ℝ) • unitVector i) (by
    rw [euclideanSq_zero_l413, euclideanSq_smul_l413, euclideanSq_unitVector]
    norm_num)
  rw [hsplit, htarget]
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- The entries of `b_{z,r}` are within `12E` of those of the identity under the same bound
(fill: polarization, `½ p·āp + ½ q·ā⁻¹q - p·q` has mixed part `-p·q`). -/
theorem abs_expectedFluxMatrix_sub_le [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    {A : Mat d} (z : Vec d) {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (herr : ∀ p q : Vec d, |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤
      E * (euclideanSq p + euclideanSq q)) (i j : Fin d) :
    |expectedFluxMatrix P J z r i j - (1 : Mat d) i j| ≤ 12 * E := by
  have hI := fun p q => integrable_of_boundedJointVersion_l413 hJ z hr p q
  have hsplit : expectedFluxMatrix P J z r i j =
      -4 * (∫ a, J a z r ((1 / 2 : ℝ) • (0 + unitVector i)) ((1 / 2 : ℝ) • unitVector j) ∂P -
        ∫ a, J a z r ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • unitVector j) ∂P -
        ∫ a, J a z r ((1 / 2 : ℝ) • unitVector i) 0 ∂P) := by
    simp only [expectedFluxMatrix, fluxPolarizationVectorOf]
    rw [integral_const_mul, integral_sub, integral_sub]
    all_goals first | exact hI _ _ | exact (hI _ _).sub (hI _ _)
  have htarget : (1 : Mat d) i j =
      -4 * (homogenizedJ1 A ((1 / 2 : ℝ) • (0 + unitVector i)) ((1 / 2 : ℝ) • unitVector j) -
        homogenizedJ1 A ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • unitVector j) -
        homogenizedJ1 A ((1 / 2 : ℝ) • unitVector i) 0) := by
    simp only [homogenizedJ1, smul_zero, zero_add, Matrix.mulVec_zero, Matrix.mulVec_smul,
      dot_eq_dotProduct_l413, zero_dotProduct, dotProduct_zero, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, unitVector_dotProduct_unitVector_l413]
    ring
  have hE1 : ∀ p q : Vec d, euclideanSq p + euclideanSq q ≤ 1 →
      |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤ E :=
    fun p q h => (herr p q).trans (mul_le_of_le_one_right hE h)
  have e1 := hE1 ((1 / 2 : ℝ) • (0 + unitVector i)) ((1 / 2 : ℝ) • unitVector j) (by
    rw [zero_add, euclideanSq_smul_l413, euclideanSq_smul_l413, euclideanSq_unitVector,
      euclideanSq_unitVector]
    norm_num)
  have e2 := hE1 ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • unitVector j) (by
    rw [smul_zero, euclideanSq_zero_l413, euclideanSq_smul_l413, euclideanSq_unitVector]
    norm_num)
  have e3 := hE1 ((1 / 2 : ℝ) • unitVector i) 0 (by
    rw [euclideanSq_zero_l413, euclideanSq_smul_l413, euclideanSq_unitVector]
    norm_num)
  rw [hsplit, htarget]
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **(4.36) at a scale** (AKM 8847-8848; fill: the printed proof gives no argument here). Under
(4.28) and `|E[J₁(Φ_{z,r}, p, q)] - (½ p·āp + ½ q·ā⁻¹q - p·q)| ≤ E(|p|² + |q|²)`,
`|(a_{z,r} - ā)v| ≤ 24 d Λ(1 + Λ) E |v|`, from `a_{z,r} - ā = (b_{z,r} - 1)ā_{z,r} +
ā_{z,r}(ā⁻¹ - ā_{z,r}⁻¹)ā` and the entry bounds. -/
theorem lemma413Matrix_sub_le [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    (hQ : IsQuadraticInLoads P J) {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hsym : A.transpose = A) (hΛ : 1 ≤ Λ) (z : Vec d) {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (h428 : ∀ q : Vec d, 1 / 4 * dot q (A⁻¹.mulVec q) ≤ ∫ a, J a z r 0 q ∂P)
    (herr : ∀ p q : Vec d, |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤
      E * (euclideanSq p + euclideanSq q)) (v : Vec d) :
    euclideanNorm ((lemma413Matrix P J z r - A).mulVec v) ≤
      24 * d * Λ * (1 + Λ) * E * euclideanNorm v := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨hdet, hGinv⟩ := isUnit_det_expectedGradMatrix hJ hQ hA hsym hΛ0 z hr h428
  have hAdet : IsUnit A.det := BaseExponent.isUnit_det_of_coercive fun ξ => (hA ξ).1
  have hη : 0 ≤ Real.sqrt d * (12 * E) := by positivity
  have hcolG : ∀ j, euclideanNorm (A⁻¹.mulVec (unitVector j) -
      (expectedGradMatrix P J z r).mulVec (unitVector j)) ≤ Real.sqrt d * (12 * E) := fun j =>
    euclideanNorm_le_of_abs_le_l413 (by positivity) fun i => by
      simp only [Pi.sub_apply, mulVec_unitVector_apply_l413]
      rw [abs_sub_comm]
      exact abs_expectedGradMatrix_sub_le hJ hsym z hr hE herr i j
  have hcolF : ∀ j, euclideanNorm ((expectedFluxMatrix P J z r).mulVec (unitVector j) -
      (1 : Mat d).mulVec (unitVector j)) ≤ Real.sqrt d * (12 * E) := fun j =>
    euclideanNorm_le_of_abs_le_l413 (by positivity) fun i => by
      simp only [Pi.sub_apply, mulVec_unitVector_apply_l413]
      exact abs_expectedFluxMatrix_sub_le hJ z hr hE herr i j
  have hG' := euclideanNorm_sub_mulVec_le_of_columns hη hcolG
  have hF' := euclideanNorm_sub_mulVec_le_of_columns hη hcolF
  set G := expectedGradMatrix P J z r with hGdef
  set F := expectedFluxMatrix P J z r with hFdef
  have hM : F * G⁻¹ - A = (F - 1) * G⁻¹ + G⁻¹ * (A⁻¹ - G) * A := by
    rw [sub_mul F 1 G⁻¹, one_mul, mul_sub G⁻¹ A⁻¹ G, sub_mul (G⁻¹ * A⁻¹) (G⁻¹ * G) A,
      mul_assoc G⁻¹ A⁻¹ A, Matrix.nonsing_inv_mul A hAdet, mul_one,
      Matrix.nonsing_inv_mul G hdet, one_mul]
    abel
  have hv : (lemma413Matrix P J z r - A).mulVec v =
      (F - 1).mulVec (G⁻¹.mulVec v) + G⁻¹.mulVec ((A⁻¹ - G).mulVec (A.mulVec v)) := by
    rw [show lemma413Matrix P J z r = F * G⁻¹ from rfl, hM]
    simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hAv := euclideanNorm_homogenized_mulVec_le hsym hA hΛ0.le v
  have hs : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  rw [hv]
  calc _ ≤ euclideanNorm ((F - 1).mulVec (G⁻¹.mulVec v)) +
        euclideanNorm (G⁻¹.mulVec ((A⁻¹ - G).mulVec (A.mulVec v))) := euclideanNorm_add_le _ _
    _ ≤ Real.sqrt d * (Real.sqrt d * (12 * E)) * (2 * Λ * euclideanNorm v) +
        2 * Λ * (Real.sqrt d * (Real.sqrt d * (12 * E)) * (Λ * euclideanNorm v)) :=
      add_le_add ((hF' _).trans (mul_le_mul_of_nonneg_left (hGinv v) (by positivity)))
        ((hGinv _).trans (mul_le_mul_of_nonneg_left ((hG' _).trans
          (mul_le_mul_of_nonneg_left hAv (by positivity))) (by positivity)))
    _ = 24 * d * Λ * (1 + Λ) * E * euclideanNorm v := by
      linear_combination (24 * Λ * (1 + Λ) * E * euclideanNorm v) * hs

/-- **Lemma 4.13, Step 1** (AKM 8829-8848): with the random scale `X = O_τ(C')` of Proposition 4.3
above which `|J₁ - (½ p·āp + ½ q·ā⁻¹q - p·q)| ≤ 7C r^{-μ}(|p|² + |q|²)`, there is a deterministic
`r₀ ≥ 1` such that for every `z` and `r ≥ r₀`: the matrix of `q ↦ E[∫ Φ_{z,r} ∇v(·, Φ_{z,r}, 0, q)]`
is invertible (by (4.28)); (4.35) holds for `a_{z,r} := b_{z,r} ā_{z,r}`; and (4.36)
`|a_{z,r} - ā| ≤ C r^{-ε}` with `ε = min(μ, 1)` (fill: from the same bound, as (4.28)). -/
theorem lemma_4_13_step_1 [IsProbabilityMeasure P] (hJ : IsBoundedJointVersion P J)
    (hQ : IsQuadraticInLoads P J) {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hsym : A.transpose = A) (hΛ : 1 ≤ Λ) {X : CoefficientField d Λ → Vec d → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ a z, 0 ≤ X a z) {τ C' C μ : ℝ}
    (hX : ∀ z, OsBound P (fun a => X a z) τ C') (hC : 0 ≤ C) (hC' : 0 ≤ C') (hμ : 0 < μ)
    (hgood : ∀ z, ∀ᵐ a ∂P, ∀ r : ℝ, X a z ≤ r → ∀ p q : Vec d,
      |J1Heat a z r p q - homogenizedJ1 A p q| ≤
        7 * (C * r ^ (-μ)) * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (z : Vec d) (r : ℝ), r₀ ≤ r →
      IsUnit (expectedGradMatrix P J z r).det ∧
      (∀ q : Vec d, (fun i => ∫ a, fluxPolarizationVectorOf J a z r 0 q i ∂P) =
        (lemma413Matrix P J z r).mulVec (fun i => ∫ a, polarizationVectorOf J a z r 0 q i ∂P)) ∧
      ∀ v : Vec d, euclideanNorm ((lemma413Matrix P J z r - A).mulVec v) ≤
        24 * d * Λ * (1 + Λ) * (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') *
          r ^ (-min μ 1) * euclideanNorm v := by
  obtain ⟨r₀, hr₀, h428⟩ := exists_scale_expected_J_ge hJ hA hsym hΛ hXm hX0 hX hC hC' hμ hgood
  refine ⟨r₀, hr₀, fun z r hr => ?_⟩
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hΛ0 : 0 < Λ := by linarith
  have hB : 0 ≤ (|Λ| + Λ + 2) * momentConstant τ * C' := by
    have := momentConstant_pos τ
    positivity
  have hE0 : 0 ≤ 7 * C * r ^ (-μ) + (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹ := by
    have := Real.rpow_nonneg hr0.le (-μ)
    positivity
  have herr := fun p q =>
    abs_integral_J_sub_homogenizedJ1_le_rpow hJ hA hΛ0.le hXm hX0 hX hC hgood z hr0 p q
  have h428' : ∀ q : Vec d, 1 / 4 * dot q (A⁻¹.mulVec q) ≤ ∫ a, J a z r 0 q ∂P :=
    fun q => (h428 z r hr 0 q).2
  have hdet := (isUnit_det_expectedGradMatrix hJ hQ hA hsym hΛ0 z hr0 h428').1
  refine ⟨hdet, integral_flux_eq_lemma413Matrix_mulVec hJ hQ z hr0 hdet, fun v => ?_⟩
  refine (lemma413Matrix_sub_le hJ hQ hA hsym hΛ z hr0 hE0 h428' herr v).trans ?_
  have h1 : r ^ (-μ) ≤ r ^ (-min μ 1) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_left _ _))
  have h2 : r⁻¹ ≤ r ^ (-min μ 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_right _ _))
  have hEle : 7 * C * r ^ (-μ) + (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹ ≤
      (7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') * r ^ (-min μ 1) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 7 * C)
    have := mul_le_mul_of_nonneg_left h2 hB
    linarith
  have hK : (0 : ℝ) ≤ 24 * d * Λ * (1 + Λ) := by positivity
  have hv0 := euclideanNorm_nonneg v
  calc 24 * d * Λ * (1 + Λ) * (7 * C * r ^ (-μ) +
        (|Λ| + Λ + 2) * momentConstant τ * C' * r⁻¹) * euclideanNorm v
      ≤ 24 * d * Λ * (1 + Λ) * ((7 * C + (|Λ| + Λ + 2) * momentConstant τ * C') *
          r ^ (-min μ 1)) * euclideanNorm v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEle hK) hv0
    _ = _ := by ring

end Estimate436

end QSH
