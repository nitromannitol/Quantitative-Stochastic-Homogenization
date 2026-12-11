import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.AppE.LemmaE8Interfaces

/-!
# Lemma E.8 for `d = 0`

Armstrong–Kuusi–Mourrat, Appendix E, Lemma E.8 (statement AKM.txt 30603–30660, proof
30655–30750), in the separate case `d = 0`: the print works in `ℝ^d`, `d ≥ 1`, where ellipticity
forces `Λ ≥ 1` (the library route `lemma_E_8_pos` takes `0 < d`, `1 ⩽ Λ`); at `d = 0` every `Λ`
is allowed. Here `ℝ^0` is a single point carrying the unit Dirac mass,
so the solution of (E.27) is the constant `u = 1` with `∇u = 0`: the equation reduces to
`∂ₜu = 0`, the mass (E.29) is `1`, the bounds (E.30)–(E.31) hold with `C = 1` (both
`t^{-d/2}` and the Gaussian factor are `1`, and `∇u = 0`), and (E.33) is `f(0) = f(y)`.

* `volume_eq_dirac_zero_dim`: the volume of `Vec 0` is the Dirac mass at `0`.
* `oneParH1`: the constant `1` as a function of `H¹_par(I × U)`, `U ⊆ ℝ^0`, `|I| < ∞`.
* `oneParH1_isParabolicSolution`: it solves `(∂ₜ - ∇·a∇)u = 0` weakly (integration by parts in
  time, `∫ ∂ₜφ = 0`).
* `lemma_E_8_zero`: `lemmaE8_statement 0 Λ`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

namespace E8Zero

/-- The volume of `ℝ^0 = Vec 0` is the Dirac mass at its only point. -/
theorem volume_eq_dirac_zero_dim : (volume : Measure (Vec 0)) = Measure.dirac 0 := by
  rw [MeasureTheory.volume_pi]
  exact Measure.pi_of_empty _ _

theorem isFiniteMeasure_volume_zero_dim : IsFiniteMeasure (volume : Measure (Vec 0)) := by
  rw [volume_eq_dirac_zero_dim]
  infer_instance

/-- The cylinder `U × I` of `ℝ^0 × ℝ` has finite measure when `|I| < ∞`. -/
theorem volume_prod_lt_top_zero_dim (U : Set (Vec 0)) {I : Set ℝ} (hI : volume I ≠ ⊤) :
    volume (U ×ˢ I) < ⊤ := by
  have := isFiniteMeasure_volume_zero_dim
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) hI.lt_top

/-- **The constant `1` in `H¹_par(I × U)`** for `U ⊆ ℝ^0` and a time interval of finite length,
with spatial gradient `0` (the gradient conditions are empty in `ℝ^0`). -/
def oneParH1 (U : Set (Vec 0)) (I : Set ℝ) (hI : volume I ≠ ⊤) : PDE.ParH1Function U I where
  toFun := fun _ => 1
  grad := fun _ => 0
  memL2 := by
    have : IsFiniteMeasure (volume.restrict (U ×ˢ I)) :=
      isFiniteMeasure_restrict.2 (volume_prod_lt_top_zero_dim U hI).ne
    exact memLp_const 1
  gradMemL2 := fun i => i.elim0
  sliceWeakGradient := Eventually.of_forall fun _ i => i.elim0
  sliceL2loc := fun _ _ _ _ _ => by
    have := isFiniteMeasure_volume_zero_dim
    exact memLp_const 1
  weakCont := fun ψ _ => by
    show ContinuousOn (fun _ => ∫ x in U, 1 * ψ x) I
    exact continuousOn_const

theorem oneParH1_toFun (U : Set (Vec 0)) (I : Set ℝ) (hI : volume I ≠ ⊤) :
    (oneParH1 U I hI).toFun = fun _ => 1 := rfl

theorem oneParH1_grad (U : Set (Vec 0)) (I : Set ℝ) (hI : volume I ≠ ⊤) :
    (oneParH1 U I hI).grad = fun _ => 0 := rfl

/-- **The constant `1` solves `(∂ₜ - ∇·a∇)u = 0` in `I × U`, `U ⊆ ℝ^0`.** The flux `a∇u` lies in
`ℝ^0`, so the weak formulation reduces to `∫ ∂ₜφ = 0` for a `C¹` test function `φ` with compact
support, which is integration by parts in the direction `(0, 1)`. -/
theorem oneParH1_isParabolicSolution {Λ : ℝ} (a : CoefficientField 0 Λ) (U : Set (Vec 0))
    {I : Set ℝ} (hI : volume I ≠ ⊤) :
    IsParabolicSolution a U I (oneParH1 U I hI) (fun _ => 0) := by
  intro φ
  have hdot : ∀ v w : Vec 0, dot v w = 0 := fun v w => by simp [dot]
  have hcont : Continuous (fun z => fderiv ℝ φ.toFun z ((0 : Vec 0), (1 : ℝ))) :=
    (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (fun z => fderiv ℝ φ.toFun z ((0 : Vec 0), (1 : ℝ))) :=
    φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _
  have hint : Integrable (fun z => fderiv ℝ φ.toFun z ((0 : Vec 0), (1 : ℝ))) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hφint : Integrable φ.toFun :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  simp only [oneParH1_toFun, oneParH1_grad, PDE.parTimeDeriv, one_mul, hdot, add_zero]
  refine ⟨hint.neg.integrableOn, ?_⟩
  rw [integral_neg, neg_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero ?_]
  · rw [Measure.volume_eq_prod] at hint hφint ⊢
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable_aux1
      (μ := (volume : Measure (Vec 0))) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := fun _ : Vec 0 × ℝ => (1 : ℝ)) (f' := fun _ => 0) (g := φ.toFun)
      (g' := fun z => fderiv ℝ φ.toFun z ((0 : Vec 0), (1 : ℝ)))
      (by simp) (by simpa using hint) (by simpa using hφint)
      (fun z _ => by
        simpa using (hasFDerivAt_const (1 : ℝ) z).hasLineDerivAt ((0 : Vec 0), (1 : ℝ)))
      (fun z _ => (φ.contDiff.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt _)
    simpa using h
  · intro z hz
    have hz' : z ∉ tsupport φ.toFun := fun h =>
      hz ⟨(φ.tsupport_subset h).1, interior_subset (φ.tsupport_subset h).2⟩
    have h0 : fderiv ℝ φ.toFun z = 0 :=
      Function.notMem_support.mp fun h => hz' (support_fderiv_subset ℝ h)
    simp [h0]

/-- On `ℝ^0`, `∫ 1 · g = g(y)` for every point `y` (there is only one). -/
theorem integral_one_mul_zero_dim (g : Vec 0 → ℝ) (y : Vec 0) (t : ℝ) :
    ∫ x, (fun _ : Vec 0 × ℝ => (1 : ℝ)) (x, t) * g x = g y := by
  rw [volume_eq_dirac_zero_dim, integral_dirac, Subsingleton.elim y 0]
  simp

end E8Zero

open E8Zero

/-- **Lemma E.8 for `d = 0`** (statement AKM.txt 30603–30660, proof 30655–30750). FORM (forced,
ruling E8-d0): the print works in `ℝ^d`, `d ≥ 1`, where ellipticity forces `Λ ≥ 1` (the library
route `lemma_E_8_pos` takes `0 < d`, `1 ⩽ Λ`); at `d = 0` every `Λ` is allowed. It is the
separate case of `ℝ^0`, a single point with the unit Dirac mass.
Filled gap: the solution of (E.27) is `u = 1`, `∇u = 0`, a weak solution on every cylinder
(`oneParH1_isParabolicSolution`); (E.28) holds with the same constant function of `H¹_par` and
`β = 1/2` (a constant has Hölder seminorm `0`); (E.29) is the unit mass of the point; (E.30)
and (E.31) hold with `C(α) = 1`, since `t^{-0/2} = 1`, `|x - y|² = 0` and `∇u = 0`; (E.33) is
`∫ u(t, ·) f = f(0) = f(y)` for every `t > 0`. -/
theorem lemma_E_8_zero (Λ : ℝ) : lemmaE8_statement 0 Λ := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ => 1, fun a y => ?_⟩
  refine ⟨fun _ => 1, fun _ => 0, fun _ _ => zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (E.27): the equation on every cylinder
    intro R _ t₀ t₁ _ _
    exact ⟨oneParH1 _ _ measure_Icc_lt_top.ne, fun _ _ => ⟨rfl, rfl⟩,
      oneParH1_isParabolicSolution a _ _⟩
  · -- (E.27): the initial value `δ_y`
    intro φ _ _
    exact tendsto_const_nhds.congr fun t => (integral_one_mul_zero_dim φ y t).symm
  · -- the gradient of every slice (no coordinates in `ℝ^0`)
    intro _ _ i
    exact i.elim0
  · -- (E.28)
    intro ε _
    refine ⟨fun R _ t₀ t₁ _ _ => ⟨oneParH1 _ _ measure_Icc_lt_top.ne, fun _ _ => ⟨rfl, rfl⟩⟩,
      fun R _ t₁ _ => ⟨oneParH1 _ _ measure_Ioc_lt_top.ne, fun _ _ => ⟨rfl, rfl⟩⟩,
      continuousOn_const, ?_⟩
    unfold parabolicHolderNorm parabolicHolderSeminorm
    refine lt_of_le_of_lt (add_le_add (iSup₂_le fun z _ => ?_)
      (iSup₂_le fun z _ => iSup₂_le fun w _ => ?_)) (?_ : (1 : ℝ≥0∞) + 0 < ⊤)
    · simp
    · simp
    · simp
  · -- (E.29)–(E.31)
    intro t ht
    refine ⟨?_, fun α _ x => ⟨?_, fun r _ => ?_⟩⟩
    · rw [volume_eq_dirac_zero_dim, lintegral_dirac]
      simp
    · simp [euclideanSq, dot]
    · have h0 : normalizedLqNorm (ball x r) 2
          (fun w => ENNReal.ofReal (euclideanNorm ((fun _ : Vec 0 × ℝ => (0 : Vec 0)) (w, t)))) =
            0 := by
        simp [normalizedLqNorm, euclideanNorm, euclideanSq, dot]
      rw [h0, mul_zero]
      exact zero_le
  · -- (E.32)–(E.33)
    intro f _ _ _ _ _
    exact tendsto_const_nhds.congr fun t => (integral_one_mul_zero_dim f y t).symm

end QSH
