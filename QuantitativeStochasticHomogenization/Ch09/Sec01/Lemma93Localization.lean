import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalCoefficientRepresentative

/-!
# Lemma 9.3: the modified coefficient field and the measurability of `P_{x',r}`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3 (AKM.txt 21712-21725). For `x' ∈ ℝ^d` and `r ≥ 1` the
book defines the modified coefficient field `a_{x',r} := a 1_{x'+2r□₀} + Id 1_{ℝ^d \ (x'+2r□₀)}`
and its parabolic Green function `P_{x',r}`, and says: "It is clear that `P_{x',r}(t, x, y)` is an
`F(x' + 2r□₀)`-measurable random variable".

Here `modifiedField` is `a_{x',r}` for any measurable set `U` in place of `x' + 2r□₀`;
`measurable_modifiedField` proves that `a ↦ a_{x',r}` is `F(B)`-measurable for every ball `B ⊇ U`
(the test integrals of `a_{x',r}` are those of `a` against `1_U u`, plus a constant), and
`measurable_modifiedField_comp` gives the book's sentence for `P_{x',r} = G(a_{x',r})` and its
`y`-gradient, jointly in `(a, y)`, from the joint measurability of `G` and `DyG` assumed in
`lemma_9_3_statement`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open Classical in
/-- **The modified coefficient field** `a_{x',r} = a 1_U + Id 1_{ℝ^d \ U}` of the proof of
Lemma 9.3 (AKM.txt 21719-21721, with `U = x' + 2r□₀`), for a measurable set `U`. -/
def modifiedField (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (a : CoefficientField d Λ) : CoefficientField d Λ where
  field := fun x => if x ∈ U then a.field x else 1
  locally_integrable := fun i j => by
    have h1 : LocallyIntegrable (fun x => U.indicator (fun x => a.field x i j) x) volume :=
      (a.locally_integrable i j).indicator hU
    have h2 : LocallyIntegrable (fun x => Uᶜ.indicator (fun _ => (1 : Mat d) i j) x) volume :=
      (locallyIntegrable_const _).indicator hU.compl
    refine (h1.add h2).congr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  symmetric := fun x => by
    by_cases hx : x ∈ U
    · simp only [hx, ↓reduceIte]; exact a.symmetric x
    · simp only [hx, ↓reduceIte]; exact Matrix.transpose_one
  elliptic := fun x ξ => by
    by_cases hx : x ∈ U
    · simp only [hx, ↓reduceIte]; exact a.elliptic x ξ
    · simp only [hx, ↓reduceIte, Matrix.one_mulVec]
      refine ⟨le_refl _, ?_⟩
      have h0 : 0 ≤ dot ξ ξ := Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
      show dot ξ ξ ≤ Λ * dot ξ ξ
      nlinarith

theorem modifiedField_apply_of_mem (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (a : CoefficientField d Λ) {x : Vec d} (hx : x ∈ U) :
    (modifiedField hΛ hU a).field x = a.field x := by
  simp [modifiedField, hx]

theorem modifiedField_apply_of_not_mem (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (a : CoefficientField d Λ) {x : Vec d} (hx : x ∉ U) :
    (modifiedField hΛ hU a).field x = 1 := by
  simp [modifiedField, hx]

/-- The test integrals of `a_{x',r}` split into the part on `U` and a constant. -/
theorem testIntegral_modifiedField (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : MeasurableSet U)
    (a : CoefficientField d Λ) (u : SmoothCompactTest d) (i j : Fin d) :
    testIntegral (modifiedField hΛ hU a) u i j =
      (∫ x in U, u x * a.field x i j) + ∫ x in Uᶜ, u x * (1 : Mat d) i j := by
  have hu : Integrable (fun x => u x * (modifiedField hΛ hU a).field x i j) volume := by
    have hc : Continuous u.toFun := u.smooth.continuous
    exact ((modifiedField hΛ hU a).locally_integrable i j).integrable_smul_left_of_hasCompactSupport
      hc u.compact |>.congr (Filter.Eventually.of_forall fun x => by simp [smul_eq_mul])
  unfold testIntegral
  rw [← integral_add_compl hU hu]
  congr 1
  · refine setIntegral_congr_fun hU fun x hx => ?_
    rw [modifiedField_apply_of_mem hΛ hU a hx]
  · refine setIntegral_congr_fun hU.compl fun x hx => ?_
    rw [modifiedField_apply_of_not_mem hΛ hU a hx]

/-- **`a ↦ a_{x',r}` is `F(B)`-measurable** for every ball `B ⊇ U` (the book's "It is clear that
`P_{x',r}(t, x, y)` is an `F(x' + 2r□₀)`-measurable random variable", AKM.txt 21723-21725, for
the field itself). -/
theorem measurable_modifiedField (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : MeasurableSet U)
    {z : Vec d} {T : ℝ} (hUB : U ⊆ ball z T) :
    @Measurable (CoefficientField d Λ) (CoefficientField d Λ) (localSigma (ball z T)) _
      (modifiedField hΛ hU) := by
  rw [measurable_iff_comap_le]
  simp only [instMeasurableSpaceCoefficientField, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  refine iSup_le fun u => iSup_le fun i => iSup_le fun j => ?_
  rw [← measurable_iff_comap_le]
  show Measurable[localSigma (ball z T)] fun a => testIntegral (modifiedField hΛ hU a) u i j
  have hg : Integrable (U.indicator u.toFun) (ballMeasure z T) :=
    ((u.smooth.continuous.integrable_of_hasCompactSupport u.compact).indicator hU).restrict
  have heq : (fun a : CoefficientField d Λ => testIntegral (modifiedField hΛ hU a) u i j) =
      fun a => (∫ x in ball z T, U.indicator u.toFun x * a x i j) +
        ∫ x in Uᶜ, u x * (1 : Mat d) i j := by
    funext a
    rw [testIntegral_modifiedField]
    congr 1
    have : (fun x => U.indicator u.toFun x * a x i j) =
        U.indicator (fun x => u x * a.field x i j) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx]
    rw [this, setIntegral_indicator hU, inter_eq_right.mpr hUB]
  rw [heq]
  exact (measurable_setIntegral_mul_coefficient z T hg i j).add_const _

/-- **`(a, y) ↦ F(a_{x',r}, t, x, y)` is `F(B) ⊗ Borel`-measurable** for every family `F` jointly
measurable in `(a, t, x, y)` and every ball `B ⊇ U` (AKM.txt 21723-21725, for `P_{x',r}` and its
`y`-gradient: `F = G` or `F = DyG`). -/
theorem measurable_modifiedField_comp {β : Type*} [MeasurableSpace β] (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {z : Vec d} {T : ℝ} (hUB : U ⊆ ball z T)
    {F : CoefficientField d Λ → ℝ → Vec d → Vec d → β}
    (hF : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2)) (t : ℝ) (x : Vec d) :
    Measurable[(localSigma (ball z T)).prod inferInstance]
      (fun p : CoefficientField d Λ × Vec d => F (modifiedField hΛ hU p.1) t x p.2) := by
  have h1 : Measurable[(localSigma (ball z T)).prod inferInstance]
      (fun p : CoefficientField d Λ × Vec d => modifiedField hΛ hU p.1) :=
    (measurable_modifiedField hΛ hU hUB).comp (@measurable_fst _ _ (localSigma (ball z T)) _)
  have h2 : Measurable[(localSigma (ball z T)).prod inferInstance]
      (fun p : CoefficientField d Λ × Vec d =>
        (modifiedField hΛ hU p.1, t, x, p.2)) :=
    h1.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (@measurable_snd _ _ (localSigma (ball z T)) _)))
  exact hF.comp h2

end QSH
