import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Of
import QuantitativeStochasticHomogenization.AppE.GreenSemigroup
import QuantitativeStochasticHomogenization.AppE.GreenUniqueness

/-!
# Bridges from Theorem 8.20 to `greenScale_8_76` (library lemmas, in our own terms)

`greenScale_8_76` (Lemma918Of.lean) is the form (8.76) of Theorem 8.20 takes for the data of
Section 9.2. Team B's `theorem_8_20_statement` has, besides the data, the hypotheses
* `∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)` and the slice weak gradient of
  `x ↦ Pg a t x y` at every `t > 0` (B4: `green_hypotheses_of_data`);
* the semigroup property with the integrability of `z ↦ P(t, x, z)P(s, z, y)` (B2:
  `green_semigroup_integrable`);
* the Nash–Aronson bound (8.47) with a constant function `CA` chosen before the coefficient field
  (B3: `green_gaussian_bound`, from Proposition E.1 and the uniqueness of the Green function);
* `1 < Λ`: the case `Λ = 1` is separate (B5): every coefficient field is the identity
  (`coefficientField_one_eq`), `ā = Id` (`homogenizedMatrix_eq_one`), `P̄ = Φ`
  (`homogenizedHeatKernel_one`), and, once the standard heat kernel is known to be the Green
  function of the identity (`heatKernelIsGreen_statement`, proved as `heatKernelIsGreen` in
  `HeatKernelGreen.lean`), `G a = P̄` and (8.76) holds with
  `Y ≡ 0` (`greenScale_8_76_one`).

The statements carry the quantifiers of team B's predicates (`HasGreenSemigroupProperty`,
`IsNashAronsonBounded` with `gaussianDecay α t v = t^{-d/2} exp(-(α|v|²)/(4t))`), written out, so
that the wrap is a rewriting once their definitions land.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lemma918Bridges

/-! ## B2: the semigroup property with integrability -/

/-- `z ↦ P(t, x, z)` and `z ↦ P(t, z, y)` are continuous for `t > 0`. -/
theorem green_continuous_snd {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (x : Vec d) : Continuous (fun z => P t x z) :=
  hP.continuousOn.comp_continuous (f := fun z : Vec d => (t, x, z)) (by fun_prop)
    (fun _ => ⟨ht, trivial⟩)

theorem green_continuous_fst {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) : Continuous (fun z => P t z y) :=
  hP.continuousOn.comp_continuous (f := fun z : Vec d => (t, z, y)) (by fun_prop)
    (fun _ => ⟨ht, trivial⟩)

/-- `z ↦ P(t, z, y)` is integrable (mass (E.4)). -/
theorem green_integrable_fst {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} (hP : IsParabolicGreenFunction a P DxP DyP) {t : ℝ}
    (ht : 0 < t) (y : Vec d) : Integrable (fun z => P t z y) := by
  refine ⟨(green_continuous_fst hP ht y).aestronglyMeasurable, ?_⟩
  show ∫⁻ z, ‖P t z y‖ₑ < ⊤
  simp only [Real.enorm_eq_ofReal_abs]
  rw [hP.mass_fst t ht y]
  exact ENNReal.one_lt_top

/-- **B2: the semigroup property** in the form of team B's `HasGreenSemigroupProperty` (for
`0 < d`, needed by `exists_green_le`; 8.20 has `2 ≤ d`): for
`t, s > 0`, `z ↦ P(t, x, z)P(s, z, y)` is integrable and
`P(t + s, x, y) = ∫ P(t, x, z)P(s, z, y) dz`
(`parabolicGreenFunction_semigroup`; integrability: `P(t, x, ·)` is bounded (`exists_green_le`) and
`P(s, ·, y)` integrable (E.4)). -/
theorem green_semigroup_integrable (hd : 0 < d) {Λ : ℝ} (a : CoefficientField d Λ)
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) :
    ∀ t s : ℝ, 0 < t → 0 < s → ∀ x y : Vec d,
      Integrable (fun z => P t x z * P s z y) ∧ P (t + s) x y = ∫ z, P t x z * P s z y := by
  intro t s ht hs x y
  refine ⟨?_, parabolicGreenFunction_semigroup a hP ht hs x y⟩
  obtain ⟨M, hM⟩ := exists_green_le hd a hP ht
  have hi := green_integrable_fst hP hs y
  refine Integrable.mono' (hi.abs.const_mul M)
    ((green_continuous_snd hP ht x).mul (green_continuous_fst hP hs y)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg t ht x z)]
  exact mul_le_mul_of_nonneg_right (hM t le_rfl x z) (abs_nonneg _)

/-! ## B3: the Nash–Aronson bound with the constant of Proposition E.1 -/

/-- **B3: the Gaussian upper bound** (8.47), (E.7), in the form of team B's `IsNashAronsonBounded`:
one constant function `CA` (that of Proposition E.1) for every coefficient field and every Green
function of it (by `parabolicGreenFunction_unique`). -/
theorem green_gaussian_bound {Λ : ℝ} (hE1 : propositionE1_statement d Λ) :
    ∃ CA : ℝ → ℝ, ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        |P t x y| ≤ CA α * (t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) := by
  obtain ⟨C, hC⟩ := hE1
  refine ⟨C, fun a P DxP DyP hP α hα0 hα1 t ht x y => ?_⟩
  obtain ⟨Pa, DxPa, DyPa, hPa, ⟨_, _, hb⟩, _⟩ := hC a
  rw [parabolicGreenFunction_unique d Λ a P Pa DxP DyP DxPa DyPa hP hPa t ht x y,
    show -(α * euclideanSq (x - y)) = -α * euclideanSq (x - y) by ring, ← mul_assoc]
  exact (hb α ⟨hα0, hα1⟩ t ht x y).1

/-! ## B4: the hypotheses on the Green family -/

/-- **B4**: the Green family of Section 9.2 gives the hypotheses of Theorem 8.20 on `Pg`: each
`G a` is a Green function of `a`, and `x ↦ G a t x y` has the weak gradient `DxG a t · y` at every
`t > 0` (`IsGreenFamily.sliceGradX`). -/
theorem green_hypotheses_of_data {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (h : IsGreenFunctionData P G DxG DyG) :
    (∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)) ∧
      ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
        HasWeakGradient univ (fun x => G a t x y) (fun x => DxG a t x y) :=
  ⟨h.family.green, h.family.sliceGradX⟩

/-! ## B5: the case `Λ = 1` -/

theorem dot_add_left (u v w : Vec d) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (u v w : Vec d) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_single_mulVec_single (B : Mat d) (i j : Fin d) :
    dot (Pi.single i 1) (B.mulVec (Pi.single j 1)) = B i j := by
  simp [dot, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A symmetric matrix with `ξ·Aξ = |ξ|²` for every `ξ` is the identity (polarization). -/
theorem matrix_eq_one_of_quadratic {A : Mat d} (hs : A.transpose = A)
    (h : ∀ ξ : Vec d, dot ξ (A.mulVec ξ) = euclideanSq ξ) : A = 1 := by
  set B : Mat d := A - 1 with hB
  have hq : ∀ ξ : Vec d, dot ξ (B.mulVec ξ) = 0 := by
    intro ξ
    rw [hB, Matrix.sub_mulVec, Matrix.one_mulVec]
    have e : dot ξ (A.mulVec ξ - ξ) = dot ξ (A.mulVec ξ) - dot ξ ξ := by
      simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [e, h ξ]
    simp [euclideanSq]
  have hBs : ∀ i j, B i j = B j i := by
    intro i j
    have := congrFun (congrFun hs j) i
    simp only [Matrix.transpose_apply] at this
    simp only [hB, Matrix.sub_apply, Matrix.one_apply, this]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ite_false]
  ext i j
  have hii := hq (Pi.single i 1)
  have hjj := hq (Pi.single j 1)
  have hij := hq (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add, dot_add_left, dot_add_right, dot_add_right, hii, hjj,
    dot_single_mulVec_single, dot_single_mulVec_single] at hij
  rw [dot_single_mulVec_single] at hii
  have hBij : B i j = 0 := by rw [hBs j i] at hij; linarith
  have : A i j = B i j + (1 : Mat d) i j := by rw [hB, Matrix.sub_apply]; ring
  rw [this, hBij, zero_add]

/-- **B5 (i)**: for `Λ = 1`, every coefficient field is the identity: `|ξ|² ⩽ ξ·a(x)ξ ⩽ |ξ|²`. -/
theorem coefficientField_one_eq (a : CoefficientField d 1) (x : Vec d) : a.field x = 1 :=
  matrix_eq_one_of_quadratic (a.symmetric x) fun ξ =>
    le_antisymm (by simpa only [one_mul] using (a.elliptic x ξ).2) (a.elliptic x ξ).1

/-- **B5 (ii)**: for `Λ = 1`, `ā = Id`. -/
theorem homogenizedMatrix_eq_one {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) :
    homogenizedMatrix P = 1 := by
  obtain ⟨hs, hb⟩ := homogenizedMatrix_symmetric_elliptic (le_refl (1 : ℝ)) hP
  exact matrix_eq_one_of_quadratic hs fun ξ =>
    le_antisymm (by simpa only [one_mul] using (hb ξ).2) (hb ξ).1

/-- `P̄ = Φ` for `ā = Id`. -/
theorem homogenizedHeatKernel_one (t : ℝ) (v : Vec d) :
    homogenizedHeatKernel (1 : Mat d) t v = euclideanHeatKernel t v := by
  unfold homogenizedHeatKernel euclideanHeatKernel
  simp only [Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.one_mulVec]
  rfl

/-- **The standard heat kernel is the Green function of the identity** (proved as
`heatKernelIsGreen`, `HeatKernelGreen.lean`, which imports this file): for every coefficient
field `a` with `Λ = 1` (each is the identity, `coefficientField_one_eq`), `Φ(t, x − y)` satisfies
(E.1)-(E.4) with continuity (`IsParabolicGreenFunction`), for some gradients. -/
def heatKernelIsGreen_statement (d : ℕ) : Prop :=
  ∀ a : CoefficientField d 1, ∃ DxP DyP : ℝ → Vec d → Vec d → Vec d,
    IsParabolicGreenFunction a (fun t x y => euclideanHeatKernel t (x - y)) DxP DyP

/-- **B5**: for `Λ = 1`, (8.76) holds with `Y ≡ 0`: the Green function is `Φ = P̄`, by uniqueness,
once `heatKernelIsGreen_statement` is known. -/
theorem greenScale_8_76_one (hheat : heatKernelIsGreen_statement d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Ioo (0 : ℝ) d,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
      ∀ (P : Measure (CoefficientField d 1)) (G : CoefficientField d 1 → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d 1 → ℝ → Vec d → Vec d → Vec d),
        IsGreenFunctionData P G DxG DyG →
        ∃ Y : Vec d → CoefficientField d 1 → ℝ,
          Measurable (fun p : Vec d × CoefficientField d 1 => Y p.1 p.2) ∧
          (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound P (Y y) τ C₀) ∧
          ∀ α ∈ Ioo (0 : ℝ) (1 : ℝ)⁻¹, ∀ᵐ a ∂P, ∀ (x y : Vec d) (t : ℝ), 0 < t →
            min (Y x a) (Y y a) ≤ Real.sqrt t →
            |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)| ≤
              C α * t ^ (-δ * ((d : ℝ) - τ)) * t ^ (-(d : ℝ) / 2) *
                Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
  refine ⟨1, one_pos, fun τ hτ => ⟨1, one_pos, fun _ => 1, fun _ => one_pos, ?_⟩⟩
  intro P G DxG DyG hdata
  have : IsProbabilityMeasure P := hdata.law.1
  refine ⟨fun _ _ => 0, measurable_const, fun _ => continuous_const, fun y => ?_, ?_⟩
  · refine ⟨measurable_const, hτ.1, one_pos, ?_⟩
    simp only [max_self, mul_zero, Real.zero_rpow hτ.1.ne', Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one]
    norm_num
  · intro α _
    refine Eventually.of_forall fun a x y t ht _ => ?_
    obtain ⟨DxP, DyP, hheat'⟩ := hheat a
    rw [parabolicGreenFunction_unique d 1 a (G a) _ (DxG a) (DyG a) DxP DyP
      (hdata.family.green a) hheat' t ht x y, homogenizedMatrix_eq_one hdata.law,
      homogenizedHeatKernel_one, sub_self, abs_zero]
    positivity

end Lemma918Bridges

end QSH
