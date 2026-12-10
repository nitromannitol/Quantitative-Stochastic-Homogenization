import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionBlocks

/-!
# Proposition 5.25: stationarity of the blocks and moments of small errors

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, Step 1: the reduction to `z ∈ [0, 1)^d` by `ℤ^d`-stationarity.

* `comboBlock_add_latticeShift`: the `ℤ^d`-stationarity of the blocks, from the translation
  covariance of the localized energy and (P1);
* `IsNearGaussian.comp_measurePreserving`: the notation `N(σ², λ, c)` only depends on the law;
* moments of variables with `O_s` bounds, and differences of small centered errors.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

/-! ### Stationarity -/

section Stationarity

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

private theorem translate_translate_add (ℓ x : Vec d) (a : CoefficientField d Λ) :
    translate x (translate ℓ a) = translate (ℓ + x) a := by
  rcases a with ⟨f, h1, h2, h3⟩
  simp only [translate, add_assoc]

/-- **Translation covariance of the localized energy**:
`J₁^{(δ)}(a, ℓ + x, t, p, q) = J₁^{(δ)}(T_ℓ a, x, t, p, q)`. -/
private theorem familyJ1_add (hσ : 0 < σ) (hC₀ : 0 ≤ C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (a : CoefficientField d Λ) (ℓ x : Vec d) (t : ℝ) (p q : Vec d) :
    familyJ1 W a (ℓ + x) t p q = familyJ1 W (translate ℓ a) x t p q := by
  unfold familyJ1
  split_ifs with ht
  · rw [localizedJ1_eq_translate hσ hC₀ W a (ℓ + x) t ht p q,
      localizedJ1_eq_translate hσ hC₀ W (translate ℓ a) x t ht p q, translate_translate_add]
  · rfl

variable (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
  (W : LocalizedFamily d Λ δ γ α σ θ C₀) {P : Measure (CoefficientField d Λ)}
  (hP : LawHypotheses P)
include hΛ hσ hθ hC₀ hP

/-- `E[J₁^{(δ)}(·, k + x, t, p, q)] = E[J₁^{(δ)}(·, x, t, p, q)]` for `k ∈ ℤ^d`, by (P1). -/
private theorem integral_familyJ1_add_latticeShift (k : LatticeIndex d) (x : Vec d) (t : ℝ)
    (p q : Vec d) :
    ∫ a, familyJ1 W a (latticeShift k + x) t p q ∂P = ∫ a, familyJ1 W a x t p q ∂P := by
  simp_rw [familyJ1_add hσ hC₀.le W _ (latticeShift k) x]
  have hm : Measurable fun a => familyJ1 W a x t p q :=
    (measurable_familyJ1_uncurry hΛ hσ hθ hC₀ W t p q).of_uncurry_right
  have h := integral_map (μ := P) (measurable_translateCoefficient (latticeShift k)).aemeasurable
    (hm.aestronglyMeasurable (μ := Measure.map (translate (latticeShift k)) P))
  rw [hP.2.1 k] at h
  exact h.symm

private theorem centeredJ1_add_latticeShift (k : LatticeIndex d) (x : Vec d) (t : ℝ) (p q : Vec d)
    (a : CoefficientField d Λ) :
    centeredJ1 P W t p q a (latticeShift k + x) =
      centeredJ1 P W t p q (translate (latticeShift k) a) x := by
  unfold centeredJ1
  rw [familyJ1_add hσ hC₀.le W, integral_familyJ1_add_latticeShift hΛ hσ hθ hC₀ W hP]

omit hΛ hσ hθ hC₀ hP in
/-- Translation of a cube integral. -/
private theorem setIntegral_cube_add (v z : Vec d) (R : ℝ) (g : Vec d → ℝ) :
    ∫ x in cube (v + z) R, g x = ∫ x in cube z R, g (v + x) := by
  rw [← integral_indicator (measurableSet_cube _ _), ← integral_indicator (measurableSet_cube _ _),
    ← integral_add_left_eq_self (μ := volume) (fun y => (cube (v + z) R).indicator g y) v]
  congr 1
  funext x
  have hmem : v + x ∈ cube (v + z) R ↔ x ∈ cube z R := by
    simp only [cube, Set.mem_ofPred_eq, Pi.add_apply, add_sub_add_left_eq_sub]
  by_cases hx : x ∈ cube z R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.1 hx)]

/-- **`ℤ^d`-stationarity of the blocks.** -/
theorem comboBlock_add_latticeShift (η : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d)
    (r : ℝ) (k : LatticeIndex d) (z : Vec d) (a : CoefficientField d Λ) :
    comboBlock P W η c p q r (latticeShift k + z) a =
      comboBlock P W η c p q r z (translate (latticeShift k) a) := by
  unfold comboBlock comboIntegral
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_cube_add]
  simp_rw [centeredJ1_add_latticeShift hΛ hσ hθ hC₀ W hP]

end Stationarity

/-- **The notation `N(σ², λ, c)` depends only on the law**: it is preserved by a
measure-preserving map. -/
theorem IsNearGaussian.comp_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {X : Ω → ℝ} (hX : Measurable X) {v l c : ℝ}
    (h : IsNearGaussian P X v l c) : IsNearGaussian P (fun ω => X (T ω)) v l c := by
  intro t ht
  obtain ⟨hi, hb⟩ := h t ht
  have hm : Measurable fun ω => Real.exp (t * X ω) := (measurable_const.mul hX).exp
  refine ⟨(hT.integrable_comp hm.aestronglyMeasurable).2 hi, ?_⟩
  have e : ∫ ω, Real.exp (t * X (T ω)) ∂P = ∫ ω, Real.exp (t * X ω) ∂P := by
    have h2 := integral_map (μ := P) hT.measurable.aemeasurable
      (hm.aestronglyMeasurable (μ := Measure.map T P))
    rw [hT.map_eq] at h2
    exact h2.symm
  rw [e]
  exact hb

/-! ### Exponential moments and small centered errors -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X ≥ 0` with `X ≤ O_1(θ)` has `E[exp(X/θ)] ≤ 2`. -/
theorem OsBound.integrable_exp_and_integral_le_two {X : Ω → ℝ} {θ : ℝ} (h : OsBound P X 1 θ)
    (hX0 : ∀ ω, 0 ≤ X ω) :
    Integrable (fun ω => Real.exp (θ⁻¹ * X ω)) P ∧ ∫ ω, Real.exp (θ⁻¹ * X ω) ∂P ≤ 2 := by
  obtain ⟨hX, -, hθ, hb⟩ := h
  simp only [Real.rpow_one, max_eq_left (hX0 _)] at hb
  have hm : Measurable fun ω => Real.exp (θ⁻¹ * X ω) := (measurable_const.mul hX).exp
  have hint : Integrable (fun ω => Real.exp (θ⁻¹ * X ω)) P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact hb.trans_lt (by norm_num)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  have := ENNReal.toReal_mono (by norm_num) hb
  simpa using this

/-- A variable with `|X| ≤ O_s(θ)`, `s ≥ 1`, is integrable. -/
theorem OsBound.integrable_of_abs {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P (fun ω => |X ω|) s θ)
    (hs : 1 ≤ s) (hX : Measurable X) : Integrable X P :=
  (integrable_norm_iff hX.aestronglyMeasurable).1
    (h.integrable_and_integral_le hs fun _ => abs_nonneg _).1

/-- **The difference of two small centered errors** is a small centered error. -/
theorem SmallCentered.sub {X Y : Ω → ℝ} {s θ θ' : ℝ} (hs : 1 ≤ s) (hX : SmallCentered P X s θ)
    (hY : SmallCentered P Y s θ') :
    SmallCentered P (fun ω => X ω - Y ω) s (θ + θ') := by
  obtain ⟨hX1, hX2, hX3⟩ := hX
  obtain ⟨hY1, hY2, hY3⟩ := hY
  have hXi := (hX1.abs_of_neg hX2).integrable_of_abs hs hX1.1
  have hYi := (hY1.abs_of_neg hY2).integrable_of_abs hs hY1.1
  refine ⟨?_, ?_, ?_⟩
  · show OsBound P (fun ω => X ω - Y ω) s (θ + θ')
    simpa only [← sub_eq_add_neg] using osBound_add hX1 hY2 hs
  · show OsBound P (fun ω => -(X ω - Y ω)) s (θ + θ')
    have e : (fun ω => -(X ω - Y ω)) = fun ω => -X ω + Y ω := by
      funext ω
      ring
    rw [e]
    exact osBound_add hX2 hY1 hs
  · show ∫ ω, (X ω - Y ω) ∂P = 0
    rw [integral_sub hXi hYi, hX3, hY3, sub_zero]

end Moments

end QSH
