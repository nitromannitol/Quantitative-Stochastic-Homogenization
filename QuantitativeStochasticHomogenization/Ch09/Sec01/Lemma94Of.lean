import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Steps
import QuantitativeStochasticHomogenization.AppB.FractionalEmbedding

/-!
# Lemma 9.4 (Localization of u): the printed steps

Armstrong–Kuusi–Mourrat, Lemma 9.4, AKM.txt 21977-21996 (the definition (9.22) of
`u′(r, t, x) = −∫ g(y)·∇_y P_r(t, x, y) dy` and the statement), proof AKM.txt 21997-22001:

"Since for every x ∈ Rd, the random variable g(x) is F(B1(x))-measurable, we obtain that u′(r, t, x)
is F(Br(x))-measurable from (9.10). The bounds (9.23) and (9.24) are immediate consequences of the
estimates (9.13) and (9.14) and the fact that ‖g‖_{L∞(Rd)} ⩽ 1."

(9.24) is not part of `lemma_9_4_statement` (statement erratum L94-grad).

* **(9.23)** (`exists_abs_semigroupSolution_sub_localized_le`): `|u − u′| ≤ ‖∇P(t, x, ·) −
  ∇P_r(t, x, ·)‖_{L¹}` by `‖g‖_{L∞} ⩽ 1` (`abs_semigroupSolution_sub_le`), and the `L¹` norm is
  bounded by (9.14) on the balls `B_{√t}(y)` (`lintegral_gradY_sub_localized_le`). FILL: the
  integrals (9.2) and (9.22) are Lebesgue integrals; their integrands are integrable by (9.9)
  (`exists_lintegral_greenGradient_le`, from Proposition E.1, as in Lemma 9.2) and (9.36)
  (`lintegral_gradY_localized_le`).
* **The measurability** (`exists_localSigma_ae_eq_semigroupSolution_localized`): for each `y`, the
  integrand `g(y)·∇_yP_r(t, x, y)` of (9.22) is `F(B_r(x))`-measurable: for `|y − x| ≤ r − 1` because
  `g(y)` is `F(B₁(y))`-measurable and `B₁(y) ⊆ B_r(x)`, and `∇_yP_r(t, x, y)` is
  `F(B_r(x))`-measurable by (9.10); for `|y − x| > r − 1` the integrand vanishes by (9.11). FILL
  (form of the step "from (9.10)"): `g` is `F(B₁(y))`-measurable for each `y` but not given jointly
  measurable in `(a, y)` for `F(B_r(x)) ⊗ Borel`, so the integral over `y` is shown to be
  `F(B_r(x))`-measurable up to a null set (the reading of the statement) by conditional
  expectation: `E[W u′] = E[E[W | F(B_r(x))] u′]` for every bounded `W` (Fubini on each
  integrand), hence `u′ = E[u′ | F(B_r(x))]` almost surely.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Helpers

private theorem localSigma_mono_l {U V : Set (Vec d)} (h : U ⊆ V) :
    localSigma (Λ := Λ) U ≤ localSigma V := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le ⟨u.1, u.2.trans h⟩ le_rfl

private theorem localSigma_le_l (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le u.1 le_rfl

private theorem prod_le_prod_l {α β : Type*} {m₁ m₂ : MeasurableSpace α} {mβ : MeasurableSpace β}
    (h : m₁ ≤ m₂) : m₁.prod mβ ≤ m₂.prod mβ := by
  unfold MeasurableSpace.prod
  exact sup_le_sup_right (MeasurableSpace.comap_mono h) _

private theorem measurable_dot_m {α : Type*} [mα : MeasurableSpace α] {f h : α → Vec d}
    (hf : Measurable f) (hh : Measurable h) : Measurable fun z => dot (f z) (h z) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hh)

private theorem measurable_euclideanNorm_m {α : Type*} [MeasurableSpace α] {f : α → Vec d}
    (hf : Measurable f) : Measurable fun z => euclideanNorm (f z) :=
  continuous_euclideanNorm_vec.measurable.comp hf

private theorem integrable_euclideanNorm_of_lintegral_m {D : Vec d → Vec d} (hD : Measurable D)
    (hi : ∫⁻ y, ENNReal.ofReal (euclideanNorm (D y)) ≠ ⊤) :
    Integrable fun y => euclideanNorm (D y) :=
  (integrable_toReal_of_lintegral_ne_top
    (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_m hD)).aemeasurable hi).congr
      (Eventually.of_forall fun _ => ENNReal.toReal_ofReal (euclideanNorm_nonneg _))

private theorem abs_dot_le_of_norm_le_one {u v : Vec d} (hu : euclideanNorm u ≤ 1) :
    |dot u v| ≤ euclideanNorm v :=
  (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans
    (mul_le_of_le_one_left (euclideanNorm_nonneg _) hu)

end Helpers

/-! ## (9.23) -/

section Estimate

/-- **(9.23)**, AKM.txt 21991-21992 and 21999-22001: `|u(t, x) − u′(r, t, x)| ⩽ C t^{-1/2}
exp(−r²/(Ct))`, for every coefficient field, with `C` depending only on `d` and the constant `C₀`
of Lemma 9.3. Printed step: `‖g‖_{L∞} ⩽ 1` (`abs_semigroupSolution_sub_le`) and (9.14)
(`lintegral_gradY_sub_localized_le`, which sums (9.14) over the balls `B_{√t}(y)`). FILL: the
integrability of `∇P(t, x, ·)` and `∇P_r(t, x, ·)` ((9.9) from Proposition E.1, and (9.36)). -/
theorem exists_abs_semigroupSolution_sub_localized_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ (r : ℝ) (Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsLocalizedGreenFunction C₀ r G DyG Pr DPr →
        ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ (a : CoefficientField d Λ) (x : Vec d),
          |semigroupSolution g DyG a t x - semigroupSolution g DPr a t x| ≤
            C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(r ^ 2) / (C * t)) := by
  obtain ⟨C₁, hC₁, h99⟩ := exists_lintegral_greenGradient_le hE1 hΛ
  have hC' : 0 < max C₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : 0 ≤ max C₀ 1 * (Real.pi * max C₀ 1) ^ ((d : ℝ) / 2) :=
    mul_nonneg hC'.le (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le hC'.le) _)
  refine ⟨max (max C₀ 1 * (Real.pi * max C₀ 1) ^ ((d : ℝ) / 2)) (max C₀ 1),
    lt_of_lt_of_le hC' (le_max_right _ _), ?_⟩
  intro P g G DxG DyG hD r Pr DPr hL t ht a x
  have ht0 : 0 < t := ht.1
  have hmGa : Measurable fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2 :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hmG : Measurable fun y => DyG a t x y :=
    hmGa.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmP : Measurable fun y => DPr a t x y :=
    measurable_section_of_prod (hL.measurable t ht x).2.1 a
  have hG1 := h99 a (G a) (DxG a) (DyG a) (hD.green a) hmGa (hD.sliceGradY a) t ht0 x
  have hP1 := lintegral_gradY_localized_le hL a ht x hC₁.le hmG hmP hG1
  have hdiff := lintegral_gradY_sub_localized_le hL a ht x (hmG.sub hmP)
  have hg : Measurable (g a) := hD.stationary.1.comp (measurable_const.prodMk measurable_id)
  have key := abs_semigroupSolution_sub_le (g := g) (D₁ := DyG) (D₂ := DPr) a t x hg
    (hD.bounded a) hmG hmP (hG1.trans_lt ENNReal.ofReal_lt_top).ne
    (hP1.trans_lt ENNReal.ofReal_lt_top).ne
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  refine key.trans ((ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (div_nonneg hK hst.le) (Real.exp_pos _).le) hdiff).trans ?_)
  rw [div_eq_mul_inv (max C₀ 1 * (Real.pi * max C₀ 1) ^ ((d : ℝ) / 2)) (Real.sqrt t),
    Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]
  have hCC : max C₀ 1 ≤ max (max C₀ 1 * (Real.pi * max C₀ 1) ^ ((d : ℝ) / 2)) (max C₀ 1) :=
    le_max_right _ _
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (mul_nonneg (hK.trans (le_max_left _ _)) (Real.rpow_nonneg ht0.le _))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg r) (mul_pos hC' ht0)
    (mul_le_mul_of_nonneg_right hCC ht0.le)

end Estimate

/-! ## The measurability of `u′(r, t, x)` -/

section Measurability

variable {U : Set (Vec d)} {P : Measure (CoefficientField d Λ)}

/-- `E[W E[f | F(U)]] = E[E[W | F(U)] f]` for a bounded measurable `W` and an integrable `f` (both sides
are `E[E[W | F(U)] E[f | F(U)]]`, by the pull-out property). -/
theorem integral_mul_condExp_eq_integral_condExp_mul [IsFiniteMeasure P]
    {W f : CoefficientField d Λ → ℝ} (hW : Measurable W) {c : ℝ} (hWc : ∀ a, |W a| ≤ c)
    (hf : Integrable f P) :
    ∫ a, W a * condExp (localSigma U) P f a ∂P = ∫ a, condExp (localSigma U) P W a * f a ∂P := by
  have hm := localSigma_le_l (Λ := Λ) U
  have hWi : Integrable W P :=
    Integrable.of_bound hW.aestronglyMeasurable c (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact hWc a)
  have hEW : ∀ᵐ a ∂P, |condExp (localSigma U) P W a| ≤ c :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hWc)
  have h1 : Integrable (W * condExp (localSigma U) P f) P :=
    integrable_condExp.bdd_mul hW.aestronglyMeasurable
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hWc a)
  have h2 : Integrable (condExp (localSigma U) P W * f) P :=
    hf.bdd_mul (integrable_condExp.aestronglyMeasurable)
      (hEW.mono fun a ha => by rw [Real.norm_eq_abs]; exact ha)
  calc ∫ a, W a * condExp (localSigma U) P f a ∂P
      = ∫ a, condExp (localSigma U) P (W * condExp (localSigma U) P f) a ∂P := (integral_condExp hm).symm
    _ = ∫ a, (condExp (localSigma U) P W * condExp (localSigma U) P f) a ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp h1 hWi)
    _ = ∫ a, condExp (localSigma U) P (condExp (localSigma U) P W * f) a ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp h2 hf).symm
    _ = ∫ a, condExp (localSigma U) P W a * f a ∂P := integral_condExp hm

/-- **The integral of `F(U)`-measurable integrands is `F(U)`-measurable in the mean**: if `Φ` is
integrable on `P ⊗ dy` and `a ↦ Φ(a, y)` is `F(U)`-measurable for every `y`, then
`E[W ∫ Φ(·, y) dy] = E[E[W | F(U)] ∫ Φ(·, y) dy]` for every bounded measurable `W` (Fubini, and
`E[W Φ(·, y)] = E[E[W | F(U)] Φ(·, y)]` for almost every `y`). -/
theorem integral_mul_integral_eq_condExp_mul [IsFiniteMeasure P]
    {Φ : CoefficientField d Λ × Vec d → ℝ} (hΦ : Integrable Φ (P.prod volume))
    (hΦm : ∀ y, StronglyMeasurable[localSigma U] fun a => Φ (a, y))
    {W : CoefficientField d Λ → ℝ} (hW : Measurable W) {c : ℝ} (hWc : ∀ a, |W a| ≤ c) :
    ∫ a, W a * (∫ y, Φ (a, y)) ∂P = ∫ a, condExp (localSigma U) P W a * (∫ y, Φ (a, y)) ∂P := by
  have hm := localSigma_le_l (Λ := Λ) U
  have hEW : ∀ᵐ a ∂P, |condExp (localSigma U) P W a| ≤ c :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hWc)
  have hEWm : StronglyMeasurable (condExp (localSigma U) P W) := stronglyMeasurable_condExp.mono hm
  have hI1 : Integrable (fun p : CoefficientField d Λ × Vec d => W p.1 * Φ p) (P.prod volume) :=
    hΦ.bdd_mul (hW.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hWc p.1)
  have hI2 : Integrable (fun p : CoefficientField d Λ × Vec d => condExp (localSigma U) P W p.1 * Φ p)
      (P.prod volume) :=
    hΦ.bdd_mul (hEWm.comp_measurable measurable_fst).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure (Vec d)))).ae
        (p := fun a => ‖condExp (localSigma U) P W a‖ ≤ c) (hEW.mono fun a ha => by
          rw [Real.norm_eq_abs]; exact ha))
  have e1 : ∫ a, W a * (∫ y, Φ (a, y)) ∂P =
      ∫ y, ∫ a, W a * Φ (a, y) ∂P := by
    simp_rw [← integral_const_mul]
    exact (integral_prod _ hI1).symm.trans (integral_prod_symm _ hI1)
  have e2 : ∫ a, condExp (localSigma U) P W a * (∫ y, Φ (a, y)) ∂P =
      ∫ y, ∫ a, condExp (localSigma U) P W a * Φ (a, y) ∂P := by
    simp_rw [← integral_const_mul]
    exact (integral_prod _ hI2).symm.trans (integral_prod_symm _ hI2)
  rw [e1, e2]
  refine integral_congr_ae (hΦ.prod_left_ae.mono fun y hy => ?_)
  have hWi : Integrable W P :=
    Integrable.of_bound hW.aestronglyMeasurable c (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact hWc a)
  have h1 : Integrable (W * fun a => Φ (a, y)) P :=
    hy.bdd_mul hW.aestronglyMeasurable
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hWc a)
  calc ∫ a, W a * Φ (a, y) ∂P
      = ∫ a, condExp (localSigma U) P (W * fun a => Φ (a, y)) a ∂P := (integral_condExp hm).symm
    _ = ∫ a, condExp (localSigma U) P W a * Φ (a, y) ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right (hΦm y) h1 hWi)

/-- **A random variable that is `F(U)`-measurable in the mean is almost surely `F(U)`-measurable**: if
`Z` is integrable and `E[W Z] = E[E[W | F(U)] Z]` for every bounded measurable `W`, then
`Z = E[Z | F(U)]` almost surely. -/
theorem ae_eq_condExp_of_forall_integral_mul_eq [IsFiniteMeasure P]
    {Z : CoefficientField d Λ → ℝ} (hZ : Integrable Z P)
    (h : ∀ W : CoefficientField d Λ → ℝ, Measurable W → (∀ a, |W a| ≤ 1) →
      ∫ a, W a * Z a ∂P = ∫ a, condExp (localSigma U) P W a * Z a ∂P) :
    Z =ᵐ[P] condExp (localSigma U) P Z := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hZ.integrableOn)
    (fun s _ _ => integrable_condExp.integrableOn) fun s hs _ => ?_
  have hWm : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
  have hWb : ∀ a, |s.indicator (fun _ => (1 : ℝ)) a| ≤ 1 := fun a => by
    by_cases ha : a ∈ s <;> simp [ha]
  have hind : ∀ f : CoefficientField d Λ → ℝ,
      ∫ a in s, f a ∂P = ∫ a, s.indicator (fun _ => (1 : ℝ)) a * f a ∂P := fun f => by
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ s <;> simp [ha]
  rw [hind, hind, h _ hWm hWb,
    integral_mul_condExp_eq_integral_condExp_mul hWm hWb hZ]

end Measurability

/-- **The measurability in Lemma 9.4**, AKM.txt 21987-21989 and 21997-21999: `u′(r, t, x)` of (9.22)
is almost surely equal to an `F(B_r(x))`-measurable random variable. Printed step: `g(y)` is
`F(B₁(y))`-measurable and `∇_yP_r(t, x, y)` is `F(B_r(x))`-measurable (9.10); for `|y − x| > r − 1`
the integrand vanishes ((9.11), the weak gradient of `P_r(t, x, ·)` vanishes off `B̄_{r−1}(x)`).
FILL (the integral over `y` of these integrands, see the module docstring): the conditional
expectation `E[u′ | F(B_r(x))]` (`integral_mul_integral_eq_condExp_mul`,
`ae_eq_condExp_of_forall_integral_mul_eq`); integrability by (9.36) (from (9.9), Proposition E.1). -/
theorem exists_localSigma_ae_eq_semigroupSolution_localized (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) {C₀ : ℝ} {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) {r : ℝ}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C₀ r G DyG Pr DPr) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (r ^ 2))
    (x : Vec d) :
    ∃ X : CoefficientField d Λ → ℝ, Measurable[localSigma (ball x r)] X ∧
      (fun a => semigroupSolution g DPr a t x) =ᵐ[P] X := by
  have : IsProbabilityMeasure P := hD.law.1
  obtain ⟨C₁, hC₁, h99⟩ := exists_lintegral_greenGradient_le hE1 hΛ
  have hF : localSigma (ball x r) ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) :=
    localSigma_le_l _
  have ht0 : 0 < t := ht.1
  -- the closed ball `S = B̄_{r−1}(x)` outside which `∇_yP_r(t, x, ·)` vanishes
  set S : Set (Vec d) := {y | euclideanNorm (y - x) ≤ r - 1} with hSdef
  have hSc : IsClosed S :=
    isClosed_le (continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const))
      continuous_const
  have hSm : MeasurableSet S := hSc.measurableSet
  -- the uniform `L¹` bound (9.36) of `∇_yP_r(t, x, ·)`
  set M : ℝ := (C₁ + max C₀ 1 * (Real.pi * max C₀ 1) ^ ((d : ℝ) / 2)) / Real.sqrt t with hMdef
  have hmP : ∀ a, Measurable fun y => DPr a t x y := fun a =>
    measurable_section_of_prod (hL.measurable t ht x).2.1 a
  have hL1 : ∀ a, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DPr a t x y)) ≤ ENNReal.ofReal M := by
    intro a
    have hmGa : Measurable fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2 :=
      hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
    have hmG : Measurable fun y => DyG a t x y :=
      hmGa.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact lintegral_gradY_localized_le hL a ht x hC₁.le hmG (hmP a)
      (h99 a (G a) (DxG a) (DyG a) (hD.green a) hmGa (hD.sliceGradY a) t ht0 x)
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    refine div_nonneg (add_nonneg hC₁.le (mul_nonneg (zero_le_one.trans (le_max_right _ _))
      (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le (zero_le_one.trans (le_max_right _ _))) _)))
      (Real.sqrt_nonneg _)
  have hDint : ∀ a, Integrable fun y => euclideanNorm (DPr a t x y) := fun a =>
    integrable_euclideanNorm_of_lintegral_m (hmP a) ((hL1 a).trans_lt ENNReal.ofReal_lt_top).ne
  have hDle : ∀ a, ∫ y, euclideanNorm (DPr a t x y) ≤ M := fun a => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => euclideanNorm_nonneg _)
      (hDint a).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hL1 a)
  -- the integrand of (9.22), cut off outside `S`
  set Φ : CoefficientField d Λ × Vec d → ℝ :=
    (Prod.snd ⁻¹' S).indicator fun p => -dot (g p.1 p.2) (DPr p.1 t x p.2) with hΦdef
  have hΦapp : ∀ a y, Φ (a, y) = S.indicator (fun y => -dot (g a y) (DPr a t x y)) y := by
    intro a y
    by_cases hy : y ∈ S
    · rw [hΦdef, indicator_of_mem (show (a, y) ∈ Prod.snd ⁻¹' S from hy), indicator_of_mem hy]
    · rw [hΦdef, indicator_of_notMem (show (a, y) ∉ Prod.snd ⁻¹' S from hy),
        indicator_of_notMem hy]
  have hmDPr : Measurable fun p : CoefficientField d Λ × Vec d => DPr p.1 t x p.2 :=
    (hL.measurable t ht x).2.1.mono (prod_le_prod_l hF) le_rfl
  have hΦm : Measurable Φ :=
    ((measurable_dot_m hD.stationary.1 hmDPr).neg).indicator (measurable_snd hSm)
  have hΦb : ∀ a, ∀ᵐ y, ‖Φ (a, y)‖ ≤ euclideanNorm (DPr a t x y) := fun a =>
    (hD.bounded a).mono fun y hy => by
      rw [hΦapp, Real.norm_eq_abs]
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS, abs_neg]
        exact abs_dot_le_of_norm_le_one hy
      · rw [indicator_of_notMem hyS, abs_zero]
        exact euclideanNorm_nonneg _
  have hΦsec : ∀ a, Integrable (fun y => Φ (a, y)) :=
    fun a => (hDint a).mono' (hΦm.comp measurable_prodMk_left).aestronglyMeasurable (hΦb a)
  have hΦi : Integrable Φ (P.prod volume) := by
    rw [integrable_prod_iff hΦm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hΦsec, ?_⟩
    refine Integrable.of_bound
      (hΦm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable M
      (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact (integral_mono_ae (hΦsec a).norm (hDint a) (hΦb a)).trans (hDle a)
  -- `u′(r, t, x) = ∫ Φ(·, y) dy`: `∇_yP_r(t, x, ·) = 0` almost everywhere off `S` ((9.11))
  have hZ : ∀ a, semigroupSolution g DPr a t x = ∫ y, Φ (a, y) := by
    intro a
    have h0 : ∀ i : Fin d, ∀ᵐ y, y ∉ S → DPr a t x y i = 0 := fun i =>
      ae_weakGradient_eq_zero_off_closed (hL.weakGradient a t ht x) hSc
        (fun y hy => hL.support a t ht x y fun hb =>
          hy (le_of_lt (show euclideanNorm (y - x) < r - 1 from hb))) i
    rw [← ae_all_iff] at h0
    unfold semigroupSolution
    rw [← integral_neg]
    refine integral_congr_ae (h0.mono fun y hy => ?_)
    show -dot (g a y) (DPr a t x y) = Φ (a, y)
    rw [hΦapp]
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS]
    · rw [indicator_of_notMem hyS]
      have : DPr a t x y = 0 := funext fun i => hy i hyS
      simp only [this]
      unfold dot
      simp
  -- each integrand is `F(B_r(x))`-measurable
  have hΦF : ∀ y, StronglyMeasurable[localSigma (ball x r)] fun a => Φ (a, y) := by
    intro y
    by_cases hyS : y ∈ S
    · have hsub : ball y 1 ⊆ ball x r := fun z hz => by
        have hz' : euclideanNorm (z - y) < 1 := hz
        have hyS' : euclideanNorm (y - x) ≤ r - 1 := hyS
        show euclideanNorm (z - x) < r
        have := euclideanNorm_add_le (z - y) (y - x)
        rw [show z - y + (y - x) = z - x by abel] at this
        linarith
      have hg : Measurable[localSigma (ball x r)] fun a => g a y :=
        (hD.localDependence y).mono (localSigma_mono_l hsub) le_rfl
      have hDy : Measurable[localSigma (ball x r)] fun a => DPr a t x y := by
        let _ : MeasurableSpace (CoefficientField d Λ) := localSigma (ball x r)
        exact (hL.measurable t ht x).2.1.comp measurable_prodMk_right
      have : (fun a => Φ (a, y)) = fun a => -dot (g a y) (DPr a t x y) := by
        funext a
        rw [hΦapp, indicator_of_mem hyS]
      rw [this]
      exact ((measurable_dot_m (mα := localSigma (ball x r)) hg hDy).neg).stronglyMeasurable
    · have : (fun a => Φ (a, y)) = fun _ => (0 : ℝ) := by
        funext a
        rw [hΦapp, indicator_of_notMem hyS]
      rw [this]
      exact stronglyMeasurable_const
  -- `u′ = E[u′ | F(B_r(x))]` almost surely
  have hZi : Integrable (fun a => ∫ y, Φ (a, y)) P := hΦi.integral_prod_left
  refine ⟨condExp (localSigma (ball x r)) P fun a => ∫ y, Φ (a, y),
    stronglyMeasurable_condExp.measurable, ?_⟩
  have key := ae_eq_condExp_of_forall_integral_mul_eq hZi fun W hW hWb =>
    integral_mul_integral_eq_condExp_mul hΦi hΦF hW hWb
  filter_upwards [key] with a ha
  rw [hZ a]
  exact ha

/-- **Lemma 9.4 (Localization of u)**, AKM.txt 21977-21996, proof AKM.txt 21997-22001, from
Proposition E.1. Printed step proved; inputs open (Proposition E.1, through (9.9)).

Statement erratum L94-grad (approved lc-coord2 2026-12-10): (9.24) is not part of
`lemma_9_4_statement`.

ROUTE TABLE (book line | Lean | SAME/FILL):
* 21997-21999 "Since for every x ∈ Rd, the random variable g(x) is F(B1(x))-measurable, we obtain
  that u′(r, t, x) is F(Br(x))-measurable from (9.10)" |
  `exists_localSigma_ae_eq_semigroupSolution_localized`: each integrand `g(y)·∇_yP_r(t, x, y)` is
  `F(B_r(x))`-measurable (`localDependence`, `B₁(y) ⊆ B_r(x)` for `|y − x| ⩽ r − 1`, (9.10)),
  and vanishes for `|y − x| > r − 1` ((9.11)) | SAME; FILL of form: the integral over `y` is
  `F(B_r(x))`-measurable up to a null set (the reading of the statement), by conditional
  expectation, since `g` is not given jointly measurable for `F(B_r(x)) ⊗ Borel`.
* 21999-22001 "The bounds (9.23) ... are immediate consequences of the estimates (9.13) and (9.14)
  and the fact that ‖g‖_{L∞(Rd)} ⩽ 1" | `exists_abs_semigroupSolution_sub_localized_le`:
  `‖g‖_{L∞} ⩽ 1` (`abs_semigroupSolution_sub_le`) and (9.14) summed over the balls `B_{√t}(y)`
  (`lintegral_gradY_sub_localized_le`) | SAME; FILL: the integrability of the integrands of (9.2)
  and (9.22), by (9.9) (`exists_lintegral_greenGradient_le`, Proposition E.1) and (9.36). -/
theorem lemma_9_4_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) :
    lemma_9_4_statement := by
  intro d _ Λ hΛ C₀
  obtain ⟨C, -, hC⟩ := exists_abs_semigroupSolution_sub_localized_le (hE1 d Λ) hΛ C₀
  exact ⟨C, fun P g G DxG DyG _ hD _ r _ Pr DPr hL t ht =>
    ⟨fun x => exists_localSigma_ae_eq_semigroupSolution_localized (hE1 d Λ) hΛ hD hL ht x,
      fun a x => hC P g G DxG DyG hD r Pr DPr hL t ht a x⟩⟩

end QSH
