import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Step3Grad

/-!
# Lemma 9.3: `F(B_r(x))`-measurability of `P_r(t, x, ·)` and of its `y`-gradient

The localized kernel `P_r(t, x, y) = P̃_r(t, x, y) / ∫ P̃_r(t, x', y) dx'` and its `y`-gradient
are `F(B_r(x)) ⊗ Borel`-measurable in `(a, y)` once `17(d + 1)ρ ⩽ r` (`ρ` the lattice scale of the
construction): this is the measurability (9.10) of the localized Green function (AKM.txt
21855-21858, "P_r(t, x, y) is F(B_r(x))-measurable"). The book treats the normalizer
`N(y) = ∫ P̃_r(t, x', y) dx'` as clear; here: `P_r(t, x, y) = 0` unless `y ∈ x + 12ρ□₀`, and for
such `y` only the boxes `ρk + 12ρ□₀` with `|y − ρk|_∞ ⩽ 5ρ` contribute to `N(y)` and to `∇N(y)`;
they lie in `B_r(x)`, so `N` and `∇N` are, on `x + 12ρ□₀`, integrals in `x'` of finite sums of
`F(B_r(x)) ⊗ Borel ⊗ Borel`-measurable functions of `(a, y, x')`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `(a, y, x') ↦ F(a_U, t, x', y)` is `F(B) ⊗ Borel ⊗ Borel`-measurable for every ball `B ⊇ U`
(the base point `x'` free, unlike `measurable_modifiedField_comp`). -/
theorem measurable_modifiedField_comp_snd {β : Type*} [MeasurableSpace β] (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {z : Vec d} {T : ℝ} (hUB : U ⊆ ball z T)
    {F : CoefficientField d Λ → ℝ → Vec d → Vec d → β}
    (hF : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2)) (t : ℝ) :
    Measurable[((localSigma (ball z T)).prod inferInstance).prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
        F (modifiedField hΛ hU q.1.1) t q.2 q.1.2) := by
  have hfst : @Measurable ((CoefficientField d Λ × Vec d) × Vec d) (CoefficientField d Λ × Vec d)
      (((localSigma (ball z T)).prod inferInstance).prod inferInstance)
      ((localSigma (ball z T)).prod inferInstance) (fun q => q.1) :=
    @measurable_fst _ _ ((localSigma (ball z T)).prod inferInstance) _
  have h1 : Measurable[((localSigma (ball z T)).prod inferInstance).prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d => modifiedField hΛ hU q.1.1) :=
    ((measurable_modifiedField hΛ hU hUB).comp
      (@measurable_fst _ _ (localSigma (ball z T)) _)).comp hfst
  have hy : Measurable[((localSigma (ball z T)).prod inferInstance).prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d => q.1.2) :=
    (@measurable_snd _ _ (localSigma (ball z T)) _).comp hfst
  have hx : Measurable[((localSigma (ball z T)).prod inferInstance).prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d => q.2) :=
    @measurable_snd _ _ ((localSigma (ball z T)).prod inferInstance) _
  exact hF.comp (h1.prodMk (measurable_const.prodMk (hx.prodMk hy)))

/-- The parametric integral of a jointly measurable function is measurable, for any σ-algebra on
the parameter space. -/
theorem stronglyMeasurable_integral_snd_l93 {α : Type*} (mα : MeasurableSpace α)
    {F : α × Vec d → ℝ} (hF : StronglyMeasurable[mα.prod inferInstance] F) :
    StronglyMeasurable[mα] (fun p => ∫ x', F (p, x')) :=
  hF.integral_prod_right'

/-- The finite sum of the terms of `P̃_ρ(t, x', y)` over a set `S` of lattice points. -/
def localGreenSum (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (ρ : ℝ)
    (S : Finset (LatticeIndex d)) (a : CoefficientField d Λ) (t : ℝ) (x' y : Vec d) : ℝ :=
  ∑ k ∈ S, latticePartition ρ (x' - ρ • latticeShift k) * latticeCutoff ρ (y - ρ • latticeShift k) *
    G (modifiedField hΛ (measurableSet_localizationBox ρ k) a) t x' y

/-- The finite sum of the terms of `∇_yP̃_ρ(t, x', y)` over a set `S` of lattice points. -/
def localGreenGradSum (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (ρ : ℝ)
    (S : Finset (LatticeIndex d)) (a : CoefficientField d Λ) (t : ℝ) (x' y : Vec d) : Vec d :=
  ∑ k ∈ S, latticePartition ρ (x' - ρ • latticeShift k) •
    (shiftedCutoff ρ k y • DyG (modifiedField hΛ (measurableSet_localizationBox ρ k) a) t x' y +
      G (modifiedField hΛ (measurableSet_localizationBox ρ k) a) t x' y •
        gradient (shiftedCutoff ρ k) y)

/-- A box `ρk + 12ρ□₀` with `|y − ρk|_∞ ⩽ 5ρ`, `y ∈ x + 12ρ□₀`, lies in `B_r(x)` when
`17(d + 1)ρ ⩽ r`. -/
theorem localizationBox_subset_ball_of_near {ρ r : ℝ} (hρ : 0 < ρ) (hρr : 17 * (d + 1) * ρ ≤ r)
    {x y : Vec d} (hy : y ∈ cube x (12 * ρ)) {k : LatticeIndex d}
    (hk : ∀ i, |(y - ρ • latticeShift k) i| ≤ 5 * ρ) : localizationBox ρ k ⊆ ball x r := by
  intro w hw
  have hcoord : ∀ i, |(w - x) i| ≤ 17 * ρ := by
    intro i
    have h1 : |w i - (ρ • latticeShift k) i| < 12 * ρ / 2 := hw i
    have h2 : |y i - x i| < 12 * ρ / 2 := hy i
    have h3 := hk i
    simp only [Pi.sub_apply] at h3 ⊢
    calc |w i - x i| = |(w i - (ρ • latticeShift k) i) + ((ρ • latticeShift k) i - y i) +
          (y i - x i)| := by congr 1; ring
      _ ≤ |w i - (ρ • latticeShift k) i| + |(ρ • latticeShift k) i - y i| + |y i - x i| :=
          abs_add_three _ _ _
      _ ≤ 17 * ρ := by rw [abs_sub_comm ((ρ • latticeShift k) i)]; linarith
  have hnorm : ‖w - x‖ ≤ 17 * ρ :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hcoord i
  show euclideanNorm (w - x) < r
  calc euclideanNorm (w - x) ≤ d * ‖w - x‖ := euclideanNorm_le_mul_norm _
    _ ≤ d * (17 * ρ) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)
    _ < r := by nlinarith

theorem abs_le_sum_abs_add_of_mem_cube {ρ : ℝ} {x y : Vec d} (hy : y ∈ cube x (12 * ρ))
    (i : Fin d) : |y i| ≤ ∑ j, |x j| + 6 * ρ := by
  have h1 : |y i - x i| < 12 * ρ / 2 := hy i
  have h2 : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 : |y i| ≤ |y i - x i| + |x i| := by
    calc |y i| = |(y i - x i) + x i| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith

/-- On `x + 12ρ□₀`, `P̃_ρ(t, x', y)` is the finite sum over the lattice points of `cutoffWindow`
whose boxes lie in `B_r(x)`. -/
theorem preLocalizedGreen_eq_localGreenSum (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {ρ r : ℝ} (hρ : 0 < ρ)
    (hρr : 17 * (d + 1) * ρ ≤ r) (a : CoefficientField d Λ) (t : ℝ) {x y : Vec d}
    (hy : y ∈ cube x (12 * ρ)) (x' : Vec d) [DecidablePred fun k : LatticeIndex d =>
      localizationBox ρ k ⊆ ball x r] :
    preLocalizedGreen hΛ G ρ a t x' y = localGreenSum hΛ G ρ
      ((cutoffWindow ρ (∑ j, |x j| + 6 * ρ)).filter fun k => localizationBox ρ k ⊆ ball x r)
      a t x' y := by
  rw [preLocalizedGreen_eq_sum_cutoffWindow hΛ G hρ a t x' (abs_le_sum_abs_add_of_mem_cube hy),
    localGreenSum]
  refine (Finset.sum_filter_of_ne fun k _ hne => ?_).symm
  refine localizationBox_subset_ball_of_near hρ hρr hy fun i => ?_
  by_contra hlt
  exact hne (by rw [latticeCutoff_eq_zero hρ (not_le.1 hlt).le, mul_zero, zero_mul])

/-- On `x + 12ρ□₀`, `∇_yP̃_ρ(t, x', y)` is the finite sum over the lattice points of
`cutoffWindow` whose boxes lie in `B_r(x)`. -/
theorem preLocalizedGreenGrad_eq_localGreenGradSum (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {ρ r : ℝ} (hρ : 0 < ρ)
    (hρr : 17 * (d + 1) * ρ ≤ r) (a : CoefficientField d Λ) (t : ℝ) {x y : Vec d}
    (hy : y ∈ cube x (12 * ρ)) (x' : Vec d) [DecidablePred fun k : LatticeIndex d =>
      localizationBox ρ k ⊆ ball x r] :
    preLocalizedGreenGrad hΛ G DyG ρ a t x' y = localGreenGradSum hΛ G DyG ρ
      ((cutoffWindow ρ (∑ j, |x j| + 6 * ρ)).filter fun k => localizationBox ρ k ⊆ ball x r)
      a t x' y := by
  rw [preLocalizedGreenGrad_eq_sum_cutoffWindow hΛ G DyG hρ a t x'
    (abs_le_sum_abs_add_of_mem_cube hy), localGreenGradSum]
  refine (Finset.sum_filter_of_ne fun k _ hne => ?_).symm
  refine localizationBox_subset_ball_of_near hρ hρr hy fun i => ?_
  by_contra hlt
  have hlt' : 5 * ρ < |(y - ρ • latticeShift k) i| := not_le.1 hlt
  have h0 : shiftedCutoff ρ k y = 0 := latticeCutoff_eq_zero hρ hlt'.le
  exact hne (by rw [h0, gradient_shiftedCutoff_eq_zero hρ hlt', zero_smul, smul_zero, zero_add,
    smul_zero])

/-- `∇_yP̃_ρ(t, x, ·)` vanishes off `x + 12ρ□₀`. -/
theorem preLocalizedGreenGrad_eq_zero (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {ρ : ℝ} (hρ : 0 < ρ)
    (a : CoefficientField d Λ) (t : ℝ) {x y : Vec d} (hy : y ∉ cube x (12 * ρ)) :
    preLocalizedGreenGrad hΛ G DyG ρ a t x y = 0 := by
  rw [preLocalizedGreenGrad_eq_sum hΛ G DyG hρ.ne']
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hψ : latticePartition ρ (x - ρ • latticeShift k) = 0
  · rw [hψ, zero_smul]
  · simp only [cube, mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨i, hi⟩ := hy
    have h1 := abs_sub_lt_of_latticePartition_ne_zero hρ hψ i
    have h2 : 5 * ρ < |(y - ρ • latticeShift k) i| := by
      simp only [Pi.sub_apply] at h1 ⊢
      have h3 : |y i - x i| ≤ |y i - (ρ • latticeShift k) i| + |x i - (ρ • latticeShift k) i| := by
        calc |y i - x i| = |(y i - (ρ • latticeShift k) i) - (x i - (ρ • latticeShift k) i)| := by
              congr 1; ring
          _ ≤ _ := abs_sub _ _
      linarith
    have h0 : shiftedCutoff ρ k y = 0 := latticeCutoff_eq_zero hρ h2.le
    rw [h0, gradient_shiftedCutoff_eq_zero hρ h2, zero_smul, smul_zero, zero_add, smul_zero]

/-- **(9.10) for the printed division**: for `17(d + 1)ρ ⩽ r`, `(a, y) ↦ P_ρ(t, x, y)` and
`(a, y) ↦ ∇_yP_ρ(t, x, y)` are `F(B_r(x)) ⊗ Borel`-measurable (AKM.txt 21855-21858). -/
theorem measurable_localizedGreen (hΛ : 1 ≤ Λ) {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2)) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : 17 * (d + 1) * ρ ≤ r)
    (t : ℝ) (x : Vec d) :
    Measurable[(localSigma (ball x r)).prod inferInstance]
        (fun p : CoefficientField d Λ × Vec d => localizedGreen hΛ G ρ p.1 t x p.2) ∧
      Measurable[(localSigma (ball x r)).prod inferInstance]
        (fun p : CoefficientField d Λ × Vec d => localizedGreenGrad hΛ G DyG ρ p.1 t x p.2) := by
  classical
  set m : MeasurableSpace (CoefficientField d Λ × Vec d) :=
    (localSigma (ball x r)).prod inferInstance with hm
  set S := (cutoffWindow ρ (∑ j, |x j| + 6 * ρ)).filter fun k => localizationBox ρ k ⊆ ball x r
    with hS
  have hSb : ∀ k ∈ S, localizationBox ρ k ⊆ ball x r := fun k hk => (Finset.mem_filter.1 hk).2
  have hball : ball x (9 * (d + 1) * ρ) ⊆ ball x r := fun w hw =>
    lt_of_lt_of_le hw (show 9 * ((d : ℝ) + 1) * ρ ≤ r by
      have : (0 : ℝ) ≤ ((d : ℝ) + 1) * ρ := by positivity
      nlinarith)
  -- the measurable building blocks
  have hfst : @Measurable ((CoefficientField d Λ × Vec d) × Vec d) (CoefficientField d Λ × Vec d)
      (m.prod inferInstance) m (fun q => q.1) := @measurable_fst _ _ m _
  have hy3 : Measurable[m.prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d => q.1.2) :=
    (@measurable_snd _ _ (localSigma (ball x r)) _).comp hfst
  have hx3 : Measurable[m.prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d => q.2) := @measurable_snd _ _ m _
  have hy2 : Measurable[m] (fun p : CoefficientField d Λ × Vec d => p.2) :=
    @measurable_snd _ _ (localSigma (ball x r)) _
  have hψc : Continuous (latticePartition (d := d) ρ) :=
    (contDiff_latticePartition ρ (n := 0)).continuous
  have hζc : Continuous (latticeCutoff (d := d) ρ) := (contDiff_latticeCutoff ρ (n := 0)).continuous
  have hsc : ∀ k : LatticeIndex d, Continuous (shiftedCutoff ρ k) := fun k =>
    (contDiff_shiftedCutoff ρ k (n := 1)).continuous
  have hgc : ∀ k : LatticeIndex d, Continuous (gradient (shiftedCutoff ρ k)) := fun k =>
    continuous_pi fun i => continuous_coordinateDerivative (contDiff_shiftedCutoff ρ k) i
  have hfm : Measurable[m.prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d => localGreenSum hΛ G ρ S q.1.1 t q.2 q.1.2) := by
    simp only [localGreenSum]
    refine Finset.measurable_sum _ fun k hk => ?_
    exact ((hψc.measurable.comp (hx3.sub_const _)).mul (hζc.measurable.comp (hy3.sub_const _))).mul
      (measurable_modifiedField_comp_snd hΛ (measurableSet_localizationBox ρ k) (hSb k hk) hG t)
  have hgm : Measurable[m.prod inferInstance]
      (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
        localGreenGradSum hΛ G DyG ρ S q.1.1 t q.2 q.1.2) := by
    simp only [localGreenGradSum]
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (hψc.measurable.comp (hx3.sub_const _)).smul
      ((((hsc k).measurable.comp hy3).smul
        (measurable_modifiedField_comp_snd hΛ (measurableSet_localizationBox ρ k) (hSb k hk) hD t)).add
        ((measurable_modifiedField_comp_snd hΛ (measurableSet_localizationBox ρ k) (hSb k hk) hG t).smul
          ((hgc k).measurable.comp hy3)))
  have hN : Measurable[m] (fun p : CoefficientField d Λ × Vec d =>
      ∫ x', localGreenSum hΛ G ρ S p.1 t x' p.2) :=
    (stronglyMeasurable_integral_snd_l93 m
      (F := fun q : (CoefficientField d Λ × Vec d) × Vec d =>
        localGreenSum hΛ G ρ S q.1.1 t q.2 q.1.2) hfm.stronglyMeasurable).measurable
  have hNg : Measurable[m] (fun p : CoefficientField d Λ × Vec d =>
      (fun i => ∫ x', localGreenGradSum hΛ G DyG ρ S p.1 t x' p.2 i : Vec d)) :=
    measurable_pi_iff.2 fun i =>
      (stronglyMeasurable_integral_snd_l93 m
        (F := fun q : (CoefficientField d Λ × Vec d) × Vec d =>
          localGreenGradSum hΛ G DyG ρ S q.1.1 t q.2 q.1.2 i)
        ((measurable_pi_apply i).comp hgm).stronglyMeasurable).measurable
  have hP : Measurable[m] (fun p : CoefficientField d Λ × Vec d =>
      preLocalizedGreen hΛ G ρ p.1 t x p.2) := by
    simp_rw [preLocalizedGreen_eq_sum hΛ G hρ.ne']
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (measurable_const.mul (hζc.measurable.comp (hy2.sub_const _))).mul
      (measurable_modifiedField_comp hΛ (measurableSet_localizationBox ρ k)
        ((localizationBox_subset_ball hρ hk).trans hball) hG t x)
  have hPg : Measurable[m] (fun p : CoefficientField d Λ × Vec d =>
      preLocalizedGreenGrad hΛ G DyG ρ p.1 t x p.2) := by
    simp_rw [preLocalizedGreenGrad_eq_sum hΛ G DyG hρ.ne']
    refine Finset.measurable_sum _ fun k hk => ?_
    have hU := (localizationBox_subset_ball hρ hk).trans hball
    exact ((((hsc k).measurable.comp hy2).smul
      (measurable_modifiedField_comp hΛ (measurableSet_localizationBox ρ k) hU hD t x)).add
      ((measurable_modifiedField_comp hΛ (measurableSet_localizationBox ρ k) hU hG t x).smul
        ((hgc k).measurable.comp hy2))).const_smul (latticePartition ρ (x - ρ • latticeShift k))
  -- the identities
  have heqN : ∀ (a : CoefficientField d Λ) (y : Vec d), y ∈ cube x (12 * ρ) →
      (fun x' => preLocalizedGreen hΛ G ρ a t x' y) = fun x' => localGreenSum hΛ G ρ S a t x' y :=
    fun a y hy => funext fun x' => preLocalizedGreen_eq_localGreenSum hΛ G hρ hρr a t hy x'
  have heqNg : ∀ (a : CoefficientField d Λ) (y : Vec d), y ∈ cube x (12 * ρ) →
      normalizerGrad hΛ G DyG ρ a t y = fun i => ∫ x', localGreenGradSum hΛ G DyG ρ S a t x' y i :=
    fun a y hy => funext fun i => by
      simp only [normalizerGrad]
      congr 1
      funext x'
      rw [preLocalizedGreenGrad_eq_localGreenGradSum hΛ G DyG hρ hρr a t hy x']
  refine ⟨?_, ?_⟩
  · have h : (fun p : CoefficientField d Λ × Vec d => localizedGreen hΛ G ρ p.1 t x p.2) =
        fun p => (∫ x', localGreenSum hΛ G ρ S p.1 t x' p.2)⁻¹ *
          preLocalizedGreen hΛ G ρ p.1 t x p.2 := by
      funext p
      by_cases hy : p.2 ∈ cube x (12 * ρ)
      · rw [localizedGreen, heqN p.1 p.2 hy]
      · rw [localizedGreen, preLocalizedGreen_eq_zero hΛ G hρ p.1 t hy, mul_zero, mul_zero]
    rw [h]
    exact hN.inv.mul hP
  · have h : (fun p : CoefficientField d Λ × Vec d => localizedGreenGrad hΛ G DyG ρ p.1 t x p.2) =
        fun p => (∫ x', localGreenSum hΛ G ρ S p.1 t x' p.2)⁻¹ •
            preLocalizedGreenGrad hΛ G DyG ρ p.1 t x p.2 -
          (preLocalizedGreen hΛ G ρ p.1 t x p.2 *
            ((∫ x', localGreenSum hΛ G ρ S p.1 t x' p.2) *
              ∫ x', localGreenSum hΛ G ρ S p.1 t x' p.2)⁻¹) •
            (fun i => ∫ x', localGreenGradSum hΛ G DyG ρ S p.1 t x' p.2 i : Vec d) := by
      funext p
      by_cases hy : p.2 ∈ cube x (12 * ρ)
      · rw [localizedGreenGrad, heqN p.1 p.2 hy, heqNg p.1 p.2 hy, div_eq_mul_inv, sq]
      · rw [localizedGreenGrad, preLocalizedGreen_eq_zero hΛ G hρ p.1 t hy,
          preLocalizedGreenGrad_eq_zero hΛ G DyG hρ p.1 t hy]
        simp
    rw [h]
    exact (hN.inv.smul hPg).sub ((hP.mul (hN.mul hN).inv).smul hNg)

/-! ## Joint measurability in `(x', y)` with locality (repair G2) -/

/-- `q ↦ F(a_U(q), t, x(q), y(q))` is measurable for any σ-algebra on the parameter space in which
`q ↦ a(q)` is `F(B)`-measurable for a ball `B ⊇ U`. -/
theorem measurable_modifiedField_comp_of {α β : Type*} [MeasurableSpace β] (mα : MeasurableSpace α)
    (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hU : MeasurableSet U) {z : Vec d} {T : ℝ}
    (hUB : U ⊆ ball z T) {F : CoefficientField d Λ → ℝ → Vec d → Vec d → β}
    (hF : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      F p.1 p.2.1 p.2.2.1 p.2.2.2)) (t : ℝ) {fa : α → CoefficientField d Λ}
    (hfa : @Measurable α _ mα (localSigma (ball z T)) fa) {fx fy : α → Vec d}
    (hfx : Measurable[mα] fx) (hfy : Measurable[mα] fy) :
    Measurable[mα] (fun q => F (modifiedField hΛ hU (fa q)) t (fx q) (fy q)) :=
  hF.comp (((measurable_modifiedField hΛ hU hUB).comp hfa).prodMk
    (measurable_const.prodMk (hfx.prodMk hfy)))

/-- `P̃_ρ(t, x', y)` is the finite sum over the lattice points of `cutoffWindow ρ R` whose boxes lie
in `B`, when `|y_i| ⩽ R` and every box with `|y − ρk|_∞ ⩽ 5ρ` lies in `B`. -/
theorem preLocalizedGreen_eq_localGreenSum_of (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) {ρ R : ℝ} (hρ : 0 < ρ) {B : Set (Vec d)}
    (a : CoefficientField d Λ) (t : ℝ) {y : Vec d} (hR : ∀ i, |y i| ≤ R)
    (hB : ∀ k : LatticeIndex d, (∀ i, |(y - ρ • latticeShift k) i| ≤ 5 * ρ) →
      localizationBox ρ k ⊆ B)
    (x' : Vec d) [DecidablePred fun k : LatticeIndex d => localizationBox ρ k ⊆ B] :
    preLocalizedGreen hΛ G ρ a t x' y = localGreenSum hΛ G ρ
      ((cutoffWindow ρ R).filter fun k => localizationBox ρ k ⊆ B) a t x' y := by
  rw [preLocalizedGreen_eq_sum_cutoffWindow hΛ G hρ a t x' hR, localGreenSum]
  refine (Finset.sum_filter_of_ne fun k _ hne => ?_).symm
  refine hB k fun i => ?_
  by_contra hlt
  exact hne (by rw [latticeCutoff_eq_zero hρ (not_le.1 hlt).le, mul_zero, zero_mul])

/-- `∇_yP̃_ρ(t, x', y)` is the finite sum over the lattice points of `cutoffWindow ρ R` whose boxes
lie in `B`, under the hypotheses of `preLocalizedGreen_eq_localGreenSum_of`. -/
theorem preLocalizedGreenGrad_eq_localGreenGradSum_of (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) {ρ R : ℝ} (hρ : 0 < ρ)
    {B : Set (Vec d)} (a : CoefficientField d Λ) (t : ℝ) {y : Vec d} (hR : ∀ i, |y i| ≤ R)
    (hB : ∀ k : LatticeIndex d, (∀ i, |(y - ρ • latticeShift k) i| ≤ 5 * ρ) →
      localizationBox ρ k ⊆ B)
    (x' : Vec d) [DecidablePred fun k : LatticeIndex d => localizationBox ρ k ⊆ B] :
    preLocalizedGreenGrad hΛ G DyG ρ a t x' y = localGreenGradSum hΛ G DyG ρ
      ((cutoffWindow ρ R).filter fun k => localizationBox ρ k ⊆ B) a t x' y := by
  rw [preLocalizedGreenGrad_eq_sum_cutoffWindow hΛ G DyG hρ a t x' hR, localGreenGradSum]
  refine (Finset.sum_filter_of_ne fun k _ hne => ?_).symm
  refine hB k fun i => ?_
  by_contra hlt
  have hlt' : 5 * ρ < |(y - ρ • latticeShift k) i| := not_le.1 hlt
  have h0 : shiftedCutoff ρ k y = 0 := latticeCutoff_eq_zero hρ hlt'.le
  exact hne (by rw [h0, gradient_shiftedCutoff_eq_zero hρ hlt', zero_smul, smul_zero, zero_add,
    smul_zero])

/-- `|v_i| ⩽ |v|`. -/
theorem abs_apply_le_euclideanNorm_l93 (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_apply_le_euclideanSq_l93 v i)

/-- For `x' ∈ B_s(x)` and `y ∈ x' + 12ρ□₀`: `|y_i| ⩽ ∑_j |x_j| + s + 6ρ`. -/
theorem abs_le_of_mem_ball_of_mem_cube {ρ s : ℝ} {x x' y : Vec d} (hx' : x' ∈ ball x s)
    (hy : y ∈ cube x' (12 * ρ)) (i : Fin d) : |y i| ≤ ∑ j, |x j| + s + 6 * ρ := by
  have h1 : |y i - x' i| < 12 * ρ / 2 := hy i
  have h2 : |x' i - x i| < s :=
    (abs_apply_le_euclideanNorm_l93 (x' - x) i).trans_lt hx'
  have h3 : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h4 : |y i| ≤ |y i - x' i| + |x' i - x i| + |x i| := by
    calc |y i| = |(y i - x' i) + (x' i - x i) + x i| := by congr 1; ring
      _ ≤ _ := abs_add_three _ _ _
  linarith

/-- For `x' ∈ B_s(x)`, `y ∈ x' + 12ρ□₀` and `17(d + 1)ρ ⩽ r`, every box `ρk + 12ρ□₀` with
`|y − ρk|_∞ ⩽ 5ρ` lies in `B_{s+r}(x)`. -/
theorem localizationBox_subset_ball_add_of_near {ρ r s : ℝ} (hρ : 0 < ρ)
    (hρr : 17 * (d + 1) * ρ ≤ r) {x x' y : Vec d} (hx' : x' ∈ ball x s)
    (hy : y ∈ cube x' (12 * ρ)) (k : LatticeIndex d)
    (hk : ∀ i, |(y - ρ • latticeShift k) i| ≤ 5 * ρ) : localizationBox ρ k ⊆ ball x (s + r) := by
  intro w hw
  have h1 : euclideanNorm (w - x') < r := localizationBox_subset_ball_of_near hρ hρr hy hk hw
  have h2 : euclideanNorm (x' - x) < s := hx'
  have h3 := euclideanNorm_add_le' (w - x') (x' - x)
  rw [sub_add_sub_cancel] at h3
  show euclideanNorm (w - x) < s + r
  linarith

/-- The set `{(a, x', y) : x' ∈ B_s(x), y ∈ x' + 12ρ□₀}` is measurable (for any σ-algebra on the
field space). -/
theorem measurableSet_ball_cube_l93 (mα : MeasurableSpace (CoefficientField d Λ)) (x : Vec d)
    (s ρ : ℝ) :
    MeasurableSet[mα.prod inferInstance]
      {p : CoefficientField d Λ × (Vec d × Vec d) | p.2.1 ∈ ball x s ∧ p.2.2 ∈ cube p.2.1 (12 * ρ)} := by
  have hE : IsOpen {q : Vec d × Vec d | q.1 ∈ ball x s ∧ q.2 ∈ cube q.1 (12 * ρ)} := by
    have h1 : {q : Vec d × Vec d | q.2 ∈ cube q.1 (12 * ρ)} =
        ⋂ i : Fin d, {q : Vec d × Vec d | |q.2 i - q.1 i| < 12 * ρ / 2} := by
      ext q; simp [cube]
    have h2 : IsOpen {q : Vec d × Vec d | q.2 ∈ cube q.1 (12 * ρ)} := by
      rw [h1]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    exact ((isOpen_ball_l93 x s).preimage continuous_fst).inter h2
  exact (@measurable_snd _ _ mα _) hE.measurableSet

/-- **(9.10), joint form with locality (repair G2), for the printed division**: for
`17(d + 1)ρ ⩽ r` and `s > 0`, on `x' ∈ B_s(x)` the maps `(a, x', y) ↦ P_ρ(t, x', y)` and
`(a, x', y) ↦ ∇_yP_ρ(t, x', y)` are `F(B_{s+r}(x)) ⊗ Borel`-measurable (AKM.txt 21855-21858): for
`y ∈ x' + 12ρ□₀` only the boxes inside `B_{s+r}(x)` of one fixed finite window contribute. -/
theorem measurable_indicator_localizedGreen (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2)) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : 17 * (d + 1) * ρ ≤ r)
    (t : ℝ) (x : Vec d) (s : ℝ) :
    Measurable[(localSigma (ball x (s + r))).prod inferInstance]
        (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
          (ball x s).indicator (fun x' => localizedGreen hΛ G ρ p.1 t x' p.2.2) p.2.1) ∧
      Measurable[(localSigma (ball x (s + r))).prod inferInstance]
        (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
          (ball x s).indicator (fun x' => localizedGreenGrad hΛ G DyG ρ p.1 t x' p.2.2) p.2.1) := by
  classical
  set B := ball x (s + r) with hBdef
  set m : MeasurableSpace (CoefficientField d Λ × (Vec d × Vec d)) :=
    (localSigma B).prod inferInstance with hm
  set S := (cutoffWindow ρ (∑ j, |x j| + s + 6 * ρ)).filter fun k => localizationBox ρ k ⊆ B
    with hS
  have hSb : ∀ k ∈ S, localizationBox ρ k ⊆ B := fun k hk => (Finset.mem_filter.1 hk).2
  set E := {p : CoefficientField d Λ × (Vec d × Vec d) |
    p.2.1 ∈ ball x s ∧ p.2.2 ∈ cube p.2.1 (12 * ρ)} with hEdef
  have hE : MeasurableSet[m] E := measurableSet_ball_cube_l93 (localSigma B) x s ρ
  -- the measurable building blocks
  have hfst : @Measurable ((CoefficientField d Λ × (Vec d × Vec d)) × Vec d)
      (CoefficientField d Λ × (Vec d × Vec d)) (m.prod inferInstance) m (fun q => q.1) :=
    @measurable_fst _ _ m _
  have ha3 : @Measurable ((CoefficientField d Λ × (Vec d × Vec d)) × Vec d) (CoefficientField d Λ)
      (m.prod inferInstance) (localSigma B) (fun q => q.1.1) :=
    (@measurable_fst _ _ (localSigma B) _).comp hfst
  have hy3 : Measurable[m.prod inferInstance]
      (fun q : (CoefficientField d Λ × (Vec d × Vec d)) × Vec d => q.1.2.2) :=
    measurable_snd.comp ((@measurable_snd _ _ (localSigma B) _).comp hfst)
  have hx3 : Measurable[m.prod inferInstance]
      (fun q : (CoefficientField d Λ × (Vec d × Vec d)) × Vec d => q.2) := @measurable_snd _ _ m _
  have ha2 : @Measurable (CoefficientField d Λ × (Vec d × Vec d)) (CoefficientField d Λ) m
      (localSigma B) (fun p => p.1) := @measurable_fst _ _ (localSigma B) _
  have hx2 : Measurable[m] (fun p : CoefficientField d Λ × (Vec d × Vec d) => p.2.1) :=
    measurable_fst.comp (@measurable_snd _ _ (localSigma B) _)
  have hy2 : Measurable[m] (fun p : CoefficientField d Λ × (Vec d × Vec d) => p.2.2) :=
    measurable_snd.comp (@measurable_snd _ _ (localSigma B) _)
  have hψc : Continuous (latticePartition (d := d) ρ) :=
    (contDiff_latticePartition ρ (n := 0)).continuous
  have hζc : Continuous (latticeCutoff (d := d) ρ) := (contDiff_latticeCutoff ρ (n := 0)).continuous
  have hsc : ∀ k : LatticeIndex d, Continuous (shiftedCutoff ρ k) := fun k =>
    (contDiff_shiftedCutoff ρ k (n := 1)).continuous
  have hgc : ∀ k : LatticeIndex d, Continuous (gradient (shiftedCutoff ρ k)) := fun k =>
    continuous_pi fun i => continuous_coordinateDerivative (contDiff_shiftedCutoff ρ k) i
  have hsum : ∀ {α : Type _} (mα : MeasurableSpace α) {fa : α → CoefficientField d Λ}
      (_ : @Measurable α _ mα (localSigma B) fa) {fx fy : α → Vec d}
      (_ : Measurable[mα] fx) (_ : Measurable[mα] fy),
      Measurable[mα] (fun q => localGreenSum hΛ G ρ S (fa q) t (fx q) (fy q)) := by
    intro α mα fa hfa fx fy hfx hfy
    simp only [localGreenSum]
    refine Finset.measurable_sum _ fun k hk => ?_
    exact ((hψc.measurable.comp (hfx.sub_const _)).mul (hζc.measurable.comp (hfy.sub_const _))).mul
      (measurable_modifiedField_comp_of mα hΛ (measurableSet_localizationBox ρ k) (hSb k hk) hG t
        hfa hfx hfy)
  have hgsum : ∀ {α : Type _} (mα : MeasurableSpace α) {fa : α → CoefficientField d Λ}
      (_ : @Measurable α _ mα (localSigma B) fa) {fx fy : α → Vec d}
      (_ : Measurable[mα] fx) (_ : Measurable[mα] fy),
      Measurable[mα] (fun q => localGreenGradSum hΛ G DyG ρ S (fa q) t (fx q) (fy q)) := by
    intro α mα fa hfa fx fy hfx hfy
    simp only [localGreenGradSum]
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (hψc.measurable.comp (hfx.sub_const _)).smul
      ((((hsc k).measurable.comp hfy).smul
        (measurable_modifiedField_comp_of mα hΛ (measurableSet_localizationBox ρ k) (hSb k hk) hD t
          hfa hfx hfy)).add
        ((measurable_modifiedField_comp_of mα hΛ (measurableSet_localizationBox ρ k) (hSb k hk) hG t
          hfa hfx hfy).smul ((hgc k).measurable.comp hfy)))
  have hN : Measurable[m] (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
      ∫ x'', localGreenSum hΛ G ρ S p.1 t x'' p.2.2) :=
    (stronglyMeasurable_integral_snd_l93 m
      (F := fun q : (CoefficientField d Λ × (Vec d × Vec d)) × Vec d =>
        localGreenSum hΛ G ρ S q.1.1 t q.2 q.1.2.2)
      (hsum (m.prod inferInstance) ha3 hx3 hy3).stronglyMeasurable).measurable
  have hNg : Measurable[m] (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
      (fun i => ∫ x'', localGreenGradSum hΛ G DyG ρ S p.1 t x'' p.2.2 i : Vec d)) :=
    measurable_pi_iff.2 fun i =>
      (stronglyMeasurable_integral_snd_l93 m
        (F := fun q : (CoefficientField d Λ × (Vec d × Vec d)) × Vec d =>
          localGreenGradSum hΛ G DyG ρ S q.1.1 t q.2 q.1.2.2 i)
        ((measurable_pi_apply i).comp
          (hgsum (m.prod inferInstance) ha3 hx3 hy3)).stronglyMeasurable).measurable
  have hP : Measurable[m] (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
      localGreenSum hΛ G ρ S p.1 t p.2.1 p.2.2) := hsum m ha2 hx2 hy2
  have hPg : Measurable[m] (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
      localGreenGradSum hΛ G DyG ρ S p.1 t p.2.1 p.2.2) := hgsum m ha2 hx2 hy2
  -- the identities on `E`
  have heq : ∀ (a : CoefficientField d Λ) (x' y : Vec d), x' ∈ ball x s → y ∈ cube x' (12 * ρ) →
      ∀ x'', preLocalizedGreen hΛ G ρ a t x'' y = localGreenSum hΛ G ρ S a t x'' y :=
    fun a x' y hx' hy x'' => preLocalizedGreen_eq_localGreenSum_of hΛ G hρ a t
      (abs_le_of_mem_ball_of_mem_cube hx' hy)
      (localizationBox_subset_ball_add_of_near hρ hρr hx' hy) x''
  have heqg : ∀ (a : CoefficientField d Λ) (x' y : Vec d), x' ∈ ball x s →
      y ∈ cube x' (12 * ρ) → ∀ x'',
      preLocalizedGreenGrad hΛ G DyG ρ a t x'' y = localGreenGradSum hΛ G DyG ρ S a t x'' y :=
    fun a x' y hx' hy x'' => preLocalizedGreenGrad_eq_localGreenGradSum_of hΛ G DyG hρ a t
      (abs_le_of_mem_ball_of_mem_cube hx' hy)
      (localizationBox_subset_ball_add_of_near hρ hρr hx' hy) x''
  refine ⟨?_, ?_⟩
  · have h : (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
          (ball x s).indicator (fun x' => localizedGreen hΛ G ρ p.1 t x' p.2.2) p.2.1) =
        E.indicator fun p => (∫ x'', localGreenSum hΛ G ρ S p.1 t x'' p.2.2)⁻¹ *
          localGreenSum hΛ G ρ S p.1 t p.2.1 p.2.2 := by
      funext p
      obtain ⟨a, x', y⟩ := p
      dsimp only
      by_cases hx' : x' ∈ ball x s
      · rw [indicator_of_mem hx']
        by_cases hy : y ∈ cube x' (12 * ρ)
        · rw [indicator_of_mem (show (a, (x', y)) ∈ E from ⟨hx', hy⟩), localizedGreen,
            heq a x' y hx' hy x', show (fun x'' => preLocalizedGreen hΛ G ρ a t x'' y) =
              fun x'' => localGreenSum hΛ G ρ S a t x'' y from funext (heq a x' y hx' hy)]
        · rw [indicator_of_notMem (show (a, (x', y)) ∉ E from fun h => hy h.2),
            localizedGreen_eq_zero hΛ G hρ a t hy]
      · rw [indicator_of_notMem hx', indicator_of_notMem (show (a, (x', y)) ∉ E from
          fun h => hx' h.1)]
    rw [h]
    exact (hN.inv.mul hP).indicator hE
  · have h : (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
          (ball x s).indicator (fun x' => localizedGreenGrad hΛ G DyG ρ p.1 t x' p.2.2) p.2.1) =
        E.indicator fun p => (∫ x'', localGreenSum hΛ G ρ S p.1 t x'' p.2.2)⁻¹ •
            localGreenGradSum hΛ G DyG ρ S p.1 t p.2.1 p.2.2 -
          (localGreenSum hΛ G ρ S p.1 t p.2.1 p.2.2 /
            (∫ x'', localGreenSum hΛ G ρ S p.1 t x'' p.2.2) ^ 2) •
            (fun i => ∫ x'', localGreenGradSum hΛ G DyG ρ S p.1 t x'' p.2.2 i : Vec d) := by
      funext p
      obtain ⟨a, x', y⟩ := p
      dsimp only
      by_cases hx' : x' ∈ ball x s
      · rw [indicator_of_mem hx']
        by_cases hy : y ∈ cube x' (12 * ρ)
        · have hNe : (∫ x'', preLocalizedGreen hΛ G ρ a t x'' y) =
              ∫ x'', localGreenSum hΛ G ρ S a t x'' y := by
            rw [show (fun x'' => preLocalizedGreen hΛ G ρ a t x'' y) =
              fun x'' => localGreenSum hΛ G ρ S a t x'' y from funext (heq a x' y hx' hy)]
          have hNg' : normalizerGrad hΛ G DyG ρ a t y =
              fun i => ∫ x'', localGreenGradSum hΛ G DyG ρ S a t x'' y i := by
            funext i
            simp only [normalizerGrad]
            congr 1
            funext x''
            rw [heqg a x' y hx' hy x'']
          rw [indicator_of_mem (show (a, (x', y)) ∈ E from ⟨hx', hy⟩), localizedGreenGrad, hNe,
            hNg', heq a x' y hx' hy x', heqg a x' y hx' hy x']
        · rw [indicator_of_notMem (show (a, (x', y)) ∉ E from fun h => hy h.2), localizedGreenGrad,
            preLocalizedGreen_eq_zero hΛ G hρ a t hy,
            preLocalizedGreenGrad_eq_zero hΛ G DyG hρ a t hy]
          simp
      · rw [indicator_of_notMem hx', indicator_of_notMem (show (a, (x', y)) ∉ E from
          fun h => hx' h.1)]
    rw [h]
    exact ((hN.inv.smul hPg).sub ((hP.div (hN.pow_const 2)).smul hNg)).indicator hE

end QSH
