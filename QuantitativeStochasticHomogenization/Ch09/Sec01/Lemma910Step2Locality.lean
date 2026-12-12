import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma94Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Mean
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersionLocal

/-!
# Lemma 9.10, Step 2 on the `z`-side: locality of the cube integrals of `h_r`

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22704-22790.

ROUTE DEVIATION (erratum L910-S2). Step 2 runs on the `z`-side (check coord-check-L910-S1S2,
ruling lc-coord2 10 Dec 02:24Z) with `h_r(z) = u′(r, τ, z) W_r(z)`,
`W_r(z) = ∫ (ā − a(y)) ∇_yP_r(τ, z, y)·∇P̄(s, x − y) dy`. The printed step uses that the localized
summands are local: here the integral of `h_r` over a set `Q ⊆ B_ρ(z′)` is almost surely equal to an
`F(B_{ρ+r+1}(z′))`-measurable random variable
(`exists_localSigma_ae_eq_setIntegral_localizedFlux`). Printed facts used: `g(y)` is
`F(B₁(y))`-measurable, `∇_yP_r(τ, z, ·)` is `F(B_r(z))`-measurable (9.10) and vanishes off
`B̄_{r−1}(z)` (9.11); library input: the measurable version of `a` is local
(`measurable_coefficientVersion_local`). Difference of form (lc-chk2 FORCED, L910-RQ1), as in Lemma 9.4
(`lemma_9_4_of`): `g` is not given jointly
measurable for `F(U) ⊗ Borel`, so the integral is `F(U)`-measurable up to a null set, by conditional
expectation (`integral_mul_integral_eq_condExp_mul`, `ae_eq_condExp_of_forall_integral_mul_eq`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Helpers

theorem localSigma_mono_l910 {U V : Set (Vec d)} (h : U ⊆ V) :
    localSigma (Λ := Λ) U ≤ localSigma V := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le ⟨u.1, u.2.trans h⟩ le_rfl

theorem localSigma_le_l910 (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  unfold localSigma
  refine iSup_le fun u => ?_
  exact le_iSup_of_le u.1 le_rfl

theorem prod_le_prod_l910 {α β : Type*} {m₁ m₂ : MeasurableSpace α} {mβ : MeasurableSpace β}
    (h : m₁ ≤ m₂) : m₁.prod mβ ≤ m₂.prod mβ := by
  unfold MeasurableSpace.prod
  exact sup_le_sup_right (MeasurableSpace.comap_mono h) _

theorem measurable_dot_l910 {α : Type*} [MeasurableSpace α] {f h : α → Vec d}
    (hf : Measurable f) (hh : Measurable h) : Measurable fun z => dot (f z) (h z) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hh)

theorem abs_dot_le_of_norm_le_one_l910 {u v : Vec d} (hu : euclideanNorm u ≤ 1) :
    |dot u v| ≤ euclideanNorm v :=
  (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans
    (mul_le_of_le_one_left (euclideanNorm_nonneg _) hu)

/-- `integral_mul_integral_eq_condExp_mul` (Lemma 9.4) for integrands on `P ⊗ ν`, with `ν` on any
space. -/
theorem integral_mul_integral_eq_condExp_mul_l910 {U : Set (Vec d)}
    {P : Measure (CoefficientField d Λ)} [IsFiniteMeasure P] {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν]
    {Φ : CoefficientField d Λ × β → ℝ} (hΦ : Integrable Φ (P.prod ν))
    (hΦm : ∀ y, StronglyMeasurable[localSigma U] fun a => Φ (a, y))
    {W : CoefficientField d Λ → ℝ} (hW : Measurable W) {c : ℝ} (hWc : ∀ a, |W a| ≤ c) :
    ∫ a, W a * (∫ y, Φ (a, y) ∂ν) ∂P =
      ∫ a, condExp (localSigma U) P W a * (∫ y, Φ (a, y) ∂ν) ∂P := by
  have hm := localSigma_le_l910 (Λ := Λ) U
  have hEW : ∀ᵐ a ∂P, |condExp (localSigma U) P W a| ≤ c :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hWc)
  have hEWm : StronglyMeasurable (condExp (localSigma U) P W) := stronglyMeasurable_condExp.mono hm
  have hI1 : Integrable (fun p : CoefficientField d Λ × β => W p.1 * Φ p) (P.prod ν) :=
    hΦ.bdd_mul (hW.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hWc p.1)
  have hI2 : Integrable (fun p : CoefficientField d Λ × β => condExp (localSigma U) P W p.1 * Φ p)
      (P.prod ν) :=
    hΦ.bdd_mul (hEWm.comp_measurable measurable_fst).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae
        (p := fun a => ‖condExp (localSigma U) P W a‖ ≤ c) (hEW.mono fun a ha => by
          rw [Real.norm_eq_abs]; exact ha))
  have e1 : ∫ a, W a * (∫ y, Φ (a, y) ∂ν) ∂P = ∫ y, ∫ a, W a * Φ (a, y) ∂P ∂ν := by
    simp_rw [← integral_const_mul]
    exact (integral_prod _ hI1).symm.trans (integral_prod_symm _ hI1)
  have e2 : ∫ a, condExp (localSigma U) P W a * (∫ y, Φ (a, y) ∂ν) ∂P =
      ∫ y, ∫ a, condExp (localSigma U) P W a * Φ (a, y) ∂P ∂ν := by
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

end Helpers

set_option maxHeartbeats 800000 in
/-- ROUTE DEVIATION (erratum L910-S2): the localized summand is `h_r` on the `z`-side. Each integrand
`g(y)·∇_yP_r(τ, z, y) W_r(z)` with `|y − z| ⩽ r − 1` is `F(B_{ρ+r+1}(z′))`-measurable
(`localDependence`, (9.10), and `W_r(z)` through `measurable_coefficientVersion_local`); the
integrands vanish almost everywhere off `B̄_{r−1}(z)` ((9.11)).

**Locality of the cube integrals of `h_r`** (Step 2 of Lemma 9.10 on the `z`-side): for a
measurable `Q ⊆ B_ρ(z′)`, `∫_Q u′(r, τ, z) W_r(z) dz` is almost surely equal to an
`F(B_{ρ+r+1}(z′))`-measurable random variable.

Difference of form (lc-chk2 L910-RQ1, FORCED): AKM 22785-22786 "For each y ∈ ℝ^d, the random
variables f(r, y) and g_k(r, y) are F(B_r(y))-measurable and F(B_{2^k r}(y))-measurable, respectively.
We may therefore apply Lemmas A.12 and A.4" passes from per-point measurability to the cube
integrals; the printed per-point locality of `g` (21646, `localDependence`) gives no jointly
`F(U) ⊗ Borel`-measurable version, so the cube integrals are almost surely equal to local variables
(conditional expectation, as in Lemma 9.4), not local themselves, and Lemma A.12 is applied to the
local versions, equal almost surely. -/
theorem exists_localSigma_ae_eq_setIntegral_localizedFlux (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) {C₀ : ℝ} {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) {r : ℝ}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C₀ r G DyG Pr DPr) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (r ^ 2))
    {A : Mat d} (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {s : ℝ} (hs : 0 < s)
    (x z' : Vec d) {ρ : ℝ} (hρ : 0 < ρ) {Q : Set (Vec d)} (hQm : MeasurableSet Q)
    (hQ : Q ⊆ ball z' ρ) :
    ∃ X : CoefficientField d Λ → ℝ, Measurable[localSigma (ball z' (ρ + r + 1))] X ∧
      (fun a => ∫ z in Q, semigroupSolution g DPr a τ z *
          ∫ y, dot ((A - a y).mulVec (DPr a τ z y))
            (gradient (homogenizedHeatKernel A s) (x - y))) =ᵐ[P] X := by
  have : IsProbabilityMeasure P := hD.law.1
  have hτ0 : 0 < τ := hτ.1
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C₁, hC₁, h99⟩ := exists_lintegral_greenGradient_le hE1 hΛ
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨Cg, hCg, hgb⟩ := exists_gradient_homogenizedHeatKernel_le_uniform (d := d) hα
  set U : Set (Vec d) := ball z' (ρ + r + 1) with hUdef
  have hF : localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) :=
    localSigma_le_l910 _
  -- the gradient of `P̄(s)`
  set N : Vec d → Vec d := gradient (homogenizedHeatKernel A s) with hNdef
  have hNc : Continuous N :=
    continuous_pi fun i => continuous_coordinateDerivative_homogenizedHeatKernel hsymm s i
  set Gb : ℝ := Cg * s ^ (-(1 / 2 : ℝ)) * s ^ (-(d : ℝ) / 2) with hGbdef
  have hGb0 : 0 ≤ Gb := by positivity
  have hGb : ∀ w, euclideanNorm (N w) ≤ Gb := fun w => by
    refine (hgb A hsymm hA s hs w).trans (mul_le_of_le_one_right hGb0 ?_)
    rw [Real.exp_le_one_iff]
    have hq : 0 ≤ euclideanSq w := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have : 0 ≤ (2 * Λ)⁻¹ * euclideanSq w / (4 * s) := by positivity
    rw [neg_mul, neg_div]
    linarith
  -- the uniform `L¹` bound (9.36) of `∇_yP_r(τ, z, ·)`
  set M : ℝ := (C₁ + max C₀ 1 * (Real.pi * max C₀ 1) ^ ((d : ℝ) / 2)) / Real.sqrt τ with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    refine div_nonneg (add_nonneg hC₁.le (mul_nonneg (zero_le_one.trans (le_max_right _ _))
      (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le (zero_le_one.trans (le_max_right _ _))) _)))
      (Real.sqrt_nonneg _)
  have hmP : ∀ a z, Measurable fun y => DPr a τ z y := fun a z =>
    measurable_section_of_prod (hL.measurable τ hτ z).2.1 a
  have hL1 : ∀ a z, ∫⁻ y, ENNReal.ofReal (euclideanNorm (DPr a τ z y)) ≤ ENNReal.ofReal M := by
    intro a z
    have hmGa : Measurable fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2 :=
      hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
    have hmG : Measurable fun y => DyG a τ z y :=
      hmGa.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact lintegral_gradY_localized_le hL a hτ z hC₁.le hmG (hmP a z)
      (h99 a (G a) (DxG a) (DyG a) (hD.green a) hmGa (hD.sliceGradY a) τ hτ0 z)
  have hDint : ∀ a z, Integrable fun y => euclideanNorm (DPr a τ z y) := fun a z =>
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp
        (hmP a z))).aemeasurable ((hL1 a z).trans_lt ENNReal.ofReal_lt_top).ne).congr
      (Eventually.of_forall fun _ => ENNReal.toReal_ofReal (euclideanNorm_nonneg _))
  have hDle : ∀ a z, ∫ y, euclideanNorm (DPr a τ z y) ≤ M := fun a z => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => euclideanNorm_nonneg _)
      (hDint a z).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hL1 a z)
  -- `∇_yP_r(τ, z, ·) = 0` almost everywhere off `S_z = B̄_{r−1}(z)` ((9.11))
  set T : Set (Vec d × Vec d) := {q | euclideanNorm (q.2 - q.1) ≤ r - 1} with hTdef
  have hTc : IsClosed T :=
    isClosed_le (continuous_euclideanNorm_vec.comp (continuous_snd.sub continuous_fst))
      continuous_const
  have hTm : MeasurableSet T := hTc.measurableSet
  have hzero : ∀ a z, ∀ᵐ y, (z, y) ∉ T → DPr a τ z y = 0 := by
    intro a z
    have hSc : IsClosed {y : Vec d | euclideanNorm (y - z) ≤ r - 1} :=
      isClosed_le (continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const))
        continuous_const
    have h0 : ∀ i : Fin d, ∀ᵐ y, y ∉ {y : Vec d | euclideanNorm (y - z) ≤ r - 1} →
        DPr a τ z y i = 0 := fun i =>
      ae_weakGradient_eq_zero_off_closed (hL.weakGradient a τ hτ z) hSc
        (fun y hy => hL.support a τ hτ z y fun hb =>
          hy (le_of_lt (show euclideanNorm (y - z) < r - 1 from hb))) i
    rw [← ae_all_iff] at h0
    exact h0.mono fun y hy hyT => funext fun i => hy i hyT
  have hTball : ∀ z y, (z, y) ∈ T → y ∈ ball z r := fun z y h => by
    show euclideanNorm (y - z) < r
    have : euclideanNorm (y - z) ≤ r - 1 := h
    linarith
  -- the jointly measurable cut-off of `∇_yP_r` on `B_ρ(z′)`
  set D : CoefficientField d Λ → Vec d → Vec d → Vec d := fun a z y =>
    (ball z' ρ).indicator (fun x' => DPr a τ x' y) z with hDdef
  have hDeq : ∀ a z y, z ∈ Q → D a z y = DPr a τ z y := fun a z y hz => by
    rw [hDdef]
    exact indicator_of_mem (hQ hz) _
  have hDm : Measurable fun p : CoefficientField d Λ × (Vec d × Vec d) => D p.1 p.2.1 p.2.2 :=
    ((hL.measurable τ hτ z').2.2 ρ hρ).2.mono (prod_le_prod_l910 (localSigma_le_l910 _)) le_rfl
  -- `W′(a, z)`, the flux with the measurable version and the cut-off
  have hDq : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d => D q.1.1 q.1.2 q.2 :=
    hDm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hent : ∀ i j : Fin d, Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      A i j - coefficientVersionEntry i j q.1.1 q.2 := fun i j => by
    have h0 := (measurable_coefficientVersionEntry (d := d) (Λ := Λ) i j).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d => q.2))
    simp only [Function.comp_def] at h0
    exact measurable_const.sub h0
  have hw3 : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d => N (x - q.2) :=
    hNc.measurable.comp (measurable_const.sub measurable_snd)
  obtain ⟨w, hwdef⟩ : ∃ w : (CoefficientField d Λ × Vec d) × Vec d → ℝ, w = fun q =>
      T.indicator (fun _ => (1 : ℝ)) (q.1.2, q.2) *
        ∑ i, ∑ j, (A i j - coefficientVersionEntry i j q.1.1 q.2) * D q.1.1 q.1.2 q.2 j *
          N (x - q.2) i := ⟨_, rfl⟩
  have hwm : Measurable w := by
    rw [hwdef]
    refine ((measurable_const.indicator hTm).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul ?_
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((hent i j).mul ((measurable_pi_apply j).comp hDq)).mul ((measurable_pi_apply i).comp hw3)
  set W' : CoefficientField d Λ → Vec d → ℝ := fun a z => ∫ y, w ((a, z), y) with hW'def
  have hW'm : Measurable fun p : CoefficientField d Λ × Vec d => W' p.1 p.2 :=
    hwm.stronglyMeasurable.integral_prod_right'.measurable
  -- `W′ = W_r` on `Q`, and its bound
  have hWeq : ∀ a z, z ∈ Q → ∫ y, dot ((A - a y).mulVec (DPr a τ z y)) (N (x - y)) = W' a z := by
    intro a z hz
    refine integral_congr_ae ?_
    filter_upwards [hzero a z, ae_coefficientVersion_eq a] with y hy hcv
    simp only [hwdef]
    rw [hDeq a z y hz]
    by_cases hyT : (z, y) ∈ T
    · rw [indicator_of_mem hyT, one_mul]
      unfold dot Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : coefficientVersionEntry i j a y = a y i j := by
        show coefficientVersion a y i j = _
        rw [hcv]
      rw [hij]
      rfl
    · rw [indicator_of_notMem hyT, zero_mul, hy hyT]
      simp [dot]
  have hsq : ∀ ξ : Vec d, 0 ≤ euclideanSq ξ := fun ξ => by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hWb : ∀ a z, z ∈ Q → |W' a z| ≤ 2 * Λ * M * Gb := by
    intro a z hz
    rw [← hWeq a z hz]
    have hAb : ∀ ξ : Vec d, 0 ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ :=
      fun ξ => ⟨(hsq ξ).trans (hA ξ).1, (hA ξ).2⟩
    have hab : ∀ y, ∀ ξ : Vec d, 0 ≤ dot ξ ((a y).mulVec ξ) ∧
        dot ξ ((a y).mulVec ξ) ≤ Λ * euclideanSq ξ := fun y ξ =>
      ⟨(hsq ξ).trans (a.elliptic y ξ).1,
        (a.elliptic y ξ).2⟩
    have hpt : ∀ y, |dot ((A - a y).mulVec (DPr a τ z y)) (N (x - y))| ≤
        2 * Λ * Gb * euclideanNorm (DPr a τ z y) := fun y => by
      have h := abs_dot_sub_mulVec_le hsymm (a.symmetric y) hΛ0.le hAb (hab y) (DPr a τ z y)
        (N (x - y))
      calc _ ≤ 2 * Λ * euclideanNorm (DPr a τ z y) * euclideanNorm (N (x - y)) := h
        _ ≤ 2 * Λ * euclideanNorm (DPr a τ z y) * Gb :=
            mul_le_mul_of_nonneg_left (hGb _) (by positivity [euclideanNorm_nonneg (DPr a τ z y)])
        _ = _ := by ring
    calc |∫ y, dot ((A - a y).mulVec (DPr a τ z y)) (N (x - y))|
        ≤ ∫ y, 2 * Λ * Gb * euclideanNorm (DPr a τ z y) :=
          abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
            (Eventually.of_forall fun y => abs_nonneg _) ((hDint a z).const_mul _)
            (Eventually.of_forall hpt))
      _ = 2 * Λ * Gb * ∫ y, euclideanNorm (DPr a τ z y) := integral_const_mul _ _
      _ ≤ 2 * Λ * Gb * M := mul_le_mul_of_nonneg_left (hDle a z) (by positivity)
      _ = 2 * Λ * M * Gb := by ring
  -- the integrand `Φ(a, (z, y))`
  set Φ : CoefficientField d Λ × (Vec d × Vec d) → ℝ := fun p =>
    Q.indicator (fun _ => (1 : ℝ)) p.2.1 * T.indicator (fun _ => (1 : ℝ)) p.2 *
      (-dot (g p.1 p.2.2) (D p.1 p.2.1 p.2.2)) * W' p.1 p.2.1 with hΦdef
  have hΦm : Measurable Φ := by
    refine (((measurable_const.indicator hQm).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_const.indicator hTm).comp measurable_snd)).mul ?_ |>.mul ?_
    · exact (measurable_dot_l910 (hD.stationary.1.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hDm).neg
    · exact hW'm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  set Bd : ℝ := 2 * Λ * M * Gb with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  -- the dominating function `1_Q(z) Bd |∇_yP_r(τ, z, y)|`
  set b : CoefficientField d Λ → Vec d × Vec d → ℝ := fun a q =>
    Q.indicator (fun _ => (1 : ℝ)) q.1 * (Bd * euclideanNorm (D a q.1 q.2)) with hbdef
  have hΦb : ∀ a, ∀ᵐ q ∂(volume : Measure (Vec d × Vec d)), ‖Φ (a, q)‖ ≤ b a q := by
    intro a
    have hg : ∀ᵐ q ∂(volume : Measure (Vec d × Vec d)), euclideanNorm (g a q.2) ≤ 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))
        (ν := (volume : Measure (Vec d)))).ae (hD.bounded a)
    filter_upwards [hg] with q hq
    rw [Real.norm_eq_abs]
    simp only [hΦdef, hbdef]
    by_cases hz : q.1 ∈ Q
    · rw [indicator_of_mem hz, one_mul, one_mul, abs_mul, abs_mul, hDeq a q.1 q.2 hz]
      have h1 : |T.indicator (fun _ => (1 : ℝ)) q| ≤ 1 := by
        by_cases hT : q ∈ T <;> simp [hT]
      have h2 : |-dot (g a q.2) (DPr a τ q.1 q.2)| ≤ euclideanNorm (DPr a τ q.1 q.2) := by
        rw [abs_neg]; exact abs_dot_le_of_norm_le_one_l910 hq
      have h3 := hWb a q.1 hz
      have hn := euclideanNorm_nonneg (DPr a τ q.1 q.2)
      calc |T.indicator (fun _ => (1 : ℝ)) q| * |-dot (g a q.2) (DPr a τ q.1 q.2)| * |W' a q.1|
          ≤ 1 * euclideanNorm (DPr a τ q.1 q.2) * Bd := by gcongr
        _ = Bd * euclideanNorm (DPr a τ q.1 q.2) := by ring
    · rw [indicator_of_notMem hz]
      simp
  have hQfin : volume Q < ⊤ :=
    (measure_mono hQ).trans_lt (lt_top_iff_ne_top.2 (volume_ball_ne_top' z' ρ))
  have hbm : ∀ a, Measurable (b a) := fun a =>
    ((measurable_const.indicator hQm).comp measurable_fst).mul (measurable_const.mul
      (continuous_euclideanNorm_vec.measurable.comp
        (hDm.comp (measurable_const.prodMk measurable_id))))
  have hbsec : ∀ a z, Integrable fun y => b a (z, y) := by
    intro a z
    by_cases hz : z ∈ Q
    · refine ((hDint a z).const_mul Bd).congr (Eventually.of_forall fun y => ?_)
      simp only [hbdef, indicator_of_mem hz, one_mul, hDeq a z y hz]
    · simp only [hbdef, indicator_of_notMem hz, zero_mul]
      exact integrable_zero _ _ _
  have hbint : ∀ a z, ∫ y, b a (z, y) ≤ Q.indicator (fun _ => Bd * M) z := by
    intro a z
    by_cases hz : z ∈ Q
    · simp only [hbdef, indicator_of_mem hz, one_mul, hDeq a z _ hz]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hDle a z) hBd0
    · simp [hbdef, hz]
  have hQi : Integrable (Q.indicator fun _ : Vec d => Bd * M) :=
    (integrable_indicator_iff hQm).2 (integrableOn_const hQfin.ne)
  have hbi : ∀ a, Integrable (b a) (volume : Measure (Vec d × Vec d)) := by
    intro a
    rw [show (volume : Measure (Vec d × Vec d)) = volume.prod volume from rfl,
      integrable_prod_iff (hbm a).aestronglyMeasurable]
    refine ⟨Eventually.of_forall (hbsec a), hQi.mono'
      ((hbm a).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    have hb0 : ∀ y, 0 ≤ b a (z, y) := fun y => by
      simp only [hbdef]
      by_cases hz : z ∈ Q
      · rw [indicator_of_mem hz]; positivity [euclideanNorm_nonneg (D a z y)]
      · rw [indicator_of_notMem hz, zero_mul]
    simp_rw [Real.norm_of_nonneg (hb0 _)]
    exact hbint a z
  have hbtot : ∀ a, ∫ q, b a q ≤ volume.real Q * (Bd * M) := by
    intro a
    rw [show (volume : Measure (Vec d × Vec d)) = volume.prod volume from rfl,
      integral_prod _ (hbi a)]
    calc ∫ z, ∫ y, b a (z, y) ≤ ∫ z, Q.indicator (fun _ => Bd * M) z :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => integral_nonneg fun y => by
            simp only [hbdef]
            by_cases hz : z ∈ Q
            · rw [indicator_of_mem hz]; positivity [euclideanNorm_nonneg (D a z y)]
            · simp [hz]) hQi (Eventually.of_forall (hbint a))
      _ = volume.real Q * (Bd * M) := by
          rw [integral_indicator hQm, setIntegral_const, smul_eq_mul]
  have hΦsec : ∀ a, Integrable (fun q => Φ (a, q)) (volume : Measure (Vec d × Vec d)) :=
    fun a => (hbi a).mono' (hΦm.comp measurable_prodMk_left).aestronglyMeasurable (hΦb a)
  have hΦi : Integrable Φ (P.prod volume) := by
    rw [integrable_prod_iff hΦm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hΦsec, ?_⟩
    refine Integrable.of_bound
      (hΦm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (volume.real Q * (Bd * M)) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
    exact (integral_mono_ae (hΦsec a).norm (hbi a) (hΦb a)).trans (hbtot a)
  -- the cube integral is the integral of `Φ`
  have hZ : ∀ a, (∫ z in Q, semigroupSolution g DPr a τ z *
      ∫ y, dot ((A - a y).mulVec (DPr a τ z y)) (N (x - y))) = ∫ q, Φ (a, q) := by
    intro a
    rw [show (volume : Measure (Vec d × Vec d)) = volume.prod volume from rfl,
      integral_prod _ (hΦsec a), ← integral_indicator hQm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz, hWeq a z hz]
      simp only [hΦdef, indicator_of_mem hz, one_mul]
      rw [integral_mul_const]
      congr 1
      unfold semigroupSolution
      rw [← integral_neg]
      refine integral_congr_ae ((hzero a z).mono fun y hy => ?_)
      show -dot (g a y) (DPr a τ z y) =
        T.indicator (fun _ => (1 : ℝ)) (z, y) * -dot (g a y) (D a z y)
      rw [hDeq a z y hz]
      by_cases hyT : (z, y) ∈ T
      · rw [indicator_of_mem hyT, one_mul]
      · rw [indicator_of_notMem hyT, zero_mul, hy hyT]
        simp [dot]
    · rw [indicator_of_notMem hz]
      simp only [hΦdef, indicator_of_notMem hz, zero_mul, integral_zero]
  -- each integrand is `F(U)`-measurable
  have hdist : ∀ z y w : Vec d, z ∈ ball z' ρ → euclideanNorm (y - z) ≤ r - 1 →
      euclideanNorm (w - y) < 1 → w ∈ U := by
    intro z y w hz hy hw
    show euclideanNorm (w - z') < ρ + r + 1
    have hz' : euclideanNorm (z - z') < ρ := hz
    have h1 := euclideanNorm_add_le (w - y) (y - z)
    have h2 := euclideanNorm_add_le (w - y + (y - z)) (z - z')
    rw [show w - y + (y - z) + (z - z') = w - z' by abel] at h2
    linarith
  have hballU : ∀ z, z ∈ ball z' ρ → ∀ R, R ≤ r + 1 → ball z R ⊆ U := by
    intro z hz R hR w hw
    show euclideanNorm (w - z') < ρ + r + 1
    have hz' : euclideanNorm (z - z') < ρ := hz
    have hw' : euclideanNorm (w - z) < R := hw
    have h1 := euclideanNorm_add_le (w - z) (z - z')
    rw [show w - z + (z - z') = w - z' by abel] at h1
    linarith
  have hWF : ∀ z, z ∈ Q → Measurable[localSigma U] fun a => W' a z := by
    intro z hz
    have hsub : ball z (r + 1) ⊆ U := hballU z (hQ hz) (r + 1) le_rfl
    obtain ⟨wz, hwzdef⟩ : ∃ wz : CoefficientField d Λ × Vec d → ℝ, wz = fun p =>
        T.indicator (fun _ => (1 : ℝ)) (z, p.2) *
          ∑ i, ∑ j,
            (A i j - (ball z r).indicator (fun y => coefficientVersionEntry i j p.1 y) p.2) *
            DPr p.1 τ z p.2 j * N (x - p.2) i := ⟨_, rfl⟩
    have hwz : ∀ a y, w ((a, z), y) = wz (a, y) := by
      intro a y
      simp only [hwdef, hwzdef, hDeq a z y hz]
      by_cases hyT : (z, y) ∈ T
      · simp only [indicator_of_mem hyT, indicator_of_mem (hTball z y hyT)]
      · rw [indicator_of_notMem hyT, zero_mul, zero_mul]
    have hcvl := fun i j => measurable_coefficientVersionEntry_local (Λ := Λ) z r i j
    have hDl := (hL.measurable τ hτ z).2.1
    let m : MeasurableSpace (CoefficientField d Λ) := localSigma (ball z (r + 1))
    have hDl' : Measurable fun p : CoefficientField d Λ × Vec d => DPr p.1 τ z p.2 :=
      hDl.mono (prod_le_prod_l910 (localSigma_mono_l910 fun w hw => by
        have h : euclideanNorm (w - z) < r := hw
        show euclideanNorm (w - z) < r + 1
        linarith)) le_rfl
    have hwzm : Measurable wz := by
      rw [hwzdef]
      refine ((measurable_const.indicator hTm).comp
        (measurable_const.prodMk measurable_snd)).mul ?_
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        ((measurable_const.sub (hcvl i j)).mul ((measurable_pi_apply j).comp hDl')).mul
          ((measurable_pi_apply i).comp (hNc.measurable.comp (measurable_const.sub measurable_snd)))
    have hint : Measurable fun a => ∫ y, wz (a, y) :=
      hwzm.stronglyMeasurable.integral_prod_right'.measurable
    have hfun : (fun a => W' a z) = fun a => ∫ y, wz (a, y) := funext fun a => by
      simp only [hW'def, hwz]
    rw [hfun]
    exact hint.mono (localSigma_mono_l910 hsub) le_rfl
  have hΦF : ∀ q : Vec d × Vec d, StronglyMeasurable[localSigma U] fun a => Φ (a, q) := by
    intro q
    by_cases hz : q.1 ∈ Q
    · by_cases hT : q ∈ T
      · have hg : Measurable[localSigma U] fun a => g a q.2 :=
          (hD.localDependence q.2).mono (localSigma_mono_l910 fun w hw =>
            hdist q.1 q.2 w (hQ hz) hT hw) le_rfl
        have hDy : Measurable[localSigma U] fun a => DPr a τ q.1 q.2 := by
          let _ : MeasurableSpace (CoefficientField d Λ) := localSigma (ball q.1 r)
          have h : Measurable fun a => DPr a τ q.1 q.2 :=
            (hL.measurable τ hτ q.1).2.1.comp measurable_prodMk_right
          exact h.mono (localSigma_mono_l910 (hballU q.1 (hQ hz) r (by linarith))) le_rfl
        have : (fun a => Φ (a, q)) = fun a => -dot (g a q.2) (DPr a τ q.1 q.2) * W' a q.1 := by
          funext a
          simp only [hΦdef, indicator_of_mem hz, indicator_of_mem hT, one_mul, hDeq a q.1 q.2 hz]
        rw [this]
        let _ : MeasurableSpace (CoefficientField d Λ) := localSigma U
        exact (((measurable_dot_l910 hg hDy).neg).mul (hWF q.1 hz)).stronglyMeasurable
      · have : (fun a => Φ (a, q)) = fun _ => (0 : ℝ) := by
          funext a
          simp only [hΦdef, indicator_of_notMem hT, mul_zero, zero_mul]
        rw [this]
        exact stronglyMeasurable_const
    · have : (fun a => Φ (a, q)) = fun _ => (0 : ℝ) := by
        funext a
        simp only [hΦdef, indicator_of_notMem hz, zero_mul]
      rw [this]
      exact stronglyMeasurable_const
  -- the integral is `E[· | F(U)]` almost surely
  have hZi : Integrable (fun a => ∫ q, Φ (a, q)) P := hΦi.integral_prod_left
  refine ⟨condExp (localSigma U) P fun a => ∫ q, Φ (a, q),
    stronglyMeasurable_condExp.measurable, ?_⟩
  have key := ae_eq_condExp_of_forall_integral_mul_eq (U := U) hZi fun W hW hWb =>
    integral_mul_integral_eq_condExp_mul_l910 hΦi hΦF hW hWb
  filter_upwards [key] with a ha
  simp only [hNdef] at hZ
  rw [hZ a]
  exact ha

end QSH
