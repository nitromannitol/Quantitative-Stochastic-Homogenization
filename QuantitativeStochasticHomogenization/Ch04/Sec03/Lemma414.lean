import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Bound
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Flux
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Printed

/-!
# Lemma 4.14

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Lemma 4.14 and its proof. With
`H_r(x) = sup_{u ∈ A₁(x,r)} |∫_{Φ_{x,r}} (a - ā)∇u|` (`commutatorSup a ā x r`):

* (4.45): `0 ≤ H_r(x) ≤ 2Λ` for every coefficient field (`commutatorSup_nonneg`,
  `commutatorSup_le`), and `H_r(x) = O_s(C r^{-α})` is Lemma 4.13 (`lemma_4_13`); the constant is
  `C = max(2Λ, C_{4.13})`.
* (4.46), for every coefficient field: `∇(u ∗ Φ_r)(x) = ∫_{Φ_{x,r}} ∇u`
  (`HarmonicA1.gradient_heat_convolution`), so that
  `ā∇(u ∗ Φ_r)(x) = ∫_{Φ_{x,r}} a∇u - ∫_{Φ_{x,r}} (a - ā)∇u`; the first term integrates to zero
  against `∇ψ` by the equation (`HarmonicA1.integral_dot_heat_average_flux_eq_zero`), and the
  second is at most `‖∇u‖_{L²(Φ_{x,r})} H_r(x)` (`HarmonicA1.euclideanNorm_integral_sub_mulVec_le`).
  The right side of (4.46) is integrable: `∇ψ` vanishes off the support of `ψ` and is integrable
  there, `x ↦ ‖∇u‖_{L²(Φ_{x,r})}` is continuous, hence bounded on the support, `H_r ≤ 2Λ`, and
  `x ↦ H_r(x)` is measurable (`measurable_commutatorSup`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- **Lemma 4.14** for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_14_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        (∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ a : CoefficientField d Λ, 0 ≤ commutatorSup a (homogenizedMatrix P) x r ∧
            commutatorSup a (homogenizedMatrix P) x r ≤ C) ∧
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) x r) s (C * r ^ (-α))) ∧
        ∀ (a : CoefficientField d Λ) (r : ℝ), 1 ≤ r → ∀ (u : HarmonicA1 a) (ψ : Vec d → ℝ)
          (g : Vec d → Vec d),
          MemLp ψ 2 volume → (∀ i, MemLp (fun x => g x i) 2 volume) →
          HasWeakGradient Set.univ ψ g → HasCompactSupport ψ →
          Integrable (fun x => euclideanNorm (g x) *
            Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
            commutatorSup a (homogenizedMatrix P) x r) ∧
          |∫ x, dot (g x) ((homogenizedMatrix P).mulVec
              (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))| ≤
            ∫ x, euclideanNorm (g x) * Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
              commutatorSup a (homogenizedMatrix P) x r := by
  obtain ⟨C₀, hC₀, h413⟩ := lemma_4_13_printed_ext hd hΛ hs0 hα0 hαs hCF
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ1 : 1 ≤ Λ := hΛ.le
  refine ⟨max (2 * Λ) C₀, hC₀.trans_le (le_max_right _ _), fun P hP J hJ hF => ?_⟩
  set A := homogenizedMatrix P with hAdef
  have hsym : A.transpose = A := homogenizedMatrix_transpose hP hΛ0
  have hbd : HomogenizedMatrixBounds A Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  refine ⟨fun x r hr => ⟨fun a => ⟨commutatorSup_nonneg a A x r,
    (commutatorSup_le a hsym hbd hΛ0 x (by linarith)).trans (le_max_left _ _)⟩, ?_⟩, ?_⟩
  · -- (4.45): Lemma 4.13, with a larger constant
    obtain ⟨hm, hs, hθ, hint⟩ := h413 P hP J hJ hF x r hr
    have hρ : 0 < r ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
    have hle : C₀ * r ^ (-α) ≤ max (2 * Λ) C₀ * r ^ (-α) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.le
    refine ⟨hm, hs, hθ.trans_le hle, le_trans (lintegral_mono fun a => ?_) hint⟩
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (rpow_inv_mul_max_le hθ hle hs (le_max_right _ _)))
  -- (4.46), for every coefficient field
  intro a r hr u ψ g hψ hg hψg hψc
  have hr0 : 0 < r := by linarith
  have hE : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ →
      Integrable (fun y => heatKernel z ρ y * euclideanSq (u.grad y)) := fun z ρ hρ =>
    u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 z hρ
  obtain ⟨-, hgrad⟩ := u.gradient_heat_convolution hE hr0
  obtain ⟨hfluxI, hflux0⟩ := u.integral_dot_heat_average_flux_eq_zero hE hr0 hψ hg hψg hψc
  set H : Vec d → ℝ := fun x => commutatorSup a A x r with hH
  set N : Vec d → ℝ := fun x => Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y))
    with hN
  set V : Vec d → Vec d := fun x => ∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y))
    with hV
  set Fl : Vec d → Vec d := fun x => ∫ y, heatKernel x r y • (a y).mulVec (u.grad y) with hFl
  -- `ā ∫_{Φ_{x,r}} ∇u = ∫_{Φ_{x,r}} a∇u - ∫_{Φ_{x,r}} (a - ā)∇u`
  have hsplit : ∀ x, A.mulVec (∫ y, heatKernel x r y • u.grad y) = Fl x - V x := fun x => by
    have hΦ0 := heatKernel_nonneg x r
    have hΦ := integrable_heatKernel x hr0
    have hm := u.aemeasurable_grad
    have h1 : Integrable (fun y => heatKernel x r y • u.grad y) :=
      integrable_mask_smul hΦ0 hΦ hm (hE x r hr0)
    have h2 : Integrable (fun y => heatKernel x r y • (a y).mulVec (u.grad y)) :=
      integrable_mask_smul hΦ0 hΦ (aemeasurable_mulVec a hm)
        (integrable_mask_mul_euclideanSq_mulVec a hΦ0 hΦ hm (hE x r hr0))
    set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
    have hLx : ∀ v, L v = A.mulVec v := fun v => rfl
    have h3 : Integrable (fun y => A.mulVec (heatKernel x r y • u.grad y)) := L.integrable_comp h1
    have heq : (fun y => heatKernel x r y • ((a y - A).mulVec (u.grad y))) =
        fun y => heatKernel x r y • (a y).mulVec (u.grad y) -
          A.mulVec (heatKernel x r y • u.grad y) := by
      funext y
      rw [Matrix.sub_mulVec, smul_sub, Matrix.mulVec_smul]
    have h4 : (∫ y, A.mulVec (heatKernel x r y • u.grad y)) =
        A.mulVec (∫ y, heatKernel x r y • u.grad y) := by
      simpa only [hLx] using L.integral_comp_comm h1
    show _ = Fl x - ∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y))
    rw [heq, integral_sub h2 h3, h4]
    abel
  -- the right side of (4.46) is integrable
  have hKc : IsCompact (tsupport ψ) := hψc
  have hg0 : ∀ᵐ x, x ∉ tsupport ψ → g x = 0 := by
    have h := ae_all_iff.mpr hψg.ae_eq_zero_of_notMem_tsupport
    filter_upwards [h] with x hx hxK
    exact funext fun i => hx i hxK
  have hgi : ∀ j, Integrable (fun x => g x j) := fun j =>
    integrable_of_memLp_two_of_ae_eq_zero_off_compact hKc (hg j)
      (hψg.ae_eq_zero_of_notMem_tsupport j)
  have hgm : AEMeasurable g volume :=
    aemeasurable_pi_iff.mpr fun j => (hgi j).aestronglyMeasurable.aemeasurable
  have hgnorm : Integrable (fun x => euclideanNorm (g x)) := by
    refine (integrable_finsetSum Finset.univ fun j _ => (hgi j).abs).mono'
      (continuous_euclideanNorm'.measurable.comp_aemeasurable hgm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
    exact euclideanNorm_le_sum_abs (g x)
  have hNc : Continuous N :=
    Real.continuous_sqrt.comp (u.continuous_integral_heatKernel_mul_euclideanSq_grad hΛ1 hr0)
  have hHm : Measurable H := measurable_commutatorSup hΛ1 a hsym hbd hr0
  obtain ⟨M₀, hM⟩ := hKc.exists_bound_of_continuousOn hNc.continuousOn
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hRm : AEStronglyMeasurable (fun x => euclideanNorm (g x) * N x * H x) volume :=
    (((continuous_euclideanNorm'.measurable.comp_aemeasurable hgm).mul
      hNc.measurable.aemeasurable).mul hHm.aemeasurable).aestronglyMeasurable
  have hRi : Integrable (fun x => euclideanNorm (g x) * N x * H x) := by
    refine (hgnorm.mul_const (M * (2 * Λ))).mono' hRm (hg0.mono fun x hx => ?_)
    have hH0 : 0 ≤ H x := commutatorSup_nonneg a A x r
    have hH2 : H x ≤ 2 * Λ := commutatorSup_le a hsym hbd hΛ0 x hr0
    have hN0 : 0 ≤ N x := Real.sqrt_nonneg _
    have hg0' : 0 ≤ euclideanNorm (g x) := euclideanNorm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hg0' hN0) hH0)]
    by_cases hxK : x ∈ tsupport ψ
    · have hNM : N x ≤ M := by
        have := hM x hxK
        rw [Real.norm_eq_abs, abs_of_nonneg hN0] at this
        exact this.trans (le_max_left _ _)
      calc euclideanNorm (g x) * N x * H x
          ≤ euclideanNorm (g x) * M * (2 * Λ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNM hg0') hH2 hH0 (mul_nonneg hg0' hM0)
        _ = _ := by ring
    · rw [hx hxK]
      have : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      rw [this, zero_mul, zero_mul, zero_mul]
  refine ⟨hRi, ?_⟩
  -- the bound
  have hVc : Continuous V := u.continuous_integral_heatKernel_smul_sub_mulVec hΛ1 hsym hbd hr0
  have hdV : ∀ x, |dot (g x) (V x)| ≤ euclideanNorm (g x) * N x * H x := fun x => by
    refine (abs_dot_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.euclideanNorm_integral_sub_mulVec_le hΛ1 hsym hbd x hr0)
      (euclideanNorm_nonneg _)
  have hdVi : Integrable (fun x => dot (g x) (V x)) :=
    hRi.mono' (aemeasurable_dot hgm hVc.measurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hdV x)
  have hint : (fun x => dot (g x) (A.mulVec
      (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))) =
      fun x => dot (g x) (Fl x) - dot (g x) (V x) := by
    funext x
    rw [hgrad x, hsplit x]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hint, integral_sub hfluxI hdVi, hflux0, zero_sub, abs_neg]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono hdVi.abs hRi fun x => hdV x)

/-- **Lemma 4.14**: under `Fluc(s, α)`, `H_r(x) ≤ C ∧ O_s(C r^{-α})` (4.45), and, for every coefficient field,
every `r ≥ 1`, `u ∈ A₁` and `ψ ∈ H¹_c(ℝ^d)` with weak gradient `g`,
`|∫ ∇ψ · ā∇(u ∗ Φ_r)| ≤ ∫ |∇ψ(x)| ‖∇u‖_{L²(Φ_{x,r})} H_r(x) dx` (4.46), the right side being integrable. -/
theorem lemma_4_14 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        (∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ a : CoefficientField d Λ, 0 ≤ commutatorSup a (homogenizedMatrix P) x r ∧
            commutatorSup a (homogenizedMatrix P) x r ≤ C) ∧
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) x r) s (C * r ^ (-α))) ∧
        ∀ (a : CoefficientField d Λ) (r : ℝ), 1 ≤ r → ∀ (u : HarmonicA1 a) (ψ : Vec d → ℝ) (g : Vec d → Vec d),
          MemLp ψ 2 volume → (∀ i, MemLp (fun x => g x i) 2 volume) →
          HasWeakGradient Set.univ ψ g → HasCompactSupport ψ →
          Integrable (fun x => euclideanNorm (g x) *
            Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
            commutatorSup a (homogenizedMatrix P) x r) ∧
          |∫ x, dot (g x) ((homogenizedMatrix P).mulVec
              (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))| ≤
            ∫ x, euclideanNorm (g x) * Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
              commutatorSup a (homogenizedMatrix P) x r :=
  lemma_4_14_ext hd hΛ hs0 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF

end QSH

end
