import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Change

/-!
# Proposition 4.27, Step 0 for every homogenization datum

Armstrong–Kuusi–Mourrat, Proposition 4.27 (AKM.txt 11642-11647, proof 11648-12090), Step 0 of the
gap erratum E-4.27-S6. `p427_step0` gives the identity and the bound of Step 0 for one
homogenization datum (the one of (4.149)). The statement of Proposition 4.27 quantifies over every
datum `S : HomogenizationData P`, and the library's datum is not unique, while the printed proof
fixes `φ_e`. `p427_step0_forall` gives Step 0 for every datum, with the same constant.

Filled gap (internal step):
* the identity `(φ_e ∗ Φ^ā_r)(0) − (φ_e ∗ Φ_r)(0) = ∫ W · ∇φ_e` is deterministic
  (`p427_integral_covGaussian_sub_eq`), so it holds for the corrector of every datum;
* the matrix `ā` of every datum is the homogenized matrix of the law
  (`p321_homogenized_eq_homogenizedMatrix`), so the frame hypothesis is the same for all data;
* correctors of the same slope have almost surely the same gradient (`Corrector.ae_grad_eq`), so
  `∫ W · ∇φ_e` and its bound `X` are the same for all data.
-/

open MeasureTheory
open scoped Matrix

noncomputable section

namespace QSH

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **Step 0 of the gap erratum E-4.27-S6 for every homogenization datum** (`d = 2`):
the conclusion of `p427_step0`, with the same constant `C(s, Λ)`, for every datum `S` of the law
instead of one. Filled gap (the printed proof fixes `φ_e`; the library's datum is not unique): the
identity is deterministic (`p427_integral_covGaussian_sub_eq`), the frame hypothesis does not depend
on the datum (`p321_homogenized_eq_homogenizedMatrix`), and `∫ W · ∇φ_e` does not depend on the
datum because the gradients of the correctors agree almost surely (`Corrector.ae_grad_eq`). -/
theorem p427_step0_forall (Λ s : ℝ) (hΛ : 1 < Λ) (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e ≤ 1 →
        ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 →
          (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
          (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) → ∀ r : ℝ, 1 ≤ r →
            ∃ X : CoefficientField 2 Λ → ℝ, OsBound P X s C ∧ ∀ᵐ a ∂P,
              (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) *
                  (S.corrector e).potential a y) -
                  ∫ y, heatKernel 0 r y * (S.corrector e).potential a y =
                ∫ y, dot (p427CovField U lam r y) ((S.corrector e).grad a y) ∧
              |∫ y, dot (p427CovField U lam r y) ((S.corrector e).grad a y)| ≤ X a := by
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  obtain ⟨C, hC, h0⟩ := p427_step0 Λ s hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he U lam hU hA hlam r hr => ?_⟩
  obtain ⟨S₀, hS₀⟩ := h0 P hP
  have hā : S.homogenized = S₀.homogenized := by
    rw [p321_homogenized_eq_homogenizedMatrix hP hΛ0 S,
      p321_homogenized_eq_homogenizedMatrix hP hΛ0 S₀]
  obtain ⟨X, hXos, hX⟩ := hS₀ e he U lam hU (hā ▸ hA) hlam r hr
  refine ⟨X, hXos, ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  filter_upwards [hX, Corrector.ae_grad_eq le_rfl hΛ1 hP (S.corrector e) (S₀.corrector e),
    Corrector.ae_heatCalculusData hΛ1 (S.corrector e)] with a hXa hg hH
  have hφ : GaussianIntegrable ((S.corrector e).potential a) :=
    ⟨hH.aestronglyMeasurable, fun t ht x => hH.integrable_abs ht x⟩
  have hgi : ∀ k, GaussianIntegrable (fun y => (S.corrector e).grad a y k) := fun k =>
    ⟨hH.aestronglyMeasurable_grad k, fun t ht x => hH.integrable_grad t ht x k⟩
  have hW : ∫ y, dot (p427CovField U lam r y) ((S.corrector e).grad a y) =
      ∫ y, dot (p427CovField U lam r y) ((S₀.corrector e).grad a y) :=
    integral_congr_ae (hg.mono fun y hy => by simp only [hy])
  refine ⟨p427_integral_covGaussian_sub_eq hU hΛ1 hlam hr0 hH.weak_gradient hφ hgi, ?_⟩
  rw [hW]
  exact hXa.2

end QSH
