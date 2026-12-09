import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientUnitBallTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradientEstimates
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGaussianDecay
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientStationarity
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPoissonZero
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHomogenized
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSkewRepresentative

open MeasureTheory Filter Set

noncomputable section

namespace QSH

/-- FORM (checked lc-chk3 9 Dec 20:48Z, ra77-F1): Step 2, near part (AKM 15460-15548), prints `∇∂_jΦ(t, y − x) = −p.v.∫_{B3} G(y − z)∇∂_jΔΦ(t, z − x) dz = … + R(x, y, t)` with `|R| ≤ Ct^{-2}e^{-1/(4t)}`; the library has no principal-value integrals on bounded sets and no Green identity with boundary terms, and the print's own proof of (6.12) (AKM 15514-15524) bounds the singular integral by the Fourier multiplier on `ℝ^d`. The Lean makes the same representation on `ℝ^d` for the time windows (`(6.7)` read through time truncations), so `R ≡ 0`, and bounds both printed terms by the Plancherel bound of (6.12) (`eLpNorm_heatHessianWindow_le`); nothing after Step 2 uses `R` or `B3`.
ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): waits for Theorem 4.24 at α = 1/2 — the `O_{2+δ}` branch of (6.11) (AKM 15426-15433) by an interpolation through the high-contrast energy bound.

**Lemma 6.1** of Armstrong–Kuusi–Mourrat, for every ellipticity ratio `K ≥ 1`.

The five conjuncts are:
1. the normalized unit-ball estimate (6.8), with `δ, C` depending only on `d, K`;
2. the Gaussian decay (6.9) for each `s ∈ (0, 2)`, with the constant depending on `s, d, K`;
3. `∇S_{e,ij} ∈ L²_pot` together with the weak Poisson identity (6.10), in the sign convention
   `−ΔS_{ij} = ∂_i g_j − ∂_j g_i` recorded in the correspondence notes;
4. the skew symmetry (6.5) up to a constant, for the given flux corrector;
5. the identity (6.6) for the skew representative with the same selected gradient, where `ā` is
   the homogenized matrix of the supplied homogenization data. -/
theorem lemma_6_1 (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 ≤ K) :
    (∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ W : CoefficientField d K → ℝ,
          (∀ a, 0 ≤ W a) ∧ OsBound P W (2 + δ) C ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P, ∀ i j : Fin d,
              vectorRms volume (ball 0 1) (S.grad a i j) ≤ W a) ∧
    (∀ s : ℝ, 0 < s → s < 2 →
      ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
          (i j : Fin d) (x : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • S.grad a i j y)) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • S.grad a i j y)) s
              (C * r ^ (-((d : ℝ) / 2)))) ∧
    (∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d) (φ : Corrector P e) (S : FluxCorrector φ),
        (∀ i j : Fin d, IsStationaryPotentialField P (fun a => S.grad a i j)) ∧
        ∀ᵐ a ∂P, ∀ (i j : Fin d) (ψ : Vec d → ℝ), IsSmoothCompact ψ →
          (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
            (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
              ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x) ∧
    (∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d) (φ : Corrector P e) (S : FluxCorrector φ),
        ∀ᵐ a ∂P, ∀ j k : Fin d, ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (Vec d)),
          S.potential a x j k + S.potential a x k j = c) ∧
    (∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (H : HomogenizationData P) (e : Vec d) (φ : Corrector P e) (S : FluxCorrector φ),
        ∃ S' : FluxCorrector φ, S'.grad = S.grad ∧
          (∀ a x (i j : Fin d), S'.potential a x j i = -S'.potential a x i j) ∧
          ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S'.potential a x j k)
            (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j)) := by
  have hskew : ∀ (P : Measure (CoefficientField d K)) (H : HomogenizationData P)
      (e : Vec d) (φ : Corrector P e) (S : FluxCorrector φ),
      (∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
        (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j)) →
      ∃ S' : FluxCorrector φ, S'.grad = S.grad ∧
          (∀ a x (i j : Fin d), S'.potential a x j i = -S'.potential a x i j) ∧
          ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S'.potential a x j k)
            (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) := by
    intro P H e φ S hdiv
    refine ⟨S.skew, rfl, S.skew_potential_apply_swap, ?_⟩
    filter_upwards [hdiv, S.ae_add_transpose_eq_const] with a ha hsym j
    exact hasWeakDivergence_skew_row (σ := fun x => S.potential a x)
      (f := fun j x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) ha hsym j
  rcases hK.eq_or_lt with rfl | hlt
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨δ, C, hδ, hC, h⟩ := exists_fluxCorrector_gradient_unitBall_tail_of_unit_ellipticity
        d hd
      refine ⟨δ, C, hδ, hC, fun P hP => ?_⟩
      obtain ⟨W, hW0, hW, hae⟩ := h P hP.1
      exact ⟨W, hW0, hW, fun e he φ S => (hae e he φ S).mono fun a ha i j => (ha i j).2⟩
    · intro s hs _
      obtain ⟨C, hC, h⟩ := exists_fluxCorrector_gradient_gaussian_decay_of_unit_ellipticity
        d hd s hs
      exact ⟨C, hC, fun P hP => h P hP.1⟩
    · intro P hP e φ S
      have : IsProbabilityMeasure P := hP.1
      exact ⟨fun i j => S.isStationaryPotentialField_grad hP i j,
        S.ae_weakPoisson_of_unit_ellipticity hd⟩
    · intro P hP e φ S
      exact S.ae_add_transpose_eq_const
    · intro P hP H e φ S
      have : IsProbabilityMeasure P := hP.1
      exact hskew P H e φ S (S.ae_hasWeakDivergence_homogenized_of_unit_ellipticity hd H)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact exists_fluxCorrector_gradient_unitBall_tail d hd K hlt
    · intro s hs hs₂
      exact exists_fluxCorrector_gradient_gaussian_decay d hd K s hlt hs hs₂
    · intro P hP e φ S
      exact ⟨fun i j => S.isStationaryPotentialField_grad hP i j,
        S.ae_weakPoisson_all_slopes hd hlt hP⟩
    · intro P hP e φ S
      exact S.ae_add_transpose_eq_const
    · intro P hP H e φ S
      exact hskew P H e φ S (S.ae_hasWeakDivergence_homogenized_all_slopes hd hlt hP H)

end QSH
