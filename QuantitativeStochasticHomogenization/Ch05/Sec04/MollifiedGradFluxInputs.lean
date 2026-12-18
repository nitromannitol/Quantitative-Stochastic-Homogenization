import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevPointwise
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction

/-!
# Theorem 4.24, (4.125): the inputs for the gradient and the flux

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24 (pp. 177–180), the gradient `∇φ_e` and the
flux `a(e + ∇φ_e) − āe` of the corrector, component by component. The inputs, at the level of the
Gaussian averages `∫ Φ_{z,r} F`, `r ≥ 1`, in the hypothesis form of
`osBound_abs_heatAverage_mollifierConv_decay` for the scalar fields `F = (∇φ_e)_j` and
`F = (fluxVersion)_j`:

* `measurable_grad_apply`, `measurable_fluxVersion_apply`: joint measurability in the coefficients
  and the point (the flux through its version `fluxVersion`, with `ã = coefficientVersion`);
* `integral_heatKernel_mul_fluxVersion_apply`: the transfer of the Gaussian averages of the
  components from the flux to `fluxVersion`;
* `ae_integrable_heatKernel_gradFlux`: `Φ_{z,r} F` is almost surely integrable;
* `heatKernel_gradFlux_decay`: (4.2)–(4.3) (`heatKernel_component_critical`),
  `|∫ Φ_{z,r} F| ≤ O_s(C r^{-d/2})` for `s ∈ (0, 2)`, at and above `d/2`;
* `heatKernel_gradFlux_below`: the extra `δ` below `d/2` (`heatKernel_component_below`),
  `|∫ Φ_{z,r} F| ≤ O_σ(C r^{-λd/2})` with `σ = 4(2 + δ)/(4 + δ(1 + λ)) > 2`.

The scales are written `C * r ^ (-b)`, the form of the decay hypothesis, from the printed
`C * r ^ (-b' / 2)` by `neg_div`.

Filled gap: the extra δ below d/2 (pp. 179–180: 'α < d/2, (4.143) and
Lemma A.3(ii)') needs a pointwise bound without decay, and (4.143) bounds only the L^p(Ψ) norm.
Here Lemma A.3(ii) interpolates the Gaussian average at radius √t/ε ⩾ 1 between (4.2) [energy:
(4.4) at s < 1, E-4.4-s] and its unit-scale bound from (3.87) and Lemma A.4 (the ingredients of
(4.143)), before the average over ζ (Lemma A.4), as in (4.126) Stage B.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Version

variable {P : Measure (CoefficientField d Λ)}

/-- **Joint measurability of a component of the corrector gradient** `(a, y) ↦ (∇φ_e)_j(a, y)`. -/
theorem measurable_grad_apply (S : HomogenizationData P) (e : Vec d) (j : Fin d) :
    Measurable (Function.uncurry fun (a : CoefficientField d Λ) (y : Vec d) =>
      (S.corrector e).grad a y j) := by
  have h := (measurable_pi_apply j).comp (S.corrector e).measurable_grad
  exact h

/-- **Joint measurability of a component of the flux version** `(a, y) ↦ (fluxVersion)_j(a, y)`. -/
theorem measurable_fluxVersion_apply (S : HomogenizationData P) (e : Vec d) (j : Fin d) :
    Measurable (Function.uncurry fun (a : CoefficientField d Λ) (y : Vec d) =>
      fluxVersion S e a y j) := by
  have h := (measurable_pi_apply j).comp (measurable_fluxVersion S e)
  exact h

/-- **The transfer to `fluxVersion`, in component form**: for every coefficient field, the
Gaussian average of a component of the flux version is the one of the flux. -/
theorem integral_heatKernel_mul_fluxVersion_apply (S : HomogenizationData P) (e : Vec d)
    (a : CoefficientField d Λ) (z : Vec d) (r : ℝ) (j : Fin d) :
    ∫ y, heatKernel z r y * fluxVersion S e a y j =
      ∫ y, heatKernel z r y *
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) j := by
  refine integral_congr_ae ?_
  filter_upwards [ae_fluxVersion_eq S e a] with y hy
  rw [hy]

end Version

/-- **Almost sure integrability of the components against `Φ_{z,r}`**, `r ≥ 1` (Theorem 4.1,
(4.2)–(4.3), integrability part): for `|e| < 1`, `Φ_{z,r} (∇φ_e)_j` and `Φ_{z,r} (fluxVersion)_j`
are almost surely integrable. -/
theorem ae_integrable_heatKernel_gradFlux (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) (he : euclideanNorm e < 1) (z : Vec d) (r : ℝ) (hr : 1 ≤ r) (j : Fin d) :
    (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y * (S.corrector e).grad a y j)) ∧
      ∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y * fluxVersion S e a y j) := by
  obtain ⟨_, -, hG⟩ := theorem_4_1_gradient hd hΛ one_pos one_lt_two
  obtain ⟨_, -, hF⟩ := theorem_4_1_flux hd hΛ one_pos one_lt_two
  have hFv := (fluxVersion_large_of_flux S e (hF P hP S e he z r hr)).1
  refine ⟨(hG P hP S e he z r hr).1.mono fun a ha => ?_, hFv.mono fun a ha => ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul] using ha.eval j
  · simpa only [Pi.smul_apply, smul_eq_mul] using ha.eval j

/-- **(4.142) at and above the critical shape, in the form of the decay hypothesis**: for
`s ∈ (0, 2)` there is `C` such that, for `|e| < 1`, every centre `z`, `r ≥ 1` and every `j`,
`|∫ Φ_{z,r} (∇φ_e)_j|` and `|∫ Φ_{z,r} (fluxVersion)_j|` are `O_s(C r^{-d/2})`
(`heatKernel_component_critical`, Theorem 4.1, (4.2)–(4.3)). -/
theorem heatKernel_gradFlux_decay (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ j : Fin d,
        AEOsBound P (fun a => |∫ y, heatKernel z r y * (S.corrector e).grad a y j|) s
          (C * r ^ (-((d : ℝ) / 2))) ∧
        AEOsBound P (fun a => |∫ y, heatKernel z r y * fluxVersion S e a y j|) s
          (C * r ^ (-((d : ℝ) / 2))) := by
  obtain ⟨C, hC, h⟩ := heatKernel_component_critical hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he z r hr j => ?_⟩
  simp only [integral_heatKernel_mul_fluxVersion_apply, ← neg_div]
  exact h P hP S e he z r hr j

/-- **(4.142) below the critical shape, in the form of the decay hypothesis** (Lemma A.3 (ii)
between (4.2) and the Meyers bound, `heatKernel_component_below`): there is `δ(d, Λ) > 0` such
that for every `λ ∈ (0, 1)` there is `C`, chosen before the law, with
`|∫ Φ_{z,r} (∇φ_e)_j|, |∫ Φ_{z,r} (fluxVersion)_j| ≤ O_σ(C r^{-λd/2})`,
`σ = 4(2 + δ)/(4 + δ(1 + λ)) > 2` (`two_lt_pointwiseExponent`), for `|e| < 1`, every centre `z`,
`r ≥ 1` and every `j`. Filled gap (the extra δ below d/2): see the module docstring. -/
theorem heatKernel_gradFlux_below (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ j : Fin d,
        AEOsBound P (fun a => |∫ y, heatKernel z r y * (S.corrector e).grad a y j|)
          (4 * (2 + δ) / (4 + δ * (1 + l))) (C * r ^ (-(l * d / 2))) ∧
        AEOsBound P (fun a => |∫ y, heatKernel z r y * fluxVersion S e a y j|)
          (4 * (2 + δ) / (4 + δ * (1 + l))) (C * r ^ (-(l * d / 2))) := by
  obtain ⟨δ, hδ, h⟩ := heatKernel_component_below hd hΛ
  refine ⟨δ, hδ, fun l hl0 hl1 => ?_⟩
  obtain ⟨C, hC, hl⟩ := h l hl0 hl1
  refine ⟨C, hC, fun P hP S e he z r hr j => ?_⟩
  simp only [integral_heatKernel_mul_fluxVersion_apply, ← neg_div]
  exact hl P hP S e he z r hr j

end QSH

end
