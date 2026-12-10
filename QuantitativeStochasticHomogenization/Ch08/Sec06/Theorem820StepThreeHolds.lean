import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820RandomEnvelope
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821StepThree
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma822GradientBound
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820FromTheorem87
import QuantitativeStochasticHomogenization.Ch08.Sec05.CentredCaccioppoli
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimates
import QuantitativeStochasticHomogenization.AppC.GehringLevelSet

/-!
# Theorem 8.20: the Step 3 inputs that the library proves

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 8.20, Step 3 (AKM 21290-21432). The assembly `theorem_8_20_of_envelope_inputs_pos` takes
the Step 3 tools as an input: Lemmas 8.1 and 8.2 at a centre, the `C^{1,1}` estimate of
Theorem 8.12 above `X` at every centre (`CaloricC11At`), a bound on `‖∇φ_{e_k}‖_{L̲²(B_r(x))}` for
`r ⩾ X(x)` and the weak gradients of the correctors. All but the `C^{1,1}` estimate are proved:

* Lemmas 8.1 and 8.2 at a centre: `lemma_8_1_at`, `lemma_8_2_at`;
* the weak gradients: `Corrector.weak_gradient`;
* the gradient bound (AKM 21428-21432: "the desired estimate follows from the Caccioppoli
  inequality"): Caccioppoli for `ℓ_e + φ_e` (`vectorRms_corrector_grad_le`) on `B_{2r}(x)`, with
  the oscillation bound (3.85) `‖φ_e - (φ_e)_{B_{2r}(x)}‖_{L̲²(B_{2r}(x))} ⩽ K(2r)^{1-θ} ⩽ 2Kr` of
  `Theorem820ScaleAt` for `2r ⩾ X ⩾ 1`: `‖∇φ_{e_k}‖_{L̲²(B_r(x))} ⩽ 1 + C(2 + 2 max(K, 0))`
  (`corrector_grad_bound_of_correctorL2`, `ae_theorem820StepThree_corrector`);
* `theorem_8_20_of_envelope_inputs_C11`: Theorem 8.20 from `Theorem820ScaleInputs` and the
  `C^{1,1}` estimate only, with Lemmas 8.22 and 8.25 (`lemma_8_22`, `lemma_8_25`).

The `C^{1,1}` estimate stays a hypothesis: Theorem 8.12 `(iii)_1` (`theorem_8_12_per_k_of_8_3`)
is stated at the centre `(0, 0)` above its own scale, with some element of `A_1(Q_∞)` in place of
`c + ℓ_ξ + φ_ξ`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open Lemma415Energy

variable {d : ℕ}

/-- `∑_i |(e_k)_i| = 1`. -/
theorem sum_abs_unitVector (k : Fin d) : ∑ i, |(unitVector k : Vec d) i| = 1 := by
  simp [unitVector, Pi.single_apply, apply_ite]

/-- **The gradient of a corrector above the scale** (AKM 21428-21432, the Caccioppoli inequality):
for a corrector `φ` (weak gradient `Dφ ∈ L²_loc`, `-∇·a(e + Dφ) = 0`) with the oscillation bound
`‖φ - (φ)_{B_ρ(x)}‖_{L̲²(B_ρ(x))} ⩽ K ρ^{1-θ}` for `ρ ⩾ X`, `X ⩾ 1` and `θ ⩾ 0`: for `r ⩾ X`,
`‖Dφ‖_{L̲²(B_r(x))} ⩽ |e| + C(2 ∑_i |e_i| + 2 max(K, 0))`, `C = caccioppoliRmsConstant d Λ`
(`vectorRms_corrector_grad_le` on `B_{2r}(x)`, with `(2r)^{1-θ} ⩽ 2r`). -/
theorem corrector_grad_bound_of_correctorL2 {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (e : Vec d) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} (hw : HasWeakGradient univ φ Dφ)
    (hloc : ∀ R : ℝ, 0 < R → MemLp Dφ 2 (volume.restrict (ball 0 R)))
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + Dφ z)) (fun _ => 0))
    {x : Vec d} {X θ K r : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ)
    (hL2 : ∀ ρ : ℝ, X ≤ ρ → MemLp φ 2 (volume.restrict (ball x ρ)) ∧
      scalarRms volume (ball x ρ) (fun z => φ z - ⨍ w in ball x ρ, φ w) ≤ K * ρ ^ (1 - θ))
    (hr : X ≤ r) :
    (∀ i, MemLp (fun z => Dφ z i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) Dφ ≤
        euclideanNorm e + caccioppoliRmsConstant d Λ * ((∑ i, |e i|) * 2 + max K 0 * 2) := by
  have hr1 : 1 ≤ r := hX.trans hr
  have hr0 : 0 < r := by linarith
  have hcomp : ∀ ρ : ℝ, 0 < ρ → ∀ i, MemLp (fun z => Dφ z i) 2 (volume.restrict (ball x ρ)) := by
    intro ρ hρ i
    have hsub : ball x ρ ⊆ ball 0 (euclideanNorm (x - 0) + ρ) := ball_subset_ball_of_norm le_rfl
    have hR : 0 < euclideanNorm (x - 0) + ρ := by
      have := euclideanNorm_nonneg (x - 0)
      linarith
    have h : MemLp Dφ 2 (volume.restrict (ball x ρ)) :=
      (hloc _ hR).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact h.of_le ((continuous_apply i).comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun z => norm_le_pi_norm (Dφ z) i)
  refine ⟨hcomp r hr0, ?_⟩
  obtain ⟨hφ2, hosc⟩ := hL2 (2 * r) (by linarith)
  have h2r : (2 * r) ^ (1 - θ) ≤ 2 * r := by
    calc (2 * r) ^ (1 - θ) ≤ (2 * r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 2 * r := Real.rpow_one _
  have hB : scalarRms volume (ball x (2 * r))
      (fun z => φ z - ⨍ w in ball x (2 * r), φ w) ≤ max K 0 * (2 * r) := by
    refine hosc.trans ?_
    calc K * (2 * r) ^ (1 - θ) ≤ max K 0 * (2 * r) ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max K 0 * (2 * r) := mul_le_mul_of_nonneg_left h2r (le_max_right _ _)
  have h := vectorRms_corrector_grad_le hΛ a x e hr0 hw hφ2 (hcomp (2 * r) (by linarith)) hdiv hB
  have e1 : caccioppoliRmsConstant d Λ / r * ((∑ i, |e i|) * (2 * r) + max K 0 * (2 * r)) =
      caccioppoliRmsConstant d Λ * ((∑ i, |e i|) * 2 + max K 0 * 2) := by
    rw [div_mul_eq_mul_div, div_eq_iff hr0.ne']
    ring
  linarith

/-- **The corrector parts of the Step 3 input hold almost surely**: where the supremum of
Remark 8.14 at the origin is finite (so `X ⩾ 1`, `one_le_latticeSupScale`) and
`Theorem820ScaleAt` holds with `θ ⩾ 0`, the correctors `φ_{e_k}` have the weak gradients of
`HomogenizationData` and, for `r ⩾ X(x)`,
`‖∇φ_{e_k}‖_{L̲²(B_r(x))} ⩽ 1 + C(2 + 2 max(K, 0))` (`corrector_grad_bound_of_correctorL2` with
(3.85) of `Theorem820ScaleAt`). -/
theorem ae_theorem820StepThree_corrector {Λ : ℝ} (hd : 1 ≤ d) (hΛ : 1 ≤ Λ)
    {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (Yl : CoefficientField d Λ → LatticeIndex d → ℝ) (hY1 : ∀ a z, 1 ≤ Yl a z)
    {θ K : ℝ} {CG CE : ℝ → ℝ} (hθ : 0 ≤ θ) :
    ∀ᵐ a ∂Pr, BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a →
      (∀ x r, latticeSupScale (Yl a) x ≤ r → (∀ (k i : Fin d),
        MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2
          (volume.restrict (ball x r))) ∧
        ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤
          1 + caccioppoliRmsConstant d Λ * (2 + max K 0 * 2)) ∧
      (∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
        ((S.corrector (unitVector k)).grad a)) := by
  have hw := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).weak_gradient
  have hl := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).locally_square_integrable
  have hh := ae_all_iff.2 fun k : Fin d => (S.corrector (unitVector k)).harmonic
  filter_upwards [hw, hl, hh] with a hwa hla hha hb hsc
  obtain ⟨⟨cd, hcd, hcy⟩, -, -⟩ := hsc
  refine ⟨fun x r hr => ?_, hwa⟩
  have hX := one_le_latticeSupScale hd hb (hY1 a) x
  have hk : ∀ k : Fin d, _ := fun k =>
    corrector_grad_bound_of_correctorL2 hΛ a (unitVector k) (hwa k)
      (fun R hR => (hla k R hR).2) (hha k) hX hθ
      (fun ρ hρ => by
        have h := (hcy x).2.1 ρ hρ k
        rw [hcd k] at h
        exact h) hr
  refine ⟨fun k => (hk k).1, fun k => (hk k).2.trans (le_of_eq ?_)⟩
  rw [euclideanNorm_unitVector_eq_one, sum_abs_unitVector]
  ring

/-- **Theorem 8.20 from `Theorem820ScaleInputs` and the `C^{1,1}` estimate** (AKM 21119-21432;
the route and the errata 8.20-large, 8.20-E1, 8.20-s of `theorem_8_20_of_envelope_inputs_pos`):
the other Step 3 inputs are proved: Lemmas 8.1 and 8.2 at a centre (`lemma_8_1_at`,
`lemma_8_2_at`), the corrector gradients (`ae_theorem820StepThree_corrector`, with
`L = 1 + C(2 + 2 max(K, 0))` chosen after `K`, before the law) and the weak gradients; Lemmas 8.22
and 8.25 are `lemma_8_22`, `lemma_8_25`. The hypothesis `hC` is the `C^{1,1}` part of
`Theorem820StepThreeInputs` (Theorem 8.12 `(iii)_1` above `X` at every centre, `CaloricC11At`). -/
theorem theorem_8_20_of_envelope_inputs_C11 (hS : Theorem820ScaleInputs)
    (hC : ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ (θ K : ℝ) (CG CE : ℝ → ℝ), ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
      ∀ (S : HomogenizationData Pr) (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
        (Yl : CoefficientField d Λ → LatticeIndex d → ℝ), (∀ a z, 1 ≤ Yl a z) →
      ∀ᵐ a ∂Pr, Theorem820ScaleAt S DPg DyPg Yl θ K CG CE a →
        ∀ x, CaloricC11At S a (latticeSupScale (Yl a) x) C₁ x) :
    theorem_8_20_statement := by
  refine theorem_8_20_of_envelope_inputs_pos lemma_8_22 lemma_8_25 hS fun d Λ hd hΛ => ?_
  have hd0 : 0 < d := by omega
  obtain ⟨C81, hC81, h81⟩ := lemma_8_1_at (d := d) hΛ.le hd0
  obtain ⟨C82, hC82, h82⟩ := lemma_8_2_at d Λ
  refine ⟨C81, C82, hC81.le, hC82.le, h81, h82, fun θ K CG CE hθ => ?_⟩
  obtain ⟨C₁, hC₁, hC1⟩ := hC d Λ hd hΛ θ K CG CE
  refine ⟨C₁, 1 + caccioppoliRmsConstant d Λ * (2 + max K 0 * 2), hC₁,
    add_nonneg zero_le_one (mul_nonneg (caccioppoliRmsConstant_nonneg d Λ)
      (add_nonneg zero_le_two (mul_nonneg (le_max_right K 0) zero_le_two))),
    fun Pr hLaw S DPg DyPg Yl hY1 => ?_⟩
  filter_upwards [hC1 Pr hLaw S DPg DyPg Yl hY1,
    ae_theorem820StepThree_corrector (by omega) hΛ.le S DPg DyPg Yl hY1 hθ.le] with a h1 h2 hb hsc
  obtain ⟨h3, h4⟩ := h2 hb hsc
  exact ⟨h1 hsc, h3, h4⟩

end QSH
