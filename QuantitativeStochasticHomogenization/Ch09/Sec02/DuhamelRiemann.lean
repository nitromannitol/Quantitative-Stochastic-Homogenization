import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelClass
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1Quadratic
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914TwoDimLimit

/-!
# The Duhamel identity b20: the identity on `[t₁, t₂] ⊂ [t, t + s)` (piece D3 of card c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693), which the book states without proof ("by an integration by parts—passing the
parabolic operator from K̃ to P and using that P is a solution").

Step R3 of the plan (tasks/c80.report.md, 'c80p plan'). With `τ(r) = T − r`,
`Φ(r, ρ) = ∫ W(r, z) P(T − ρ, x, z) dz` and `t₀ ≤ t₁ < t₂ < T`:

* `integral_class_mul_sub_eq` (time step, `ρ` fixed):
  `Φ(r₂, ρ) − Φ(r₁, ρ) = ∫_{r₁}^{r₂} ∫ ∂ₜW(r) P(T − ρ)`,
  from the absolute continuity of `A`, `B_k` and Fubini;
* `integral_class_green_sub_eq` (Green step, `r` fixed): `Φ(r, ρ₂) − Φ(r, ρ₁) =
  ∫_{ρ₁}^{ρ₂} ∫ a∇W(r) · ∇_zP(T − ρ)`, the pairing R1 (`green_pairing_sub_eq_general`) with the test
  function `W(r)` (piece D2) and the symmetry of `a`;
* `class_green_sub_eq_integral`: `Φ(t₂, t₂) − Φ(t₁, t₁) = ∫_{t₁}^{t₂} (∫ ∂ₜW(r) P(T − r) +
  ∫ a∇W(r) · ∇_zP(T − r)) dr`. Telescoping over a uniform partition `r_i` writes the left side as
  `∑_i ∫_{r_i}^{r_{i+1}} ∫ ∂ₜW(r) P(T − r_{i+1}) dr +
  ∑_i ∫_{r_i}^{r_{i+1}} ∫ a∇W(r_i) · ∇_zP(T − ρ) dρ`.
  The errors against the diagonal are bounded by moduli of continuity that do not depend on the
  frozen variable: `ρ ↦ P(T − ρ, x, ·)` in the weighted `L¹` (Gaussian bound (E.7)), and
  `r ↦ ∇W(r, ·)` in the Gaussian-weighted `L²`, paired with the weighted `L²` bound of `∇_zP` on
  compact time intervals (piece D1). No time regularity of `∇_zP` is used.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-! ## Measure-theoretic helpers -/

theorem prod_restrict_univ_cr (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (Vec d)) =
      ((volume : Measure ℝ).prod (volume : Measure (Vec d))).restrict (I ×ˢ univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem aestronglyMeasurable_prod_of_continuousOn {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℝ × Vec d → E} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : ContinuousOn f (I ×ˢ univ)) :
    AEStronglyMeasurable f ((volume.restrict I).prod volume) := by
  rw [prod_restrict_univ_cr]
  exact hf.aestronglyMeasurable (hI.prod MeasurableSet.univ)

theorem ae_prod_fst_mem {I : Set ℝ} (hI : MeasurableSet I) :
    ∀ᵐ p ∂((volume.restrict I).prod (volume : Measure (Vec d))), p.1 ∈ I := by
  rw [prod_restrict_univ_cr]
  exact ae_restrict_of_forall_mem (hI.prod MeasurableSet.univ) fun p hp => hp.1

/-- `(r, z) ↦ a(z)u(r, z) · v(r, z)` is a.e.-strongly measurable on a product. -/
theorem aestronglyMeasurable_dot_coeff_prod (a : CoefficientField d Λ) {μ : Measure ℝ}
    [SFinite μ] {u v : ℝ × Vec d → Vec d} (hu : AEStronglyMeasurable u (μ.prod volume))
    (hv : AEStronglyMeasurable v (μ.prod volume)) :
    AEStronglyMeasurable (fun p => dot ((a p.2).mulVec (u p)) (v p)) (μ.prod volume) := by
  have ha : ∀ i j, AEStronglyMeasurable (fun p : ℝ × Vec d => a.field p.2 i j)
      (μ.prod volume) := fun i j => (a.locally_integrable i j).aestronglyMeasurable.comp_snd
  have hui : ∀ j, AEStronglyMeasurable (fun p => u p j) (μ.prod volume) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hu
  have hvi : ∀ i, AEStronglyMeasurable (fun p => v p i) (μ.prod volume) := fun i =>
    (continuous_apply i).comp_aestronglyMeasurable hv
  have e : (fun p : ℝ × Vec d => dot ((a p.2).mulVec (u p)) (v p)) =
      fun p => ∑ i, (∑ j, a.field p.2 i j * u p j) * v p i := by
    funext p
    rfl
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (ha i j).mul (hui j)).mul (hvi i)

/-- **Uniform smallness near the diagonal**: a function continuous on the square `[a, b]²` and
zero on the diagonal is small near the diagonal (Heine–Cantor). -/
theorem exists_delta_of_continuousOn_diag {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc a b)) (h0 : ∀ r ∈ Icc a b, g (r, r) = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, |r - r'| < δ → |g (r, r')| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg) ε hε
  refine ⟨δ, hδ, fun r hr r' hr' hrr => ?_⟩
  have hd : dist (r, r') (r', r') < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
    exact hrr
  have := h (r, r') ⟨hr, hr'⟩ (r', r') ⟨hr', hr'⟩ hd
  rwa [h0 r' hr', Real.dist_eq, sub_zero] at this

/-! ## Gaussian majorants -/

/-- `e^{-c|x - z|²} ψ` is integrable when `∫ e^{-γ|z|²} ψ² < ∞` for every `γ > 0`. -/
theorem integrable_gaussKernel_mul {ψ : Vec d → ℝ} (hψm : AEStronglyMeasurable ψ volume)
    (hψw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * ψ z ^ 2))
    {c : ℝ} (hc : 0 < c) (x : Vec d) :
    Integrable (fun z => Real.exp (-c * euclideanSq (x - z)) * ψ z) := by
  have h := integrable_mul_of_weight (u := ψ)
    (k := fun z => Real.exp (-c * euclideanSq (x - z)))
    (w := fun z => Real.exp (-(c / 2) * euclideanSq z))
    (h := fun z => Real.exp (c * euclideanSq x) * Real.exp (-c * euclideanSq (x - z))) hψm
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_euclideanSq.comp
      (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (fun z => Real.exp_pos _) (hψw (c / 2) (by positivity))
    ((integrable_exp_neg_mul_euclideanSq_sub hc x).const_mul _) (fun z => ?_)
  · exact h.congr (Eventually.of_forall fun z => mul_comm _ _)
  show Real.exp (-c * euclideanSq (x - z)) ^ 2 / Real.exp (-(c / 2) * euclideanSq z) ≤
    Real.exp (c * euclideanSq x) * Real.exp (-c * euclideanSq (x - z))
  rw [sq, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := euclideanSq_sub_le_two_mul z x 0
  rw [sub_zero, sub_zero, euclideanSq_sub_comm z x] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  nlinarith

/-- The Gaussian bound (E.7) on a time window `[τa, τb]`, `0 < τa`. -/
theorem abs_green_le_window {G : ℝ → Vec d → Vec d → ℝ} {C α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G C α) (hα : 0 < α) {τa τb τ : ℝ}
    (hτa : 0 < τa) (hτ : τ ∈ Icc τa τb) (x z : Vec d) :
    |G τ x z| ≤ |C| * τa ^ (-(d : ℝ) / 2) *
      Real.exp (-(α / (4 * τb)) * euclideanSq (x - z)) := by
  have hτ0 : 0 < τ := hτa.trans_le hτ.1
  have hτb : 0 < τb := hτ0.trans_le hτ.2
  have h1 : τ ^ (-(d : ℝ) / 2) ≤ τa ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hτa hτ.1
      (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have h2 : -α * euclideanSq (x - z) / (4 * τ) ≤ -(α / (4 * τb)) * euclideanSq (x - z) := by
    have hS := zero_le_euclideanSq (x - z)
    have h3 : α * euclideanSq (x - z) / (4 * τb) ≤ α * euclideanSq (x - z) / (4 * τ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hτ.2])
    have e1 : -α * euclideanSq (x - z) / (4 * τ) = -(α * euclideanSq (x - z) / (4 * τ)) := by
      ring
    have e2 : -(α / (4 * τb)) * euclideanSq (x - z) = -(α * euclideanSq (x - z) / (4 * τb)) := by
      ring
    rw [e1, e2]
    linarith
  calc |G τ x z| ≤ C * τ ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * τ)) :=
        hGa τ hτ0 x z
    _ ≤ |C| * τ ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * τ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg hτ0.le _)) (Real.exp_pos _).le
    _ ≤ |C| * τa ^ (-(d : ℝ) / 2) * Real.exp (-(α / (4 * τb)) * euclideanSq (x - z)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg C)) (Real.exp_le_exp.2 h2)
          (Real.exp_pos _).le (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hτa.le _))

/-- **An integrable majorant of `ψ |P(τ, x, ·)|`, uniform for `τ ∈ [τa, τb]`**. -/
theorem exists_green_majorant {G : ℝ → Vec d → Vec d → ℝ} {C α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G C α) (hα : 0 < α) {τa τb : ℝ}
    (hτa : 0 < τa) (hab : τa ≤ τb) (x : Vec d) {ψ : Vec d → ℝ} (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψm : AEStronglyMeasurable ψ volume)
    (hψw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * ψ z ^ 2)) :
    ∃ H : Vec d → ℝ, Integrable H ∧ ∀ τ ∈ Icc τa τb, ∀ z, ψ z * |G τ x z| ≤ H z := by
  have hτb : 0 < τb := hτa.trans_le hab
  refine ⟨fun z => |C| * τa ^ (-(d : ℝ) / 2) *
    (Real.exp (-(α / (4 * τb)) * euclideanSq (x - z)) * ψ z),
    (integrable_gaussKernel_mul hψm hψw (by positivity) x).const_mul _, fun τ hτ z => ?_⟩
  have h := mul_le_mul_of_nonneg_left (abs_green_le_window hGa hα hτa hτ x z) (hψ0 z)
  calc ψ z * |G τ x z| ≤ ψ z * (|C| * τa ^ (-(d : ℝ) / 2) *
      Real.exp (-(α / (4 * τb)) * euclideanSq (x - z))) := h
    _ = _ := by ring

/-- **The flux bound**: `|∫ a u · F| ≤ Λ (η ∫ e^{-γ|z|²}|u|² + η⁻¹ M_F)/2` for every `η > 0`, when
`∫ e^{γ|z|²}|F|² ≤ M_F`. -/
theorem flux_bound (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ) {u F : Vec d → Vec d}
    (hu : AEStronglyMeasurable u volume) (hF : AEStronglyMeasurable F volume) {γ η MF : ℝ}
    (hη : 0 < η) (hMF : 0 ≤ MF)
    (huw : Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (u z)))
    (hFw : ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) * euclideanSq (F z)) ≤
      ENNReal.ofReal MF) :
    Integrable (fun z => dot ((a z).mulVec (u z)) (F z)) ∧
      |∫ z, dot ((a z).mulVec (u z)) (F z)| ≤
        Λ * ((η * ∫ z, Real.exp (-γ * euclideanSq z) * euclideanSq (u z)) + MF / η) / 2 := by
  set I := ∫ z, Real.exp (-γ * euclideanSq z) * euclideanSq (u z) with hI
  have hI0 : 0 ≤ I :=
    integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (zero_le_euclideanSq _)
  have hA : ∫⁻ z, ENNReal.ofReal (η * Real.exp (-γ * euclideanSq z) *
      euclideanNorm (u z) ^ 2) ≤ ENNReal.ofReal (η * I) := by
    have h := lintegral_le_of_integrable (huw.const_mul η)
      (fun z => mul_nonneg hη.le (mul_nonneg (Real.exp_pos _).le (zero_le_euclideanSq _)))
    rw [integral_const_mul] at h
    calc _ = ∫⁻ z, ENNReal.ofReal (η * (Real.exp (-γ * euclideanSq z) * euclideanSq (u z))) :=
          lintegral_congr fun z => by rw [sq_euclideanNorm, mul_assoc]
      _ ≤ _ := h
  have hB : ∫⁻ z, ENNReal.ofReal ((η * Real.exp (-γ * euclideanSq z))⁻¹ *
      euclideanSq (F z)) ≤ ENNReal.ofReal (MF / η) := by
    calc _ = ∫⁻ z, ENNReal.ofReal η⁻¹ *
          ENNReal.ofReal (Real.exp (γ * euclideanSq z) * euclideanSq (F z)) :=
          lintegral_congr fun z => by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), mul_inv, ← Real.exp_neg, neg_mul,
              neg_neg, mul_assoc]
      _ = ENNReal.ofReal η⁻¹ *
          ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) * euclideanSq (F z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal η⁻¹ * ENNReal.ofReal MF := by gcongr
      _ = ENNReal.ofReal (MF / η) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), div_eq_inv_mul]
  obtain ⟨hint, hle⟩ := integrable_abs_mul_norm_of_weight
    (u := fun z => euclideanNorm (u z)) (F := F)
    (euclideanNorm_continuous.comp_aestronglyMeasurable hu) hF
    (w := fun z => η * Real.exp (-γ * euclideanSq z))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_euclideanSq))) (fun z => mul_pos hη (Real.exp_pos _))
    (mul_nonneg hη.le hI0) (div_nonneg hMF hη.le) hA hB
  have hpt : ∀ z, ‖dot ((a z).mulVec (u z)) (F z)‖ ≤
      Λ * (|euclideanNorm (u z)| * euclideanNorm (F z)) := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_euclideanNorm _)]
    exact abs_dot_coeff_le hΛ0 a z _ _
  have hdi : Integrable (fun z => dot ((a z).mulVec (u z)) (F z)) :=
    (hint.const_mul Λ).mono' (aestronglyMeasurable_dot_coeff a hu hF)
      (Eventually.of_forall hpt)
  refine ⟨hdi, ?_⟩
  calc |∫ z, dot ((a z).mulVec (u z)) (F z)|
      ≤ ∫ z, |dot ((a z).mulVec (u z)) (F z)| := abs_integral_le_integral_abs
    _ ≤ ∫ z, Λ * (|euclideanNorm (u z)| * euclideanNorm (F z)) :=
        integral_mono hdi.abs (hint.const_mul Λ) fun z => by
          have := hpt z; rwa [Real.norm_eq_abs] at this
    _ = Λ * ∫ z, |euclideanNorm (u z)| * euclideanNorm (F z) := integral_const_mul _ _
    _ ≤ Λ * ((η * I + MF / η) / 2) := mul_le_mul_of_nonneg_left hle hΛ0
    _ = _ := by ring

/-! ## The class: bounds and measurability -/

/-- **Hypotheses on the potentials** of the class: weak gradients, measurability and
Gaussian-weighted `L²` bounds (for the corrector: `integrable_gauss_mul_sq_of_expWeight`,
`integrable_gauss_mul_grad_sq_of_heatWeight`). -/
structure ClassPotentials (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) : Prop where
  weak : ∀ k, HasWeakGradient univ (φ k) (Dφ k)
  meas : ∀ k, AEStronglyMeasurable (φ k) volume
  measD : ∀ k, AEStronglyMeasurable (Dφ k) volume
  gauss : ∀ k, ∀ γ : ℝ, 0 < γ →
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * φ k z ^ 2)
  gaussD : ∀ k, ∀ γ : ℝ, 0 < γ →
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (Dφ k z))

/-- The weight `(1 + |z|)^N m(z)` of the class. -/
def classWeight (N : ℕ) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) (z : Vec d) : ℝ :=
  (1 + euclideanNorm z) ^ N * twoScaleMajorant φ Dφ z

theorem classWeight_nonneg (N : ℕ) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (z : Vec d) : 0 ≤ classWeight N φ Dφ z :=
  mul_nonneg (pow_nonneg (by linarith [zero_le_euclideanNorm z]) _)
    (zero_le_one.trans (one_le_twoScaleMajorant φ Dφ z))

theorem ClassPotentials.aestronglyMeasurable_weight {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ) (N : ℕ) :
    AEStronglyMeasurable (classWeight N φ Dφ) volume :=
  ((continuous_const.add euclideanNorm_continuous).pow N).aestronglyMeasurable.mul
    (aestronglyMeasurable_twoScaleMajorant hφ.meas hφ.measD)

theorem ClassPotentials.gauss_weight {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d}
    (hφ : ClassPotentials φ Dφ) (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * classWeight N φ Dφ z ^ 2) :=
  integrable_gauss_mul_twoScaleMajorant_sq hφ.meas hφ.measD hφ.gauss hφ.gaussD N hγ

/-- A function bounded by `M` times a weight with Gaussian-weighted `L²` bounds has them too. -/
theorem gauss_of_abs_le {f w : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ}
    (hb : ∀ z, |f z| ≤ M * w z)
    (hw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * w z ^ 2))
    {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * f z ^ 2) := by
  refine ((hw γ hγ).const_mul (M ^ 2)).mono' (((Real.continuous_exp.comp (continuous_const.mul
    continuous_euclideanSq)).aestronglyMeasurable).mul (hf.pow 2))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have h : f z ^ 2 ≤ (M * w z) ^ 2 := by
    rw [← sq_abs (f z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  calc Real.exp (-γ * euclideanSq z) * f z ^ 2
      ≤ Real.exp (-γ * euclideanSq z) * (M * w z) ^ 2 :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = M ^ 2 * (Real.exp (-γ * euclideanSq z) * w z ^ 2) := by ring

/-- Vector version of `gauss_of_abs_le`. -/
theorem gauss_vec_of_norm_le {f : Vec d → Vec d} {w : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {M : ℝ} (hb : ∀ z, euclideanNorm (f z) ≤ M * w z)
    (hw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * w z ^ 2))
    {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (f z)) := by
  have h := gauss_of_abs_le (euclideanNorm_continuous.comp_aestronglyMeasurable hf)
    (f := fun z => euclideanNorm (f z))
    (fun z => by rw [abs_of_nonneg (zero_le_euclideanNorm _)]; exact hb z) hw hγ
  exact h.congr (Eventually.of_forall fun z => by simp only [sq_euclideanNorm])

/-- **The class is bounded by the weight**: `|W|, |∂ₜW|, |∇W| ≤ M(1 + |z|)^N m(z)` on `[t₀, T]`. -/
theorem _root_.QSH.IsTwoScaleCoefficients.exists_classBound {t₀ T : ℝ}
    {A A' : ℝ → Vec d → ℝ}
    {B B' : Fin d → ℝ → Vec d → ℝ} (hW : IsTwoScaleCoefficients t₀ T A A' B B')
    (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ r ∈ Icc t₀ T, ∀ z,
      |twoScaleClass A B φ r z| ≤ M * classWeight N φ Dφ z ∧
      |twoScaleClassTime A' B' φ r z| ≤ M * classWeight N φ Dφ z ∧
      euclideanNorm (twoScaleClassGrad A B φ Dφ r z) ≤ M * classWeight N φ Dφ z := by
  obtain ⟨M, N, hg⟩ := hW.growth
  refine ⟨max M 0, le_max_right _ _, N, fun r hr z => ?_⟩
  have hP : 0 ≤ (1 + euclideanNorm z) ^ N := pow_nonneg (by linarith [zero_le_euclideanNorm z]) _
  have hM : M * (1 + euclideanNorm z) ^ N ≤ max M 0 * (1 + euclideanNorm z) ^ N :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hP
  obtain ⟨hA, hB⟩ := hg r hr z
  have hA0 := abs_nonneg (A r z)
  have hA1 := zero_le_euclideanNorm (gradient (A r) z)
  have hA2 := abs_nonneg (A' r z)
  have hBk : ∀ k, |B k r z| ≤ max M 0 * (1 + euclideanNorm z) ^ N ∧
      |B' k r z| ≤ max M 0 * (1 + euclideanNorm z) ^ N ∧
      |B k r z| + euclideanNorm (gradient (B k r) z) ≤ max M 0 * (1 + euclideanNorm z) ^ N :=
    fun k => by
      have h := hB k
      have h0 := abs_nonneg (B k r z)
      have h1 := zero_le_euclideanNorm (gradient (B k r) z)
      have h2 := abs_nonneg (B' k r z)
      exact ⟨by linarith, by linarith, by linarith⟩
  have e : ∀ c : ℝ, c * (1 + euclideanNorm z) ^ N * twoScaleMajorant φ Dφ z =
      c * classWeight N φ Dφ z := fun c => by unfold classWeight; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← e]
    exact abs_twoScaleClass_le Dφ (by linarith) fun k => (hBk k).1
  · rw [← e]
    exact abs_twoScaleClass_le (A := A') (B := B') Dφ (by linarith) fun k => (hBk k).2.1
  · rw [← e]
    exact euclideanNorm_twoScaleClassGrad_le (by linarith) fun k => (hBk k).2.2

/-- The slices of `W`, `∂ₜW`, `∇W` at a time `r ∈ [t₀, T]` are a.e.-strongly measurable. -/
theorem _root_.QSH.IsTwoScaleCoefficients.aestronglyMeasurable_slice {t₀ T : ℝ}
    {A A' : ℝ → Vec d → ℝ}
    {B B' : Fin d → ℝ → Vec d → ℝ} (hW : IsTwoScaleCoefficients t₀ T A A' B B')
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ) {r : ℝ}
    (hr : r ∈ Icc t₀ T) :
    AEStronglyMeasurable (twoScaleClass A B φ r) volume ∧
      AEStronglyMeasurable (twoScaleClassTime A' B' φ r) volume ∧
      AEStronglyMeasurable (twoScaleClassGrad A B φ Dφ r) volume := by
  have hmap : MapsTo (fun z : Vec d => (r, z)) univ (Icc t₀ T ×ˢ univ) :=
    fun z _ => ⟨hr, mem_univ z⟩
  have hc : ∀ {E : Type} [TopologicalSpace E] {f : ℝ × Vec d → E},
      ContinuousOn f (Icc t₀ T ×ˢ univ) → Continuous (fun z => f (r, z)) := fun hf =>
    continuousOn_univ.1 (hf.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
  obtain ⟨hA, hgA, hBc⟩ := hW.continuousOn
  have hmt : ∀ {f : ℝ × Vec d → ℝ}, Measurable f → Measurable (fun z => f (r, z)) := fun hf =>
    hf.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, ?_, ?_⟩
  · exact (hc hA).aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (hc (hBc k).1).aestronglyMeasurable.mul (hφ.meas k))
  · exact (hmt hW.measurable_time.1).aestronglyMeasurable.add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (hmt (hW.measurable_time.2 k)).aestronglyMeasurable.mul (hφ.meas k))
  · exact (hc hgA).aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      ((hφ.meas k).smul (hc (hBc k).2).aestronglyMeasurable).add
        ((hc (hBc k).1).aestronglyMeasurable.smul (hφ.measD k)))

/-- `r ↦ ∇W(r, z)` is continuous on `[t₀, T]`. -/
theorem _root_.QSH.IsTwoScaleCoefficients.continuousOn_grad_time {t₀ T : ℝ}
    {A A' : ℝ → Vec d → ℝ}
    {B B' : Fin d → ℝ → Vec d → ℝ} (hW : IsTwoScaleCoefficients t₀ T A A' B B')
    (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) (z : Vec d) :
    ContinuousOn (fun r => twoScaleClassGrad A B φ Dφ r z) (Icc t₀ T) := by
  have hmap : MapsTo (fun r : ℝ => (r, z)) (Icc t₀ T) (Icc t₀ T ×ˢ univ) :=
    fun r hr => ⟨hr, mem_univ z⟩
  have hc : ∀ {E : Type} [TopologicalSpace E] {f : ℝ × Vec d → E},
      ContinuousOn f (Icc t₀ T ×ˢ univ) → ContinuousOn (fun r => f (r, z)) (Icc t₀ T) :=
    fun hf => hf.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  obtain ⟨-, hgA, hBc⟩ := hW.continuousOn
  have hk : ∀ k, ContinuousOn (fun r => φ k z • gradient (B k r) z + B k r z • Dφ k z)
      (Icc t₀ T) := fun k =>
    ((hc (hBc k).2).const_smul (φ k z)).add ((hc (hBc k).1).smul continuousOn_const)
  have hs : ContinuousOn (fun r => ∑ k : Fin d, (φ k z • gradient (B k r) z + B k r z • Dφ k z))
      (Icc t₀ T) := continuousOn_finsetSum _ fun k _ => hk k
  exact (hc hgA).add hs

/-- `(r, z) ↦ ∂ₜW(r, z)` is a.e.-strongly measurable on products. -/
theorem _root_.QSH.IsTwoScaleCoefficients.aestronglyMeasurable_time_prod {t₀ T : ℝ}
    {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ) (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (fun p : ℝ × Vec d => twoScaleClassTime A' B' φ p.1 p.2)
      (μ.prod volume) :=
  hW.measurable_time.1.aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    (hW.measurable_time.2 k).aestronglyMeasurable.mul (hφ.meas k).comp_snd)

/-- `(r, z) ↦ ∇W(r, z)` is a.e.-strongly measurable on `I × ℝ^d`, `I ⊆ [t₀, T]`. -/
theorem _root_.QSH.IsTwoScaleCoefficients.aestronglyMeasurable_grad_prod {t₀ T : ℝ}
    {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ) {I : Set ℝ} (hI : MeasurableSet I)
    (hIs : I ⊆ Icc t₀ T) :
    AEStronglyMeasurable (fun p : ℝ × Vec d => twoScaleClassGrad A B φ Dφ p.1 p.2)
      ((volume.restrict I).prod volume) := by
  have hc : ∀ {E : Type} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
      {f : ℝ × Vec d → E}, ContinuousOn f (Icc t₀ T ×ˢ univ) →
      AEStronglyMeasurable f ((volume.restrict I).prod volume) := fun hf =>
    aestronglyMeasurable_prod_of_continuousOn hI (hf.mono (prod_mono hIs subset_rfl))
  obtain ⟨-, hgA, hBc⟩ := hW.continuousOn
  exact (hc hgA).add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    ((hφ.meas k).comp_snd.smul (hc (hBc k).2)).add ((hc (hBc k).1).smul (hφ.measD k).comp_snd))

/-! ## The time step -/

/-- **The time step**: for `g` with `∫ w|g| < ∞`, `r ↦ ∫ ∂ₜW(r) g` is interval integrable on
`[t₀, T]` and `∫ W(r) g − ∫ W(t₀) g = ∫_{t₀}^{r} ∫ ∂ₜW(r') g dr'` (absolute continuity of `A`,
`B_k` in time, `IsTwoScaleCoefficients.absCont`, and Fubini). -/
theorem integral_class_mul_sub_eq {t₀ T : ℝ} {A A' : ℝ → Vec d → ℝ}
    {B B' : Fin d → ℝ → Vec d → ℝ} (hW : IsTwoScaleCoefficients t₀ T A A' B B') (h0T : t₀ ≤ T)
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ)
    {w g : Vec d → ℝ} (hgm : AEStronglyMeasurable g volume)
    (hwg : Integrable (fun z => w z * |g z|)) {M : ℝ}
    (hb : ∀ r ∈ Icc t₀ T, ∀ z, |twoScaleClass A B φ r z| ≤ M * w z ∧
      |twoScaleClassTime A' B' φ r z| ≤ M * w z) :
    IntervalIntegrable (fun r => ∫ z, twoScaleClassTime A' B' φ r z * g z) volume t₀ T ∧
    ∀ r ∈ Icc t₀ T, (∫ z, twoScaleClass A B φ r z * g z) -
        (∫ z, twoScaleClass A B φ t₀ z * g z) =
      ∫ r' in t₀..r, ∫ z, twoScaleClassTime A' B' φ r' z * g z := by
  obtain ⟨Mg, Ng, hg⟩ := hW.growth
  have hprod : ∀ r ∈ Icc t₀ T, Integrable
      (fun p : ℝ × Vec d => twoScaleClassTime A' B' φ p.1 p.2 * g p.2)
      ((volume.restrict (Ioc t₀ r)).prod volume) := by
    intro r hr
    have : IsFiniteMeasure (volume.restrict (Ioc t₀ r)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    refine ((integrable_const (1 : ℝ)).mul_prod (hwg.const_mul M)).mono'
      ((hW.aestronglyMeasurable_time_prod hφ _).mul hgm.comp_snd) ?_
    filter_upwards [ae_prod_fst_mem (d := d) (measurableSet_Ioc (a := t₀) (b := r))] with p hp
    have hp' : p.1 ∈ Icc t₀ T := ⟨hp.1.le, hp.2.trans hr.2⟩
    show ‖twoScaleClassTime A' B' φ p.1 p.2 * g p.2‖ ≤ 1 * (M * (w p.2 * |g p.2|))
    rw [Real.norm_eq_abs, abs_mul, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb p.1 hp' p.2).2 (abs_nonneg _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h0T).2
    (hprod T ⟨h0T, le_rfl⟩).integral_prod_left, fun r hr => ?_⟩
  have hint : ∀ r' ∈ Icc t₀ T, Integrable (fun z => twoScaleClass A B φ r' z * g z) :=
    fun r' hr' => (hwg.const_mul M).mono' ((hW.aestronglyMeasurable_slice hφ hr').1.mul hgm)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb r' hr' z).1 (abs_nonneg _))
  have hsub : Icc t₀ r ⊆ Icc t₀ T := fun r' h => ⟨h.1, h.2.trans hr.2⟩
  have hpt : ∀ z, twoScaleClass A B φ r z - twoScaleClass A B φ t₀ z =
      ∫ r' in t₀..r, twoScaleClassTime A' B' φ r' z := by
    intro z
    have hgA : ∀ r' ∈ Icc t₀ r, |A' r' z| ≤ Mg * (1 + euclideanNorm z) ^ Ng := fun r' hr' => by
      have := (hg r' (hsub hr') z).1
      linarith [abs_nonneg (A r' z), zero_le_euclideanNorm (gradient (A r') z)]
    have hgB : ∀ k, ∀ r' ∈ Icc t₀ r, |B' k r' z| * |φ k z| ≤
        Mg * (1 + euclideanNorm z) ^ Ng * |φ k z| := fun k r' hr' => by
      have := (hg r' (hsub hr') z).2 k
      exact mul_le_mul_of_nonneg_right (by
        linarith [abs_nonneg (B k r' z), zero_le_euclideanNorm (gradient (B k r') z)])
        (abs_nonneg _)
    have hIo : ∀ r' ∈ uIoc t₀ r, r' ∈ Icc t₀ r := fun r' h => by
      rw [uIoc_of_le hr.1] at h; exact Ioc_subset_Icc_self h
    have hiA : IntervalIntegrable (fun r' => A' r' z) volume t₀ r :=
      Lemma914.intervalIntegrable_of_abs_le
        (hW.measurable_time.1.comp (measurable_id.prodMk measurable_const))
        fun r' h => hgA r' (hIo r' h)
    have hiB : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        IntervalIntegrable (fun r' => B' k r' z * φ k z) volume t₀ r := fun k _ =>
      Lemma914.intervalIntegrable_of_abs_le
        (((hW.measurable_time.2 k).comp (measurable_id.prodMk measurable_const)).mul_const _)
        fun r' hr' => by rw [abs_mul]; exact hgB k r' (hIo r' hr')
    have hiS : IntervalIntegrable (fun r' => ∑ k : Fin d, B' k r' z * φ k z) volume t₀ r := by
      have h := IntervalIntegrable.sum Finset.univ hiB
      have e : (∑ k : Fin d, fun r' => B' k r' z * φ k z) =
          fun r' => ∑ k : Fin d, B' k r' z * φ k z := by
        funext r'
        simp [Finset.sum_apply]
      rwa [e] at h
    have e1 : twoScaleClass A B φ r z - twoScaleClass A B φ t₀ z =
        (A r z - A t₀ z) + ∑ k : Fin d, (B k r z - B k t₀ z) * φ k z := by
      simp only [twoScaleClass, sub_mul, Finset.sum_sub_distrib]
      ring
    have e2 : ∫ r' in t₀..r, twoScaleClassTime A' B' φ r' z =
        (∫ r' in t₀..r, A' r' z) + ∑ k : Fin d, (∫ r' in t₀..r, B' k r' z) * φ k z := by
      unfold twoScaleClassTime
      rw [intervalIntegral.integral_add hiA hiS, intervalIntegral.integral_finsetSum hiB]
      simp only [intervalIntegral.integral_mul_const]
    rw [e1, e2]
    obtain ⟨hA, hB⟩ := hW.absCont z r hr
    congr 1
    · rw [hA]; ring
    · exact Finset.sum_congr rfl fun k _ => by rw [hB k]; ring
  rw [← integral_sub (hint r hr) (hint t₀ ⟨le_rfl, h0T⟩)]
  have hsw := integral_integral_swap
    (f := fun r' z => twoScaleClassTime A' B' φ r' z * g z) (hprod r hr)
  rw [intervalIntegral.integral_of_le hr.1]
  calc ∫ z, (twoScaleClass A B φ r z * g z - twoScaleClass A B φ t₀ z * g z)
      = ∫ z, ∫ r' in Ioc t₀ r, twoScaleClassTime A' B' φ r' z * g z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show twoScaleClass A B φ r z * g z - twoScaleClass A B φ t₀ z * g z = _
        rw [← sub_mul, hpt z, intervalIntegral.integral_of_le hr.1]
        exact (integral_mul_const (g z) _).symm
    _ = ∫ r' in Ioc t₀ r, ∫ z, twoScaleClassTime A' B' φ r' z * g z := hsw.symm

/-! ## The Green step -/

/-- **The Green step**: for `r ∈ [t₀, T]` and `ρ₁ < ρ₂ < T`,
`∫ W(r) P(T − ρ₂) − ∫ W(r) P(T − ρ₁) = ∫_{ρ₁}^{ρ₂} ∫ a∇W(r) · ∇_zP(T − ρ) dρ`: the pairing R1 with
the test function `W(r)` (piece D2), the symmetry of `a` (`dot_mulVec_comm_of_coefficientField`) and
`τ = T − ρ`. -/
theorem integral_class_green_sub_eq (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ)
    {t₀ T : ℝ} {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') {M : ℝ} {N : ℕ}
    (hb : ∀ r ∈ Icc t₀ T, ∀ z, |twoScaleClass A B φ r z| ≤ M * classWeight N φ Dφ z ∧
      euclideanNorm (twoScaleClassGrad A B φ Dφ r z) ≤ M * classWeight N φ Dφ z)
    {r : ℝ} (hr : r ∈ Icc t₀ T) (x : Vec d) {ρ₁ ρ₂ : ℝ} (h12 : ρ₁ < ρ₂) (h2T : ρ₂ < T) :
    IntervalIntegrable (fun ρ => ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z))
      (D (T - ρ) x z)) volume ρ₁ ρ₂ ∧
    (∫ z, twoScaleClass A B φ r z * G (T - ρ₂) x z) -
        (∫ z, twoScaleClass A B φ r z * G (T - ρ₁) x z) =
      ∫ ρ in ρ₁..ρ₂, ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z)) (D (T - ρ) x z) := by
  obtain ⟨hψm, -, hgm⟩ := hW.aestronglyMeasurable_slice hφ hr
  have hψw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      twoScaleClass A B φ r z ^ 2) := fun γ hγ =>
    gauss_of_abs_le hψm (fun z => (hb r hr z).1) (fun γ hγ => hφ.gauss_weight N hγ) hγ
  have hgw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      euclideanSq (twoScaleClassGrad A B φ Dφ r z)) := fun γ hγ =>
    gauss_vec_of_norm_le hgm (fun z => (hb r hr z).2) (fun γ hγ => hφ.gauss_weight N hγ) hγ
  obtain ⟨hI, heq⟩ := green_pairing_sub_eq_general hE1 hΛ a hG hm hY
    (hasWeakGradient_twoScaleClass hφ.weak (hW.contDiff r hr).1 (hW.contDiff r hr).2)
    (fun R _ => ⟨memLp_ball_of_gauss hψm hψw R, memLp_ball_vec_of_gauss hgm hgw R⟩)
    hψm hgm hψw hgw x (show 0 < T - ρ₂ by linarith) (show T - ρ₂ < T - ρ₁ by linarith)
  set k : ℝ → ℝ := fun τ => ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z))
    (D τ x z) with hk
  have hk' : (fun τ => ∫ z, dot ((a z).mulVec (D τ x z)) (twoScaleClassGrad A B φ Dφ r z)) = k :=
    funext fun τ => integral_congr_ae (Eventually.of_forall fun z => by
      have hc : ∀ p q : Vec d, dot p q = dot q p := fun p q => by
        unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      show dot ((a z).mulVec (D τ x z)) _ = dot ((a z).mulVec _) (D τ x z)
      rw [hc, dot_mulVec_comm_of_coefficientField a z, hc])
  rw [hk'] at hI heq
  have hII : IntervalIntegrable k volume (T - ρ₂) (T - ρ₁) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hI
  refine ⟨?_, ?_⟩
  · have h := hII.comp_sub_left T
    simp only [sub_sub_cancel] at h
    exact h.symm
  · have e : ∫ ρ in ρ₁..ρ₂, k (T - ρ) = ∫ τ in Ioc (T - ρ₂) (T - ρ₁), k τ := by
      rw [intervalIntegral.integral_comp_sub_left k T,
        intervalIntegral.integral_of_le (by linarith)]
    have e2 : ∀ ρ, (∫ z, twoScaleClass A B φ r z * G (T - ρ) x z) =
        ∫ z, G (T - ρ) x z * twoScaleClass A B φ r z := fun ρ =>
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    show _ = ∫ ρ in ρ₁..ρ₂, k (T - ρ)
    rw [e, e2, e2]
    linarith

/-! ## Riemann sums -/

/-- **The Riemann-sum argument**, abstractly: if `Φ(r₂, ρ) − Φ(r₁, ρ) = ∫_{r₁}^{r₂} p_T(·, ρ)` and
`Φ(r, ρ₂) − Φ(r, ρ₁) = ∫_{ρ₁}^{ρ₂} p_G(r, ·)`, `p_T` is continuous in its second variable uniformly
in the first and `p_G` in its first variable uniformly in the second, then
`Φ(t₂, t₂) − Φ(t₁, t₁) = ∫_{t₁}^{t₂} (p_T(r, r) + p_G(r, r)) dr`. -/
theorem sub_diag_eq_integral {Φ pT pG : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hT : ∀ r₁ ∈ Icc t₁ t₂, ∀ r₂ ∈ Icc t₁ t₂, r₁ ≤ r₂ → ∀ ρ ∈ Icc t₁ t₂,
      IntervalIntegrable (fun r => pT r ρ) volume r₁ r₂ ∧
        Φ r₂ ρ - Φ r₁ ρ = ∫ r in r₁..r₂, pT r ρ)
    (hG : ∀ r ∈ Icc t₁ t₂, ∀ ρ₁ ∈ Icc t₁ t₂, ∀ ρ₂ ∈ Icc t₁ t₂, ρ₁ < ρ₂ →
      IntervalIntegrable (fun ρ => pG r ρ) volume ρ₁ ρ₂ ∧
        Φ r ρ₂ - Φ r ρ₁ = ∫ ρ in ρ₁..ρ₂, pG r ρ)
    (hTd : IntervalIntegrable (fun r => pT r r) volume t₁ t₂)
    (hGd : IntervalIntegrable (fun r => pG r r) volume t₁ t₂)
    (hmT : ∀ c > 0, ∃ δ > 0, ∀ r ∈ Icc t₁ t₂, ∀ ρ ∈ Icc t₁ t₂, ∀ ρ' ∈ Icc t₁ t₂,
      |ρ - ρ'| < δ → |pT r ρ - pT r ρ'| ≤ c)
    (hmG : ∀ c > 0, ∃ δ > 0, ∀ r ∈ Icc t₁ t₂, ∀ r' ∈ Icc t₁ t₂, ∀ ρ ∈ Icc t₁ t₂,
      |r - r'| < δ → |pG r ρ - pG r' ρ| ≤ c) :
    Φ t₂ t₂ - Φ t₁ t₁ = (∫ r in t₁..t₂, pT r r) + ∫ r in t₁..t₂, pG r r := by
  set L := t₂ - t₁ with hL
  have hL0 : 0 < L := by linarith
  set E := Φ t₂ t₂ - Φ t₁ t₁ - ((∫ r in t₁..t₂, pT r r) + ∫ r in t₁..t₂, pG r r) with hE
  have key : ∀ c > 0, |E| ≤ 2 * c * L := by
    intro c hc
    obtain ⟨δT, hδT, hT'⟩ := hmT c hc
    obtain ⟨δG, hδG, hG'⟩ := hmG c hc
    set δ := min δT δG with hδ
    have hδ0 : 0 < δ := lt_min hδT hδG
    obtain ⟨n, hn⟩ := exists_nat_gt (L / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hL0.le hδ0.le) hn
    set h := L / n with hh
    have hh0 : 0 < h := div_pos hL0 hn0
    have hhδ : h < δ := by
      rw [hh, div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hδ0] at hn
      linarith
    set r : ℕ → ℝ := fun i => t₁ + i * h with hr
    have hnh : (n : ℝ) * h = L := by rw [hh]; field_simp
    have hr0 : r 0 = t₁ := by simp [hr]
    have hrn : r n = t₂ := by simp only [hr]; rw [hnh, hL]; ring
    have hrs : ∀ i, r (i + 1) = r i + h := fun i => by simp only [hr]; push_cast; ring
    have hrm : ∀ i ≤ n, r i ∈ Icc t₁ t₂ := fun i hi => by
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
      have h1 : (i : ℝ) * h ≤ n * h := mul_le_mul_of_nonneg_right hi' hh0.le
      refine ⟨?_, ?_⟩
      · simp only [hr]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
      · simp only [hr]; linarith
    have hsub : ∀ i < n, Icc (r i) (r (i + 1)) ⊆ Icc t₁ t₂ := fun i hi u hu =>
      ⟨(hrm i hi.le).1.trans hu.1, hu.2.trans (hrm (i + 1) hi).2⟩
    have huI : ∀ i < n, uIcc (r i) (r (i + 1)) ⊆ uIcc t₁ t₂ := fun i hi => by
      rw [uIcc_of_le (by rw [hrs]; linarith), uIcc_of_le h12.le]
      exact hsub i hi
    have hsT := intervalIntegral.sum_integral_adjacent_intervals (a := r) (n := n)
      (f := fun u => pT u u) (μ := volume) fun i hi => hTd.mono_set (huI i hi)
    have hsG := intervalIntegral.sum_integral_adjacent_intervals (a := r) (n := n)
      (f := fun u => pG u u) (μ := volume) fun i hi => hGd.mono_set (huI i hi)
    rw [hr0, hrn] at hsT hsG
    have htel := Finset.sum_range_sub (fun i => Φ (r i) (r i)) n
    simp only [hr0, hrn] at htel
    have hEsum : E = ∑ i ∈ Finset.range n, ((Φ (r (i + 1)) (r (i + 1)) - Φ (r i) (r i)) -
        (∫ u in r i..r (i + 1), pT u u) - ∫ u in r i..r (i + 1), pG u u) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htel, hsT, hsG, hE]
      ring
    have hpiece : ∀ i ∈ Finset.range n, |(Φ (r (i + 1)) (r (i + 1)) - Φ (r i) (r i)) -
        (∫ u in r i..r (i + 1), pT u u) - ∫ u in r i..r (i + 1), pG u u| ≤ 2 * c * h := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have hle : r i ≤ r (i + 1) := by rw [hrs]; linarith
      have hlt : r i < r (i + 1) := by rw [hrs]; linarith
      have hm0 := hrm i hi.le
      have hm1 := hrm (i + 1) hi
      obtain ⟨hTi, hTe⟩ := hT (r i) hm0 (r (i + 1)) hm1 hle (r (i + 1)) hm1
      obtain ⟨hGi, hGe⟩ := hG (r i) hm0 (r i) hm0 (r (i + 1)) hm1 hlt
      have hTdi := hTd.mono_set (huI i hi)
      have hGdi := hGd.mono_set (huI i hi)
      have e : (Φ (r (i + 1)) (r (i + 1)) - Φ (r i) (r i)) -
          (∫ u in r i..r (i + 1), pT u u) - ∫ u in r i..r (i + 1), pG u u =
          (∫ u in r i..r (i + 1), (pT u (r (i + 1)) - pT u u)) +
            ∫ u in r i..r (i + 1), (pG (r i) u - pG u u) := by
        rw [intervalIntegral.integral_sub hTi hTdi, intervalIntegral.integral_sub hGi hGdi, ← hTe,
          ← hGe]
        ring
      have hloc : ∀ u ∈ uIoc (r i) (r (i + 1)), u ∈ Icc t₁ t₂ ∧ |r (i + 1) - u| < δ ∧
          |r i - u| < δ := fun u hu => by
        rw [uIoc_of_le hle] at hu
        refine ⟨hsub i hi ⟨hu.1.le, hu.2⟩, ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith [hu.2])]; rw [hrs] at hu ⊢; linarith [hu.1]
        · rw [abs_of_nonpos (by linarith [hu.1])]; rw [hrs] at hu; linarith [hu.2]
      have b1 : ‖∫ u in r i..r (i + 1), (pT u (r (i + 1)) - pT u u)‖ ≤ c * |r (i + 1) - r i| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
          obtain ⟨hu1, hu2, -⟩ := hloc u hu
          rw [Real.norm_eq_abs]
          exact hT' u hu1 _ hm1 u hu1 (hu2.trans_le (min_le_left _ _))
      have b2 : ‖∫ u in r i..r (i + 1), (pG (r i) u - pG u u)‖ ≤ c * |r (i + 1) - r i| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
          obtain ⟨hu1, -, hu3⟩ := hloc u hu
          rw [Real.norm_eq_abs]
          exact hG' _ hm0 u hu1 u hu1 (hu3.trans_le (min_le_right _ _))
      rw [Real.norm_eq_abs] at b1 b2
      have hd : |r (i + 1) - r i| = h := by rw [hrs, add_sub_cancel_left, abs_of_pos hh0]
      rw [hd] at b1 b2
      rw [e]
      calc _ ≤ |∫ u in r i..r (i + 1), (pT u (r (i + 1)) - pT u u)| +
            |∫ u in r i..r (i + 1), (pG (r i) u - pG u u)| := abs_add_le _ _
        _ ≤ c * h + c * h := add_le_add b1 b2
        _ = 2 * c * h := by ring
    rw [hEsum]
    calc _ ≤ ∑ i ∈ Finset.range n, |(Φ (r (i + 1)) (r (i + 1)) - Φ (r i) (r i)) -
          (∫ u in r i..r (i + 1), pT u u) - ∫ u in r i..r (i + 1), pG u u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, 2 * c * h := Finset.sum_le_sum hpiece
      _ = 2 * c * L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hnh]
          ring
  have hE0 : E = 0 := by
    by_contra hne
    have hpos : 0 < |E| := abs_pos.2 hne
    have h := key (|E| / (4 * L)) (by positivity)
    have e : 2 * (|E| / (4 * L)) * L = |E| / 2 := by field_simp; ring
    rw [e] at h
    linarith
  rw [hE] at hE0
  linarith

/-! ## The identity on `[t₁, t₂]` -/

/-- **The Duhamel identity on `[t₁, t₂]`**, `t₀ ≤ t₁ < t₂ < T`: both diagonal integrands are
interval integrable and `∫ W(t₂) P(T − t₂) − ∫ W(t₁) P(T − t₁) = ∫_{t₁}^{t₂} ∫ ∂ₜW(r) P(T − r) dr +
∫_{t₁}^{t₂} ∫ a∇W(r) · ∇_zP(T − r) dr` (`sub_diag_eq_integral` with the time and Green steps). -/
theorem class_green_sub_eq_integral (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ)
    {t₀ T : ℝ} {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') (x : Vec d) {t₁ t₂ : ℝ} (h01 : t₀ ≤ t₁)
    (h12 : t₁ < t₂) (h2T : t₂ < T) :
    IntervalIntegrable (fun r => ∫ z, twoScaleClassTime A' B' φ r z * G (T - r) x z)
      volume t₁ t₂ ∧
    IntervalIntegrable (fun r => ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z))
      (D (T - r) x z)) volume t₁ t₂ ∧
    (∫ z, twoScaleClass A B φ t₂ z * G (T - t₂) x z) -
        (∫ z, twoScaleClass A B φ t₁ z * G (T - t₁) x z) =
      (∫ r in t₁..t₂, ∫ z, twoScaleClassTime A' B' φ r z * G (T - r) x z) +
        ∫ r in t₁..t₂, ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z))
          (D (T - r) x z) := by
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have h0T : t₀ ≤ T := by linarith
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨-, hGa, -⟩ := hbd a G DxG D hG hY
  have hτa : 0 < T - t₂ := by linarith
  have hab : T - t₂ ≤ T - t₀ := by linarith
  have hwin : ∀ ρ ∈ Icc t₀ t₂, T - ρ ∈ Icc (T - t₂) (T - t₀) := fun ρ hρ =>
    ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hpos : ∀ ρ ∈ Icc t₀ t₂, 0 < T - ρ := fun ρ hρ => hτa.trans_le (hwin ρ hρ).1
  have hI0 : ∀ {r}, r ∈ Icc t₁ t₂ → r ∈ Icc t₀ T := fun hr => ⟨h01.trans hr.1, hr.2.trans h2T.le⟩
  have hI2 : ∀ {r}, r ∈ Icc t₁ t₂ → r ∈ Icc t₀ t₂ := fun hr => ⟨h01.trans hr.1, hr.2⟩
  obtain ⟨M, hM0, N, hb⟩ := hW.exists_classBound φ Dφ
  have hw0 := classWeight_nonneg N φ Dφ
  have hwm := hφ.aestronglyMeasurable_weight N
  have hww : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      classWeight N φ Dφ z ^ 2) := fun γ hγ => hφ.gauss_weight N hγ
  obtain ⟨H, hHi, hH⟩ := exists_green_majorant hGa hα hτa hab x hw0 hwm hww
  obtain ⟨γ, hγ, MD, hMD⟩ :=
    exists_lintegral_gaussWeight_gradY_le_Icc hE1 hΛ a hG hm hY x hτa hab
  have hMD0 : 0 ≤ max MD 0 := le_max_right _ _
  have hMDw : ∀ ρ ∈ Icc t₀ t₂, ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) *
      euclideanSq (D (T - ρ) x z)) ≤ ENNReal.ofReal (max MD 0) := fun ρ hρ =>
    (hMD _ (hwin ρ hρ)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hGc : ∀ ρ ∈ Icc t₀ t₂, Continuous (G (T - ρ) x) := fun ρ hρ =>
    continuous_green_slice_cr hG (hpos ρ hρ) x
  have hDm : ∀ τ, Measurable (D τ x) := fun τ =>
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hsl := fun {r} (hr : r ∈ Icc t₀ T) => hW.aestronglyMeasurable_slice hφ hr
  -- the time integrand
  have hTle : ∀ r ∈ Icc t₀ T, ∀ ρ ∈ Icc t₀ t₂, ∀ z,
      |twoScaleClassTime A' B' φ r z * G (T - ρ) x z| ≤ M * H z := fun r hr ρ hρ z => by
    rw [abs_mul]
    calc _ ≤ M * classWeight N φ Dφ z * |G (T - ρ) x z| :=
          mul_le_mul_of_nonneg_right (hb r hr z).2.1 (abs_nonneg _)
      _ = M * (classWeight N φ Dφ z * |G (T - ρ) x z|) := mul_assoc _ _ _
      _ ≤ M * H z := mul_le_mul_of_nonneg_left (hH _ (hwin ρ hρ) z) hM0
  have hTint : ∀ r ∈ Icc t₀ T, ∀ ρ ∈ Icc t₀ t₂,
      Integrable (fun z => twoScaleClassTime A' B' φ r z * G (T - ρ) x z) := fun r hr ρ hρ =>
    (hHi.const_mul M).mono' ((hsl hr).2.1.mul (hGc ρ hρ).aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hTle r hr ρ hρ z)
  have hGd : ∀ ρ ∈ Icc t₀ t₂, ∀ ρ' ∈ Icc t₀ t₂, ∀ z,
      classWeight N φ Dφ z * |G (T - ρ) x z - G (T - ρ') x z| ≤ H z + H z :=
    fun ρ hρ ρ' hρ' z => by
      have h3 : |G (T - ρ) x z - G (T - ρ') x z| ≤ |G (T - ρ) x z| + |G (T - ρ') x z| := by
        simpa using abs_sub_le (G (T - ρ) x z) 0 (G (T - ρ') x z)
      calc _ ≤ classWeight N φ Dφ z * (|G (T - ρ) x z| + |G (T - ρ') x z|) :=
            mul_le_mul_of_nonneg_left h3 (hw0 z)
        _ = _ := mul_add _ _ _
        _ ≤ H z + H z := add_le_add (hH _ (hwin ρ hρ) z) (hH _ (hwin ρ' hρ') z)
  -- the flux integrand
  have hgm := fun {r} (hr : r ∈ Icc t₀ T) => (hsl hr).2.2
  have hFb : ∀ r ∈ Icc t₀ T, ∀ ρ ∈ Icc t₀ t₂, ∀ {u : Vec d → Vec d},
      AEStronglyMeasurable u volume → (∀ z, euclideanNorm (u z) ≤ (2 * M) * classWeight N φ Dφ z) →
      ∀ η > 0, Integrable (fun z => dot ((a z).mulVec (u z)) (D (T - ρ) x z)) ∧
        |∫ z, dot ((a z).mulVec (u z)) (D (T - ρ) x z)| ≤
          Λ * ((η * ∫ z, Real.exp (-γ * euclideanSq z) * euclideanSq (u z)) + max MD 0 / η) / 2 :=
    fun r hr ρ hρ u hu hub η hη => flux_bound hΛ0 a hu (hDm _).aestronglyMeasurable hη hMD0
      (gauss_vec_of_norm_le hu hub hww hγ) (hMDw ρ hρ)
  have hgb : ∀ r ∈ Icc t₀ T, ∀ z, euclideanNorm (twoScaleClassGrad A B φ Dφ r z) ≤
      (2 * M) * classWeight N φ Dφ z := fun r hr z => by
    nlinarith [(hb r hr z).2.2, hw0 z]
  set Iw := ∫ z, Real.exp (-γ * euclideanSq z) * classWeight N φ Dφ z ^ 2 with hIw
  have hgI : ∀ r ∈ Icc t₀ T, ∫ z, Real.exp (-γ * euclideanSq z) *
      euclideanSq (twoScaleClassGrad A B φ Dφ r z) ≤ (2 * M) ^ 2 * Iw := fun r hr => by
    rw [hIw, ← integral_const_mul]
    refine integral_mono (gauss_vec_of_norm_le (hgm hr) (hgb r hr) hww hγ)
      ((hww γ hγ).const_mul _) fun z => ?_
    have h := pow_le_pow_left₀ (zero_le_euclideanNorm _) (hgb r hr z) 2
    rw [sq_euclideanNorm] at h
    calc _ ≤ Real.exp (-γ * euclideanSq z) * ((2 * M) * classWeight N φ Dφ z) ^ 2 :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by ring
  -- diagonal integrability
  have hmeasI : MeasurableSet (Ioc t₁ t₂) := measurableSet_Ioc
  have : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hIoc : ∀ {r}, r ∈ Ioc t₁ t₂ → r ∈ Icc t₁ t₂ := fun hr => ⟨hr.1.le, hr.2⟩
  have hTdi : IntervalIntegrable (fun r => ∫ z, twoScaleClassTime A' B' φ r z * G (T - r) x z)
      volume t₁ t₂ := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le h12.le).2
      ((integrable_const (M * ∫ z, H z)).mono' ?_ (ae_restrict_of_forall_mem hmeasI
        fun r hr => ?_))
    · refine AEStronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × Vec d => twoScaleClassTime A' B' φ p.1 p.2 * G (T - p.1) x p.2) ?_
      refine (hW.aestronglyMeasurable_time_prod hφ _).mul
        (aestronglyMeasurable_prod_of_continuousOn hmeasI ?_)
      have hc : Continuous (fun p : ℝ × Vec d => (T - p.1, x, p.2)) := by fun_prop
      exact hG.continuousOn.comp hc.continuousOn
        fun p (hp : p ∈ Ioc t₁ t₂ ×ˢ univ) => ⟨hpos _ (hI2 (hIoc hp.1)), mem_univ _⟩
    · rw [Real.norm_eq_abs, ← integral_const_mul]
      exact (abs_integral_le_integral_abs).trans (integral_mono (hTint _ (hI0 (hIoc hr)) _
        (hI2 (hIoc hr))).abs (hHi.const_mul M) (hTle _ (hI0 (hIoc hr)) _ (hI2 (hIoc hr))))
  have hFdi : IntervalIntegrable (fun r => ∫ z, dot ((a z).mulVec
      (twoScaleClassGrad A B φ Dφ r z)) (D (T - r) x z)) volume t₁ t₂ := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le h12.le).2
      ((integrable_const (Λ * ((1 * ((2 * M) ^ 2 * Iw)) + max MD 0 / 1) / 2)).mono' ?_
        (ae_restrict_of_forall_mem hmeasI fun r hr => ?_))
    · refine AEStronglyMeasurable.integral_prod_right' (f := fun p : ℝ × Vec d =>
        dot ((a p.2).mulVec (twoScaleClassGrad A B φ Dφ p.1 p.2)) (D (T - p.1) x p.2)) ?_
      exact aestronglyMeasurable_dot_coeff_prod a
        (hW.aestronglyMeasurable_grad_prod hφ hmeasI fun r hr => hI0 (hIoc hr))
        (hm.comp ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
    · have hr0 := hI0 (hIoc hr)
      rw [Real.norm_eq_abs]
      refine ((hFb r hr0 r (hI2 (hIoc hr)) (hgm hr0) (hgb r hr0) 1 one_pos).2).trans ?_
      gcongr
      exact hgI r hr0
  refine ⟨hTdi, hFdi, ?_⟩
  -- the Riemann-sum argument
  refine sub_diag_eq_integral (Φ := fun r ρ => ∫ z, twoScaleClass A B φ r z * G (T - ρ) x z)
    (pT := fun r ρ => ∫ z, twoScaleClassTime A' B' φ r z * G (T - ρ) x z)
    (pG := fun r ρ => ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z)) (D (T - ρ) x z))
    h12 ?_ ?_ hTdi hFdi ?_ ?_
  · -- time step
    intro r₁ hr₁ r₂ hr₂ h12' ρ hρ
    obtain ⟨hii, hst⟩ := integral_class_mul_sub_eq hW h0T hφ (hGc ρ (hI2 hρ)).aestronglyMeasurable
      ((hHi).mono' (hwm.mul (hGc ρ (hI2 hρ)).abs.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 z) (abs_nonneg _))]
          exact hH _ (hwin ρ (hI2 hρ)) z))
      (fun r hr z => ⟨(hb r hr z).1, (hb r hr z).2.1⟩)
    have hsub : ∀ {u}, u ∈ Icc t₁ t₂ → u ∈ uIcc t₀ T := fun hu =>
      by rw [uIcc_of_le h0T]; exact hI0 hu
    have h1 := hii.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (hsub hr₁))
    have h2 := hii.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (hsub hr₂))
    refine ⟨hii.mono_set (uIcc_subset_uIcc (hsub hr₁) (hsub hr₂)), ?_⟩
    show (∫ z, twoScaleClass A B φ r₂ z * G (T - ρ) x z) -
      (∫ z, twoScaleClass A B φ r₁ z * G (T - ρ) x z) = _
    rw [← intervalIntegral.integral_interval_sub_left h2 h1]
    have e1 := hst r₂ (hI0 hr₂)
    have e2 := hst r₁ (hI0 hr₁)
    linarith
  · -- Green step
    intro r hr ρ₁ hρ₁ ρ₂ hρ₂ hlt
    exact integral_class_green_sub_eq hE1 hΛ a hG hm hY hφ hW
      (fun r hr z => ⟨(hb r hr z).1, (hb r hr z).2.2⟩) (hI0 hr) x hlt (hρ₂.2.trans_lt h2T)
  · -- modulus in the Green time
    intro c hc
    have hgGc : ContinuousOn (fun p : ℝ × ℝ => ∫ z, classWeight N φ Dφ z *
        |G (T - p.1) x z - G (T - p.2) x z|) (Icc t₁ t₂ ×ˢ Icc t₁ t₂) := by
      refine continuousOn_of_dominated (bound := fun z => H z + H z) (fun p hp => ?_)
        (fun p hp => Eventually.of_forall fun z => ?_) (hHi.add hHi)
        (Eventually.of_forall fun z => ?_)
      · exact hwm.mul ((hGc _ (hI2 hp.1)).sub (hGc _ (hI2 hp.2))).abs.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 z) (abs_nonneg _))]
        exact hGd _ (hI2 hp.1) _ (hI2 hp.2) z
      · have hc1 : Continuous (fun p : ℝ × ℝ => (T - p.1, x, z)) := by fun_prop
        have hc2 : Continuous (fun p : ℝ × ℝ => (T - p.2, x, z)) := by fun_prop
        have h1 : ContinuousOn (fun p : ℝ × ℝ => G (T - p.1) x z) (Icc t₁ t₂ ×ˢ Icc t₁ t₂) :=
          hG.continuousOn.comp hc1.continuousOn
            fun p (hp : p ∈ Icc t₁ t₂ ×ˢ Icc t₁ t₂) => ⟨hpos _ (hI2 hp.1), mem_univ _⟩
        have h2 : ContinuousOn (fun p : ℝ × ℝ => G (T - p.2) x z) (Icc t₁ t₂ ×ˢ Icc t₁ t₂) :=
          hG.continuousOn.comp hc2.continuousOn
            fun p (hp : p ∈ Icc t₁ t₂ ×ˢ Icc t₁ t₂) => ⟨hpos _ (hI2 hp.2), mem_univ _⟩
        exact continuousOn_const.mul (h1.sub h2).abs
    obtain ⟨δ, hδ, hδ'⟩ := exists_delta_of_continuousOn_diag hgGc
      (fun r _ => by simp) (show 0 < c / (M + 1) by positivity)
    refine ⟨δ, hδ, fun r hr ρ hρ ρ' hρ' hd => ?_⟩
    have hr0 := hI0 hr
    show |(∫ z, twoScaleClassTime A' B' φ r z * G (T - ρ) x z) -
      ∫ z, twoScaleClassTime A' B' φ r z * G (T - ρ') x z| ≤ c
    rw [← integral_sub (hTint r hr0 ρ (hI2 hρ)) (hTint r hr0 ρ' (hI2 hρ'))]
    have hwG : Integrable (fun z => classWeight N φ Dφ z * |G (T - ρ) x z - G (T - ρ') x z|) :=
      (hHi.add hHi).mono'
        (hwm.mul ((hGc _ (hI2 hρ)).sub (hGc _ (hI2 hρ'))).abs.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 z) (abs_nonneg _))]
          exact hGd _ (hI2 hρ) _ (hI2 hρ') z)
    have hsm := hδ' ρ hρ ρ' hρ' hd
    rw [abs_lt] at hsm
    calc _ ≤ ∫ z, |twoScaleClassTime A' B' φ r z * G (T - ρ) x z -
          twoScaleClassTime A' B' φ r z * G (T - ρ') x z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, M * (classWeight N φ Dφ z * |G (T - ρ) x z - G (T - ρ') x z|) :=
          integral_mono ((hTint r hr0 ρ (hI2 hρ)).sub (hTint r hr0 ρ' (hI2 hρ'))).abs
            (hwG.const_mul M) fun z => by
              rw [← mul_sub, abs_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hb r hr0 z).2.1 (abs_nonneg _)
      _ = M * ∫ z, classWeight N φ Dφ z * |G (T - ρ) x z - G (T - ρ') x z| :=
          integral_const_mul _ _
      _ ≤ M * (c / (M + 1)) := mul_le_mul_of_nonneg_left hsm.2.le hM0
      _ ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  · -- modulus in the class time
    intro c hc
    set η := Λ * max MD 0 / c + 1 with hη
    have hη0 : 0 < η := by positivity
    have hΛp : 0 < Λ := by linarith
    have hg₂c : ContinuousOn (fun p : ℝ × ℝ => ∫ z, Real.exp (-γ * euclideanSq z) *
        euclideanSq (twoScaleClassGrad A B φ Dφ p.1 z - twoScaleClassGrad A B φ Dφ p.2 z))
        (Icc t₁ t₂ ×ˢ Icc t₁ t₂) := by
      refine continuousOn_of_dominated
        (bound := fun z => (4 * M) ^ 2 * (Real.exp (-γ * euclideanSq z) *
          classWeight N φ Dφ z ^ 2)) (fun p hp => ?_)
        (fun p hp => Eventually.of_forall fun z => ?_) ((hww γ hγ).const_mul _)
        (Eventually.of_forall fun z => ?_)
      · exact (Real.continuous_exp.comp (continuous_const.mul
          continuous_euclideanSq)).aestronglyMeasurable.mul
          (continuous_euclideanSq.comp_aestronglyMeasurable
            ((hgm (hI0 hp.1)).sub (hgm (hI0 hp.2))))
      · have hn := (BaseExponent.euclideanNorm_sub_le _ _).trans
          (add_le_add (hgb _ (hI0 hp.1) z) (hgb _ (hI0 hp.2) z))
        have h := pow_le_pow_left₀ (zero_le_euclideanNorm _) hn 2
        rw [sq_euclideanNorm] at h
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (zero_le_euclideanSq _))]
        calc _ ≤ Real.exp (-γ * euclideanSq z) * (2 * M * classWeight N φ Dφ z +
              2 * M * classWeight N φ Dφ z) ^ 2 :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = _ := by ring
      · have hc1 := (hW.continuousOn_grad_time φ Dφ z).comp continuous_fst.continuousOn
          (fun p (hp : p ∈ Icc t₁ t₂ ×ˢ Icc t₁ t₂) => hI0 hp.1)
        have hc2 := (hW.continuousOn_grad_time φ Dφ z).comp continuous_snd.continuousOn
          (fun p (hp : p ∈ Icc t₁ t₂ ×ˢ Icc t₁ t₂) => hI0 hp.2)
        exact continuousOn_const.mul (continuous_euclideanSq.comp_continuousOn (hc1.sub hc2))
    obtain ⟨δ, hδ, hδ'⟩ := exists_delta_of_continuousOn_diag hg₂c
      (fun r _ => by simp [euclideanSq, dot]) (show 0 < c / (Λ * η) by positivity)
    refine ⟨δ, hδ, fun r hr r' hr' ρ hρ hd => ?_⟩
    have hr0 := hI0 hr
    have hr0' := hI0 hr'
    show |(∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z)) (D (T - ρ) x z)) -
      ∫ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r' z)) (D (T - ρ) x z)| ≤ c
    have hum := (hgm hr0).sub (hgm hr0')
    have hub : ∀ z, euclideanNorm (twoScaleClassGrad A B φ Dφ r z -
        twoScaleClassGrad A B φ Dφ r' z) ≤ (2 * M) * classWeight N φ Dφ z := fun z => by
      have := (BaseExponent.euclideanNorm_sub_le _ _).trans
        (add_le_add ((hb r hr0 z).2.2) ((hb r' hr0' z).2.2))
      linarith
    obtain ⟨-, hle⟩ := hFb r hr0 ρ (hI2 hρ)
      (u := fun z => twoScaleClassGrad A B φ Dφ r z - twoScaleClassGrad A B φ Dφ r' z) hum hub η hη0
    have hi1 := (hFb r hr0 ρ (hI2 hρ) (hgm hr0) (hgb r hr0) 1 one_pos).1
    have hi2 := (hFb r' hr0' ρ (hI2 hρ) (hgm hr0') (hgb r' hr0') 1 one_pos).1
    rw [← integral_sub hi1 hi2]
    have e : ∀ z, dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z)) (D (T - ρ) x z) -
        dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r' z)) (D (T - ρ) x z) =
        dot ((a z).mulVec (twoScaleClassGrad A B φ Dφ r z - twoScaleClassGrad A B φ Dφ r' z))
          (D (T - ρ) x z) := fun z => by
      rw [Matrix.mulVec_sub]
      unfold dot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    rw [integral_congr_ae (Eventually.of_forall e)]
    have hsm := hδ' r hr r' hr' hd
    rw [abs_lt] at hsm
    have hb1 : Λ * (η * ∫ z, Real.exp (-γ * euclideanSq z) * euclideanSq
        (twoScaleClassGrad A B φ Dφ r z - twoScaleClassGrad A B φ Dφ r' z)) ≤ c := by
      have := mul_le_mul_of_nonneg_left hsm.2.le (mul_nonneg hΛ0 hη0.le)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have hb2 : Λ * (max MD 0 / η) ≤ c := by
      rw [mul_div_assoc', div_le_iff₀ hη0, hη, mul_add, mul_div_assoc', mul_div_cancel_left₀ _
        hc.ne']
      linarith
    linarith

end Duhamel

end QSH
