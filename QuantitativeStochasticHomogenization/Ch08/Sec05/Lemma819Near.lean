import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Tools
import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815Slice

/-!
# Lemma 8.19, Step 3: (8.65) for the Green function and the `B_{r√s}(y)` branch of (8.60)

Armstrong–Kuusi–Mourrat, Section 8.5, proof of Lemma 8.19 (AKM.txt 20458-20537).

* `green_slice_dy_sqrt`: the bound on `B_{√t}(z)` at time `t` (no scale) used by the third
  inequality of (8.65) in the case `√t ≤ R`, from (E.8), Lemma 8.2 and the exact time step on
  `C(d)` balls covering `B_{√t}(z)`, with the symmetry (E.3).
* `lemma819_eq865_green`: (8.65) for every `q ∈ (0, 2]` and `R ≥ √s ≥ X(y)`, with (8.52) from
  `theorem_8_15_first_second`.
* `lintegral_heatKernel_mul_le_of_average_bound`: (8.64) and the end of Step 3 ((8.61), Hölder,
  (8.62) and the semigroup property of `Φ`) for any `f` satisfying the form of (8.65).
* `lemma819_near`: the `B_{r√s}(y)` branch of (8.60) for `p ∈ [2, ∞)`, both terms.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The bound on `B_{√t}(z)` at time `t` from (E.8) -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- On one ball `B_ρ(x₀)`, `ρ = √t/8`, `|x₀ - x| ≤ d√t`, for almost every time of `(t, t + δ)`:
Lemma 8.2 at the centre `(t + δ, x₀)` with radius `ρ`, then (E.8) on `Q_{2ρ}(t + δ, x₀)`
(`2ρ = √t/4 ≤ √(t + δ)/2`), and the comparison of the Gaussian factors by `α < α₁`. -/
theorem green_ball_ae_energy {C₂ K α α₁ ε : ℝ} (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hE8 : GreenGradientEnergyBound DxP DyP α₁ K)
    {x y x₀ : Vec d} {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hδt : δ ≤ ε * t)
    (hδρ : δ ≤ (Real.sqrt t / 8) ^ 2) (hx₀ : euclideanNorm (x₀ - x) ≤ d * Real.sqrt t) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ (Real.sqrt t / 8)) (fun x' => DxP τ x' y) ≤
        C₂ * ((2 * (Real.sqrt t / 8))⁻¹ * (K * (envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))))) := by
  set E := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) with hE
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 = t / 64 := by rw [hρdef, div_pow, hsq]; norm_num
  have h4 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
  set t₀ := t + δ with ht₀
  -- (E.8) at the centre `(t₀, x₀)` and radius `2ρ`
  have hr : 2 * ρ ≤ Real.sqrt t₀ / 2 := by
    have : Real.sqrt t ≤ Real.sqrt t₀ := Real.sqrt_le_sqrt (by linarith)
    rw [hρdef]
    linarith
  have hE8' := hE8 t₀ x₀ y (by linarith) (2 * ρ) (by positivity) hr
  set A := vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) (fun z => DxP z.2 z.1 y) with hAdef
  have hB : 0 ≤ vectorRms volume (backwardCylinder y t₀ (2 * ρ)) (fun z => DyP z.2 x₀ z.1) := by
    unfold vectorRms
    exact Real.sqrt_nonneg _
  have hshift := gaussian_shift_le (x := x) (x' := x₀) (y := y) hα hε hεα ht (τ := t₀)
    (by linarith) (by rw [add_mul, one_mul]; linarith) (by linarith)
  have hA : A ≤ (2 * ρ)⁻¹ * (K * (envelopeConst d α ε * E)) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc 2 * ρ * A
        ≤ 2 * ρ * (A + vectorRms volume (backwardCylinder y t₀ (2 * ρ))
            (fun z => DyP z.2 x₀ z.1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ K * t₀ ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x₀ - y)) / (4 * t₀)) := hE8'
      _ = K * (t₀ ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x₀ - y)) / (4 * t₀))) := by
          ring
      _ ≤ K * (envelopeConst d α ε * E) := mul_le_mul_of_nonneg_left hshift hK
  -- Lemma 8.2 at the centre `(t₀, x₀)` and radius `ρ`
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_green_cylinder hP y x₀ (2 * ρ)
    (T₀ := t₀ - (2 * ρ) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h2 := h82 a x₀ t₀ ρ hρ u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₂.grad = A := by
    rw [hAdef]
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    rw [(hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2]
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - ρ ^ 2) t₀ := fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
    ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
  have hball : ∀ x' ∈ ball x₀ ρ, DxP τ x' y = u₂.grad (x', τ) := fun x' hx' =>
    ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
      ⟨by linarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
  rw [vectorRms_congr_on (measurableSet_ball' x₀ ρ) hball]
  refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  rw [hgrad]
  exact hA

/-- The bound on `B_{√t}(x)` at time `t` from (E.8): cover `B_{√t}(x)` by the `(16d + 1)^d` balls
`B_{√t/8}(x_i)`, use `green_ball_ae_energy` on each, and pass to the exact time `t` by
`green_slice_le_of_ae_of_grad` (erratum 8.5-c (i)). No scale enters. Only the weak gradients of
the slices `P(t, ·, y)` are used. -/
theorem green_slice_sqrt_energy_of_weakGradient {C₂ K α α₁ ε : ℝ} (hd : 0 < d)
    (h82 : CentredLemma82 d Λ C₂)
    (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) {x y : Vec d} {t : ℝ} (ht : 0 < t) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x (Real.sqrt t)))) ∧
      vectorRms volume (ball x (Real.sqrt t)) (fun x' => DxP t x' y) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t) := by
  set M := K * (envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  set δ := min (ε * t) (ρ ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hρ 2)
  set m₁ := C₂ * ((2 * ρ)⁻¹ * M) with hm₁
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
    positivity
  have hb : ∀ i : Fin d → Fin (16 * d + 1), ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball (latticeCentre x ρ i) ρ) (fun x' => DxP τ x' y) ≤ m₁ := by
    intro i
    refine green_ball_ae_energy h82 hC₂ hK hα hε hεα hP hE8 ht hδ (min_le_left _ _)
      (min_le_right _ _) ?_
    have := euclideanNorm_latticeCentre_sub_le hd x hρ i
    rw [hρdef] at this
    linarith
  have hsubB : ∀ i : Fin d → Fin (16 * d + 1),
      ball (latticeCentre x ρ i) ρ ⊆ ball x (8 * d * ρ + ρ) := fun i =>
    ball_subset_ball_of_add_le (by linarith [euclideanNorm_latticeCentre_sub_le hd x hρ i])
  have hmem := green_slice_memLp_ae hP y x (8 * d * ρ + ρ) ht hδ
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x (Real.sqrt t)) (fun x' => DxP τ x' y) ≤
        Real.sqrt (Fintype.card (Fin d → Fin (16 * d + 1))) * m₁ := by
    filter_upwards [ae_all_iff.2 hb, hmem] with τ hτb hτm
    refine vectorRms_le_of_cover (volBallPos_t815 x hst)
      ((ball_subset_ball_t815 (by rw [hρdef]; linarith)).trans
        (ball_subset_iUnion_latticeCentre hd x hρ))
      (fun i => volBallLe_t815 _ _ hρ (by rw [hρdef]; linarith)) (fun i => volBallPos_t815 _ hρ)
      (fun i j => (hτm j).mono_measure (Measure.restrict_mono (hsubB i) le_rfl)) hm₁0 hτb
  have key := green_slice_le_of_ae_of_grad hP hRx y x (isOpen_ball x (Real.sqrt t)) subset_rfl
    (volume_ball_pos x hst).ne' ht hδ (by positivity) hae
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [hm₁, hMdef, hρdef, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- The bound on `B_{√t}(x)` at time `t` from (E.8) (`green_slice_sqrt_energy_of_weakGradient`
with the slice gradients of `IsParabolicGreenRegular`). -/
theorem green_slice_sqrt_energy {C₂ K α α₁ ε : ℝ} (hd : 0 < d) (h82 : CentredLemma82 d Λ C₂)
    (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) {x y : Vec d} {t : ℝ} (ht : 0 < t) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x (Real.sqrt t)))) ∧
      vectorRms volume (ball x (Real.sqrt t)) (fun x' => DxP t x' y) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t) :=
  green_slice_sqrt_energy_of_weakGradient hd h82 hC₂ hK hα hε hεα hP (fun t y ht => hR.1 t y ht)
    hE8 ht

end Green

/-- **The bound on `B_{√t}(z)` at time `t`** used by the third inequality of (8.65) when
`√t ≤ R` (AKM.txt 20511-20514): for every `x, z` and `t > 0`,
`‖∇_y P(t, x, ·)‖_{L̲²(B_{√t}(z))} ≤ C t^{-d/2-1/2} exp(-α|x - z|²/(4t))`, with no scale.

The printed route: (E.8) (`GreenGradientEnergyBound`) on the cylinders `Q_{√t/4}(t + δ, w)`, at the
pole `x` with the symmetry (E.3), and `α < α₁` to compare the Gaussian factors at the centres
`w`, `|w - z| ≤ d√t`, of `C(d)` balls of radius `√t/8` covering `B_{√t}(z)` (as in 8.5-c (ii)).

Filled gap: the print bounds a gradient in the time slice `t` by the space-time bound (E.8); the
slice needs Lemma 8.2 (`lemma_8_2_at`, slice gradient on `B_{√t/8}(w)` by the cylinder gradient on
`Q_{√t/4}`; its proof is the print's "Caccioppoli estimate (Lemma E.4) after integration in time")
and the exact time step (erratum 8.5-c (i), `green_slice_le_of_ae`). -/
theorem green_slice_dy_sqrt_of_grad {Λ α α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hαα : α < α₁)
    (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x z : Vec d) (t : ℝ), 0 < t →
        setMeanLpNorm volume (ball z (Real.sqrt t)) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - z)) / (4 * t))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  set ε := min 1 ((α₁ - α) / (3 * α)) with hεdef
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεα : α * (1 + ε) ^ 2 ≤ α₁ := by
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ (α₁ - α) / (3 * α) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le hε.le)]
  set N : ℝ := Real.sqrt ((16 * d + 1) ^ d) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hG0 : 0 < envelopeConst d α ε := by unfold envelopeConst; positivity
  set C := N * (4 * C₂) * (K * envelopeConst d α ε) + 1 with hCdef
  have hC : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC, fun a P DxP DyP hP hDx hDy hE8 x z t ht => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  obtain ⟨h1, h2⟩ := green_slice_sqrt_energy_of_weakGradient (x := z) (y := x) hd0 h82 hC₂.le hK.le
    hα.le
    hε hεα hP hDx hE8 ht
  have hw : HasWeakGradient univ (fun y' => P t x y') (fun y' => DxP t y' x) := by
    have h := hDx t x ht
    have e : (fun y' => P t y' x) = fun y' => P t x y' := funext fun y' => hP.symm t ht y' x
    rwa [e] at h
  have heq : ∀ᵐ y', DxP t y' x = DyP t x y' := by
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ hw (hDy t x ht)] with y' hy'
    exact hy' (mem_univ _)
  have hn : (fun y' => euclideanNorm (DxP t y' x)) =ᵐ[((volume (ball z (Real.sqrt t)))⁻¹ •
      volume.restrict (ball z (Real.sqrt t)))] fun y' => euclideanNorm (DyP t x y') :=
    Measure.ae_smul_measure ((ae_restrict_of_ae heq).mono fun y' hy' => by simp only [hy']) _
  have hset := setMeanLpNorm_eq_ofReal_vectorRms (volume_ball_pos z hst).ne' h1
  unfold setMeanLpNorm at hset ⊢
  rw [← eLpNorm_congr_ae hn, hset]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  set E := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - z)) / (4 * t)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hrhs : C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α * euclideanSq (x - z)) / (4 * t)) = C * (E / Real.sqrt t) := by
    rw [hE, Real.rpow_sub ht, Real.sqrt_eq_rpow]
    ring
  rw [hrhs, euclideanSq_sub_comm z x, ← hE]
  have e : N * (4 * C₂ * (K * envelopeConst d α ε * E) / Real.sqrt t) =
      (N * (4 * C₂) * (K * envelopeConst d α ε)) * (E / Real.sqrt t) := by ring
  rw [e, hCdef, add_mul, one_mul]
  have : 0 ≤ E / Real.sqrt t := by positivity
  linarith

/-- `green_slice_dy_sqrt_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem green_slice_dy_sqrt {Λ α α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hαα : α < α₁)
    (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x z : Vec d) (t : ℝ), 0 < t →
        setMeanLpNorm volume (ball z (Real.sqrt t)) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - z)) / (4 * t))) := by
  obtain ⟨C, hC, h⟩ := green_slice_dy_sqrt_of_grad (Λ := Λ) (α := α) (α₁ := α₁) (K := K) hd hα hαα
    hK
  exact ⟨C, hC, fun a P DxP DyP _ hP hR => h a P DxP DyP hP hR.1 hR.2.1⟩

/-- The gradient `∇_y P(t, x, ·)` is a.e. measurable when it is the weak gradient of `P(t, x, ·)`
at every time (it is locally integrable, being a weak gradient). -/
theorem aemeasurable_greenDyP_of_grad {P : ℝ → Vec d → Vec d → ℝ} {DyP : ℝ → Vec d → Vec d → Vec d}
    (hDy : ∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y))
    (x : Vec d) {t : ℝ} (ht : 0 < t) :
    AEMeasurable (fun w => DyP t x w) volume := by
  refine aemeasurable_pi_iff.2 fun i => ?_
  have h := ((hDy t x ht) i).2.1.aestronglyMeasurable
  rw [Measure.restrict_univ] at h
  exact h.aemeasurable

/-- The gradient `∇_y P(t, x, ·)` of a Green function is a.e. measurable
(`aemeasurable_greenDyP_of_grad` with the second clause of `IsParabolicGreenRegular`). -/
theorem aemeasurable_greenDyP {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}
    (hR : IsParabolicGreenRegular a P DxP DyP DDP) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    AEMeasurable (fun w => DyP t x w) volume :=
  aemeasurable_greenDyP_of_grad hR.2.1 x ht

/-- **(8.65)** (AKM.txt 20488-20520) for the Green function, for every `q ∈ (0, 2]` (the print's
`q = p/(p-1) ∈ [1, 2]`; Lemma 8.22 uses `q = 1`), `t > 0`, `s ≥ X(y)²` and `R ≥ √s`:
`‖∇_y P(t, x, ·)‖^q_{L̲^q(B_R(y))} ≤
  C t^{-q/2} t^{-(q-1)d/2} ⨍_{B_R(y)} t^{-d/2} exp(-qα|z - x|²/(4t)) dz`.
The three printed inequalities are `lemma819_eq865` (ROUTE DEVIATION (erratum 8.5-e) in
`normalizedLqNorm_two_ball_min_le`), with (8.52) from `theorem_8_15_first_second` and the bound on
`B_{√t}(z)` from (E.8) (`green_slice_dy_sqrt`). -/
theorem lemma819_eq865_green_of_grad (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα : 0 <
    α)
    (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s R q : ℝ), 0 < t → 0 < q → q ≤ 2 → X y ^ 2 ≤ s → Real.sqrt s ≤ R →
        normalizedLqNorm (ball y R) q (fun w => ENNReal.ofReal (euclideanNorm (DyP t x w))) ^ q ≤
          ENNReal.ofReal (C * t ^ (-q / 2) * t ^ (-(q - 1) * d / 2)) *
            ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R,
              ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
                Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)))) := by
  obtain ⟨C52, -, h52⟩ := theorem_8_15_first_second_of_grad d Λ α α₁ K CL hd hΛ hα hαα hK hCL
  obtain ⟨Cb, -, hb⟩ := green_slice_dy_sqrt_of_grad (d := d) (Λ := Λ) hd hα hαα hK
  refine ⟨lemma819Eq865Const d C52 Cb, ?_,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s R q ht hq hq2 hs hR' => ?_⟩
  · unfold lemma819Eq865Const
    exact mul_pos (by positivity)
      (pow_pos (mul_pos (by positivity) (lt_max_of_lt_left one_pos)) 2)
  exact lemma819_eq865 ht hq hq2 hX1 hXlip (h52 a P DxP DyP X hP hDx hDy hNA hX1 hXL).2
    (hb a P DxP DyP hP hDx hDy hE8) x y (aemeasurable_greenDyP_of_grad hDy x ht) hs hR'

/-- `lemma819_eq865_green_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem lemma819_eq865_green (d : ℕ) (Λ α α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα : 0 < α)
    (hαα : α < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s R q : ℝ), 0 < t → 0 < q → q ≤ 2 → X y ^ 2 ≤ s → Real.sqrt s ≤ R →
        normalizedLqNorm (ball y R) q (fun w => ENNReal.ofReal (euclideanNorm (DyP t x w))) ^ q ≤
          ENNReal.ofReal (C * t ^ (-q / 2) * t ^ (-(q - 1) * d / 2)) *
            ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R,
              ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
                Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)))) := by
  obtain ⟨C, hC, h⟩ := lemma819_eq865_green_of_grad d Λ α α₁ K CL hd hΛ hα hαα hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-! ## The `B_{r√s}(y)` branch of (8.60): (8.64) and the semigroup step -/

/-- Hölder's inequality for normalized averages: `⨍_U h k ≤ ‖h‖_{L̲^p(U)} ‖k‖_{L̲^q(U)}` for
Hölder conjugate `p, q`. -/
theorem average_mul_le_normalizedLqNorm (U : Set (Vec d)) {p q : ℝ} (hpq : p.HolderConjugate q)
    {h k : Vec d → ℝ≥0∞} (hh : AEMeasurable h volume) (hk : AEMeasurable k volume) :
    (volume U)⁻¹ * ∫⁻ w in U, h w * k w ≤ normalizedLqNorm U p h * normalizedLqNorm U q k := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq ((volume U)⁻¹ • volume.restrict U) hpq
    (hh.restrict.smul_measure _) (hk.restrict.smul_measure _)
  simp only [lintegral_smul_measure, Pi.mul_apply, smul_eq_mul] at H
  unfold normalizedLqNorm
  exact H

/-- `r ↦ ‖h‖_{L̲^q(B_{rρ}(y))}` is measurable (a product of a monotone and an antitone map). -/
theorem measurable_normalizedLqNorm_ball (y : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (h : Vec d → ℝ≥0∞) : Measurable fun r : ℝ => normalizedLqNorm (ball y (r * ρ)) q h := by
  unfold normalizedLqNorm
  have h1 : Antitone fun r : ℝ => (volume (ball y (r * ρ)))⁻¹ := fun r r' hrr' =>
    ENNReal.inv_le_inv.2
      (measure_mono fun w hw => lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right hrr' hρ))
  have h2 : Monotone fun r : ℝ => ∫⁻ w in ball y (r * ρ), h w ^ q := fun r r' hrr' =>
    lintegral_mono_set fun w hw => lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right hrr' hρ)
  exact (h1.measurable.mul h2.measurable).pow_const _

/-- `t^{-d/2} exp(-b|v|²/(4t)) = (4π/b)^{d/2} Φ(t/b, v)`. -/
theorem rpow_mul_exp_eq_heatKernel {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (v : Vec d) :
    t ^ (-(d : ℝ) / 2) * Real.exp (-(b * euclideanSq v) / (4 * t)) =
      (4 * Real.pi / b) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / b) v := by
  have hc : 0 < 4 * Real.pi / b := by positivity
  have h1 : (4 * Real.pi / b) ^ ((d : ℝ) / 2) * (4 * Real.pi / b) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have h2 : -euclideanSq v / (4 * (t / b)) = -(b * euclideanSq v) / (4 * t) := by
    rw [mul_div_assoc', div_div_eq_mul_div]
    ring
  unfold euclideanHeatKernel
  rw [show 4 * Real.pi * (t / b) = 4 * Real.pi / b * t by ring, Real.mul_rpow hc.le ht.le, h2]
  calc t ^ (-(d : ℝ) / 2) * Real.exp (-(b * euclideanSq v) / (4 * t))
      = ((4 * Real.pi / b) ^ ((d : ℝ) / 2) * (4 * Real.pi / b) ^ (-(d : ℝ) / 2)) *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(b * euclideanSq v) / (4 * t))) := by
        rw [h1, one_mul]
    _ = _ := by ring

/-- **The semigroup step** of Step 3 (AKM.txt 20531-20535, "the semigroup property" of `Φ`):
`∫ Φ(s/b, y - w) t^{-d/2} exp(-b|w - x|²/(4t)) dw = (t + s)^{-d/2} exp(-b|y - x|²/(4(t + s)))`. -/
theorem lintegral_heatKernel_mul_gauss {b t s : ℝ} (hb : 0 < b) (ht : 0 < t) (hs : 0 < s)
    (x y : Vec d) :
    ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / b) (y - w)) *
        ENNReal.ofReal (t ^ (-(d : ℝ) / 2) * Real.exp (-(b * euclideanSq (w - x)) / (4 * t))) =
      ENNReal.ofReal ((t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(b * euclideanSq (y - x)) / (4 * (t + s)))) := by
  have hc0 : 0 ≤ (4 * Real.pi / b) ^ ((d : ℝ) / 2) := by positivity
  have hsb : 0 < s / b := div_pos hs hb
  have htb : 0 < t / b := div_pos ht hb
  have hint : Integrable (fun w => euclideanHeatKernel (s / b) (y - w) *
      ((4 * Real.pi / b) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / b) (w - x))) volume := by
    refine (((integrable_euclideanHeatKernel htb).comp_sub_right x).const_mul
        ((4 * Real.pi / b) ^ ((d : ℝ) / 2))).bdd_mul
      ((continuous_euclideanHeatKernel (s / b)).comp
        (continuous_const.sub continuous_id :
          Continuous fun w : Vec d => y - w)).aestronglyMeasurable
      (c := (4 * Real.pi * (s / b)) ^ (-(d : ℝ) / 2)) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (euclideanHeatKernel_nonneg hsb.le _)]
    unfold euclideanHeatKernel
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg (euclideanSq_nonneg _) (by positivity))
  calc ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / b) (y - w)) *
        ENNReal.ofReal (t ^ (-(d : ℝ) / 2) * Real.exp (-(b * euclideanSq (w - x)) / (4 * t)))
      = ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / b) (y - w) *
          ((4 * Real.pi / b) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / b) (w - x))) := by
        refine lintegral_congr fun w => ?_
        rw [rpow_mul_exp_eq_heatKernel hb ht,
          ← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg hsb.le _)]
    _ = ENNReal.ofReal (∫ w, euclideanHeatKernel (s / b) (y - w) *
          ((4 * Real.pi / b) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / b) (w - x))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w =>
          mul_nonneg (euclideanHeatKernel_nonneg hsb.le _)
            (mul_nonneg hc0 (euclideanHeatKernel_nonneg htb.le _)))).symm
    _ = _ := by
        congr 1
        simp_rw [mul_left_comm _ ((4 * Real.pi / b) ^ ((d : ℝ) / 2))]
        rw [integral_const_mul, integral_euclideanHeatKernel_mul hsb htb,
          show s / b + t / b = (t + s) / b by ring,
          ← rpow_mul_exp_eq_heatKernel hb (by linarith)]

/-- **(8.64) and the end of Step 3** (AKM.txt 20458-20537) for a general nonnegative `f` in place
of `|∇_y P(t, x, ·)|`: if, for every `R ≥ √s`, with `q = p/(p - 1)`,
`⨍_{B_R(y)} f^q ≤ M t^{-(q-1)d/2} ⨍_{B_R(y)} t^{-d/2} exp(-qα|z - x|²/(4t)) dz` (the form of
(8.65)), then
`(Φ(s/β, ·) ∗ |g| f)(y) ≤ C M^{1/q} ((t+s)/t)^{d/(2p)} (t+s)^{-d/2} exp(-α|x - y|²/(4(t+s))) T`,
where `T = greenTailLpNorm p (β - α) √s y g`. The route is the print's: (8.61), Hölder in the balls
and in `r` ((8.64), splitting `exp(-βr²/4) = exp(-αr²/4) exp(-(β-α)r²/4)`), (8.65), (8.61) again
(the layer-cake identity (8.62) for `qα`) and the semigroup property of `Φ`. The print's tail has
`/4` where `greenTailLpNorm` has `/8` (plan E7); `/8` is weaker, so the bound holds as stated. -/
theorem lintegral_heatKernel_mul_le_of_average_bound (hd : 1 ≤ d) {α β p : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t s M : ℝ) (x y : Vec d) (g : Vec d → ℝ) (f : Vec d → ℝ≥0∞),
      0 < t → 0 < s → 0 ≤ M → Measurable g → AEMeasurable f volume →
      (∀ R : ℝ, Real.sqrt s ≤ R →
        (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, f w ^ (p / (p - 1)) ≤
          ENNReal.ofReal (M * t ^ (-(p / (p - 1) - 1) * d / 2)) *
            ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(p / (p - 1) * α * euclideanSq (z - x)) / (4 * t))))) →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * f z) ≤
        ENNReal.ofReal (C * M ^ ((p - 1) / p) * ((t + s) / t) ^ ((d : ℝ) / (2 * p)) *
          ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))) *
        greenTailLpNorm (ENNReal.ofReal p) (β - α) (Real.sqrt s) y g := by
  have hβ : 0 < β := hα.trans hαβ
  have hκ : 0 < β - α := sub_pos.2 hαβ
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  set q : ℝ := p / (p - 1) with hqdef
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq0 : 0 < q := hpq.right_pos
  have hqp : q * (p - 1) = p := div_mul_cancel₀ p (by linarith : p - 1 ≠ 0)
  have hinvq : 1 / q = (p - 1) / p := by rw [hqdef, one_div_div]
  have hsum : 1 / p + 1 / q = 1 := by
    rw [hinvq, ← add_div, show 1 + (p - 1) = p by ring, div_self hp0.ne']
  obtain ⟨_C1, C1', _hC1, hC1', hLC1⟩ := heatKernel_layerCake d β hd hβ
  obtain ⟨C2, _C2', hC2, _hC2', hLC2⟩ := heatKernel_layerCake d (q * α) hd (mul_pos hq0 hα)
  refine ⟨C1' * C2⁻¹ ^ ((p - 1) / p), by positivity,
    fun t s M x y g f ht hs hM hg hf hbound => ?_⟩
  have hts : 0 < t + s := by linarith
  have hst : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set f' := hf.mk f with hf'
  have hf'm : Measurable f' := hf.measurable_mk
  have hff' : f =ᵐ[volume] f' := hf.ae_eq_mk
  have hgm : Measurable fun w => ‖g w‖ₑ := hg.enorm
  set F : Vec d → ℝ≥0∞ := fun w => ‖g w‖ₑ * f' w with hF
  have hFm : Measurable F := hgm.mul hf'm
  set wp : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)) with hwp
  set wq : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) with hwq
  set A : ℝ → ℝ≥0∞ := fun r =>
    normalizedLqNorm (ball y (r * Real.sqrt s)) p (fun z => ‖g z‖ₑ) with hA
  set B : ℝ → ℝ≥0∞ := fun r => normalizedLqNorm (ball y (r * Real.sqrt s)) q f' with hB
  have hwpm : Measurable wp := by
    simp only [hwp]
    exact (by fun_prop : Continuous fun r : ℝ =>
      r ^ (d + 1) * Real.exp (-(p * (β - α) * r ^ 2) / 4)).measurable.ennreal_ofReal
  have hwqm : Measurable wq := by
    simp only [hwq]
    exact (by fun_prop : Continuous fun r : ℝ =>
      r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)).measurable.ennreal_ofReal
  have hAm : Measurable A := measurable_normalizedLqNorm_ball y hst.le p _
  have hBm : Measurable B := measurable_normalizedLqNorm_ball y hst.le q _
  -- (8.61)
  have hstepA : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * f z) ≤
      ENNReal.ofReal C1' * ∫⁻ r in Ioi (1 : ℝ),
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), F w) := by
    have e : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * f z) =
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * F z :=
      lintegral_congr_ae (hff'.mono fun z hz => by simp only [hF, hz])
    rw [e]
    exact (hLC1 s hs F hFm y).2
  -- Hölder in the balls, and the splitting of the weight
  have hstepB : ∀ r ∈ Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
        ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), F w) ≤
      (wp r ^ (1 / p) * A r) * (wq r ^ (1 / q) * B r) := by
    intro r hr
    have hr0 : 0 < r := lt_trans one_pos hr
    have hw : ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) =
        wp r ^ (1 / p) * wq r ^ (1 / q) := by
      simp only [hwp, hwq]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← Real.exp_mul]
      calc r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)
          = (r ^ (d + 1)) ^ (1 / p + 1 / q) * Real.exp (-(p * (β - α) * r ^ 2) / 4 * (1 / p) +
              -(q * α * r ^ 2) / 4 * (1 / q)) := by
            rw [hsum, Real.rpow_one,
              show -(p * (β - α) * r ^ 2) / 4 * (1 / p) + -(q * α * r ^ 2) / 4 * (1 / q) =
                -((β - α) * r ^ 2) / 4 * (p * (1 / p)) + -(α * r ^ 2) / 4 * (q * (1 / q)) by ring,
              mul_one_div_cancel hp0.ne', mul_one_div_cancel hq0.ne']
            congr 2
            ring
          _ = _ := by rw [Real.rpow_add (by positivity), Real.exp_add]; ring
    calc ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), F w)
        ≤ ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) * (A r * B r) :=
          mul_le_mul' le_rfl (average_mul_le_normalizedLqNorm _ hpq hgm.aemeasurable
            hf'm.aemeasurable)
      _ = _ := by rw [hw]; ring
  -- Hölder in `r`
  have hstepC : ∫⁻ r in Ioi (1 : ℝ), (wp r ^ (1 / p) * A r) * (wq r ^ (1 / q) * B r) ≤
      (∫⁻ r in Ioi (1 : ℝ), wp r * A r ^ p) ^ (1 / p) *
        (∫⁻ r in Ioi (1 : ℝ), wq r * B r ^ q) ^ (1 / q) := by
    have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (1 : ℝ))) hpq
      ((hwpm.pow_const (1 / p)).mul hAm).aemeasurable
      ((hwqm.pow_const (1 / q)).mul hBm).aemeasurable
    have e1 : ∀ r, (wp r ^ (1 / p) * A r) ^ p = wp r * A r ^ p := fun r => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have e2 : ∀ r, (wq r ^ (1 / q) * B r) ^ q = wq r * B r ^ q := fun r => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, e1, e2] at H
    exact H
  -- the `g` factor: the tail of `Γ_p`
  have hstepD : (∫⁻ r in Ioi (1 : ℝ), wp r * A r ^ p) ^ (1 / p) ≤
      greenTailLpNorm (ENNReal.ofReal p) (β - α) (Real.sqrt s) y g := by
    unfold greenTailLpNorm
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
    rw [ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun r hr => ?_)
      (by positivity)
    have hr0 : 0 < r := lt_trans one_pos hr
    simp only [hwp, hA]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) (by positivity))) le_rfl
    have : 0 ≤ p * (β - α) * r ^ 2 := by positivity
    linarith
  -- the `f` factor: (8.65), (8.61) again and the semigroup property
  have hstepE : ∫⁻ r in Ioi (1 : ℝ), wq r * B r ^ q ≤
      ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) * ((ENNReal.ofReal C2)⁻¹ *
        ENNReal.ofReal ((t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(q * α * euclideanSq (y - x)) / (4 * (t + s))))) := by
    set G : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
      Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t))) with hG
    have hGm : Measurable G := by
      simp only [hG]
      refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
      unfold euclideanSq dot
      fun_prop
    have hLC := (hLC2 s hs G hGm y).1
    have hC20 : ENNReal.ofReal C2 ≠ 0 := (ENNReal.ofReal_pos.2 hC2).ne'
    calc ∫⁻ r in Ioi (1 : ℝ), wq r * B r ^ q
        ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) *
            (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
              ((volume (ball y (r * Real.sqrt s)))⁻¹ *
                ∫⁻ w in ball y (r * Real.sqrt s), G w)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
          have hr1 : 1 ≤ r := le_of_lt hr
          have hR : Real.sqrt s ≤ r * Real.sqrt s := le_mul_of_one_le_left hst.le hr1
          have hBq : B r ^ q = (volume (ball y (r * Real.sqrt s)))⁻¹ *
              ∫⁻ w in ball y (r * Real.sqrt s), f w ^ q := by
            simp only [hB]
            rw [normalizedLqNorm_rpow_self _ hq0]
            congr 1
            exact lintegral_congr_ae (ae_restrict_of_ae (hff'.mono fun w hw => by simp only [hw]))
          rw [hBq]
          calc wq r * ((volume (ball y (r * Real.sqrt s)))⁻¹ *
                ∫⁻ w in ball y (r * Real.sqrt s), f w ^ q)
              ≤ wq r * (ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) *
                  ((volume (ball y (r * Real.sqrt s)))⁻¹ *
                    ∫⁻ w in ball y (r * Real.sqrt s), G w)) :=
                mul_le_mul' le_rfl (hbound _ hR)
            _ = _ := mul_left_comm _ _ _
      _ = ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) * ∫⁻ r in Ioi (1 : ℝ),
            ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
              ((volume (ball y (r * Real.sqrt s)))⁻¹ *
                ∫⁻ w in ball y (r * Real.sqrt s), G w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) * ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
              ((volume (ball y (r * Real.sqrt s)))⁻¹ *
                ∫⁻ w in ball y (r * Real.sqrt s), G w) :=
          mul_le_mul' le_rfl (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
      _ = ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) * ((ENNReal.ofReal C2)⁻¹ *
            ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (y - w)) * G w) := by
          rw [hLC, ← mul_assoc (ENNReal.ofReal C2)⁻¹,
            ENNReal.inv_mul_cancel hC20 ENNReal.ofReal_ne_top, one_mul]
      _ = _ := congrArg (fun X => ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) *
            ((ENNReal.ofReal C2)⁻¹ * X)) (lintegral_heatKernel_mul_gauss (mul_pos hq0 hα) ht hs x y)
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * f z)
      ≤ ENNReal.ofReal C1' * ∫⁻ r in Ioi (1 : ℝ),
          (wp r ^ (1 / p) * A r) * (wq r ^ (1 / q) * B r) :=
        hstepA.trans (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi hstepB))
    _ ≤ ENNReal.ofReal C1' * (greenTailLpNorm (ENNReal.ofReal p) (β - α) (Real.sqrt s) y g *
          (ENNReal.ofReal (M * t ^ (-(q - 1) * d / 2)) * ((ENNReal.ofReal C2)⁻¹ *
            ENNReal.ofReal ((t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(q * α * euclideanSq (y - x)) / (4 * (t + s)))))) ^ (1 / q)) :=
        mul_le_mul' le_rfl (hstepC.trans (mul_le_mul' hstepD
          (ENNReal.rpow_le_rpow hstepE (by positivity))))
    _ = _ := by
        rw [← ENNReal.ofReal_inv_of_pos hC2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          mul_comm (greenTailLpNorm _ _ _ _ _), ← mul_assoc, ← ENNReal.ofReal_mul hC1'.le, hinvq]
        congr 2
        have hE1 : -(q - 1) * (d : ℝ) / 2 * ((p - 1) / p) = -((d : ℝ) / (2 * p)) := by
          rw [show -(q - 1) * (d : ℝ) / 2 * ((p - 1) / p) = -((q - 1) * (p - 1)) * d / (2 * p) by
            ring, show (q - 1) * (p - 1) = 1 by linear_combination hqp]
          ring
        have hE2 : -(d : ℝ) / 2 * ((p - 1) / p) = -(d : ℝ) / 2 + d / (2 * p) := by
          rw [show -(d : ℝ) / 2 * ((p - 1) / p) = -(d : ℝ) / 2 * (p / p) + d / (2 * p) by ring,
            div_self hp0.ne', mul_one]
        have hE3 : -(q * α * euclideanSq (y - x)) / (4 * (t + s)) * ((p - 1) / p) =
            -(α * euclideanSq (x - y)) / (4 * (t + s)) := by
          rw [← hinvq, show -(q * α * euclideanSq (y - x)) / (4 * (t + s)) * (1 / q) =
            -(α * euclideanSq (y - x)) / (4 * (t + s)) * (q * (1 / q)) by ring,
            mul_one_div_cancel hq0.ne', mul_one, euclideanSq_sub_comm y x]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
          ← Real.rpow_mul hts.le, ← Real.exp_mul, hE1, hE2, hE3, Real.rpow_add hts,
          Real.div_rpow hts.le ht.le, Real.rpow_neg ht.le]
        ring

/-- **The `B_{r√s}(y)` branch of Lemma 8.19, (8.60)** (AKM.txt 20458-20537), for `p ∈ [2, ∞)`:
for `t > 0`, `s ≥ X(y)²` and measurable `g`,
`(Φ(s/β, ·) ∗ (|g| (|P(t, x, ·)| + t^{1/2} |∇_y P(t, x, ·)|)))(y)
  ≤ C ((t+s)/t)^{d/(2p)} (t + s)^{-d/2} exp(-α|x - y|²/(4(t + s))) T`
with `T = greenTailLpNorm p (β - α) √s y g`, the first term of `Γ_p[g]` without its prefactor.
Both terms as printed: `t^{1/2} ∇_y P` by (8.64)-(8.65) (`lemma819_eq865_green` and
`lintegral_heatKernel_mul_le_of_average_bound`); `P` by "directly the Nash–Aronson bound", which
gives the same form of (8.65) pointwise:
`|P(t, x, z)|^q ≤ K^q t^{-(q-1)d/2} t^{-d/2} exp(-qα|z - x|²/(4t))`. -/
theorem lemma819_near_of_grad (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K)
    (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * ((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal)) *
            ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))) *
          greenTailLpNorm p (β - α) (Real.sqrt s) y g := by
  have hαα₁ : α < α₁ := hαβ.trans hβα₁
  have hd0 : 0 < d := by omega
  obtain ⟨pr, hpr0, rfl⟩ : ∃ pr : ℝ, 0 ≤ pr ∧ ENNReal.ofReal pr = p :=
    ⟨p.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hpt⟩
  have hp2 : 2 ≤ pr := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    rwa [ENNReal.toReal_ofReal hpr0, ENNReal.toReal_ofNat] at this
  rw [ENNReal.toReal_ofReal hpr0]
  have hp0 : 0 < pr := by linarith
  set q : ℝ := pr / (pr - 1) with hqdef
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  have hq2 : q ≤ 2 := by rw [hqdef, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨C65, hC65, h65⟩ := lemma819_eq865_green_of_grad d Λ α α₁ K CL hd hΛ hα hαα₁ hK hCL
  obtain ⟨Cb, hCb, hbr⟩ :=
    lintegral_heatKernel_mul_le_of_average_bound (d := d) (by omega) hα hαβ hp2
  refine ⟨Cb * (K ^ q) ^ ((pr - 1) / pr) + Cb * C65 ^ ((pr - 1) / pr), by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y] : (0 : ℝ) < X y ^ 2) hs
  have hPm : AEMeasurable (fun z => P t x z) volume := by
    have h := ((hDy t x ht) ⟨0, hd0⟩).1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.aemeasurable
  have hnorm : Continuous fun v : Vec d => euclideanNorm v := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  set fP : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal |P t x z| with hfP
  set fD : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.sqrt t * euclideanNorm (DyP t x z))
    with hfD
  have hfPm : AEMeasurable fP volume :=
    (continuous_abs.measurable.comp_aemeasurable hPm).ennreal_ofReal
  have hfDm : AEMeasurable fD volume :=
    ((continuous_const.mul hnorm).measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)).ennreal_ofReal
  -- the `P` term: the form of (8.65) from the Nash–Aronson bound
  have hPq : ∀ z, fP z ^ q ≤ ENNReal.ofReal (K ^ q * t ^ (-(q - 1) * d / 2)) *
      ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
        Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t))) := by
    intro z
    simp only [hfP]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(α₁ * euclideanSq (z - x)) / (4 * t) * q) ≤
        Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)) := by
      refine Real.exp_le_exp.2 ?_
      have he := euclideanSq_nonneg (z - x)
      have h1 : q * α * euclideanSq (z - x) ≤ q * α₁ * euclideanSq (z - x) := by gcongr
      rw [show -(α₁ * euclideanSq (z - x)) / (4 * t) * q = -(q * α₁ * euclideanSq (z - x)) / (4 * t)
        by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc |P t x z| ^ q ≤ (K * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α₁ * euclideanSq (x - z)) / (4 * t))) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (hNA t x z ht) hq0.le
      _ = K ^ q * (t ^ (-(q - 1) * d / 2) * t ^ (-(d : ℝ) / 2)) *
          Real.exp (-(α₁ * euclideanSq (z - x)) / (4 * t) * q) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK.le (by positivity),
            ← Real.rpow_mul ht.le, ← Real.exp_mul,
            show -(d : ℝ) / 2 * q = -(q - 1) * d / 2 + -(d : ℝ) / 2 by ring, Real.rpow_add ht,
            euclideanSq_sub_comm x z]
      _ ≤ K ^ q * (t ^ (-(q - 1) * d / 2) * t ^ (-(d : ℝ) / 2)) *
          Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hboundP : ∀ R : ℝ, Real.sqrt s ≤ R →
      (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fP w ^ q ≤
        ENNReal.ofReal (K ^ q * t ^ (-(q - 1) * d / 2)) *
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)))) := by
    intro R _
    calc (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fP w ^ q
        ≤ (volume (ball y R))⁻¹ * ∫⁻ z in ball y R,
            ENNReal.ofReal (K ^ q * t ^ (-(q - 1) * d / 2)) *
              ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
                Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t))) :=
          mul_le_mul' le_rfl (lintegral_mono hPq)
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
  -- the gradient term: (8.65)
  have hboundD : ∀ R : ℝ, Real.sqrt s ≤ R →
      (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fD w ^ q ≤
        ENNReal.ofReal (C65 * t ^ (-(q - 1) * d / 2)) *
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)))) := by
    intro R hR'
    have h1 := h65 a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s R q ht hq0 hq2 hs hR'
    have e : (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fD w ^ q =
        ENNReal.ofReal (t ^ (q / 2)) * normalizedLqNorm (ball y R) q
          (fun w => ENNReal.ofReal (euclideanNorm (DyP t x w))) ^ q := by
      rw [normalizedLqNorm_rpow_self _ hq0, mul_left_comm,
        ← lintegral_const_mul' (ENNReal.ofReal (t ^ (q / 2))) _ ENNReal.ofReal_ne_top]
      congr 1
      refine lintegral_congr fun w => ?_
      simp only [hfD]
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq0.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht.le, one_div_mul_eq_div]
    rw [e]
    calc ENNReal.ofReal (t ^ (q / 2)) * normalizedLqNorm (ball y R) q
          (fun w => ENNReal.ofReal (euclideanNorm (DyP t x w))) ^ q
        ≤ ENNReal.ofReal (t ^ (q / 2)) *
            (ENNReal.ofReal (C65 * t ^ (-q / 2) * t ^ (-(q - 1) * d / 2)) *
              ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
                Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t))))) :=
          mul_le_mul' le_rfl h1
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show t ^ (q / 2) * (C65 * t ^ (-q / 2) * t ^ (-(q - 1) * d / 2)) =
              C65 * (t ^ (q / 2) * t ^ (-q / 2)) * t ^ (-(q - 1) * d / 2) by ring,
            ← Real.rpow_add ht, show q / 2 + -q / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have hΦP := hbr t s (K ^ q) x y g fP ht hs0 (by positivity) hg hfPm hboundP
  have hΦD := hbr t s C65 x y g fD ht hs0 hC65.le hg hfDm hboundD
  have hsplit : ∀ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) =
      ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * fP z) +
        ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * fD z) := by
    intro z
    have hΦ := euclideanHeatKernel_nonneg (div_pos hs0 (hα.trans hαβ)).le (y - z)
    have e1 : ‖g z‖ₑ * fP z = ENNReal.ofReal (|g z| * |P t x z|) := by
      simp only [hfP]
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    have e2 : ‖g z‖ₑ * fD z =
        ENNReal.ofReal (|g z| * (Real.sqrt t * euclideanNorm (DyP t x z))) := by
      simp only [hfD]
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    have h1 : 0 ≤ euclideanHeatKernel (s / β) (y - z) * (|g z| * |P t x z|) :=
      mul_nonneg hΦ (by positivity)
    have h2 : 0 ≤ euclideanHeatKernel (s / β) (y - z) *
        (|g z| * (Real.sqrt t * euclideanNorm (DyP t x z))) :=
      mul_nonneg hΦ (mul_nonneg (abs_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    rw [e1, e2, ← ENNReal.ofReal_mul hΦ, ← ENNReal.ofReal_mul hΦ, ← ENNReal.ofReal_add h1 h2]
    congr 1
    ring
  have hΦm : AEMeasurable (fun z => ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) *
      (‖g z‖ₑ * fP z)) volume :=
    ((continuous_euclideanHeatKernel (s / β)).comp
      (continuous_const.sub continuous_id :
        Continuous fun w : Vec d => y - w)).measurable.ennreal_ofReal.aemeasurable.mul
      (hg.enorm.aemeasurable.mul hfPm)
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z)))
      = ∫⁻ z, (ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * fP z) +
          ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * fD z)) :=
        lintegral_congr hsplit
    _ = (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * fP z)) +
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * fD z) :=
        lintegral_add_left' hΦm _
    _ ≤ ENNReal.ofReal (Cb * (K ^ q) ^ ((pr - 1) / pr) * ((t + s) / t) ^ ((d : ℝ) / (2 * pr)) *
            ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))) *
          greenTailLpNorm (ENNReal.ofReal pr) (β - α) (Real.sqrt s) y g +
        ENNReal.ofReal (Cb * C65 ^ ((pr - 1) / pr) * ((t + s) / t) ^ ((d : ℝ) / (2 * pr)) *
            ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))) *
          greenTailLpNorm (ENNReal.ofReal pr) (β - α) (Real.sqrt s) y g := add_le_add hΦP hΦD
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- `lemma819_near_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem lemma819_near (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K)
    (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * ((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal)) *
            ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))) *
          greenTailLpNorm p (β - α) (Real.sqrt s) y g := by
  obtain ⟨C, hC, h⟩ := lemma819_near_of_grad d Λ α β α₁ K CL p hd hΛ hp hpt hα hαβ hβα₁ hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

end QSH
