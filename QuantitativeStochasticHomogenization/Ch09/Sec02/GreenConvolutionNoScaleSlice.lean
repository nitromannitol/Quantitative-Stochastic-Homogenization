import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Near

/-!
# (8.60) without the scale, the slice bound below `√t` (FILL c95f; batch b26)

Armstrong–Kuusi–Mourrat, proof of Lemma 8.19, Step 3, the third inequality of (8.65) (AKM.txt
20511-20520), and Step 4, (8.67) (AKM.txt 20584-20602). Filled gap (c95f, checked by lc-chk2 in
coord-check-c95f §1): below `√t` the print uses (8.52), which needs the scale; in its place, as in
(8.67), Remark 8.18 and (9.9), Lemma 8.2 (time slices) and (E.8) on balls of radius `ρ ≤ √t`:

`‖∇_y P(t, x, ·)‖_{L̲²(B_ρ(z))} ≤ C ρ⁻¹ t^{-d/2} exp(-α|x - z|²/(4t))`, `0 < ρ ≤ √t`, `α < α₁`.

This is `green_slice_dy_sqrt` (`Ch08/Sec05/Lemma819Near.lean`, the case `ρ = √t`) at any radius
`ρ ≤ √t`, by the same argument: `C(d)` balls of radius `ρ/8` cover `B_ρ(z)`; on each, Lemma 8.2 at
the centre `(t + δ, x₀)` and (E.8) on `Q_{ρ/4}(t + δ, x₀)` (`ρ/4 ≤ √(t + δ)/2`); `α < α₁` compares
the Gaussian factors at the centres (`|x₀ - z| ≤ dρ ≤ d√t`); the exact time `t` by
`green_slice_le_of_ae_of_grad` (erratum 8.5-c (i)); the symmetry (E.3) for `∇_y`. Only the weak
gradients of the time slices are used (the first two clauses of `IsParabolicGreenRegular`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- On one ball `B_{ρ/8}(x₀)`, `0 < ρ ≤ √t`, `|x₀ - x| ≤ d√t`, for almost every time of
`(t, t + δ)`: Lemma 8.2 at the centre `(t + δ, x₀)` with radius `ρ/8`, then (E.8) on
`Q_{ρ/4}(t + δ, x₀)` (`ρ/4 ≤ √(t + δ)/2`), and the comparison of the Gaussian factors by
`α < α₁` (`green_ball_ae_energy` with `√t` replaced by `ρ`). -/
theorem green_ball_ae_energy_radius {C₂ K α α₁ ε : ℝ} (h82 : CentredLemma82 d Λ C₂)
    (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hE8 : GreenGradientEnergyBound DxP DyP α₁ K)
    {x y x₀ : Vec d} {t δ r : ℝ} (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ Real.sqrt t) (hδ : 0 < δ)
    (hδt : δ ≤ ε * t) (hδρ : δ ≤ (r / 8) ^ 2) (hx₀ : euclideanNorm (x₀ - x) ≤ d * Real.sqrt t) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ (r / 8)) (fun x' => DxP τ x' y) ≤
        C₂ * ((2 * (r / 8))⁻¹ * (K * (envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))))) := by
  set E := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) with hE
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set ρ := r / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 ≤ t / 64 := by
    rw [hρdef, div_pow, ← hsq]
    have := pow_le_pow_left₀ hr.le hrt 2
    linarith
  set t₀ := t + δ with ht₀
  -- (E.8) at the centre `(t₀, x₀)` and radius `2ρ`
  have hr2 : 2 * ρ ≤ Real.sqrt t₀ / 2 := by
    have : Real.sqrt t ≤ Real.sqrt t₀ := Real.sqrt_le_sqrt (by linarith)
    rw [hρdef]
    linarith
  have hE8' := hE8 t₀ x₀ y (by linarith) (2 * ρ) (by positivity) hr2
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
    (T₀ := t₀ - (2 * ρ) ^ 2) (T₁ := t₀) (by nlinarith) (by nlinarith) Ioc_subset_Icc_self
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
      ⟨by nlinarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
  rw [vectorRms_congr_on (measurableSet_ball' x₀ ρ) hball]
  refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  rw [hgrad]
  exact hA

/-- The bound on `B_r(x)`, `0 < r ≤ √t`, at time `t` from (E.8): cover `B_r(x)` by the
`(16d + 1)^d` balls `B_{r/8}(x_i)`, use `green_ball_ae_energy_radius` on each, and pass to the
exact time `t` by `green_slice_le_of_ae_of_grad` (erratum 8.5-c (i)). No scale enters
(`green_slice_sqrt_energy_of_weakGradient` with `√t` replaced by `r`). -/
theorem green_slice_radius_energy {C₂ K α α₁ ε : ℝ} (hd : 0 < d) (h82 : CentredLemma82 d Λ C₂)
    (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) {x y : Vec d} {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hrt : r ≤ Real.sqrt t) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) / r) := by
  set M := K * (envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  set ρ := r / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  set δ := min (ε * t) (ρ ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hρ 2)
  set m₁ := C₂ * ((2 * ρ)⁻¹ * M) with hm₁
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
    positivity
  have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb : ∀ i : Fin d → Fin (16 * d + 1), ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball (latticeCentre x ρ i) ρ) (fun x' => DxP τ x' y) ≤ m₁ := by
    intro i
    refine green_ball_ae_energy_radius h82 hC₂ hK hα hε hεα hP hE8 ht hr hrt hδ
      (min_le_left _ _) (min_le_right _ _) ?_
    have := euclideanNorm_latticeCentre_sub_le hd x hρ i
    rw [hρdef] at this
    nlinarith
  have hsubB : ∀ i : Fin d → Fin (16 * d + 1),
      ball (latticeCentre x ρ i) ρ ⊆ ball x (8 * d * ρ + ρ) := fun i =>
    ball_subset_ball_of_add_le (by linarith [euclideanNorm_latticeCentre_sub_le hd x hρ i])
  have hmem := green_slice_memLp_ae hP y x (8 * d * ρ + ρ) ht hδ
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x r) (fun x' => DxP τ x' y) ≤
        Real.sqrt (Fintype.card (Fin d → Fin (16 * d + 1))) * m₁ := by
    filter_upwards [ae_all_iff.2 hb, hmem] with τ hτb hτm
    refine vectorRms_le_of_cover (volBallPos_t815 x hr)
      ((ball_subset_ball_t815 (by rw [hρdef]; linarith)).trans
        (ball_subset_iUnion_latticeCentre hd x hρ))
      (fun i => volBallLe_t815 _ _ hρ (by rw [hρdef]; linarith)) (fun i => volBallPos_t815 _ hρ)
      (fun i j => (hτm j).mono_measure (Measure.restrict_mono (hsubB i) le_rfl)) hm₁0 hτb
  have key := green_slice_le_of_ae_of_grad hP hRx y x (isOpen_ball x r) subset_rfl
    (volume_ball_pos x hr).ne' ht hδ (by positivity) hae
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [hm₁, hMdef, hρdef, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring

end Green

/-- **The slice bound below `√t`** (Filled gap (c95f); Lemma 8.2 and (E.8) in place of (8.52), as in
(8.67), Remark 8.18, (9.9)): for `α < α₁` there is `C` such that for every Green function with the
weak gradients of its time slices and (E.8), every `x, z`, `t > 0` and `0 < ρ ≤ √t`,
`‖∇_y P(t, x, ·)‖_{L̲²(B_ρ(z))} ≤ C ρ⁻¹ t^{-d/2} exp(-α|x - z|²/(4t))`, with `∇_y P(t, x, ·)` in
`L²(B_ρ(z))`. `green_slice_dy_sqrt` is the case `ρ = √t`; the proof is the same. The covering of `B_ρ(z)` by
`ρ/8`-balls with Lemma 8.2 is the form F1 (DEVIATIONS) of `green_slice_dy_sqrt`. -/
theorem green_slice_dy_radius {Λ α α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hαα : α < α₁)
    (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x z : Vec d) (t ρ : ℝ), 0 < t → 0 < ρ → ρ ≤ Real.sqrt t →
        setMeanLpNorm volume (ball z ρ) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C * ρ⁻¹ * (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - z)) / (4 * t)))) := by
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
  refine ⟨C, hC, fun a P DxP DyP hP hRx hRy hE8 x z t ρ ht hρ hρt => ?_⟩
  obtain ⟨h1, h2⟩ := green_slice_radius_energy (x := z) (y := x) hd0 h82 hC₂.le hK.le hα.le
    hε hεα hP hRx hE8 ht hρ hρt
  have hw : HasWeakGradient univ (fun y' => P t x y') (fun y' => DxP t y' x) := by
    have h := hRx t x ht
    have e : (fun y' => P t y' x) = fun y' => P t x y' := funext fun y' => hP.symm t ht y' x
    rwa [e] at h
  have heq : ∀ᵐ y', DxP t y' x = DyP t x y' := by
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ hw (hRy t x ht)] with y' hy'
    exact hy' (mem_univ _)
  have hn : (fun y' => euclideanNorm (DxP t y' x)) =ᵐ[((volume (ball z ρ))⁻¹ •
      volume.restrict (ball z ρ))] fun y' => euclideanNorm (DyP t x y') :=
    Measure.ae_smul_measure ((ae_restrict_of_ae heq).mono fun y' hy' => by simp only [hy']) _
  have hset := setMeanLpNorm_eq_ofReal_vectorRms (volume_ball_pos z hρ).ne' h1
  unfold setMeanLpNorm at hset ⊢
  rw [← eLpNorm_congr_ae hn, hset]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  set E := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - z)) / (4 * t)) with hE
  have hE0 : 0 ≤ E := by positivity
  rw [euclideanSq_sub_comm z x, ← hE]
  have e : N * (4 * C₂ * (K * envelopeConst d α ε * E) / ρ) =
      (N * (4 * C₂) * (K * envelopeConst d α ε)) * (ρ⁻¹ * E) := by
    field_simp
  rw [e, hCdef, mul_assoc _ ρ⁻¹, add_mul, one_mul]
  have : 0 ≤ ρ⁻¹ * E := by positivity
  linarith

end QSH
