import QuantitativeStochasticHomogenization.AppE.LemmaE8Far
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius

/-!
# Appendix E: Lemma E.8, Step 3 — the gradient bound (E.31) for almost every time near `t`

Armstrong–Kuusi–Mourrat, Lemma E.8 (AKM.txt 30603-30660), Step 3 of the proof
(AKM.txt 30691-30715):

"By the Caccioppoli estimate and Lemma 8.2 we have, for every t > 0 and r ∈ (0, ⅛(Λ⁻¹ − α)√t),
that r²‖∇u(t, ·)‖²_{L̲²(B_r(z))} ⩽ C ⨍_{t−(2r)²}^t ⨍_{B_{3r}(z)} |u(s, z')|² dz' ds ⩽ ...
On the other hand, for z ∈ B_{√t}(x), we have by the triangle inequality and convexity ...
A covering argument then shows the gradient estimate (E.31)."

The same steps for the limit `u` at the pole `0`, in the form already used for (8.51) in
Section 8.5 (`green_ball_ae_large`, `green_slice_large_of_grad`):
* `cyl_of_halfSpaceSol`: `u` restricted to a cylinder `B_ρ(x₀) × J`, `J ⊆ [T₀, T₁]`, `T₀ > 0`, is an
  `H¹_par` solution with gradient `Du` (the witnesses of `IsHalfSpaceParabolicSolution`);
* `abs_le_envelope`: (E.30) at an exponent `α₁ > α` bounds `u` near `(t, x)` by the Gaussian of
  `(t, x)` at the exponent `α` (the convexity step, `gaussian_shift_le`);
* `ball_ae_E31`: on one ball `B_ρ(x₀)`, `ρ ⩽ √t/8`, `|x₀ − x| ⩽ d√t`, for almost every time of
  `(t, t + δ)`: Lemma 8.2 at the centre `(t + δ, x₀)`, the Caccioppoli inequality (8.8) of Lemma 8.1
  at radius `2ρ`, and `abs_le_envelope` on `Q_{4ρ}(t + δ, x₀)`;
* `cover_ae_E31`: the covering of `B_r(x)`, `√t/8 ⩽ r ⩽ √t`, by the `(16d + 1)^d` balls
  `B_{√t/8}(x_i)`.

Lemma 8.2 bounds the slices for almost every time only; the bound at the exact time `t` is the
lower semicontinuity step of Section 8.5 (`slice_vectorRms_le_of_ae`, the fill of erratum
8.5-c (i)), applied in the next file once the slice gradient exists at every `t > 0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- **`u` on a cylinder above time `0`**: on `B_ρ(x₀) × J` with `J ⊆ [T₀, T₁]`, `T₀ > 0`, the
limit is an `H¹_par` solution with gradient `Du` (as `exists_green_cylinder`). -/
theorem cyl_of_halfSpaceSol {Λ : ℝ} {a : CoefficientField d Λ} {u : Vec d × ℝ → ℝ}
    {Du : Vec d × ℝ → Vec d} (hsol : IsHalfSpaceParabolicSolution a u Du) (x₀ : Vec d)
    (ρ : ℝ) {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (hT : T₀ < T₁) {J : Set ℝ} (hJ : J ⊆ Icc T₀ T₁) :
    ∃ v : PDE.ParH1Function (ball x₀ ρ) J,
      (∀ z ∈ ball x₀ ρ ×ˢ J, v.toFun z = u z ∧ v.grad z = Du z) ∧
      IsParabolicSolution a (ball x₀ ρ) J v (fun _ => 0) := by
  have hR : 0 < euclideanNorm x₀ + |ρ| + 1 := by
    have := euclideanNorm_nonneg x₀
    positivity
  obtain ⟨v, hv1, hv2⟩ := hsol _ hR T₀ T₁ hT₀ hT
  have hsub : ball x₀ ρ ⊆ ball (0 : Vec d) (euclideanNorm x₀ + |ρ| + 1) :=
    ball_subset_ball_of_add_le (by rw [sub_zero]; linarith [le_abs_self ρ])
  exact ⟨PDE.Parabolic.NashLower.restrictParH1 hsub hJ v,
    fun z hz => hv1 z ⟨hsub hz.1, hJ hz.2⟩, E7.isParabolicSolution_restrict hsub hJ hv2⟩

/-- **(E.30) near `(t, x)`** (the convexity step of Step 3): for `τ ∈ [t/2, (1 + ε)t]` and
`|x' − x| ⩽ (d + 1)√t`, `|u(x', τ)| ⩽ K c(d, α, ε) t^{-d/2} exp(−α|x|²/(4t))` when
`α(1 + ε)² ⩽ α₁` and (E.30) holds at the exponent `α₁` with constant `K`. -/
theorem abs_le_envelope {α α₁ ε K : ℝ} {u : Vec d × ℝ → ℝ}
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * t)))
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) {t τ : ℝ} (ht : 0 < t)
    (hτ1 : t / 2 ≤ τ) (hτ2 : τ ≤ (1 + ε) * t) {x x' : Vec d}
    (hx : euclideanNorm (x' - x) ≤ ((d : ℝ) + 1) * Real.sqrt t) :
    |u (x', τ)| ≤ K * envelopeConst d α ε *
      (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t))) := by
  have hτ : 0 < τ := by linarith
  have h := hbd τ hτ x'
  have hs := gaussian_shift_le (y := 0) hα hε hεα ht hτ1 hτ2 hx
  rw [neg_mul] at h
  calc |u (x', τ)| ≤ K * (τ ^ (-(d : ℝ) / 2) *
        Real.exp (-(α₁ * euclideanSq (x' - 0)) / (4 * τ))) := by rw [← mul_assoc]; exact h
    _ ≤ K * (envelopeConst d α ε *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t)))) :=
        mul_le_mul_of_nonneg_left hs hK
    _ = _ := by ring

/-- **(E.31) on one ball, for almost every time of `(t, t + δ)`** (Step 3, AKM.txt 30691-30697):
Lemma 8.2 at the centre `(t + δ, x₀)` with radius `ρ ⩽ √t/8`, the Caccioppoli inequality (8.8) at
radius `2ρ`, and (E.30) on `Q_{4ρ}(t + δ, x₀) ⊆ (3t/4, t + δ) × B_{(d+1)√t}(x)`. -/
theorem ball_ae_E31 {Λ C₁ C₂ K α α₁ ε : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) {a : CoefficientField d Λ}
    {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d} (hsol : IsHalfSpaceParabolicSolution a u Du)
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * t)))
    {x x₀ : Vec d} {t δ ρ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hρt : ρ ≤ Real.sqrt t / 8) (hδt : δ ≤ ε * t) (hδρ : δ ≤ ρ ^ 2)
    (hx₀ : euclideanNorm (x₀ - x) ≤ d * Real.sqrt t) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ ρ) (fun x' => Du (x', τ)) ≤
        C₂ * (C₁ * (2 * ρ)⁻¹ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t))))) := by
  set M := K * envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hρ2 : ρ ^ 2 ≤ t / 64 := by
    have := pow_le_pow_left₀ hρ.le hρt 2
    rw [div_pow, hsq] at this
    linarith
  set t₀ := t + δ with ht₀
  have h16 : (2 * (2 * ρ)) ^ 2 = 16 * ρ ^ 2 := by ring
  have h4 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
  have hρ2p : 0 < ρ ^ 2 := pow_pos hρ 2
  -- Lemma 8.1 at radius `2ρ`
  obtain ⟨u₁, hu₁1, hu₁2⟩ := cyl_of_halfSpaceSol hsol x₀ (2 * (2 * ρ))
    (T₀ := t₀ - (2 * (2 * ρ)) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC₁ a x₀ t₀ (2 * ρ) (by positivity) u₁ hu₁2
  have hsup : scalarRms volume (backwardCylinder x₀ t₀ (2 * (2 * ρ))) u₁.toFun ≤ M := by
    refine scalarRms_le_of_abs_le hM fun z hz => ?_
    rw [(hu₁1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).1]
    have hz1 : euclideanNorm (z.1 - x₀) < 2 * (2 * ρ) := hz.1
    have hz2 := hz.2
    refine abs_le_envelope hbd hK hα hε hεα ht ?_ ?_ ?_
    · linarith [hz2.1]
    · linarith [hz2.2]
    · have htri := euclideanNorm_add_le (z.1 - x₀) (x₀ - x)
      rw [show z.1 - x₀ + (x₀ - x) = z.1 - x by abel] at htri
      have e : ((d : ℝ) + 1) * Real.sqrt t = d * Real.sqrt t + Real.sqrt t := by ring
      linarith
  -- Lemma 8.2 at radius `ρ`
  obtain ⟨u₂, hu₂1, hu₂2⟩ := cyl_of_halfSpaceSol hsol x₀ (2 * ρ)
    (T₀ := t₀ - (2 * ρ) ^ 2) (T₁ := t₀) (by linarith) (by linarith) Ioc_subset_Icc_self
  have h2 := h82 a x₀ t₀ ρ hρ u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₂.grad =
      vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₁.grad := by
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    have hz1 : z.1 ∈ ball x₀ (2 * (2 * ρ)) := ball_subset_ball_t815 (by linarith) hz.1
    have hz2 : z.2 ∈ Ioc (t₀ - (2 * (2 * ρ)) ^ 2) t₀ := ⟨by linarith [hz.2.1], hz.2.2.le⟩
    rw [(hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2, (hu₁1 z ⟨hz1, hz2⟩).2]
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - ρ ^ 2) t₀ := fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
    ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
  have hball : ∀ x' ∈ ball x₀ ρ, Du (x', τ) = u₂.grad (x', τ) := fun x' hx' =>
    ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
      ⟨by linarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
  rw [vectorRms_congr_on (measurableSet_ball' x₀ ρ) hball]
  refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  rw [hgrad]
  refine h1.trans (mul_le_mul_of_nonneg_left hsup ?_)
  have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
  positivity

/-- Almost every slice of `Du` in `(t, t + δ)` is in `L²(B_ρ(x₀))`. -/
theorem slice_memLp_ae {Λ : ℝ} {a : CoefficientField d Λ} {u : Vec d × ℝ → ℝ}
    {Du : Vec d × ℝ → Vec d} (hsol : IsHalfSpaceParabolicSolution a u Du) (x₀ : Vec d)
    (ρ : ℝ) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      ∀ j, MemLp (fun x => Du (x, τ) j) 2 (volume.restrict (ball x₀ ρ)) := by
  obtain ⟨v, hv1, -⟩ := cyl_of_halfSpaceSol hsol x₀ ρ ht (by linarith : t < t + δ)
    (subset_refl (Icc t (t + δ)))
  have hsl := ae_all_iff.2 fun i =>
    ae_slice_memLp_restrict (measurableSet_ball' x₀ ρ) (v.gradMemL2 i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hsl,
    ae_restrict_mem measurableSet_Ioo] with τ h2 h3 j
  refine (h2 j).ae_eq ((ae_restrict_iff' (measurableSet_ball' x₀ ρ)).2
    (ae_of_all _ fun x hx => ?_))
  simp only
  rw [(hv1 (x, τ) ⟨hx, Ioo_subset_Icc_self h3⟩).2]

/-- **The covering argument of Step 3**: for `√t/8 ⩽ r ⩽ √t` and almost every time of
`(t, t + δ)`, `δ = min(εt, t/64)`, the bound on `B_r(x)` from `ball_ae_E31` on the `(16d + 1)^d`
balls `B_{√t/8}(x_i)`, together with `Du(·, τ) ∈ L²(B_r(x))`. -/
theorem cover_ae_E31 {Λ C₁ C₂ K α α₁ ε : ℝ} (hd : 0 < d) (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) {a : CoefficientField d Λ}
    {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d} (hsol : IsHalfSpaceParabolicSolution a u Du)
    (hbd : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * t)))
    {x : Vec d} {t r : ℝ} (ht : 0 < t) (hr1 : Real.sqrt t / 8 ≤ r) (hr2 : r ≤ Real.sqrt t) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + min (ε * t) ((Real.sqrt t / 8) ^ 2)))),
      (∀ j, MemLp (fun x' => Du (x', τ) j) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => Du (x', τ)) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t)))) /
          Real.sqrt t) := by
  set M := K * envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hr : 0 < r := hρ.trans_le hr1
  set δ := min (ε * t) (ρ ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hρ 2)
  set m₁ := C₂ * (C₁ * (2 * ρ)⁻¹ * M) with hm₁
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
    positivity
  have hb : ∀ i : Fin d → Fin (16 * d + 1), ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball (latticeCentre x ρ i) ρ) (fun x' => Du (x', τ)) ≤ m₁ := by
    intro i
    refine ball_ae_E31 h81 h82 hC₁ hC₂ hK hα hε hεα hsol hbd ht hδ hρ le_rfl (min_le_left _ _)
      (min_le_right _ _) ?_
    have := euclideanNorm_latticeCentre_sub_le hd x hρ i
    rw [hρdef] at this
    linarith
  have hsubB : ∀ i : Fin d → Fin (16 * d + 1),
      ball (latticeCentre x ρ i) ρ ⊆ ball x (8 * d * ρ + ρ) := fun i =>
    ball_subset_ball_of_add_le (by linarith [euclideanNorm_latticeCentre_sub_le hd x hρ i])
  have hrB : ball x r ⊆ ball x (8 * d * ρ + ρ) := ball_subset_ball_t815 (by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    rw [hρdef]
    have e : 8 * (d : ℝ) * (Real.sqrt t / 8) + Real.sqrt t / 8 = d * Real.sqrt t + Real.sqrt t / 8 := by
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hd1 hst.le])
  have hmem := slice_memLp_ae hsol x (8 * d * ρ + ρ) ht hδ
  filter_upwards [ae_all_iff.2 hb, hmem] with τ hτb hτm
  refine ⟨fun j => (hτm j).mono_measure (Measure.restrict_mono hrB le_rfl), ?_⟩
  refine (vectorRms_le_of_cover (volBallPos_t815 x hr)
    ((ball_subset_ball_t815 (by rw [hρdef]; linarith)).trans
      (ball_subset_iUnion_latticeCentre hd x hρ))
    (fun i => volBallLe_t815 _ _ hρ hr1) (fun i => volBallPos_t815 _ hρ)
    (fun i j => (hτm j).mono_measure (Measure.restrict_mono (hsubB i) le_rfl)) hm₁0 hτb).trans
    (le_of_eq ?_)
  rw [hm₁, hρdef, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring

end E8

end QSH
