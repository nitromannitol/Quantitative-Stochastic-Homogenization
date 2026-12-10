import QuantitativeStochasticHomogenization.AppE.LemmaE8Every

/-!
# Appendix E: Lemma E.8, Step 3 — (E.31) at every time

Armstrong–Kuusi–Mourrat, Lemma E.8 (AKM.txt 30603-30660), Step 3 (AKM.txt 30691-30715).

* `exists_regrad` (filled gap): the gradient `Du` of the limit, a weak gradient of `u(t, ·)` for
  almost every `t`, is changed on the null set of the other times to a weak gradient of `u(t, ·)`
  (`exists_slice_grad`); `u` still solves the equation with the new gradient (the witnesses of
  `IsHalfSpaceParabolicSolution` change only on whole time slices of measure zero).
* `E31_every`: (E.31) at every `t > 0`, for every `x` and `r ∈ (0, √t/2]`: for `r < √t/8` one ball
  (`ball_ae_E31` at `x₀ = x`, `ρ = r`), for `r ⩾ √t/8` the covering (`cover_ae_E31`), then the bound
  at the exact time `t` by the lower semicontinuity step `slice_vectorRms_le_of_ae` (the fill of
  erratum 8.5-c (i) in Section 8.5).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- A property of the times holding for almost every `t > 0` holds for almost every `(x, t)` with
`t > 0`. -/
theorem ae_prod_of_ae_Ioi {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), P t) :
    ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)), 0 < z.2 → P z.2 := by
  have h' := (ae_restrict_iff' measurableSet_Ioi).1 h
  rw [ae_iff] at h' ⊢
  have hsub : {z : Vec d × ℝ | ¬(0 < z.2 → P z.2)} ⊆
      (univ : Set (Vec d)) ×ˢ {t : ℝ | ¬(t ∈ Ioi 0 → P t)} := fun z hz => ⟨mem_univ _, hz⟩
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, h', mul_zero]

/-- **The gradient at every time** (filled gap): `Du` changed on the null set of times where it
is not a weak gradient of `u(t, ·)`. -/
theorem exists_regrad {Λ : ℝ} {a : CoefficientField d Λ} {u : Vec d × ℝ → ℝ}
    {Du : Vec d × ℝ → Vec d} (hsol : IsHalfSpaceParabolicSolution a u Du)
    (hgr : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t))
    (hex : ∀ t : ℝ, 0 < t → ∃ G : Vec d → Vec d, HasWeakGradient univ (PDE.parSlice u t) G) :
    ∃ Du' : Vec d × ℝ → Vec d, IsHalfSpaceParabolicSolution a u Du' ∧
      (∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du' t)) ∧
      ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)), 0 < z.2 → Du' z = Du z := by
  classical
  choose! G hG using hex
  set good : ℝ → Prop := fun s => HasWeakGradient univ (PDE.parSlice u s) (PDE.parSlice Du s)
    with hgooddef
  set Du' : Vec d × ℝ → Vec d := fun z => if good z.2 then Du z else G z.2 z.1 with hDu'
  have hgood_ae : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)), 0 < z.2 → good z.2 :=
    ae_prod_of_ae_Ioi hgr
  refine ⟨Du', ?_, ?_, hgood_ae.mono fun z h hz => by simp [Du', h hz]⟩
  · intro R hR t₀ t₁ ht₀ ht
    obtain ⟨v, hv, hvs⟩ := hsol R hR t₀ t₁ ht₀ ht
    set g' : Vec d × ℝ → Vec d := fun z => if good z.2 then v.grad z else Du' z with hg'
    have hmeas : MeasurableSet (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
      (isOpen_ball' 0 R).measurableSet.prod measurableSet_Icc
    have hae : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)), g' z = v.grad z := by
      filter_upwards [ae_restrict_of_ae hgood_ae, ae_restrict_mem hmeas] with z h hz
      simp [g', h (lt_of_lt_of_le ht₀ hz.2.1)]
    have htime : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), good s :=
      ae_restrict_of_ae_restrict_of_subset (fun s hs => lt_of_lt_of_le ht₀ hs.1 : Icc t₀ t₁ ⊆ Ioi 0)
        hgr
    refine ⟨⟨v.toFun, g', v.memL2,
      fun i => (v.gradMemL2 i).ae_eq (hae.mono fun z hz => by simp only [hz]),
      ?_, v.sliceL2loc, v.weakCont⟩, fun z hz => ⟨(hv z hz).1, ?_⟩, ?_⟩
    · filter_upwards [v.sliceWeakGradient, htime] with s hs hgs
      have e : PDE.parSlice g' s = PDE.parSlice v.grad s := funext fun x => by
        simp [PDE.parSlice, g', hgs]
      rw [e]
      exact hs
    · show g' z = Du' z
      by_cases h : good z.2
      · simp [g', Du', h, (hv z hz).2]
      · simp [g', h]
    · intro φ
      obtain ⟨hi, hI⟩ := hvs φ
      have hF : (fun z => -(v.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot ((a z.1).mulVec (v.grad z) + (fun _ => (0 : Vec d)) z)
              (PDE.parSpaceGrad φ.toFun z)) =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)]
          fun z => -(v.toFun z * PDE.parTimeDeriv φ.toFun z) +
            dot ((a z.1).mulVec (g' z) + (fun _ => (0 : Vec d)) z)
              (PDE.parSpaceGrad φ.toFun z) :=
        hae.mono fun z hz => by dsimp only; rw [hz]
      exact ⟨hi.congr_fun_ae hF, (integral_congr_ae hF).symm.trans hI⟩
  · intro t ht
    by_cases h : good t
    · have e : PDE.parSlice Du' t = PDE.parSlice Du t := funext fun x => by
        simp [PDE.parSlice, Du', h]
      rw [e]
      exact h
    · have e : PDE.parSlice Du' t = G t := funext fun x => by
        simp [PDE.parSlice, Du', h]
      rw [e]
      exact hG t ht

/-- `‖|G|‖_{L̲²(U)}` in the form `normalizedLqNorm` of (E.31) is `vectorRms`. -/
theorem normalizedLqNorm_eq_ofReal_vectorRms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    {G : Vec d → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    normalizedLqNorm U 2 (fun w => ENNReal.ofReal (euclideanNorm (G w))) =
      ENNReal.ofReal (vectorRms volume U G) := by
  have hm : AEStronglyMeasurable (fun x => euclideanNorm (G x)) (volume.restrict U) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum (f := fun i z => G z i * G z i) Finset.univ
        fun i _ => (hG i).aestronglyMeasurable.mul (hG i).aestronglyMeasurable)
  rw [← setMeanLpNorm_eq_ofReal_vectorRms hU0 hG]
  unfold normalizedLqNorm setMeanLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hm.smul_measure _),
    lintegral_smul_measure]
  congr 1
  · congr 1
    refine lintegral_congr fun w => ?_
    rw [Real.enorm_eq_ofReal (euclideanNorm_nonneg _)]
    norm_num

/-- **From almost every time of `(t, t + δ)` to the time `t`** (`slice_vectorRms_le_of_ae`), in
the form of (E.31). -/
theorem E31_at_of_ae {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (hcont : ContinuousOn u (univ ×ˢ Ioi 0))
    (hW : ∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t))
    {x : Vec d} {t r δ m : ℝ} (ht : 0 < t) (hr : 0 < r) (hδ : 0 < δ) (hm : 0 ≤ m)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      (∀ j, MemLp (fun x' => Du (x', τ) j) 2 (volume.restrict (ball x r))) ∧
        vectorRms volume (ball x r) (fun x' => Du (x', τ)) ≤ m) :
    ENNReal.ofReal r *
        normalizedLqNorm (ball x r) 2 (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
      ENNReal.ofReal (r * m) := by
  have hU0 : volume (ball x r) ≠ 0 := (volume_ball_pos x hr).ne'
  obtain ⟨hmem, hle⟩ := slice_vectorRms_le_of_ae (v := u) (Dv := Du) (isOpen_ball x r) hU0
    (volume_ball_ne_top' x r) hδ hm
    (hcont.mono (prod_mono (subset_univ _) fun s hs => (ht.trans_le hs.1 : (0 : ℝ) < s)))
    (HasWeakGradient.mono_univ (hW t ht)) (by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with τ h1 h2
      exact ⟨HasWeakGradient.mono_univ (hW τ (ht.trans h2.1)), h1.1, h1.2⟩)
  rw [normalizedLqNorm_eq_ofReal_vectorRms hU0 hmem, ← ENNReal.ofReal_mul hr.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hr.le)

/-- **(E.31) at every time** (Step 3, AKM.txt 30691-30715), at the pole `0`: with (E.30) at an
exponent `α₁ > α` and constant `K`, there is `C`, independent of the coefficient field, such that
for every `t > 0`, `x` and `r ∈ (0, √t/2]`,
`r ‖∇u(t, ·)‖_{L̲²(B_r(x))} ⩽ C t^{-d/2} exp(−α|x|²/(4t))`. -/
theorem E31_every (hd : 0 < d) {Λ K α α₁ : ℝ} (hΛ : 1 ≤ Λ) (hK : 0 ≤ K) (hα : 0 < α)
    (hαα : α < α₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
      IsHalfSpaceParabolicSolution a u Du → ContinuousOn u (univ ×ˢ Ioi 0) →
      (∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        |u (x, t)| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * euclideanSq (x - 0) / (4 * t))) →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
        ENNReal.ofReal r *
            normalizedLqNorm (ball x r) 2 (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - 0) / (4 * t))) := by
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ hd
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  set ε := min 1 ((α₁ - α) / (3 * α)) with hεdef
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεα : α * (1 + ε) ^ 2 ≤ α₁ := by
    have h1 : ε ≤ 1 := min_le_left _ _
    have h2 : ε ≤ (α₁ - α) / (3 * α) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le hε.le)]
  set N : ℝ := Real.sqrt ((16 * d + 1) ^ d) with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Real.one_le_sqrt]
    exact one_le_pow₀ (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have hG0 : 0 < envelopeConst d α ε := by unfold envelopeConst; positivity
  refine ⟨2 * N * C₁ * C₂ * (K * envelopeConst d α ε), by positivity,
    fun a u Du hsol hcont hW hbd t ht x r hr => ?_⟩
  set E : ℝ := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - 0)) / (4 * t)) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have htarget : 2 * N * C₁ * C₂ * (K * envelopeConst d α ε) * t ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - 0) / (4 * t)) =
      2 * N * C₁ * C₂ * (K * envelopeConst d α ε) * E := by
    rw [hE, neg_mul]; ring
  rw [htarget]
  obtain ⟨hr0, hr2⟩ := hr
  rcases lt_or_ge r (Real.sqrt t / 8) with hsmall | hlarge
  · -- one ball: `ρ = r`
    set δ := min (ε * t) (r ^ 2) with hδdef
    have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hr0 2)
    set m := C₂ * (C₁ * (2 * r)⁻¹ * (K * envelopeConst d α ε * E)) with hm
    have hm0 : 0 ≤ m := by
      rw [hm]; have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity); positivity
    have hae := ball_ae_E31 (x := x) (x₀ := x) h81 h82 hC₁.le hC₂.le hK hα.le hε hεα hsol hbd
      ht hδ hr0 hsmall.le (min_le_left _ _) (min_le_right _ _)
      (by rw [sub_self]; simp [euclideanNorm, euclideanSq, dot]; positivity)
    refine (E31_at_of_ae hcont hW ht hr0 hδ hm0 ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [hae, slice_memLp_ae hsol x r ht hδ] with τ h1 h2
      exact ⟨h2, h1⟩
    · rw [hm]
      have e : r * (C₂ * (C₁ * (2 * r)⁻¹ * (K * envelopeConst d α ε * E))) =
          C₁ * C₂ * (K * envelopeConst d α ε) * E / 2 := by
        field_simp
      rw [e]
      have : 0 ≤ C₁ * C₂ * (K * envelopeConst d α ε) * E := by positivity
      nlinarith
  · -- the covering
    have hae := cover_ae_E31 (x := x) hd h81 h82 hC₁.le hC₂.le hK hα.le hε hεα hsol hbd ht hlarge
      (by linarith)
    set m := N * (4 * C₁ * C₂ * (K * envelopeConst d α ε * E) / Real.sqrt t) with hm
    have hm0 : 0 ≤ m := by rw [hm]; positivity
    refine (E31_at_of_ae (δ := min (ε * t) ((Real.sqrt t / 8) ^ 2)) hcont hW ht hr0
      (lt_min (mul_pos hε ht) (pow_pos (by positivity) 2)) hm0 hae).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hm]
    calc r * (N * (4 * C₁ * C₂ * (K * envelopeConst d α ε * E) / Real.sqrt t))
        ≤ Real.sqrt t / 2 * (N * (4 * C₁ * C₂ * (K * envelopeConst d α ε * E) /
          Real.sqrt t)) := by gcongr
      _ = 2 * N * C₁ * C₂ * (K * envelopeConst d α ε) * E := by field_simp; ring

end E8

end QSH
