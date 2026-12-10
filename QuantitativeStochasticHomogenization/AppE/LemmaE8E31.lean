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

end E8

end QSH
