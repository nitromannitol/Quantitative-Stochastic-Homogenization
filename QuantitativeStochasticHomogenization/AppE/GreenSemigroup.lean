import QuantitativeStochasticHomogenization.AppE.GreenUniquenessSteps

/-!
# The semigroup property of the parabolic Green function

`parabolicGreenFunction_semigroup`: for a parabolic Green function `P` (`IsParabolicGreenFunction`,
Appendix E), `t, s > 0` and all `x, z`, `P(t + s, x, z) = ∫ P(t, x, y) P(s, y, z) dy`. This is a
LIBRARY theorem: the book uses it without proof (e.g. AKM.txt 9393, 15552, 23923, and (9.29),
AKM.txt 22091-22100).

Proof (the duality of AppE/GreenUniquenessSteps.lean, step C of `green_eq_of_pos_dim`): for
`0 < ε < t`, the column `P(·, ·, z)` on `[ε, s + ε]` (datum `P(ε, ·, z)`) and the column
`P(· + t - ε, ·, x)` on `[ε, s + ε]` (datum `P(t, ·, x)`; the coefficient field does not depend on
time, so the time translate of a Cauchy solution is one) are energy solutions of the Cauchy problem;
their duality gives `∫ P(t, y, x) P(s + ε, y, z) dy = ∫ P(ε, y, z) P(s + t, y, x) dy`. As `ε ↓ 0`
the left side tends to `∫ P(t, y, x) P(s, y, z) dy` (continuity of `P` and the bound of step A) and
the right side to `P(s + t, z, x)` (the initial trace (E.1)); the symmetry (E.3) concludes.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

section Shift

/-- The time translation `(x, τ) ↦ (x, τ + h)` preserves the Lebesgue measure. -/
theorem measurePreserving_timeShift (h : ℝ) :
    MeasurePreserving (fun z : Vec d × ℝ => (z.1, z.2 + h)) volume volume :=
  (MeasurePreserving.id volume).prod (measurePreserving_add_right volume h)

/-- The time translation as a measurable equivalence. -/
def timeShiftEquiv (h : ℝ) : Vec d × ℝ ≃ᵐ Vec d × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.addRight h)

theorem timeShiftEquiv_apply (h : ℝ) (z : Vec d × ℝ) : timeShiftEquiv h z = (z.1, z.2 + h) := rfl

theorem preimage_timeShift (h ε T : ℝ) :
    (fun z : Vec d × ℝ => (z.1, z.2 + h)) ⁻¹' ((univ : Set (Vec d)) ×ˢ Icc (ε + h) (T + h)) =
      (univ : Set (Vec d)) ×ˢ Icc ε T := by
  ext z
  simp

/-- The time translate `(x, τ) ↦ u(x, τ + h)` of a function of `H¹_par(ℝ^d × [ε + h, T + h])`. -/
def parH1Shift {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function (univ : Set (Vec d)) (Icc (ε + h) (T + h))) :
    PDE.ParH1Function (univ : Set (Vec d)) (Icc ε T) where
  toFun z := u.toFun (z.1, z.2 + h)
  grad z := u.grad (z.1, z.2 + h)
  memL2 := by
    have := u.memL2.comp_measurePreserving ((measurePreserving_timeShift (d := d) h).restrict_preimage
      (MeasurableSet.univ.prod measurableSet_Icc))
    rwa [preimage_timeShift] at this
  gradMemL2 i := by
    have := (u.gradMemL2 i).comp_measurePreserving
      ((measurePreserving_timeShift (d := d) h).restrict_preimage
        (MeasurableSet.univ.prod measurableSet_Icc))
    rwa [preimage_timeShift] at this
  sliceWeakGradient := by
    have hmt : MeasurePreserving (fun τ : ℝ => τ + h) (volume.restrict (Icc ε T))
        (volume.restrict (Icc (ε + h) (T + h))) := by
      have := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage
        (measurableSet_Icc (a := ε + h) (b := T + h))
      rwa [preimage_add_const_Icc, add_sub_cancel_right, add_sub_cancel_right] at this
    exact hmt.quasiMeasurePreserving.ae u.sliceWeakGradient
  sliceL2loc τ hτ K hK hKU :=
    u.sliceL2loc (τ + h) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ K hK hKU
  weakCont ψ hψ :=
    (u.weakCont ψ hψ).comp (continuous_id.add continuous_const).continuousOn
      fun τ (hτ : τ ∈ Icc ε T) =>
        show τ + h ∈ Icc (ε + h) (T + h) from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

theorem parH1Shift_toFun {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function (univ : Set (Vec d)) (Icc (ε + h) (T + h))) (z : Vec d × ℝ) :
    (parH1Shift h u).toFun z = u.toFun (z.1, z.2 + h) := rfl

theorem parH1Shift_grad {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function (univ : Set (Vec d)) (Icc (ε + h) (T + h))) (z : Vec d × ℝ) :
    (parH1Shift h u).grad z = u.grad (z.1, z.2 + h) := rfl

/-- **The time translate of a weak solution** of an equation whose coefficient field does not
depend on time is a weak solution. -/
theorem isParabolicWeakSolution_parH1Shift {a : PDE.ParCoeffField d} {ε T h : ℝ}
    (ha : ∀ z : Vec d × ℝ, a (z.1, z.2 + h) = a z)
    {u : PDE.ParH1Function (univ : Set (Vec d)) (Icc (ε + h) (T + h))}
    (hu : PDE.IsParabolicWeakSolution a univ (Icc (ε + h) (T + h)) u) :
    PDE.IsParabolicWeakSolution a univ (Icc ε T) (parH1Shift h u) := by
  intro φ
  set c : Vec d × ℝ := ((0 : Vec d), -h) with hc
  have hfun : (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) = fun w => φ.toFun (w + c) := by
    funext w
    congr 1
    ext <;> simp [hc, sub_eq_add_neg]
  have hsupp : tsupport (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) ⊆
      (univ : Set (Vec d)) ×ˢ interior (Icc (ε + h) (T + h)) := by
    rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl,
      tsupport_comp_eq_preimage]
    intro w hw
    have h1 := (φ.tsupport_subset hw).2
    rw [interior_Icc] at h1 ⊢
    simp only [Homeomorph.coe_addRight, Prod.snd_add, hc, mem_Ioo] at h1
    exact ⟨mem_univ _, by linarith [h1.1], by linarith [h1.2]⟩
  let ψ : PDE.ParTestFunction (univ : Set (Vec d)) (interior (Icc (ε + h) (T + h))) :=
    { toFun := fun w => φ.toFun (w.1, w.2 - h)
      contDiff := φ.contDiff.comp (by fun_prop)
      hasCompactSupport := by
        rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl]
        exact φ.hasCompactSupport.comp_homeomorph _
      tsupport_subset := hsupp }
  obtain ⟨hI, h0⟩ := hu ψ
  have hder : ∀ z : Vec d × ℝ, fderiv ℝ ψ.toFun (z.1, z.2 + h) = fderiv ℝ φ.toFun z := by
    intro z
    show fderiv ℝ (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) (z.1, z.2 + h) = _
    rw [hfun, fderiv_comp_add_right]
    congr 1
    ext <;> simp [hc]
  have heq : ∀ z : Vec d × ℝ, PDE.parWeakIntegrand a (parH1Shift h u) φ.toFun z =
      PDE.parWeakIntegrand a u ψ.toFun (z.1, z.2 + h) := by
    intro z
    unfold PDE.parWeakIntegrand PDE.parTimeDeriv PDE.parSpaceGrad
    simp only [hder, ha, parH1Shift_toFun, parH1Shift_grad]
  have hmp := measurePreserving_timeShift (d := d) h
  have hemb : MeasurableEmbedding (fun z : Vec d × ℝ => (z.1, z.2 + h)) :=
    (timeShiftEquiv h).measurableEmbedding
  have hS := preimage_timeShift (d := d) h ε T
  refine ⟨?_, ?_⟩
  · have := (hmp.integrableOn_comp_preimage hemb).2 hI
    rw [hS] at this
    exact this.congr_fun (fun z _ => (heq z).symm) (MeasurableSet.univ.prod measurableSet_Icc)
  · have := hmp.setIntegral_preimage_emb hemb (PDE.parWeakIntegrand a u ψ.toFun)
      ((univ : Set (Vec d)) ×ˢ Icc (ε + h) (T + h))
    rw [hS] at this
    simp_rw [heq]
    rw [this, h0]

/-- **The time translate of an energy solution of the Cauchy problem** (coefficient field
independent of time): datum `f` at `ε + h` becomes datum `f` at `ε`. -/
theorem isCauchySolution_parH1Shift {a : PDE.ParCoeffField d} {ε T h : ℝ}
    (ha : ∀ z : Vec d × ℝ, a (z.1, z.2 + h) = a z) {f : Vec d → ℝ}
    {u : PDE.ParH1Function (univ : Set (Vec d)) (Icc (ε + h) (T + h))}
    (hu : PDE.IsCauchySolution a (ε + h) (T + h) f u) :
    PDE.IsCauchySolution a ε T f (parH1Shift h u) :=
  ⟨isParabolicWeakSolution_parH1Shift ha hu.1, by simpa only [parH1Shift_toFun] using hu.2⟩

end Shift

section Semigroup

variable {Λ : ℝ}

/-- **The semigroup property of the parabolic Green function** (a library theorem; the book uses
it without proof, e.g. AKM.txt 9393, 15552, 23923 and (9.29), AKM.txt 22091-22100): for `t, s > 0`,
`P(t + s, x, z) = ∫ P(t, x, y) P(s, y, z) dy`. -/
theorem parabolicGreenFunction_semigroup (a : CoefficientField d Λ)
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x z : Vec d) : P (t + s) x z = ∫ y, P t x y * P s y z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hvol : (volume : Measure (Vec 0)) univ = 1 := by
      rw [volume_pi, Measure.pi_of_empty]; simp
    simp_rw [green_eq_one_of_dim_zero hP (add_pos ht hs), green_eq_one_of_dim_zero hP ht,
      green_eq_one_of_dim_zero hP hs, mul_one, integral_const, smul_eq_mul, mul_one,
      Measure.real, hvol, ENNReal.toReal_one]
  have hadj : ∀ c, PDE.parAdjCoeff (fun w : Vec d × ℝ => a w.1) c = fun w => a w.1 := by
    intro c; funext w; exact a.symmetric w.1
  have hst : 0 < s + t := add_pos hs ht
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hs
  obtain ⟨M', hM'⟩ := exists_green_le hd a hP hst
  -- the duality on `[ε, s + ε]`
  have hdual : ∀ ε ∈ Ioo 0 t,
      ∫ y, P t y x * P (s + ε) y z = ∫ y, P ε y z * P (s + t) y x := by
    rintro ε ⟨hε, hεt⟩
    set h := t - ε with hh
    have hεh : ε + h = t := by rw [hh]; ring
    have hT : s + ε + h = s + t := by rw [hh]; ring
    have hεT : ε < s + ε := by linarith
    have ha := isParabolicCoeff_coefficientField a univ (Icc ε (s + ε))
    have hu := isCauchySolution_greenColumn hd a hP hε hεT z
    have hw0 := isCauchySolution_greenColumn hd a hP (by rw [hεh]; exact ht)
      (by linarith : ε + h < s + ε + h) x
    have hw : PDE.IsCauchySolution (PDE.parAdjCoeff (fun w : Vec d × ℝ => a w.1) (ε + (s + ε)))
        ε (s + ε) (fun y => P (ε + h) y x) (parH1Shift h (greenColumnParH1 hd a hP
          (by rw [hεh]; exact ht) (by linarith : ε + h < s + ε + h) x)) := by
      rw [hadj]
      exact isCauchySolution_parH1Shift (fun _ => rfl) hw0
    have := (PDE.Ch5NashCauchyDualityProof.result d 1 (max Λ 1) _ ε (s + ε) hεT ha
      (fun y => P ε y z) (fun y => P (ε + h) y x) (memLp_green_slice hd hP hε z)
      (memLp_green_slice hd hP (by rw [hεh]; exact ht) x) _ hu _ hw).2.2
    simp only [parH1Shift_toFun, hεh] at this
    refine this.trans ?_
    congr 1
    funext y
    show P ε y z * P (s + ε + h) y x = _
    rw [hT]
  -- `ε ↓ 0` on the left: continuity of `P` in time and the bound of step A
  have hL : Tendsto (fun ε => ∫ y, P t y x * P (s + ε) y z) (𝓝[>] 0)
      (𝓝 (∫ y, P t y x * P s y z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => P t y x * M) ?_ ?_
      ((integrable_green_slice hP ht x).mul_const M) (Eventually.of_forall fun y => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((continuous_green_slice hP ht x).mul
        (continuous_green_slice hP (by linarith : 0 < s + ε) z)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg t ht y x),
        abs_of_nonneg (hP.nonneg _ (by linarith) y z)]
      exact mul_le_mul_of_nonneg_left (hM _ (by linarith) y z) (hP.nonneg t ht y x)
    · have hc : ContinuousAt (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (s, y, z) :=
        hP.continuousOn.continuousAt (prod_mem_nhds (Ioi_mem_nhds hs) univ_mem)
      have hg : Tendsto (fun ε : ℝ => (s + ε, y, z)) (𝓝 0) (𝓝 (s, y, z)) := by
        have hcont : Continuous (fun ε : ℝ => (s + ε, y, z)) := by fun_prop
        simpa using hcont.tendsto (0 : ℝ)
      exact (tendsto_const_nhds.mul (hc.tendsto.comp hg)).mono_left nhdsWithin_le_nhds
  -- `ε ↓ 0` on the right: the initial trace (E.1)
  have hR : Tendsto (fun ε => ∫ y, P ε y z * P (s + t) y x) (𝓝[>] 0) (𝓝 (P (s + t) z x)) :=
    tendsto_integral_mul_of_hasInitialDirac (v := fun w => P w.2 w.1 z) (hP.initial_fst z)
      (fun τ hτ y => hP.nonneg τ hτ y z) (fun τ hτ => continuous_green_slice hP hτ z)
      (fun τ hτ => lintegral_green_slice hP hτ z) (continuous_green_slice hP hst x)
      (K := M') fun y => by
        rw [abs_of_nonneg (hP.nonneg (s + t) hst y x)]; exact hM' (s + t) le_rfl y x
  have hR' : Tendsto (fun ε => ∫ y, P t y x * P (s + ε) y z) (𝓝[>] 0) (𝓝 (P (s + t) z x)) :=
    hR.congr' (eventually_of_mem (Ioo_mem_nhdsGT ht) fun ε hε => (hdual ε hε).symm)
  rw [add_comm t s, hP.symm (s + t) hst x z, tendsto_nhds_unique hR' hL]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [hP.symm t ht y x])

end Semigroup

end QSH
