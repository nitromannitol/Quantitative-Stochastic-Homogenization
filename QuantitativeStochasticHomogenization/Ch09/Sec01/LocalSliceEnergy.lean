import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

/-!
# The local slice energy of the difference of two solutions

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 2, the case `y ∈ B_{r/2}(x')` (AKM.txt
21815-21835): "`(t, y) ↦ H(t, y) := P(t, x, y) − P_{x',r}(t, x, y)` is a solution of
`∂ₜH − ∇·a∇H = 0` in `Q_{4√t}`. Thus we may apply the parabolic Caccioppoli inequality
(Lemma 8.1), the gradient estimate for time slices (Lemma 8.2) and the estimate (9.15)".

`P` solves the equation of `a` and `P_{x',r}` the equation of `a_{x',r}`, and the two fields agree
on `x' + 2r□₀`. Here, in general: if `v₁` solves `(∂ₜ − ∇·a∇)v₁ = 0` and `v₂` solves
`(∂ₜ − ∇·b∇)v₂ = 0` in `(0, ∞) × ℝ^d`, `a = b` on `B_{4R}(y)` and `|v₁ − v₂| ≤ M` on
`B_{4R}(y) × [t − (4R)², t]` with `(4R)² < t`, then
`∫_{B_R(y)} |∇v₁(t, ·) − ∇v₂(t, ·)|² ≤ |B_R| (K M / R)²` (`exists_lintegral_ball_slice_sub_le`).
The difference is a weak solution of the equation of `a` on the cylinder
(`isParabolicSolution_subParH1`); Lemma 8.2 at the time `t` is
`exists_lintegral_ball_slice_le_of_cylinder` (the step of `exists_lintegral_ball_slice_le`, for a
solution given on one cylinder), and Lemma 8.1 is `lemma_8_1`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

section Difference

/-- **The difference `u − v` of two parabolic energy functions** on `U × I`, `U` measurable. -/
def subParH1Local {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (u v : PDE.ParH1Function U I) : PDE.ParH1Function U I where
  toFun z := u.toFun z - v.toFun z
  grad z := u.grad z - v.grad z
  memL2 := u.memL2.sub v.memL2
  gradMemL2 i := (u.gradMemL2 i).sub (v.gradMemL2 i)
  sliceWeakGradient := by
    have h1 := PDE.Parabolic.Energy.ae_slice_memLp hU u.memL2
    have h2 := PDE.Parabolic.Energy.ae_slice_memLp hU v.memL2
    have h3 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hU (u.gradMemL2 i)
    have h4 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hU (v.gradMemL2 i)
    filter_upwards [h1, h2, h3, h4, u.sliceWeakGradient, v.sliceWeakGradient]
      with t ht1 ht2 ht3 ht4 hu hv
    have m1 := (memLp_indicator_iff_restrict hU).1 ht1
    have m2 := (memLp_indicator_iff_restrict hU).1 ht2
    have m3 := fun i => (memLp_indicator_iff_restrict hU).1 (ht3 i)
    have m4 := fun i => (memLp_indicator_iff_restrict hU).1 (ht4 i)
    exact hu.sub hv (m1.locallyIntegrable (by norm_num)) (m2.locallyIntegrable (by norm_num))
      (fun i => (m3 i).locallyIntegrable (by norm_num))
      (fun i => (m4 i).locallyIntegrable (by norm_num))
  sliceL2loc t ht K hK hKU := (u.sliceL2loc t ht K hK hKU).sub (v.sliceL2loc t ht K hK hKU)
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hK, hKU, hψ0⟩ := hψ
    have hψK : MemLp ψ 2 (volume.restrict K) :=
      hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
    refine ((u.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩).sub
      (v.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩)).congr fun t ht => ?_
    have hint : ∀ w : PDE.ParH1Function U I,
        IntegrableOn (fun x : Vec d => w.toFun (x, t) * ψ x) U := fun w =>
      (PDE.integrableOn_mul_of_memL2On (w.sliceL2loc t ht K hK hKU) hψK).of_forall_sdiff_eq_zero
        hU (fun x hx => by simp [hψ0 x hx.2])
    simp only [Pi.sub_apply]
    rw [← integral_sub (hint u) (hint v)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

@[simp] theorem subParH1_toFun {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (u v : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (subParH1Local hU u v).toFun z = u.toFun z - v.toFun z := rfl

@[simp] theorem subParH1_grad {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (u v : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (subParH1Local hU u v).grad z = u.grad z - v.grad z := rfl

/-- **The difference of two solutions for two fields that agree on `U`** solves the equation of
the first field in `U × I`: if `(∂ₜ − ∇·a∇)u = 0` and `(∂ₜ − ∇·b∇)v = 0` weakly in `I × U` and
`a = b` on `U`, then `(∂ₜ − ∇·a∇)(u − v) = 0` weakly in `I × U`. -/
theorem isParabolicSolution_subParH1 {Λ : ℝ} {a b : CoefficientField d Λ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {I : Set ℝ} (hI : MeasurableSet I) (hab : ∀ x ∈ U, a x = b x)
    {u v : PDE.ParH1Function U I} (hu : IsParabolicSolution a U I u (fun _ => 0))
    (hv : IsParabolicSolution b U I v (fun _ => 0)) :
    IsParabolicSolution a U I (subParH1Local hU u v) (fun _ => 0) := by
  intro φ
  obtain ⟨hi1, he1⟩ := hu φ
  obtain ⟨hi2, he2⟩ := hv φ
  have hm : MeasurableSet (U ×ˢ I) := hU.prod hI
  have heq : EqOn
      (fun z => -((subParH1Local hU u v).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec ((subParH1Local hU u v).grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z))
      (fun z => (-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
          dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z)
            (PDE.parSpaceGrad φ.toFun z)) -
        (-(v.toFun z * PDE.parTimeDeriv φ.toFun z) +
          dot ((b z.1).mulVec (v.grad z) + (fun _ => (0 : Vec d)) z)
            (PDE.parSpaceGrad φ.toFun z))) (U ×ˢ I) := by
    intro z hz
    simp only [subParH1_toFun, subParH1_grad, add_zero, hab z.1 hz.1, Matrix.mulVec_sub,
      TwoScale.dot_sub_left']
    ring
  refine ⟨(hi1.sub hi2).congr_fun (fun z hz => (heq hz).symm) hm, ?_⟩
  rw [setIntegral_congr_fun hm heq, integral_sub hi1 hi2, he1, he2, sub_zero]

end Difference

section Slice

variable {Λ : ℝ}

private theorem integrableOn_euclideanSq_grad_l93 {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) :
    IntegrableOn (fun w => euclideanSq (u.grad w)) (U ×ˢ I) := by
  have h : ∀ i, Integrable (fun w => u.grad w i * u.grad w i) (volume.restrict (U ×ˢ I)) :=
    fun i => by simpa [sq] using (u.gradMemL2 i).integrable_sq
  have := integrable_finsetSum Finset.univ fun i _ => h i
  unfold IntegrableOn
  simpa [euclideanSq, dot, Finset.sum_apply] using this

/-- **Lemma 8.2 at a fixed time, from one cylinder** (the step of `exists_lintegral_ball_slice_le`
for a function given as a weak solution on the cylinder `Q_{2R}` centred at `(t, y)`): if `u` is a
weak solution of `(∂ₜ − ∇·a∇)u = 0` in `B_{2R} × (−(2R)², 0]` which is `(x, s) ↦ v(y + x, t + s)`
with gradient `Dv(y + x, t + s)`, `Dv` is measurable and `Dv(·, t)` is the weak gradient of
`v(·, t)`, then `∫_{B_R(y)} |∇v(t, ·)|² ≤ |B_R| (C₂ ‖∇v‖_{L̲²(Q_{2R}(t, y))})²`. -/
theorem exists_lintegral_ball_slice_le_of_cylinder (d : ℕ) (Λ : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (a : CoefficientField d Λ) (v : Vec d × ℝ → ℝ)
      (Dv : Vec d × ℝ → Vec d), Measurable Dv →
      ∀ (t : ℝ) (y : Vec d) (R : ℝ), 0 < R →
      HasWeakGradient univ (fun x => v (x, t)) (fun x => Dv (x, t)) →
      ∀ u : PDE.ParH1Function (ball (0 : Vec d) (2 * R)) (Ioc (-(2 * R) ^ 2) 0),
      (∀ w ∈ ball (0 : Vec d) (2 * R) ×ˢ Icc (-(2 * R) ^ 2) 0,
        u.toFun w = v (y + w.1, w.2 + t) ∧ u.grad w = Dv (y + w.1, w.2 + t)) →
      IsParabolicSolution a (ball 0 (2 * R)) (Ioc (-(2 * R) ^ 2) 0) u (fun _ => 0) →
      ∫⁻ x in ball y R, ENNReal.ofReal (euclideanSq (Dv (x, t))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) *
          (C₂ * vectorRms volume (parabolicCylinder d (2 * R))
            (fun w => Dv (y + w.1, w.2 + t))) ^ 2) := by
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2 d Λ
  refine ⟨C₂, hC₂, fun a v Dv hDm t y R hR hwg u hu hsol => ?_⟩
  have h8 := h82 a R hR u hsol
  set Gf : Vec d × ℝ → Vec d := fun w => Dv (y + w.1, w.2 + t) with hGfdef
  have hGfm : Measurable Gf :=
    hDm.comp ((measurable_const.add measurable_fst).prodMk (measurable_snd.add_const t))
  set Q := parabolicCylinder d (2 * R) with hQdef
  have hQm : MeasurableSet Q :=
    (isOpen_ball (0 : Vec d) (2 * R)).measurableSet.prod measurableSet_Ioc
  have hugrad : ∀ w ∈ Q, u.grad w = Gf w := fun w hw =>
    (hu w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩).2
  have hrmsQ : vectorRms volume Q u.grad = vectorRms volume Q Gf := by
    unfold vectorRms
    congr 1
    exact setAverage_congr_fun hQm (Eventually.of_forall fun w hw => by rw [hugrad w hw])
  set Mq := C₂ * vectorRms volume Q Gf with hMq
  have hMq0 : 0 ≤ Mq := mul_nonneg hC₂.le (Real.sqrt_nonneg _)
  have hQint : IntegrableOn (fun w => euclideanSq (Gf w)) Q :=
    (integrableOn_euclideanSq_grad_l93 u).congr_fun (fun w hw => by simp only [hugrad w hw]) hQm
  have hprod : volume.restrict Q =
      (volume.restrict (ball (0 : Vec d) (2 * R))).prod
        (volume.restrict (Ioc (-(2 * R) ^ 2) 0)) := by
    rw [hQdef, parabolicCylinder, Measure.volume_eq_prod, Measure.prod_restrict]
  have hslice : ∀ᵐ s ∂(volume.restrict (Ioc (-(2 * R) ^ 2) (0 : ℝ))),
      Integrable (fun x => euclideanSq (Gf (x, s)))
        (volume.restrict (ball (0 : Vec d) (2 * R))) := by
    have h := hQint
    rw [IntegrableOn, hprod] at h
    exact h.prod_left_ae
  have hRR : -(2 * R) ^ 2 ≤ -R ^ 2 := by nlinarith
  have hBsub : ball (0 : Vec d) R ⊆ ball 0 (2 * R) := fun x hx =>
    show euclideanNorm (x - 0) < 2 * R from lt_of_lt_of_le hx (by linarith)
  have hbd : ∀ᵐ s ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (Gf (x, s))) ≤
        ENNReal.ofReal ((Real.sqrt (volume.real (ball (0 : Vec d) R)) * Mq) ^ 2) := by
    filter_upwards [h8, ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hRR) hslice,
      ae_restrict_mem measurableSet_Ioc] with s h1 h2 hs
    have hsI : s ∈ Icc (-(2 * R) ^ 2) (0 : ℝ) := ⟨by linarith [hs.1], hs.2⟩
    have hint : IntegrableOn (fun x => euclideanSq (Gf (x, s))) (ball (0 : Vec d) R) :=
      h2.mono_measure (Measure.restrict_mono hBsub le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => euclideanSq_nonneg' _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBpos : 0 < volume.real (ball (0 : Vec d) R) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)
    have hrms : vectorRms volume (ball (0 : Vec d) R) (fun x => u.grad (x, s)) =
        vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) := by
      unfold vectorRms
      congr 1
      exact setAverage_congr_fun (isOpen_ball 0 R).measurableSet
        (Eventually.of_forall fun x hx => by simp only [(hu (x, s) ⟨hBsub hx, hsI⟩).2]; rfl)
    have hsq := Lemma415Energy.vectorRms_sq_eq (ball (0 : Vec d) R) (fun x => Gf (x, s))
    have hle : vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) ≤ Mq := by
      rw [← hrms, hMq, ← hrmsQ]
      exact h1
    have hr0 : 0 ≤ vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) :=
      Real.sqrt_nonneg _
    have hsq' : vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) ^ 2 ≤ Mq ^ 2 :=
      pow_le_pow_left₀ hr0 hle 2
    rw [hsq] at hsq'
    rw [mul_pow, Real.sq_sqrt hBpos.le]
    have := mul_le_mul_of_nonneg_left hsq' hBpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hBpos.ne', one_mul] at this
  have hfix := lintegral_ball_le_of_ae_slice (ρ := 2 * R) hR (by linarith)
    (mul_nonneg (Real.sqrt_nonneg _) hMq0) u
    (f₀ := fun x => v (y + x, t)) (F₀ := fun x => Dv (y + x, t))
    (hDm.comp ((measurable_const.add measurable_id).prodMk measurable_const))
    (hwg.comp_add_left y)
    (fun x hx => by
      rw [(hu (x, 0) ⟨hx, by constructor <;> nlinarith [sq_nonneg (2 * R)]⟩).1, zero_add])
    hGfm (fun w hw => hugrad w hw) hbd
  have hpre : (fun x : Vec d => y + x) ⁻¹' ball y R = ball (0 : Vec d) R := by
    ext x
    show euclideanNorm (y + x - y) < R ↔ euclideanNorm (x - 0) < R
    rw [add_sub_cancel_left, sub_zero]
  have hcv := (measurePreserving_add_left (volume : Measure (Vec d)) y).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft y).measurableEmbedding
    (fun z => ENNReal.ofReal (euclideanSq (Dv (z, t)))) (ball y R)
  rw [hpre] at hcv
  rw [← hcv]
  calc ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (Dv (y + x, t)))
      ≤ ENNReal.ofReal ((Real.sqrt (volume.real (ball (0 : Vec d) R)) * Mq) ^ 2) := hfix
    _ = _ := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]

end Slice

section LocalSlice

variable {Λ : ℝ}

private theorem scalarRms_le_of_abs_le_l93 {Q : Set (Vec d × ℝ)} (hQ : volume Q < ⊤)
    {f : Vec d × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ w ∈ Q, |f w| ≤ M) :
    scalarRms volume Q f ≤ M := by
  unfold scalarRms
  rw [← Real.sqrt_sq hM]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, smul_eq_mul]
  have h := norm_setIntegral_le_of_norm_le_const (f := fun w => f w ^ 2) hQ
    (C := M ^ 2) (fun w hw => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf w hw) 2)
  rw [Real.norm_eq_abs] at h
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := Q)) with h0 | h0
  · rw [← h0, inv_zero, zero_mul]
    positivity
  · calc (volume.real Q)⁻¹ * ∫ w in Q, f w ^ 2 ≤ (volume.real Q)⁻¹ * (M ^ 2 * volume.real Q) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (inv_nonneg.2 h0.le)
      _ = M ^ 2 := by field_simp

private theorem timeNegativeSobolevNorm_zero_l93 (I : Set ℝ) (U : Set (Vec d)) :
    timeNegativeSobolevNorm I U (fun _ => 0) = 0 := by
  unfold timeNegativeSobolevNorm
  simp only [negativeSobolevOneNorm_zero_zero 2 U]
  simp

private theorem add_mem_ball_l93 (y : Vec d) {x : Vec d} {ρ : ℝ} (hx : x ∈ ball (0 : Vec d) ρ) :
    y + x ∈ ball y ρ := by
  show euclideanNorm (y + x - y) < ρ
  rw [add_sub_cancel_left]
  simpa [ball, sub_zero] using hx

/-- **The difference of two solutions whose fields agree on a cylinder, on a ball at a fixed
time**, AKM.txt 21815-21835 (Lemmas 8.1 and 8.2 applied to `H = P − P_{x',r}`): if
`(∂ₜ − ∇·a∇)v₁ = 0` and `(∂ₜ − ∇·b∇)v₂ = 0` in `(0, ∞) × ℝ^d` (measurable gradients `Dv₁`,
`Dv₂`), `a = b` on `B_{4R}(y)`, `(4R)² < t`, `Dvᵢ(·, t)` is the weak gradient of `vᵢ(·, t)` and
`|v₁ − v₂| ≤ M` on `B_{4R}(y) × [t − (4R)², t]`, then
`∫_{B_R(y)} |∇v₁(t, ·) − ∇v₂(t, ·)|² ≤ |B_R| (K M / R)²`. -/
theorem exists_lintegral_ball_slice_sub_le (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : CoefficientField d Λ) (v₁ v₂ : Vec d × ℝ → ℝ)
      (Dv₁ Dv₂ : Vec d × ℝ → Vec d),
      IsHalfSpaceParabolicSolution a v₁ Dv₁ → IsHalfSpaceParabolicSolution b v₂ Dv₂ →
      Measurable Dv₁ → Measurable Dv₂ →
      ∀ (t : ℝ) (y : Vec d) (R : ℝ), 0 < R → (4 * R) ^ 2 < t →
      (∀ z ∈ ball y (4 * R), a z = b z) →
      HasWeakGradient univ (fun x => v₁ (x, t)) (fun x => Dv₁ (x, t)) →
      HasWeakGradient univ (fun x => v₂ (x, t)) (fun x => Dv₂ (x, t)) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z ∈ ball y (4 * R), ∀ s ∈ Icc (t - (4 * R) ^ 2) t, |v₁ (z, s) - v₂ (z, s)| ≤ M) →
      ∫⁻ x in ball y R, ENNReal.ofReal (euclideanSq (Dv₁ (x, t) - Dv₂ (x, t))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) * (K * M / R) ^ 2) := by
  obtain ⟨C₂, hC₂, hsl⟩ := exists_lintegral_ball_slice_le_of_cylinder d Λ
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1 (d := d) hΛ hd
  refine ⟨C₂ * C₁, by positivity, ?_⟩
  intro a b v₁ v₂ Dv₁ Dv₂ hv₁ hv₂ hDm₁ hDm₂ t y R hR hRt hab hw₁ hw₂ M hM hbd
  have h4 : 4 * R = 2 * (2 * R) := by ring
  rw [h4] at hab hbd hRt
  have hR2 : 0 < 2 * R := by positivity
  have hR4 : 0 < 2 * (2 * R) := by positivity
  have hRt2 : (2 * R) ^ 2 < t := by nlinarith
  have hBm : ∀ ρ : ℝ, MeasurableSet (ball (0 : Vec d) ρ) := fun ρ =>
    (isOpen_ball (0 : Vec d) ρ).measurableSet
  have habT : ∀ ρ : ℝ, ρ ≤ 2 * (2 * R) →
      ∀ x ∈ ball (0 : Vec d) ρ, (translate y a) x = (translate y b) x := fun ρ hρ x hx =>
    hab (y + x) (add_mem_ball_l93 y (show euclideanNorm (x - 0) < 2 * (2 * R) from
      lt_of_lt_of_le hx hρ))
  -- the difference on `Q_{2R}(t, y)` (Lemma 8.2) and on `Q_{4R}(t, y)` (Lemma 8.1)
  obtain ⟨u₁, hu₁, hs₁⟩ := exists_cylinder_of_isHalfSpaceParabolicSolution a hv₁ y hR2 hRt2
  obtain ⟨u₂, hu₂, hs₂⟩ := exists_cylinder_of_isHalfSpaceParabolicSolution b hv₂ y hR2 hRt2
  obtain ⟨w₁, hw₁', hs₁'⟩ := exists_cylinder_of_isHalfSpaceParabolicSolution a hv₁ y hR4 hRt
  obtain ⟨w₂, hw₂', hs₂'⟩ := exists_cylinder_of_isHalfSpaceParabolicSolution b hv₂ y hR4 hRt
  have hsol := isParabolicSolution_subParH1 (hBm _) measurableSet_Ioc
    (habT (2 * R) (by linarith)) hs₁ hs₂
  have hsol' := isParabolicSolution_subParH1 (hBm _) measurableSet_Ioc
    (habT (2 * (2 * R)) le_rfl) hs₁' hs₂'
  have h1 := hsl (translate y a) (fun z => v₁ z - v₂ z) (fun z => Dv₁ z - Dv₂ z)
    (hDm₁.sub hDm₂) t y R hR (hasWeakGradient_sub hw₁ hw₂) (subParH1Local (hBm _) u₁ u₂)
    (fun w hw => ⟨by simp [(hu₁ w hw).1, (hu₂ w hw).1], by simp [(hu₁ w hw).2, (hu₂ w hw).2]⟩)
    hsol
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hC₂.le (Real.sqrt_nonneg _)) ?_ 2) measureReal_nonneg))
  have hc := (h81 (translate y a) (2 * R) hR2 (subParH1Local (hBm _) w₁ w₂) (fun _ => 0)
    (fun i => MemLp.zero) hsol').1
  rw [timeNegativeSobolevNorm_zero_l93, mul_zero, add_zero,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Real.sqrt_nonneg _) :
      (0 : ℝ) ≤ C₁ * (2 * R)⁻¹ *
        scalarRms volume (parabolicCylinder d (2 * (2 * R))) (subParH1Local (hBm _) w₁ w₂).toFun)]
    at hc
  have hQ2m : MeasurableSet (parabolicCylinder d (2 * R)) :=
    (isOpen_ball (0 : Vec d) (2 * R)).measurableSet.prod measurableSet_Ioc
  have hgr : vectorRms volume (parabolicCylinder d (2 * R)) (subParH1Local (hBm _) w₁ w₂).grad =
      vectorRms volume (parabolicCylinder d (2 * R))
        (fun w => Dv₁ (y + w.1, w.2 + t) - Dv₂ (y + w.1, w.2 + t)) := by
    unfold vectorRms
    congr 1
    refine setAverage_congr_fun hQ2m (Eventually.of_forall fun w hw => ?_)
    have hw' : w ∈ ball (0 : Vec d) (2 * (2 * R)) ×ˢ Icc (-(2 * (2 * R)) ^ 2) 0 :=
      ⟨show euclideanNorm (w.1 - 0) < 2 * (2 * R) from lt_of_lt_of_le hw.1 (by linarith),
        by constructor <;> nlinarith [hw.2.1, hw.2.2]⟩
    simp [(hw₁' w hw').2, (hw₂' w hw').2]
  have hfin : volume (parabolicCylinder d (2 * (2 * R))) < ⊤ := by
    rw [parabolicCylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_ball_ne_top' 0 _).lt_top measure_Ioc_lt_top
  have hsc : scalarRms volume (parabolicCylinder d (2 * (2 * R)))
      (subParH1Local (hBm _) w₁ w₂).toFun ≤ M := by
    refine scalarRms_le_of_abs_le_l93 hfin hM fun w hw => ?_
    have hwI : w ∈ ball (0 : Vec d) (2 * (2 * R)) ×ˢ Icc (-(2 * (2 * R)) ^ 2) 0 :=
      ⟨hw.1, Ioc_subset_Icc_self hw.2⟩
    rw [subParH1_toFun, (hw₁' w hwI).1, (hw₂' w hwI).1]
    exact hbd _ (add_mem_ball_l93 y hw.1) _ ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  calc C₂ * vectorRms volume (parabolicCylinder d (2 * R))
        (fun w => Dv₁ (y + w.1, w.2 + t) - Dv₂ (y + w.1, w.2 + t))
      ≤ C₂ * (C₁ * (2 * R)⁻¹ * M) := by
        rw [← hgr]
        exact mul_le_mul_of_nonneg_left (hc.trans
          (mul_le_mul_of_nonneg_left hsc (by positivity))) hC₂.le
    _ ≤ C₂ * C₁ * M / R := by
        rw [div_eq_mul_inv, mul_inv, show C₂ * (C₁ * (2⁻¹ * R⁻¹) * M) =
          (C₂ * C₁ * M * R⁻¹) * 2⁻¹ by ring]
        have : 0 ≤ C₂ * C₁ * M * R⁻¹ := by positivity
        linarith

end LocalSlice

end QSH
