import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919KernelA

/-!
# Lemma 9.19, setup (sixth part): (9.84) for `K`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 23676-23693: "by an integration by
parts—passing the parabolic operator from K̃ to P and using that P is a solution—we find that
∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K̃(t′, z) P(t + s − t′, x, z) dz dt′ = K̃(t + s, x) − ∫_{Rd} K̃(t, z) P(s, x, z) dz
= K(t + s, x, y) − ∫_{Rd} K(t, z, y)P(s, x, z) dz = ∫_t^{t+s} ∫_{Rd} (∂t − ∇z · a∇z) K(t′, z, y) P(t + s − t′, x, z) dz dt′. (9.84)"

The identity is b20 (`duhamelTwoScale_statement`, an open input) applied to the two-scale class.
Here:
* `deriv_twoScaleFirstMoment`, `twoScaleFirstMomentGrad_eq`: at positive times, `∂ₜK` and `∇ₓK` of
  the statement of Lemma 9.19 are the time derivative and the gradient of the two-scale class of
  the coefficients `A`, `B_k` of `K` (`twoScaleClassTime`, `twoScaleClassGrad`);
* `duhamel_kernel_of`: (9.84) for `K` (the outer equality) at one coefficient field, from the
  conclusion of b20 for the coefficients of `K` clamped to `[t, t + s]` (in the class by
  `kernel_isTwoScaleCoefficients`): the integrand of `lemma_9_19_statement` is interval integrable
  on `[t, t + s]` and its integral is `K(t + s, x, y) − ∫ K(t, z, y) P(s, x, z) dz`; `duhamel_kernel`:
  the same almost surely, from b20 and the heat calculus of the correctors;
* `tildeA`, `tildeB` (and their time densities): the coefficients of `K̃` (9.83); `tilde_left`,
  `tilde_right`: (9.83), `K̃(t, ·) = K(t, ·, y)` and `K̃(t + s, x) = K(t + s, x, y)`;
* `duhamel_9_84`: (9.84), the integral for `K̃` equals the integral for `K`, with the integrability
  of the integrand for `K̃` (the conclusion of b20).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

section Identify

variable (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ) (y : Vec d)

/-- **`∂ₜK` is the time derivative of the two-scale class** of the coefficients of `K`, at
positive times. -/
theorem hasDerivAt_twoScaleFirstMoment
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t' : ℝ} (ht' : 0 < t') (z : Vec d) :
    HasDerivAt (fun τ => twoScaleFirstMoment A G φ τ z y)
      (twoScaleClassTime (kernelCoeffATime A G (heatAvg φ y) h' y)
        (fun k => kernelCoeffBTime A G y k) φ t' z) t' := by
  have e : (fun τ => twoScaleFirstMoment A G φ τ z y) =
      fun τ => twoScaleClass (kernelCoeffA A G φ y) (fun k => kernelCoeffB A G y k) φ τ z :=
    funext fun τ => kernel_eq_twoScaleClass A G φ y τ z
  rw [e]
  have h0 := HasDerivAt.sum (u := Finset.univ) fun k _ =>
    (hasDerivAt_kernelCoeffB A hm k ht' z).mul_const (φ k z)
  have h0' : HasDerivAt (fun τ => ∑ k, kernelCoeffB A G y k τ z * φ k z)
      (∑ k, kernelCoeffBTime A G y k t' z * φ k z) t' := by
    convert h0 using 1
    funext τ
    simp only [Finset.sum_apply]
  exact (hasDerivAt_kernelCoeffA φ A hm hh ht' z).add h0'

theorem deriv_twoScaleFirstMoment
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t' : ℝ} (ht' : 0 < t') (z : Vec d) :
    deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' =
      twoScaleClassTime (kernelCoeffATime A G (heatAvg φ y) h' y)
        (fun k => kernelCoeffBTime A G y k) φ t' z :=
  (hasDerivAt_twoScaleFirstMoment A G φ y hm hh ht' z).deriv

/-- **`∇ₓK` (`twoScaleFirstMomentGrad`) is the gradient of the two-scale class** of the
coefficients of `K`, at positive times. -/
theorem twoScaleFirstMomentGrad_eq (Dφ : Fin d → Vec d → Vec d) {t : ℝ} (ht : 0 < t)
    (z : Vec d) :
    twoScaleFirstMomentGrad A G φ Dφ t z y =
      twoScaleClassGrad (kernelCoeffA A G φ y) (fun k => kernelCoeffB A G y k) φ Dφ t z := by
  set Qf : Vec d → ℝ := fun x' => firstMomentHeatKernel A G t x' y with hQf
  have hQd : ContDiff ℝ (⊤ : ℕ∞) Qf := by
    have e : Qf = combFun (qCoeff G y) (qFun A) y t :=
      funext fun x' => firstMomentHeatKernel_eq_combFun A G t x' y
    rw [e]
    exact contDiff_combFun (contDiffOn_qFun A) ht y
  have hBd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (kernelCoeffB A G y k t) := fun k => by
    rw [funext (kernelCoeffB_eq_combFun A G y k ht)]
    exact contDiff_combFun (fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k) ht y
  have h1 : HasFDerivAt Qf (fderiv ℝ Qf z) z :=
    (hQd.differentiable (by simp) z).hasFDerivAt
  have h2 := HasFDerivAt.sum (u := Finset.univ) fun k _ =>
    ((hBd k).differentiable (by simp) z).hasFDerivAt.const_mul (correctorHeatAverage (φ k) t y)
  have h2' : HasFDerivAt (fun z' => ∑ k, correctorHeatAverage (φ k) t y * kernelCoeffB A G y k t z')
      (∑ k, correctorHeatAverage (φ k) t y • fderiv ℝ (kernelCoeffB A G y k t) z) z := by
    convert h2 using 1
    funext z'
    simp only [Finset.sum_apply]
  have hA : HasFDerivAt (kernelCoeffA A G φ y t) (fderiv ℝ Qf z -
      ∑ k, correctorHeatAverage (φ k) t y • fderiv ℝ (kernelCoeffB A G y k t) z) z :=
    h1.sub h2'
  have hBeq : ∀ k, kernelCoeffB A G y k t = coordinateDerivative k Qf := fun k => rfl
  funext i
  simp only [twoScaleFirstMomentGrad, twoScaleClassGrad, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have gA : gradient (kernelCoeffA A G φ y t) z i = fderiv ℝ Qf z (unitVector i) -
      ∑ k, correctorHeatAverage (φ k) t y *
        fderiv ℝ (kernelCoeffB A G y k t) z (unitVector i) := by
    simp only [gradient, coordinateDerivative, hA.fderiv, _root_.sub_apply,
      FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [gA]
  simp only [← hBeq, gradient, coordinateDerivative, ← hQf]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show kernelCoeffB A G y k t z = fderiv ℝ Qf z (unitVector k) from rfl]
  ring

end Identify

/-! ## (9.84) for `K` -/

section Kernel

variable {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
  (DyG : ℝ → Vec d → Vec d → Vec d) (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)

/-- **(9.84) for `K`**, at one coefficient field: if the conclusion of b20 holds for the
coefficients of `K` clamped to `[t, t + s]` (they are in the class, `kernel_isTwoScaleCoefficients`),
then the integrand of `lemma_9_19_statement` is interval integrable on `[t, t + s]` and
`∫_t^{t+s} ∫ (∂t − ∇z · a∇z)K(t′, z, y) P(t + s − t′, x, z) dz dt′ = K(t + s, x, y) − ∫ K(t, z, y) P(s, x, z) dz`. -/
theorem duhamel_kernel_of (x y : Vec d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hD : IntervalIntegrable (fun t' => ∫ z,
          twoScaleClassTime (fun r z => kernelCoeffATime A G (heatAvg φ y) h' y
              (clampTime t (t + s) r) z)
            (fun k r z => kernelCoeffBTime A G y k (clampTime t (t + s) r) z) φ t' z *
              G (t + s - t') x z +
            dot ((a z).mulVec (twoScaleClassGrad
              (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
              (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ Dφ t' z))
              (DyG (t + s - t') x z)) volume t (t + s) ∧
        (∫ t' in t..(t + s), ∫ z,
          twoScaleClassTime (fun r z => kernelCoeffATime A G (heatAvg φ y) h' y
              (clampTime t (t + s) r) z)
            (fun k r z => kernelCoeffBTime A G y k (clampTime t (t + s) r) z) φ t' z *
              G (t + s - t') x z +
            dot ((a z).mulVec (twoScaleClassGrad
              (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
              (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ Dφ t' z))
              (DyG (t + s - t') x z)) =
          twoScaleClass (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
              (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ (t + s) x -
            ∫ z, twoScaleClass (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
              (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ t z * G s x z) :
    IntervalIntegrable (fun t' => ∫ z,
        (deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' * G (t + s - t') x z +
          dot ((a z).mulVec (twoScaleFirstMomentGrad A G φ Dφ t' z y))
            (DyG (t + s - t') x z))) volume t (t + s) ∧
      (∫ t' in t..(t + s), ∫ z,
          (deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' * G (t + s - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad A G φ Dφ t' z y))
              (DyG (t + s - t') x z))) =
        twoScaleFirstMoment A G φ (t + s) x y -
          ∫ z, twoScaleFirstMoment A G φ t z y * G s x z := by
  have hts : t ≤ t + s := by linarith
  have hc : ∀ r ∈ Icc t (t + s), clampTime t (t + s) r = r := fun r hr => clampTime_of_mem hr
  -- on `[t, t + s]` the two integrands agree
  have heq : EqOn (fun t' => ∫ z,
        twoScaleClassTime (fun r z => kernelCoeffATime A G (heatAvg φ y) h' y
            (clampTime t (t + s) r) z)
          (fun k r z => kernelCoeffBTime A G y k (clampTime t (t + s) r) z) φ t' z *
            G (t + s - t') x z +
          dot ((a z).mulVec (twoScaleClassGrad
            (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
            (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ Dφ t' z))
            (DyG (t + s - t') x z))
      (fun t' => ∫ z,
        (deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' * G (t + s - t') x z +
          dot ((a z).mulVec (twoScaleFirstMomentGrad A G φ Dφ t' z y))
            (DyG (t + s - t') x z))) (uIcc t (t + s)) := by
    intro t' ht'
    rw [uIcc_of_le hts] at ht'
    have ht'0 : 0 < t' := lt_of_lt_of_le ht ht'.1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [deriv_twoScaleFirstMoment A G φ y hm hh ht'0 z,
      twoScaleFirstMomentGrad_eq A G φ y Dφ ht'0 z]
    simp only [twoScaleClassTime, twoScaleClassGrad, hc t' ht']
  refine ⟨hD.1.congr (heq.mono uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr heq, hD.2]
  have h1 : twoScaleClass (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
      (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ (t + s) x =
        twoScaleFirstMoment A G φ (t + s) x y := by
    rw [kernel_eq_twoScaleClass]
    simp only [twoScaleClass, hc (t + s) ⟨hts, le_rfl⟩]
  have h2 : ∀ z, twoScaleClass (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
      (fun k r z => kernelCoeffB A G y k (clampTime t (t + s) r) z) φ t z =
        twoScaleFirstMoment A G φ t z y := fun z => by
    rw [kernel_eq_twoScaleClass]
    simp only [twoScaleClass, hc t ⟨le_rfl, hts⟩]
  simp only [h1, h2]

end Kernel

/-- **(9.84) for `K` from b20**: almost surely, if the potentials are continuous, then for every
`y` at which `t ↦ m(t, y)` is differentiable at positive times, every `0 < t`, `0 < s` such that
`∂ₜm(·, y)` is bounded on `[t, t + s]` (by (9.63), Lemma 9.14), and every `x`, the integrand of
`lemma_9_19_statement` is interval integrable on `[t, t + s]` and
`∫_t^{t+s} ∫ (∂t − ∇z · a∇z)K(t′, z, y) P(t + s − t′, x, z) dz dt′ = K(t + s, x, y) − ∫ K(t, z, y) P(s, x, z) dz`.
The heat averages of the potentials are differentiable in time almost surely (the heat calculus of
the correctors, `Corrector.ae_heatCalculusData`). -/
theorem duhamel_kernel (hb20 : duhamelTwoScale_statement) {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ) :
    ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) → ∀ y : Vec d,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      ∀ t s : ℝ, 0 < t → 0 < s → ∀ M : ℝ,
      (∀ r ∈ Icc t (t + s), euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ M) →
      ∀ x : Vec d,
        IntervalIntegrable (fun t' => ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))) volume t (t + s) ∧
        (∫ t' in t..(t + s), ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))) =
          twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
              (t + s) x y -
            ∫ z, twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
              t z y * G a s x z := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  filter_upwards [hb20 d hd Λ hΛ P G DxG DyG φ hG,
    ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ] with a hD hH hcont y hm t s ht hs M hmb x
  have hh := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).1
  have hh' := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).2
  have hK := kernel_isTwoScaleCoefficients (A := homogenizedMatrix P) (G := G a)
    (φ := fun k => (φ k).potential a) (y := y)
    (h' := fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) hsymm hA hΛ0 hm
    (fun k r hr => hh k r hr) (fun k r hr => hh' k r hr) ht (by linarith) hmb
  exact duhamel_kernel_of a (homogenizedMatrix P) (G a) (DyG a) (fun k => (φ k).potential a)
    (fun k => (φ k).grad a) x y hm (fun k r hr => hh k r hr) ht hs
    (hD hcont t s ht hs x _ _ _ _ hK).2

/-! ## (9.84) for `K̃` -/

section Tilde

variable (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (φ : Fin d → Vec d → ℝ) (h' : Fin d → ℝ → ℝ)
  (y : Vec d) (t s : ℝ) (x : Vec d)

/-- The coefficient `τA + (1 − τ)a₀` of `K̃` (9.83), with `A` clamped to `[t, t + s]`. -/
def tildeA : ℝ → Vec d → ℝ :=
  combo (cutoff t s) (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
    (terminalCoeffA A G φ (t + s) x y)

/-- Its time density. -/
def tildeATime : ℝ → Vec d → ℝ :=
  comboTime (cutoff t s) (cutoffDeriv t s)
    (fun r z => kernelCoeffA A G φ y (clampTime t (t + s) r) z)
    (fun r z => kernelCoeffATime A G (heatAvg φ y) h' y (clampTime t (t + s) r) z)
    (terminalCoeffA A G φ (t + s) x y)

/-- The coefficient `τB_k + (1 − τ)b₀_k` of `K̃`. -/
def tildeB (k : Fin d) : ℝ → Vec d → ℝ :=
  combo (cutoff t s) (fun r z => kernelCoeffB A G y k (clampTime t (t + s) r) z)
    (terminalCoeffB A G (t + s) x y k)

/-- Its time density. -/
def tildeBTime (k : Fin d) : ℝ → Vec d → ℝ :=
  comboTime (cutoff t s) (cutoffDeriv t s)
    (fun r z => kernelCoeffB A G y k (clampTime t (t + s) r) z)
    (fun r z => kernelCoeffBTime A G y k (clampTime t (t + s) r) z)
    (terminalCoeffB A G (t + s) x y k)

variable {t s}

/-- **`K̃(t, ·) = K(t, ·, y)`**, the first half of (9.83). -/
theorem tilde_left (hs : 0 ≤ s) (z : Vec d) :
    twoScaleClass (tildeA A G φ y t s x) (tildeB A G y t s x) φ t z =
      twoScaleFirstMoment A G φ t z y := by
  have hc : clampTime t (t + s) t = t := clampTime_of_mem ⟨le_rfl, by linarith⟩
  rw [tildeA, show tildeB A G y t s x = fun k => combo (cutoff t s)
      (fun r z => kernelCoeffB A G y k (clampTime t (t + s) r) z)
      (terminalCoeffB A G (t + s) x y k) from rfl, twoScaleClass_combo, cutoff_left,
    kernel_eq_twoScaleClass]
  simp only [twoScaleClass, hc, one_mul, sub_self, zero_mul, add_zero]

/-- **`K̃(t + s, x) = K(t + s, x, y)`**, the second half of (9.83) (for `s < 2`, `τ ≡ 1`, filled gap
L919-tau). -/
theorem tilde_right (hs : 0 ≤ s) :
    twoScaleClass (tildeA A G φ y t s x) (tildeB A G y t s x) φ (t + s) x =
      twoScaleFirstMoment A G φ (t + s) x y := by
  have hc : clampTime t (t + s) (t + s) = t + s := clampTime_of_mem ⟨by linarith, le_rfl⟩
  rw [tildeA, show tildeB A G y t s x = fun k => combo (cutoff t s)
      (fun r z => kernelCoeffB A G y k (clampTime t (t + s) r) z)
      (terminalCoeffB A G (t + s) x y k) from rfl, twoScaleClass_combo]
  by_cases h2 : 2 ≤ s
  · rw [cutoff_right h2, ← terminalExpansion_eq_twoScaleClass, terminalExpansion_self]
    ring
  · have h1 : cutoff t s (t + s) = 1 := by unfold cutoff; simp [h2]
    rw [h1, kernel_eq_twoScaleClass]
    simp only [twoScaleClass, hc, one_mul, sub_self, zero_mul, add_zero]

end Tilde

/-- **(9.84)**, AKM.txt 23676-23693, almost surely: for continuous potentials, every `y` at which
`t ↦ m(t, y)` is differentiable at positive times, `0 < t`, `0 < s` with `∂ₜm(·, y)` bounded on
`[t, t + s]`, and every `x`: the integrand of b20 for `K̃` (9.83) is integrable in `z` at every
`t′ ∈ [t, t + s)` and interval integrable in `t′`, and
`∫_t^{t+s} ∫ (∂t − ∇z · a∇z)K̃(t′, z)P(t + s − t′, x, z) dz dt′
  = ∫_t^{t+s} ∫ (∂t − ∇z · a∇z)K(t′, z, y)P(t + s − t′, x, z) dz dt′`
(both sides in the weak form of `lemma_9_19_statement`), both being
`K(t + s, x, y) − ∫ K(t, z, y)P(s, x, z) dz` by b20 and (9.83). -/
theorem duhamel_9_84 (hb20 : duhamelTwoScale_statement) {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ) :
    ∀ᵐ a ∂P, (∀ k : Fin d, Continuous ((φ k).potential a)) → ∀ y : Vec d,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      ∀ t s : ℝ, 0 < t → 0 < s → ∀ M : ℝ,
      (∀ r ∈ Icc t (t + s), euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) r) ≤ M) →
      ∀ x : Vec d,
        (∀ t' ∈ Ico t (t + s), Integrable (fun z =>
            twoScaleClassTime
                (tildeATime (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                  (fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) y t s x)
                (tildeBTime (homogenizedMatrix P) (G a) y t s x)
                (fun k => (φ k).potential a) t' z * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleClassGrad
                  (tildeA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y t s x)
                  (tildeB (homogenizedMatrix P) (G a) y t s x)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z))
                (DyG a (t + s - t') x z))) ∧
        IntervalIntegrable (fun t' => ∫ z,
            twoScaleClassTime
                (tildeATime (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                  (fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) y t s x)
                (tildeBTime (homogenizedMatrix P) (G a) y t s x)
                (fun k => (φ k).potential a) t' z * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleClassGrad
                  (tildeA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y t s x)
                  (tildeB (homogenizedMatrix P) (G a) y t s x)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z))
                (DyG a (t + s - t') x z)) volume t (t + s) ∧
        (∫ t' in t..(t + s), ∫ z,
            twoScaleClassTime
                (tildeATime (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                  (fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) y t s x)
                (tildeBTime (homogenizedMatrix P) (G a) y t s x)
                (fun k => (φ k).potential a) t' z * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleClassGrad
                  (tildeA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y t s x)
                  (tildeB (homogenizedMatrix P) (G a) y t s x)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z))
                (DyG a (t + s - t') x z)) =
          ∫ t' in t..(t + s), ∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z)) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  filter_upwards [hb20 d hd Λ hΛ P G DxG DyG φ hG,
    ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ,
    duhamel_kernel hb20 hd hΛ P G DxG DyG φ hG hsymm hA]
    with a hD hH hK hcont y hm t s ht hs M hmb x
  have hh := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).1
  have hh' := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).2
  have hC := combo_isTwoScaleCoefficients (A := homogenizedMatrix P) (G := G a)
    (φ := fun k => (φ k).potential a) (y := y)
    (h' := fun k r => heatAverageTimeDeriv ((φ k).potential a) r y) hsymm hA hΛ0 hm
    (fun k r hr => hh k r hr) (fun k r hr => hh' k r hr) ht (by linarith) hmb t s (t + s) x
  obtain ⟨c1, c2, c3⟩ := hD hcont t s ht hs x _ _ _ _ hC
  refine ⟨c1, c2, ?_⟩
  refine c3.trans ?_
  change twoScaleClass
      (tildeA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y t s x)
      (tildeB (homogenizedMatrix P) (G a) y t s x) (fun k => (φ k).potential a) (t + s) x -
    ∫ z, twoScaleClass
      (tildeA (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) y t s x)
      (tildeB (homogenizedMatrix P) (G a) y t s x) (fun k => (φ k).potential a) t z *
        G a s x z = _
  rw [tilde_right _ _ _ _ _ hs.le, (hK hcont y hm t s ht hs M hmb x).2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [tilde_left _ _ _ _ _ hs.le]

end Lemma919

end QSH
