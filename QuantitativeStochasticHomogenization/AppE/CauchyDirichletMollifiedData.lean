import QuantitativeStochasticHomogenization.AppE.CauchyDirichletMollified
import EllipticRegularity.Parabolic.Cauchy.Lions.MollifiedEnergyData

/-!
# The Cauchy–Dirichlet problem on `U`: energy data of the interior mollified field

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), continuing `AppE/CauchyDirichletMollified.lean`. For the Lions pair `u` over the tests
of an open set `U` (`DomainRepresents`), a scale `ε > 0` and the interior set
`U_ε := {x | Metric.closedBall x ε ⊆ U}` (sup norm), the representative `w` of the
mollification `u_ε` supplies the hypotheses of the abstract energy identity
`PDE.Parabolic.Energy.Data` on every compact `K` with `cthickening (δ0 + ε) K ⊆ U`
(`exists_domain_mollified_energyData`). Copies of the library's
`exists_cauchy_mollified_kernel_time_representative`, `cauchyMollifiedRepresentative_hslice`,
`cauchyMollifiedRepresentative_hwg` and `exists_cauchy_mollified_energyData`
(`PDE.Parabolic.Lions`), with `DomainRepresents` and centers whose kernels are tests of `U`:

* `cauchyDoubleKernelTest_tsupport_subset`: `k_ε * k_δ(x - ·)` is supported in
  `closedBall x (δ + ε)`;
* `exists_domain_kernel_time_representative`: for `closedBall x (δ + ε) ⊆ U`, the pairing
  `t ↦ ∫ k_δ(x - y) w(y, t) dy` is continuous on `[s, T]` with increments given by the flux;
* `domain_mollified_hslice`: the mollified time-slice identity on the collar `cthickening δ0 K`;
* `exists_domain_mollified_energyData`: the energy data, with `u = w`, `Du = (∇u)_ε`,
  `G = (a∇u)_ε`, a given cutoff `φ`, and `|w| ≤ B` on `U_ε × [s, T]`.
-/

open MeasureTheory Set Metric

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (ParCoeffField IsParabolicCoeff vecDot matVecMul spaceGradC1 basisVec)
open PDE.Parabolic.Energy (kern mollT)

variable {d : ℕ}

/-- The twice-mollified kernel test `k_ε * k_δ(x - ·)` vanishes outside the closed ball of radius
`δ + ε` around `x`. -/
theorem cauchyDoubleKernelTest_tsupport_subset {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (x : Vec d) : tsupport (cauchyDoubleKernelTest δ ε x) ⊆ closedBall x (δ + ε) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  by_contra hxy
  apply hy
  unfold cauchyDoubleKernelTest
  apply PDE.Parabolic.Energy.moll_eq_zero hε
  intro z hz
  simp only [cauchyKernelTest]
  apply PDE.Parabolic.Energy.kern_eq_zero_of_lt_norm hδ
  rw [mem_closedBall, not_le, dist_eq_norm] at hxy
  have htri := norm_sub_le_norm_sub_add_norm_sub y z x
  rw [norm_sub_rev x z]
  linarith

/-- The kernel pairing `t ↦ ∫ k_δ(x - y) w(y, t) dy` is continuous when `w` has continuous time
sections and is bounded on `closedBall x δ`. -/
private theorem kernelPairing_continuousOn {s T δ : ℝ} {w : Vec d × ℝ → ℝ}
    (hwm : Measurable w) (hwcont : ∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hδ : 0 < δ) (x : Vec d) {B : ℝ}
    (hwB : ∀ y ∈ closedBall x δ, ∀ t ∈ Icc s T, |w (y, t)| ≤ B) :
    ContinuousOn (fun t => ∫ y, kern δ (x - y) * w (y, t)) (Icc s T) := by
  have hkcont : Continuous (fun y : Vec d => kern δ (x - y)) :=
    (PDE.Parabolic.Energy.kern_continuous δ).comp (continuous_const.sub continuous_id)
  have hkint : Integrable (fun y : Vec d => kern δ (x - y)) volume :=
    hkcont.integrable_of_hasCompactSupport (cauchyKernelTest_hasCompactSupport hδ x)
  apply continuousOn_of_dominated (bound := fun y => B * ‖kern δ (x - y)‖)
  · intro t _
    exact hkcont.aestronglyMeasurable.mul
      (hwm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro t ht
    filter_upwards [] with y
    by_cases hy : y ∈ closedBall x δ
    · rw [norm_mul, Real.norm_eq_abs (w (y, t))]
      exact (mul_le_mul_of_nonneg_left (hwB y hy t ht) (norm_nonneg _)).trans_eq
        (mul_comm _ _)
    · rw [PDE.Parabolic.Energy.kern_eq_zero_of_lt_norm hδ
        (PDE.Parabolic.Energy.lt_norm_of_notMem_closedBall hy)]
      simp
  · exact hkint.norm.const_mul B
  · filter_upwards [] with y
    exact continuousOn_const.mul (hwcont y)

/-- At almost every time the kernel pairing of `w` is the Lions pairing with the twice-mollified
kernel, when `w = u_ε` almost everywhere on `U_ε × [s, T]` and `closedBall x δ ⊆ U_ε`. -/
private theorem kernelPairing_ae_eq_doubleKernel {U : Set (Vec d)} (hU : IsOpen U)
    {s T δ ε : ℝ} {u : CauchyX d s T} {w : Vec d × ℝ → ℝ}
    (hwae : ∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
      w z = mollT ε univ (cauchyEnergyValue u) z)
    (hδ : 0 < δ) (hε : 0 < ε) {x : Vec d} (hball : closedBall x δ ⊆ interiorSet U ε) :
    (fun t => ∫ y, kern δ (x - y) * w (y, t)) =ᵐ[volume.restrict (Icc s T)]
      cauchyValuePairing u (cauchyDoubleKernelTest δ ε x) := by
  have hSm : MeasurableSet (interiorSet U ε) := measurableSet_interiorSet hU hε.le
  have hprod : ∀ᵐ z ∂((volume.restrict (interiorSet U ε)).prod (volume.restrict (Icc s T))),
      w z = mollT ε univ (cauchyEnergyValue u) z := by
    rw [← PDE.Parabolic.Energy.volume_restrict_prod]
    exact hwae
  have htime := PDE.Parabolic.Energy.ae_ae_swap hprod
  have hslice := cauchyEnergyValue_ae_sliceMemLp u
  have hkcont : Continuous (cauchyKernelTest δ x) :=
    (PDE.Parabolic.Energy.kern_continuous δ).comp (continuous_const.sub continuous_id)
  filter_upwards [htime, hslice] with t hwt hraw
  have hrawLoc : LocallyIntegrable (fun y : Vec d => cauchyEnergyValue u (y, t)) volume :=
    hraw.locallyIntegrable (by norm_num)
  have hwt' := (ae_restrict_iff' hSm).1 hwt
  have hleft : ∫ y, kern δ (x - y) * w (y, t) =
      ∫ y, PDE.wholeSpaceMollify ε (fun q => cauchyEnergyValue u (q, t)) y *
        cauchyKernelTest δ x y := by
    apply integral_congr_ae
    filter_upwards [hwt'] with y hy
    by_cases hyb : y ∈ closedBall x δ
    · have hmoll : mollT ε univ (cauchyEnergyValue u) (y, t) =
          PDE.wholeSpaceMollify ε (fun q => cauchyEnergyValue u (q, t)) y := by
        simp [PDE.Parabolic.Energy.mollT]
      rw [hy (hball hyb), hmoll]
      simp only [cauchyKernelTest]
      ring
    · have hk := PDE.Parabolic.Energy.kern_eq_zero_of_lt_norm hδ
        (PDE.Parabolic.Energy.lt_norm_of_notMem_closedBall hyb)
      simp only [cauchyKernelTest, hk, zero_mul, mul_zero]
  rw [hleft, wholeSpaceMollify_pairing hε hrawLoc hkcont
    (cauchyKernelTest_hasCompactSupport hδ x), cauchyValuePairing, cauchyDoubleKernelTest]

/-- Copy of the library's private `doubleKernelFluxPairing_ae`: the flux pairing with the
twice-mollified kernel is the pairing of the mollified flux with `∇k_δ(x - ·)`. -/
private theorem domain_doubleKernelFluxPairing_ae {s T δ ε : ℝ} {Q : Vec d × ℝ → Vec d}
    (hQ : IsSlabFlux s T Q) (hδ : 0 < δ) (hε : 0 < ε) (x : Vec d) :
    -fieldPairing Q (cauchyDoubleKernelTest δ ε x) =ᵐ[volume.restrict (Icc s T)]
      fun t => ∑ i : Fin d, ∫ y,
        PDE.wholeSpaceMollify ε
          (fun q => Q (q, t) i) y *
          fderiv ℝ (kern δ) (x - y) (basisVec i) := by
  have hψ : ContDiff ℝ 1 (cauchyDoubleKernelTest δ ε x) :=
    (cauchyDoubleKernelTest_contDiff hε x).of_le (by norm_num)
  have hψc : HasCompactSupport (cauchyDoubleKernelTest δ ε x) :=
    cauchyDoubleKernelTest_hasCompactSupport hδ hε x
  have hslice := hQ.ae_sliceMemLp
  have hgradCont (i : Fin d) : Continuous fun y : Vec d =>
      fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgradComp (i : Fin d) : HasCompactSupport (fun y : Vec d =>
      fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i)) :=
    (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) (by simp)
  filter_upwards [hslice] with t ht
  let F : Fin d → Vec d → ℝ := fun i y =>
    Q (y, t) i
  have hterm (i : Fin d) : Integrable
      (fun y : Vec d => F i y * fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i)) volume :=
    (ht i).integrable_mul ((hgradCont i).memLp_of_hasCompactSupport (p := 2) (hgradComp i))
  have hpair (i : Fin d) :
      ∫ y, PDE.wholeSpaceMollify ε (F i) y * fderiv ℝ (kern δ) (x - y) (basisVec i) =
        -∫ y, F i y * fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i) := by
    simpa [F] using wholeSpaceMollify_kernelDerivative_pairing hδ hε
      ((ht i).locallyIntegrable (by norm_num)) x i
  have hsum : fieldPairing Q (cauchyDoubleKernelTest δ ε x) t =
      ∑ i : Fin d, ∫ y, F i y * fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i) := by
    rw [fieldPairing]
    calc
      ∫ y, vecDot (Q (y, t))
          (spaceGradC1 (cauchyDoubleKernelTest δ ε x) y) =
          ∫ y, ∑ i : Fin d, F i y *
            fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i) := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp [vecDot, F, spaceGradC1]
      _ = ∑ i : Fin d, ∫ y, F i y *
          fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i) :=
        integral_finsetSum _ fun i _ => hterm i
  calc
    -fieldPairing Q (cauchyDoubleKernelTest δ ε x) t =
        -∑ i : Fin d, ∫ y, F i y *
          fderiv ℝ (cauchyDoubleKernelTest δ ε x) y (basisVec i) := by rw [hsum]
    _ = ∑ i : Fin d, ∫ y, PDE.wholeSpaceMollify ε (F i) y *
          fderiv ℝ (kern δ) (x - y) (basisVec i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hpair i]

/-- **The kernel pairing of the interior representative in time** (copy of
`exists_cauchy_mollified_kernel_time_representative` with `DomainRepresents`): if `w = u_ε`
almost everywhere on `U_ε × [s, T]`, `w` has continuous time sections and is bounded on
`U_ε × [s, T]`, and `closedBall x (δ + ε) ⊆ U`, then `t ↦ ∫ k_δ(x - y) w(y, t) dy` is continuous on
`[s, T]`, with increments `∫_p^q Σ_i ∫ (a∇u)_ε,i ∂_i k_δ(x - ·)`. -/
theorem exists_domain_kernel_time_representative_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T δ ε : ℝ} (hsT : s < T)
    (hδ : 0 < δ) (hε : 0 < ε)
    (f : Vec d → ℝ) (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) (w : Vec d × ℝ → ℝ) (hwm : Measurable w)
    (hwcont : ∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hwae : ∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
      w z = mollT ε univ (cauchyEnergyValue u) z)
    {B : ℝ} (hwB : ∀ x ∈ interiorSet U ε, ∀ t ∈ Icc s T, |w (x, t)| ≤ B)
    {x : Vec d} (hx : closedBall x (δ + ε) ⊆ U) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc s T) ∧
      (∀ t ∈ Icc s T, (∫ y, kern δ (x - y) * w (y, t)) = v t) ∧
      ∀ p ∈ Icc s T, ∀ q ∈ Icc s T,
        v q - v p = ∫ t in p..q, ∑ i : Fin d, ∫ y,
          PDE.wholeSpaceMollify ε
            (fun z => Q (z, t) i) y *
            fderiv ℝ (kern δ) (x - y) (basisVec i) := by
  have hball : closedBall x δ ⊆ interiorSet U ε := by
    intro y hy
    show closedBall y ε ⊆ U
    intro z hz
    apply hx
    rw [mem_closedBall] at hy hz ⊢
    linarith [dist_triangle z y x]
  obtain ⟨v, hvcont, hvae, -, hvinc⟩ :=
    exists_domain_scalar_pairing_representative_flux U hsT f u hQ hid
      (cauchyDoubleKernelTest δ ε x)
      ((cauchyDoubleKernelTest_contDiff hε x).of_le (by norm_num))
      (cauchyDoubleKernelTest_hasCompactSupport hδ hε x)
      ((cauchyDoubleKernelTest_tsupport_subset hδ hε x).trans hx)
  have hAcont := kernelPairing_continuousOn hwm hwcont hδ x
    (fun y hy t ht => hwB y (hball hy) t ht)
  have hAev := (kernelPairing_ae_eq_doubleKernel hU hwae hδ hε hball).trans hvae
  have hEqOn := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hAev hAcont hvcont
  refine ⟨v, hvcont, fun t ht => hEqOn ht, ?_⟩
  intro p hp q hq
  have hflux' := (ae_restrict_iff' measurableSet_Icc).1
    (domain_doubleKernelFluxPairing_ae hQ hδ hε x)
  rw [hvinc p hp q hq]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hflux'] with t ht htu
  have htu' : t ∈ Icc s T := by
    rcases mem_uIoc.mp htu with ⟨hpt, htq⟩ | ⟨hqt, htp⟩
    · exact ⟨hp.1.trans hpt.le, htq.trans hq.2⟩
    · exact ⟨hq.1.trans hqt.le, htp.trans hp.2⟩
  exact ht htu'

/-- The source-free case `Q = a∇u` of `exists_domain_kernel_time_representative_flux`. -/
theorem exists_domain_kernel_time_representative {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T δ ε : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (hδ : 0 < δ) (hε : 0 < ε)
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) (w : Vec d × ℝ → ℝ) (hwm : Measurable w)
    (hwcont : ∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hwae : ∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
      w z = mollT ε univ (cauchyEnergyValue u) z)
    {B : ℝ} (hwB : ∀ x ∈ interiorSet U ε, ∀ t ∈ Icc s T, |w (x, t)| ≤ B)
    {x : Vec d} (hx : closedBall x (δ + ε) ⊆ U) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc s T) ∧
      (∀ t ∈ Icc s T, (∫ y, kern δ (x - y) * w (y, t)) = v t) ∧
      ∀ p ∈ Icc s T, ∀ q ∈ Icc s T,
        v q - v p = ∫ t in p..q, ∑ i : Fin d, ∫ y,
          PDE.wholeSpaceMollify ε
            (fun z => matVecMul (A (z, t)) (cauchyEnergyGradient u (z, t)) i) y *
            fderiv ℝ (kern δ) (x - y) (basisVec i) :=
  exists_domain_kernel_time_representative_flux hU hsT hδ hε f u (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity w hwm hwcont hwae hwB hx

/-- **The mollified time-slice identity on the collar** (copy of
`cauchyMollifiedRepresentative_hslice` with `DomainRepresents`): for `x ∈ K`, `δ ≤ δ0` and
`cthickening (δ0 + ε) K ⊆ U`, the increment of `∫_{K1} k_δ(x - y) w(y, ·) dy` over `[p, q]` is
`∫_{K1 × (p, q]} Σ_i G_i ∂_i k_δ(x - ·)`, `K1 = cthickening δ0 K`, `G = (a∇u)_ε`. -/
theorem domain_mollified_hslice_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T δ ε : ℝ} (hsT : s < T)
    (hδ : 0 < δ) (hε : 0 < ε)
    (f : Vec d → ℝ) (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {K : Set (Vec d)} (hK : IsCompact K) {δ0 : ℝ}
    (hKU : cthickening (δ0 + ε) K ⊆ U) (w : Vec d × ℝ → ℝ) (G : Vec d × ℝ → Vec d)
    (hwm : Measurable w) (hwcont : ∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hwae : ∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
      w z = mollT ε univ (cauchyEnergyValue u) z)
    {B : ℝ} (hwB : ∀ x ∈ interiorSet U ε, ∀ t ∈ Icc s T, |w (x, t)| ≤ B)
    (hGmem : ∀ i, MemLp (fun z => G z i) 2 (slabMeasure d s T))
    (hGae : ∀ i, ∀ᵐ z ∂(slabMeasure d s T),
      G z i = mollT ε univ (fun z => Q z i) z)
    {p q : ℝ} (hp : s ≤ p) (hpq : p ≤ q) (hq : q ≤ T) (hδδ : δ ≤ δ0) :
    ∀ x ∈ K,
      (∫ y in cthickening δ0 K, kern δ (x - y) * w (y, q)) -
        ∫ y in cthickening δ0 K, kern δ (x - y) * w (y, p) =
      ∫ z in cthickening δ0 K ×ˢ Ioc p q,
        ∑ i, G z i * fderiv ℝ (kern δ) (x - z.1) (basisVec i) := by
  intro x hx
  set K1 : Set (Vec d) := cthickening δ0 K
  have hK1 : IsCompact K1 := hK.cthickening
  have hK1m : MeasurableSet K1 := hK1.measurableSet
  have hxball : closedBall x δ ⊆ K1 :=
    (closedBall_subset_cthickening hx δ).trans (cthickening_mono hδδ K)
  have hxU : closedBall x (δ + ε) ⊆ U :=
    ((closedBall_subset_cthickening hx (δ + ε)).trans
      (cthickening_mono (by linarith) K)).trans hKU
  obtain ⟨v, -, hvpair, hvinc⟩ :=
    exists_domain_kernel_time_representative_flux hU hsT hδ hε f u hQ hid w hwm hwcont hwae
      hwB hxU
  have hcollar (r : ℝ) : (∫ y, kern δ (x - y) * w (y, r)) =
      ∫ y in K1, kern δ (x - y) * w (y, r) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K1)
      (f := fun y => kern δ (x - y) * w (y, r)) (fun y hy => ?_)).symm
    have hyball : y ∉ closedBall x δ := fun h => hy (hxball h)
    simp [PDE.Parabolic.Energy.kern_eq_zero_of_lt_norm hδ
      (PDE.Parabolic.Energy.lt_norm_of_notMem_closedBall hyball)]
  have hmeasure : (volume : Measure (Vec d)).prod (volume.restrict (Icc s T)) =
      slabMeasure d s T := (slabMeasure_eq_prod s T).symm
  have hkernelSupport (i : Fin d) (y : Vec d) (hy : y ∉ K1) :
      fderiv ℝ (kern δ) (x - y) (basisVec i) = 0 := by
    have hyball : y ∉ closedBall x δ := fun hy' => hy (hxball hy')
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
      (PDE.Parabolic.Energy.fderiv_kern_eq_zero_of_lt_norm hδ
        (PDE.Parabolic.Energy.lt_norm_of_notMem_closedBall hyball))
  have htimePair (i : Fin d) : ∀ᵐ t ∂(volume.restrict (Icc s T)),
      (∫ y, PDE.wholeSpaceMollify ε
          (fun z : Vec d => Q (z, t) i) y *
            fderiv ℝ (kern δ) (x - y) (basisVec i)) =
        ∫ y in K1, G (y, t) i * fderiv ℝ (kern δ) (x - y) (basisVec i) := by
    have hGprod : ∀ᵐ z ∂((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))),
        G z i = mollT ε univ (fun z => Q z i) z := by
      rw [hmeasure]
      exact hGae i
    filter_upwards [PDE.Parabolic.Energy.ae_ae_swap hGprod] with t ht
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K1)
      (f := fun y => PDE.wholeSpaceMollify ε
        (fun z : Vec d => Q (z, t) i) y *
          fderiv ℝ (kern δ) (x - y) (basisVec i))
      (fun y hy => by simp [hkernelSupport i y hy])]
    have htK : ∀ᵐ y ∂(volume.restrict K1),
        G (y, t) i = mollT ε univ
          (fun z => Q z i) (y, t) :=
      (ae_restrict_iff' hK1m).2 (ht.mono fun y hy => fun _ => hy)
    apply MeasureTheory.integral_congr_ae
    filter_upwards [htK] with y hy
    rw [hy]
    simp [PDE.Parabolic.Energy.mollT]
  have htimePairAll : ∀ᵐ t ∂(volume.restrict (Icc s T)), ∀ i : Fin d,
      (∫ y, PDE.wholeSpaceMollify ε
          (fun z : Vec d => Q (z, t) i) y *
            fderiv ℝ (kern δ) (x - y) (basisVec i)) =
        ∫ y in K1, G (y, t) i * fderiv ℝ (kern δ) (x - y) (basisVec i) := by
    rw [ae_all_iff]
    exact htimePair
  have hIoc : Ioc p q ⊆ Icc s T := fun t ht => ⟨hp.trans ht.1.le, ht.2.trans hq⟩
  have hrestrict : volume.restrict (K1 ×ˢ Ioc p q) ≤ slabMeasure d s T :=
    Measure.restrict_mono (prod_mono (subset_univ _) hIoc) le_rfl
  have : IsFiniteMeasure (volume.restrict (K1 ×ˢ Ioc p q)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hK1.measure_lt_top (by simp)⟩
  let H : Vec d × ℝ → ℝ := fun z => ∑ i : Fin d,
    G z i * fderiv ℝ (kern δ) (x - z.1) (basisVec i)
  have hHi : ∀ i : Fin d, Integrable (fun z : Vec d × ℝ =>
      G z i * fderiv ℝ (kern δ) (x - z.1) (basisVec i)) (volume.restrict (K1 ×ˢ Ioc p q)) := by
    intro i
    have hGint := ((hGmem i).mono_measure hrestrict).integrable (by norm_num)
    have hkcont : Continuous (fun z : Vec d × ℝ =>
        fderiv ℝ (kern δ) (x - z.1) (basisVec i)) :=
      (PDE.Parabolic.Energy.kern_fderiv_continuous δ (basisVec i)).comp
        (continuous_const.sub continuous_fst)
    obtain ⟨C, hC⟩ := PDE.Parabolic.Energy.kern_fderiv_bound hδ (basisVec i)
    have hbound : ∀ᵐ z ∂(volume.restrict (K1 ×ˢ Ioc p q)),
        ‖fderiv ℝ (kern δ) (x - z.1) (basisVec i)‖ ≤ max C 0 := by
      filter_upwards [] with z
      rw [Real.norm_eq_abs]
      exact (hC (x - z.1)).trans (le_max_left _ _)
    exact (hGint.mul_bdd hkcont.aestronglyMeasurable (c := max C 0) hbound).congr
      (Filter.Eventually.of_forall fun z => by ring)
  have hHint : Integrable H (volume.restrict (K1 ×ˢ Ioc p q)) :=
    integrable_finsetSum _ fun i _ => hHi i
  have hFub := PDE.Parabolic.WeakSlice.integral_prod_slices (hHint : IntegrableOn H _ volume)
  have hsliceInt : ∀ᵐ t ∂(volume.restrict (Ioc p q)), ∀ i : Fin d,
      Integrable (fun y : Vec d => G (y, t) i * fderiv ℝ (kern δ) (x - y) (basisVec i))
        (volume.restrict K1) := by
    rw [ae_all_iff]
    intro i
    have hprod : Integrable
        (fun z : Vec d × ℝ => G z i * fderiv ℝ (kern δ) (x - z.1) (basisVec i))
        ((volume.restrict K1).prod (volume.restrict (Ioc p q))) := by
      rw [← PDE.Parabolic.Energy.volume_restrict_prod]
      exact hHi i
    exact hprod.prod_left_ae
  have htimePairSummed : ∀ᵐ t ∂(volume.restrict (Ioc p q)),
      (∑ i : Fin d, ∫ y,
          PDE.wholeSpaceMollify ε
            (fun z : Vec d => Q (z, t) i) y *
            fderiv ℝ (kern δ) (x - y) (basisVec i)) =
        ∫ y in K1, H (y, t) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hIoc htimePairAll, hsliceInt]
      with t ht hs
    rw [Finset.sum_congr rfl fun i _ => ht i]
    exact (integral_finsetSum Finset.univ fun i _ => hs i).symm
  have htimeEq :
      (∫ t in p..q, ∑ i : Fin d, ∫ y,
          PDE.wholeSpaceMollify ε
            (fun z : Vec d => Q (z, t) i) y *
            fderiv ℝ (kern δ) (x - y) (basisVec i)) =
        ∫ z in K1 ×ˢ Ioc p q, H z := by
    rw [intervalIntegral.integral_of_le hpq, hFub.2]
    exact MeasureTheory.integral_congr_ae htimePairSummed
  rw [← hcollar q, ← hcollar p, hvpair q ⟨hp.trans hpq, hq⟩, hvpair p ⟨hp, hpq.trans hq⟩,
    hvinc p ⟨hp, hpq.trans hq⟩ q ⟨hp.trans hpq, hq⟩, htimeEq]

/-- The source-free case `Q = a∇u` of `domain_mollified_hslice_flux`. -/
theorem domain_mollified_hslice {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T δ ε : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (hδ : 0 < δ) (hε : 0 < ε)
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) {K : Set (Vec d)} (hK : IsCompact K) {δ0 : ℝ}
    (hKU : cthickening (δ0 + ε) K ⊆ U) (w : Vec d × ℝ → ℝ) (G : Vec d × ℝ → Vec d)
    (hwm : Measurable w) (hwcont : ∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hwae : ∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
      w z = mollT ε univ (cauchyEnergyValue u) z)
    {B : ℝ} (hwB : ∀ x ∈ interiorSet U ε, ∀ t ∈ Icc s T, |w (x, t)| ≤ B)
    (hGmem : ∀ i, MemLp (fun z => G z i) 2 (slabMeasure d s T))
    (hGae : ∀ i, ∀ᵐ z ∂(slabMeasure d s T),
      G z i = mollT ε univ (fun z => matVecMul (A z) (cauchyEnergyGradient u z) i) z)
    {p q : ℝ} (hp : s ≤ p) (hpq : p ≤ q) (hq : q ≤ T) (hδδ : δ ≤ δ0) :
    ∀ x ∈ K,
      (∫ y in cthickening δ0 K, kern δ (x - y) * w (y, q)) -
        ∫ y in cthickening δ0 K, kern δ (x - y) * w (y, p) =
      ∫ z in cthickening δ0 K ×ˢ Ioc p q,
        ∑ i, G z i * fderiv ℝ (kern δ) (x - z.1) (basisVec i) :=
  domain_mollified_hslice_flux hU hsT hδ hε f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hK
      hKU w G hwm hwcont hwae hwB hGmem hGae hp hpq hq hδδ

/-- The weak-gradient identity of a whole-space slice, tested with `k_a(x - ·)` and written on a
collar `K1 ⊇ closedBall x a` (copy of `PDE.Parabolic.Energy.weakGrad_identity` for plain
functions on `univ`); `h` is the weak-gradient identity tested with `ζ = k_a(x - ·)`. -/
private theorem weakGrad_identity_univ {F : Vec d → ℝ} {g : Vec d → Vec d} {a' : ℝ}
    {x : Vec d} {i : Fin d}
    (h : ∫ y in (univ : Set (Vec d)),
        F y * fderiv ℝ (PDE.Parabolic.Energy.zeta a' x) y (basisVec i) =
      -∫ y in (univ : Set (Vec d)), g y i * PDE.Parabolic.Energy.zeta a' x y)
    {K1 : Set (Vec d)} (hK1m : MeasurableSet K1) (ha' : 0 < a')
    (hball : closedBall x a' ⊆ K1) :
    ∫ y in K1, fderiv ℝ (kern a') (x - y) (basisVec i) * F y =
      ∫ y in K1, kern a' (x - y) * g y i := by
  have h1 : ∫ y in univ, F y * fderiv ℝ (PDE.Parabolic.Energy.zeta a' x) y (basisVec i) =
      -∫ y in K1, fderiv ℝ (kern a') (x - y) (basisVec i) * F y := by
    have hpt : ∀ y, F y * fderiv ℝ (PDE.Parabolic.Energy.zeta a' x) y (basisVec i) =
        -(fderiv ℝ (kern a') (x - y) (basisVec i) * F y) := fun y => by
      rw [PDE.Parabolic.Energy.fderiv_zeta]
      ring
    simp only [hpt, integral_neg]
    congr 1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ K1)]
    intro y hy
    have hyb : y ∉ closedBall x a' := fun hb => hy.2 (hball hb)
    simp [PDE.Parabolic.Energy.fderiv_kern_eq_zero_of_lt_norm ha'
      (PDE.Parabolic.Energy.lt_norm_of_notMem_closedBall hyb)]
  have h2 : ∫ y in univ, g y i * PDE.Parabolic.Energy.zeta a' x y =
      ∫ y in K1, kern a' (x - y) * g y i :=
    PDE.Parabolic.Energy.setIntegral_pairing ha' hball isOpen_univ hK1m (subset_univ K1)
      (fun y => g y i)
  rw [h1, h2] at h
  linarith

/-- Copy of the library's private `cauchyEnergyGradient_coord_stronglyMeasurable`. -/
private theorem energyGradient_coord_stronglyMeasurable {s T : ℝ} (u : CauchyX d s T)
    (i : Fin d) : StronglyMeasurable (fun z => cauchyEnergyGradient u z i) := by
  let L : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hbase : StronglyMeasurable (fun z => L (u z)) :=
    L.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)
  have hw : StronglyMeasurable (fun z : Vec d × ℝ => cauchyWeight (s := s) z) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (continuous_snd.sub continuous_const).stronglyMeasurable
  change StronglyMeasurable (fun z => cauchyWeight (s := s) z * L (u z))
  exact hw.mul hbase

/-- **Energy data of the interior mollified field on compacts of `U`** (copy of
`exists_cauchy_mollified_energyData` with `DomainRepresents`): one representative `w` of `u_ε`,
measurable, with continuous time sections, equal to `u_ε` almost everywhere on `U_ε × [s, T]`,
with initial values `∫ f k_ε(x - ·)` and bounded on `U_ε × [s, T]`, gives the abstract energy data
on every compact `K` with `cthickening (δ0 + ε) K ⊆ U`, every `t ∈ (s, T]` and every cutoff `φ`
vanishing on the collar outside `K`, with `u = w`, `Du = (∇u)_ε` and `G = (a∇u)_ε` almost
everywhere. -/
theorem exists_domain_mollified_energyData_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T ε : ℝ} (hsT : s < T)
    (hε : 0 < ε) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : PDE.Parabolic.Lions.CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) :
    ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
        w z = mollT ε univ (cauchyEnergyValue u) z) ∧
      (∀ x ∈ interiorSet U ε, w (x, s) = ∫ y, f y * cauchyKernelTest ε x y) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ interiorSet U ε, ∀ t ∈ Icc s T, |w (x, t)| ≤ B) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ δ0 : ℝ, 0 < δ0 → δ0 ≤ 1 →
        cthickening (δ0 + ε) K ⊆ U → ∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ →
        ∀ t : ℝ, s < t → t ≤ T →
        (∀ x τ, τ ∈ Icc s t → x ∈ cthickening (2 * δ0) K → x ∉ K → φ (x, τ) = 0) →
        ∃ E : PDE.Parabolic.Energy.Data d, E.K = K ∧ E.δ0 = δ0 ∧ E.s = s ∧ E.t = t ∧
          E.φ = φ ∧ E.u = w ∧
          (∀ i z, E.Du z i = mollT ε univ (fun q => cauchyEnergyGradient u q i) z) ∧
          (∀ i, ∀ᵐ z ∂(slabMeasure d s T),
            E.G z i = mollT ε univ (fun z => Q z i) z) := by
  obtain ⟨w, hwm, hwcont, hwsec, hwae, B, hB, hwB⟩ :=
    exists_domain_mollified_pointwise_bound_flux hU hsT hε f hf u hQ hid
  have hinit : ∀ x ∈ interiorSet U ε, w (x, s) = ∫ y, f y * cauchyKernelTest ε x y := by
    intro x hx
    obtain ⟨v, hvcont, hvAe, hv0, -⟩ :=
      exists_domain_mollified_time_representative_flux U hsT hε f u hQ hid hx
    have hwv : (fun r => w (x, r)) =ᵐ[volume.restrict (Icc s T)] v := (hwsec x hx).symm.trans hvAe
    have heq := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hwv (hwcont x) hvcont
    rw [← hv0]
    exact heq ⟨le_rfl, hsT.le⟩
  refine ⟨w, hwm, hwcont, hwae, hinit, ⟨B, hB, hwB⟩, ?_⟩
  intro K hK δ0 hδ0 hδ1 hKU φ hφ t hst htT hφK
  have hK1 : IsCompact (cthickening δ0 K) := hK.cthickening
  have hK1m : MeasurableSet (cthickening δ0 K) := hK1.measurableSet
  have hK1S : cthickening δ0 K ⊆ interiorSet U ε := by
    intro y hy
    show closedBall y ε ⊆ U
    refine ((closedBall_subset_cthickening hy ε).trans
      (cthickening_cthickening_subset hε.le hδ0.le K)).trans ?_
    rw [add_comm]
    exact hKU
  have hIcc : Ioc s t ⊆ Icc s T := fun τ hτ => ⟨hτ.1.le, hτ.2.trans htT⟩
  have hmeasureLe : volume.restrict (cthickening δ0 K ×ˢ Ioc s t) ≤ slabMeasure d s T :=
    Measure.restrict_mono (prod_mono (subset_univ _) hIcc) le_rfl
  have : IsFiniteMeasure (volume.restrict (cthickening δ0 K ×ˢ Ioc s t)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hK1.measure_lt_top (by simp)⟩
  have : IsFiniteMeasure (volume.restrict (cthickening δ0 K)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK1.measure_lt_top⟩
  let D : Vec d × ℝ → Vec d := fun z i => mollT ε univ (fun q => cauchyEnergyGradient u q i) z
  let flux : Fin d → Vec d × ℝ → ℝ := fun i z => Q z i
  let G : Vec d × ℝ → Vec d := fun z i =>
    mollT ε univ ((hQ i).aestronglyMeasurable.mk (flux i)) z
  have hDm : ∀ i, Measurable fun z => D z i := fun i =>
    (PDE.Parabolic.Energy.stronglyMeasurable_mollT MeasurableSet.univ
      (energyGradient_coord_stronglyMeasurable u i).measurable ε).measurable
  have hGm : ∀ i, Measurable fun z => G z i := fun i =>
    (PDE.Parabolic.Energy.stronglyMeasurable_mollT MeasurableSet.univ
      ((hQ i).aestronglyMeasurable.stronglyMeasurable_mk).measurable
      ε).measurable
  have hDmem : ∀ i, MemLp (fun z => D z i) 2 (slabMeasure d s T) := fun i =>
    (cauchyMollT_memLp hε (cauchyEnergyGradient_coord_memLp u i)).1
  have hGmem : ∀ i, MemLp (fun z => G z i) 2 (slabMeasure d s T) := fun i =>
    (cauchyMollT_memLp hε ((hQ i).ae_eq
      (hQ i).aestronglyMeasurable.ae_eq_mk)).1
  have hGae : ∀ i, ∀ᵐ z ∂(slabMeasure d s T), G z i = mollT ε univ (flux i) z := by
    intro i
    have hslice := PDE.Parabolic.Energy.mollT_ae_slice MeasurableSet.univ (J := Icc s T)
      (hQ i).aestronglyMeasurable.ae_eq_mk ε
    have hprod := PDE.Parabolic.Energy.ae_prod_of_ae_slice
      (μ := (volume : Measure (Vec d))) (ν := volume.restrict (Icc s T))
      (P := fun x t => mollT ε univ (flux i) (x, t) =
        mollT ε univ ((hQ i).aestronglyMeasurable.mk (flux i))
          (x, t)) hslice
    have hprod' : ∀ᵐ z ∂(slabMeasure d s T), mollT ε univ (flux i) z =
        mollT ε univ
          ((hQ i).aestronglyMeasurable.mk (flux i)) z := by
      rw [ae_iff] at hprod ⊢
      rw [← slabMeasure_eq_prod s T] at hprod
      simpa using hprod
    filter_upwards [hprod'] with z hz
    exact hz.symm
  have hu2 : MemLp w 2 (volume.restrict (cthickening δ0 K ×ˢ Ioc s t)) := by
    refine MemLp.of_bound hwm.aestronglyMeasurable B ?_
    refine (ae_restrict_iff' (hK1m.prod measurableSet_Ioc)).2 (Filter.Eventually.of_forall ?_)
    intro z hz
    rw [Real.norm_eq_abs]
    exact hwB z.1 (hK1S hz.1) z.2 (hIcc hz.2)
  have hus : ∀ τ ∈ Icc s t, MemLp (fun y => w (y, τ)) 2 (volume.restrict (cthickening δ0 K)) := by
    intro τ hτ
    refine MemLp.of_bound
      (hwm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B ?_
    refine (ae_restrict_iff' hK1m).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact hwB y (hK1S hy) τ ⟨hτ.1, hτ.2.trans htT⟩
  have hwg : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), ∀ a' : ℝ, 0 < a' → a' ≤ δ0 → ∀ x ∈ K, ∀ i,
      ∫ y in cthickening δ0 K, fderiv ℝ (kern a') (x - y) (basisVec i) * w (y, τ) =
        ∫ y in cthickening δ0 K, kern a' (x - y) * D (y, τ) i := by
    have hprod : ∀ᵐ z ∂((volume.restrict (interiorSet U ε)).prod (volume.restrict (Icc s T))),
        w z = mollT ε univ (cauchyEnergyValue u) z := by
      rw [← PDE.Parabolic.Energy.volume_restrict_prod]
      exact hwae
    have hboth := ae_restrict_of_ae_restrict_of_subset hIcc
      ((cauchyMollified_ae_sliceWeakGradient hε hclose).and
        (PDE.Parabolic.Energy.ae_ae_swap hprod))
    filter_upwards [hboth] with τ hτ a' ha' haδ x hx i
    have hball : closedBall x a' ⊆ cthickening δ0 K :=
      (closedBall_subset_cthickening hx a').trans (cthickening_mono haδ K)
    have hid := hτ.1 i (PDE.Parabolic.Energy.zeta a' x) (PDE.Parabolic.Energy.zeta_contDiff a' x)
      (PDE.Parabolic.Energy.zeta_hasCompactSupport ha' x) (subset_univ _)
    refine Eq.trans ?_ (weakGrad_identity_univ
      (F := fun y => mollT ε univ (cauchyEnergyValue u) (y, τ))
      (g := fun y j => mollT ε univ (fun q => cauchyEnergyGradient u q j) (y, τ))
      hid hK1m ha' hball)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK1S hτ.2] with y hy
    rw [hy]
  have hsl : ∀ a' : ℝ, 0 < a' → a' ≤ δ0 → ∀ x ∈ K, ∀ τ1 τ2 : ℝ, s ≤ τ1 → τ1 ≤ τ2 → τ2 ≤ t →
      (∫ y in cthickening δ0 K, kern a' (x - y) * w (y, τ2)) -
          (∫ y in cthickening δ0 K, kern a' (x - y) * w (y, τ1)) =
        ∫ z in cthickening δ0 K ×ˢ Ioc τ1 τ2,
          ∑ i, G z i * fderiv ℝ (kern a') (x - z.1) (basisVec i) := by
    intro a' ha' haδ x hx τ1 τ2 h1 h12 h2
    exact domain_mollified_hslice_flux hU hsT ha' hε f u hQ hid hK hKU w G hwm hwcont hwae hwB
      hGmem hGae h1 h12 (h2.trans htT) haδ x hx
  let E : PDE.Parabolic.Energy.Data d := {
    K := K
    hK := hK
    δ0 := δ0
    hδ0 := hδ0
    hδ1 := hδ1
    s := s
    t := t
    hst := hst
    u := w
    Du := D
    G := G
    φ := φ
    hφ := hφ
    hφK := hφK
    hDum := hDm
    hGm := hGm
    hu2 := hu2
    hDu2 := fun i => (hDmem i).mono_measure hmeasureLe
    hG2 := fun i => (hGmem i).mono_measure hmeasureLe
    hus := hus
    hwg := hwg
    hslice := hsl }
  exact ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, fun i z => rfl, hGae⟩

/-- The source-free case `Q = a∇u` of `exists_domain_mollified_energyData_flux`. -/
theorem exists_domain_mollified_energyData {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T ε : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (hε : 0 < ε) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : PDE.Parabolic.Lions.CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) :
    ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
        w z = mollT ε univ (cauchyEnergyValue u) z) ∧
      (∀ x ∈ interiorSet U ε, w (x, s) = ∫ y, f y * cauchyKernelTest ε x y) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ interiorSet U ε, ∀ t ∈ Icc s T, |w (x, t)| ≤ B) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ δ0 : ℝ, 0 < δ0 → δ0 ≤ 1 →
        cthickening (δ0 + ε) K ⊆ U → ∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ →
        ∀ t : ℝ, s < t → t ≤ T →
        (∀ x τ, τ ∈ Icc s t → x ∈ cthickening (2 * δ0) K → x ∉ K → φ (x, τ) = 0) →
        ∃ E : PDE.Parabolic.Energy.Data d, E.K = K ∧ E.δ0 = δ0 ∧ E.s = s ∧ E.t = t ∧
          E.φ = φ ∧ E.u = w ∧
          (∀ i z, E.Du z i = mollT ε univ (fun q => cauchyEnergyGradient u q i) z) ∧
          (∀ i, ∀ᵐ z ∂(slabMeasure d s T),
            E.G z i = mollT ε univ (fun z => matVecMul (A z) (cauchyEnergyGradient u z) i) z) :=
  exists_domain_mollified_energyData_flux hU hsT hε f hf u hclose (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity

end QSH.CauchyDirichlet
