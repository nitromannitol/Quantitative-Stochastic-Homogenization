import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices
import EllipticRegularity.Parabolic.Cauchy.Lions.PairingTrace
import EllipticRegularity.Parabolic.Cauchy.Lions.KernelFluxL1

/-!
# The Cauchy–Dirichlet problem on `(s, T) × U`: spatial pairings in time

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667). Copies of `PDE.Parabolic.Lions.cauchyLions_tensorTestIdentity`,
`cauchyLions_pairing_testIdentity`, `cauchyLions_pairing_hasWeakDerivOnIoo` and
`exists_cauchy_scalar_pairing_representative` for the Lions pair over the tests of `U`
(`DomainRepresents`), with spatial tests `ψ ∈ C¹_c(U)`: the pairing `P_ψ(t) = ∫ u(x,t) ψ(x)` has
weak time derivative `-∫ a∇u·∇ψ` on `(s, T)` (`domain_pairing_hasWeakDerivOnIoo`), and a continuous
representative on `[s, T]` with initial value `∫ f ψ` (`exists_domain_scalar_pairing_representative`).
The library proofs use the representation only at the tensor tests `θ(t) ψ(x)`, which are tests of
`U` when `tsupport ψ ⊆ U`.
-/

open MeasureTheory Set
open scoped Interval

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (vecDot matVecMul spaceGradC1 ParCoeffField IsParabolicCoeff basisVec parTimeDeriv
  parSpaceGrad)

/-! ### Flux fields (library fill for the source term, no book step)

The chain below is stated for an `L²` flux field `Q` (`IsSlabFlux`) with the weak identity
`DomainFluxIdentity U f u Q`; the source-free flux is `Q = a∇u` and the flux with a source `H`
is `Q = a∇u + H`. The source-free names keep their statements, as the case `Q = a∇u`. -/

/-- The spatial pairing of a flux field with the gradient of a spatial test,
`t ↦ ∫ Q(x, t)·∇ψ(x) dx`; for `Q = a∇u` it is `cauchyFluxPairing a u ψ`. -/
def fieldPairing {d : ℕ} (Q : Vec d × ℝ → Vec d) (ψ : Vec d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, vecDot (Q (x, t)) (spaceGradC1 ψ x)

/-- `cauchyFluxPairing a u ψ` is the field pairing of the flux `a∇u`. -/
theorem cauchyFluxPairing_eq_fieldPairing {d : ℕ} {s T : ℝ} (a : ParCoeffField d)
    (u : CauchyX d s T) (ψ : Vec d → ℝ) :
    cauchyFluxPairing a u ψ =
      fieldPairing (fun z => matVecMul (a z) (cauchyEnergyGradient u z)) ψ := rfl

/-- The source-free flux `a∇u` of a Lions field is an `L²` flux field. -/
theorem isSlabFlux_energyFlux {d : ℕ} {lam Lam s T : ℝ} {a : ParCoeffField d}
    (ha : IsParabolicCoeff lam Lam a univ (Icc s T)) (u : CauchyX d s T) :
    IsSlabFlux s T (fun z => matVecMul (a z) (cauchyEnergyGradient u z)) :=
  fun i => cauchyEnergyFlux_coord_memLp ha u i

/-- Almost every time slice of each coordinate of an `L²` flux field is in `L²(ℝ^d)` (copy of
`cauchyEnergyFlux_ae_sliceMemLp`). -/
theorem IsSlabFlux.ae_sliceMemLp {d : ℕ} {s T : ℝ} {Q : Vec d × ℝ → Vec d}
    (hQ : IsSlabFlux s T Q) :
    ∀ᵐ t ∂(volume.restrict (Icc s T)), ∀ i : Fin d,
      MemLp (fun y : Vec d => Q (y, t) i) 2 (volume : Measure (Vec d)) := by
  rw [ae_all_iff]
  intro i
  have hslice := PDE.Parabolic.Energy.ae_slice_memLp (d := d)
    (K1 := (univ : Set (Vec d))) (J := Icc s T) (g := fun z => Q z i) MeasurableSet.univ (hQ i)
  filter_upwards [hslice] with t ht
  simpa using ht

/-- The field pairing with a `C¹_c` test is in time `L²`, with the coordinatewise bound of its
absolute time integral (copy of `cauchyFluxPairing_memLp` and
`cauchyFluxPairing_integral_abs_le` for a flux field). -/
theorem fieldPairing_memLp_and_integral_abs_le {d : ℕ} {s T : ℝ} {Q : Vec d × ℝ → Vec d}
    (hQ : IsSlabFlux s T Q) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    MemLp (fieldPairing Q ψ) 2 (volume.restrict (Icc s T)) ∧
    (∫ t, |fieldPairing Q ψ t| ∂(volume.restrict (Icc s T))) ≤
      ∑ i : Fin d, ‖cauchyGradientTestLp hψ hψc i‖ *
        ∫ t, Real.sqrt (∫ x, (Q (x, t) i) ^ 2) ∂(volume.restrict (Icc s T)) := by
  let μt : Measure ℝ := volume.restrict (Icc s T)
  have hmeasure : slabMeasure d s T = (volume : Measure (Vec d)).prod μt := by
    rw [slabMeasure, PDE.Parabolic.Energy.volume_restrict_prod, Measure.restrict_univ]
  let : IsFiniteMeasure μt := by
    dsimp [μt]
    infer_instance
  have hgradmem : ∀ i : Fin d,
      MemLp (fun x => spaceGradC1 ψ x i) 2 (volume : Measure (Vec d)) :=
    fun i => cauchyGradientTest_memLp hψ hψc i
  let Pi : Fin d → ℝ → ℝ := fun i t => ∫ x, Q (x, t) i * spaceGradC1 ψ x i
  have hPi : ∀ i : Fin d, MemLp (Pi i) 2 μt := by
    intro i
    have h := cauchySpatialPairing_memLp (hQ i) (hgradmem i)
    simpa [Pi, μt] using h
  have hpairAe : fieldPairing Q ψ =ᵐ[μt] fun t => ∑ i : Fin d, Pi i t := by
    have hproducts : ∀ i : Fin d, Integrable
        (fun z : Vec d × ℝ => Q z i * spaceGradC1 ψ z.1 i)
        ((volume : Measure (Vec d)).prod μt) := by
      intro i
      have hprod : MemLp (fun z : Vec d × ℝ => Q z i) 2
          ((volume : Measure (Vec d)).prod μt) := by
        rw [← hmeasure]
        exact hQ i
      exact hprod.integrable_mul ((hgradmem i).comp_fst μt)
    have hsections : ∀ᵐ t ∂μt, ∀ i : Fin d,
        Integrable (fun x : Vec d => Q (x, t) i * spaceGradC1 ψ x i)
          (volume : Measure (Vec d)) := by
      rw [ae_all_iff]
      intro i
      exact (hproducts i).prod_left_ae
    filter_upwards [hsections] with t ht
    have hdot : (fun x : Vec d => vecDot (Q (x, t)) (spaceGradC1 ψ x)) =
        fun x => ∑ i : Fin d, Q (x, t) i * spaceGradC1 ψ x i := by
      funext x
      rfl
    change (∫ x, vecDot (Q (x, t)) (spaceGradC1 ψ x)) = _
    rw [hdot, integral_finsetSum Finset.univ (fun i _ => ht i)]
  have hpairsum : MemLp (fun t => ∑ i : Fin d, Pi i t) 2 μt :=
    memLp_finsetSum _ fun i _ => hPi i
  have hpairmem : MemLp (fieldPairing Q ψ) 2 μt := (memLp_congr_ae hpairAe).2 hpairsum
  refine ⟨hpairmem, ?_⟩
  have hpairint : Integrable (fieldPairing Q ψ) μt := hpairmem.integrable (by norm_num)
  have hsumabs : Integrable (fun t => ∑ i : Fin d, |Pi i t|) μt :=
    integrable_finsetSum _ fun i _ => ((hPi i).integrable (by norm_num)).abs
  have htriangle :
      (∫ t, |fieldPairing Q ψ t| ∂μt) ≤ ∫ t, ∑ i : Fin d, |Pi i t| ∂μt := by
    apply integral_mono_ae hpairint.abs hsumabs
    filter_upwards [hpairAe] with t ht
    rw [ht]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    (∫ t, |fieldPairing Q ψ t| ∂μt) ≤ ∑ i : Fin d, ∫ t, |Pi i t| ∂μt := by
      rw [integral_finsetSum Finset.univ (fun i _ =>
        ((hPi i).integrable (by norm_num)).abs)] at htriangle
      exact htriangle
    _ ≤ ∑ i : Fin d, ‖cauchyGradientTestLp hψ hψc i‖ *
          ∫ t, Real.sqrt (∫ x, (Q (x, t) i) ^ 2) ∂μt := by
      apply Finset.sum_le_sum
      intro i _
      have h := cauchySpatialPairing_integral_abs_le (hQ i) (hgradmem i)
      simpa [Pi, μt, cauchyGradientTestLp] using h

/-- The field pairing with a `C¹_c` test is in time `L²`. -/
theorem fieldPairing_memLp {d : ℕ} {s T : ℝ} {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    MemLp (fieldPairing Q ψ) 2 (volume.restrict (Icc s T)) :=
  (fieldPairing_memLp_and_integral_abs_le hQ hψ hψc).1

/-- The centered kernel flux pairing has an absolute time-integral bound independent of the
center (copy of `cauchyKernelFluxPairing_integral_abs_le` for a flux field). -/
theorem fieldKernelPairing_integral_abs_le {d : ℕ} {s T a : ℝ} {Q : Vec d × ℝ → Vec d}
    (hQ : IsSlabFlux s T Q) (haε : 0 < a) (x : Vec d) :
    (∫ t, |fieldPairing Q (cauchyKernelTest a x) t| ∂(volume.restrict (Icc s T))) ≤
      ∑ i : Fin d,
        ‖cauchyGradientTestLp (cauchyKernelTest_contDiff_one a (0 : Vec d))
          (cauchyKernelTest_hasCompactSupport haε (0 : Vec d)) i‖ *
          ∫ t, Real.sqrt (∫ y, (Q (y, t) i) ^ 2) ∂(volume.restrict (Icc s T)) := by
  have hkernelx : ContDiff ℝ 1 (cauchyKernelTest a x) := cauchyKernelTest_contDiff_one a x
  have hkernelcx : HasCompactSupport (cauchyKernelTest a x) :=
    cauchyKernelTest_hasCompactSupport haε x
  have hkernel0 : ContDiff ℝ 1 (cauchyKernelTest a (0 : Vec d)) :=
    cauchyKernelTest_contDiff_one a (0 : Vec d)
  have hkernelc0 : HasCompactSupport (cauchyKernelTest a (0 : Vec d)) :=
    cauchyKernelTest_hasCompactSupport haε (0 : Vec d)
  have h := (fieldPairing_memLp_and_integral_abs_le hQ hkernelx hkernelcx).2
  have hnorm (i : Fin d) :
      ‖cauchyGradientTestLp hkernelx hkernelcx i‖ =
        ‖cauchyGradientTestLp hkernel0 hkernelc0 i‖ :=
    cauchyKernelTest_spaceGrad_norm_eq i x
      (cauchyGradientTest_memLp hkernelx hkernelcx i)
      (cauchyGradientTest_memLp hkernel0 hkernelc0 i)
  simpa [hnorm] using h

/-- **The tensor-test identity over the tests of `U`** (copy of
`cauchyLions_tensorTestIdentity`). -/
theorem domain_tensorTestIdentity_flux {d : ℕ} (U : Set (Vec d)) {s T : ℝ}
    (f : Vec d → ℝ) (u : CauchyX d s T) {Q : Vec d × ℝ → Vec d}
    (hid : DomainFluxIdentity U f u Q)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθT : θ T = 0) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
        θ z.2 * vecDot (Q z)
          (spaceGradC1 ψ z.1) =
      ∫ x, f x * (θ s * ψ x) := by
  let Φ : CauchyTestSpace d s T := ⟨
    (fun z => θ z.2 * ψ z.1), by
      refine ⟨PDE.Parabolic.WeakSlice.contDiff_prod hθ hψ,
        PDE.Parabolic.WeakSlice.hasCompactSupport_prod hθc hψc, ?_⟩
      intro x
      simp [hθT]
    ⟩
  have hΦU : Φ ∈ domainTestSpace U s T := by
    refine ⟨tsupport ψ, hψc.isCompact, hψU, fun z hz => ?_⟩
    change θ z.2 * ψ z.1 = 0
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h := hid ⟨Φ, hΦU⟩
  have htime (z : Vec d × ℝ) :
      parTimeDeriv (Φ : Vec d × ℝ → ℝ) z = deriv θ z.2 * ψ z.1 := by
    change parTimeDeriv (fun w : Vec d × ℝ => θ w.2 * ψ w.1) z = _
    exact PDE.Parabolic.WeakSlice.parTimeDeriv_prod hθ hψ z
  have hspace (z : Vec d × ℝ) :
      parSpaceGrad (Φ : Vec d × ℝ → ℝ) z = θ z.2 • spaceGradC1 ψ z.1 := by
    change parSpaceGrad (fun w : Vec d × ℝ => θ w.2 * ψ w.1) z = _
    exact PDE.Parabolic.WeakSlice.parSpaceGrad_prod hθ hψ z
  have hrewrite :
      (fun z : Vec d × ℝ =>
        -(cauchyEnergyValue u z * parTimeDeriv (Φ : Vec d × ℝ → ℝ) z) +
          vecDot (Q z)
            (parSpaceGrad (Φ : Vec d × ℝ → ℝ) z)) =
      (fun z => -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
        θ z.2 * vecDot (Q z)
          (spaceGradC1 ψ z.1)) := by
    funext z
    rw [htime, hspace, PDE.Parabolic.WeakSlice.vecDot_smul_right']
  have htrace : (fun x : Vec d => (Φ : Vec d × ℝ → ℝ) (x, s)) =
      (fun x => θ s * ψ x) := by
    funext x
    rfl
  rw [hrewrite] at h
  calc
    _ = ∫ x, f x * (Φ : Vec d × ℝ → ℝ) (x, s) := h
    _ = ∫ x, f x * (θ s * ψ x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change f x * (Φ : Vec d × ℝ → ℝ) (x, s) = f x * (θ s * ψ x)
        rw [congrFun htrace x]

/-- **The tensor-test identity over the tests of `U`** (copy of
`cauchyLions_tensorTestIdentity`). -/
theorem domain_tensorTestIdentity {d : ℕ} (U : Set (Vec d)) {lam Lam s T : ℝ}
    {a : ParCoeffField d}
    (ha : IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθT : θ T = 0) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
        θ z.2 * vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
          (spaceGradC1 ψ z.1) =
      ∫ x, f x * (θ s * ψ x) :=
  domain_tensorTestIdentity_flux U f u hrep.fluxIdentity ψ hψ hψc hψU θ hθ hθc
    hθT

private theorem cauchyTimeDeriv_hasCompactSupport {θ : ℝ → ℝ}
    (hθc : HasCompactSupport θ) :
    HasCompactSupport (deriv θ) := by
  apply hasCompactSupport_of_zero_off hθc.isCompact
  intro t ht
  have hD : fderiv ℝ θ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (tsupport_fderiv_subset ℝ h))
  simp [deriv, hD]

private theorem cauchySpaceGrad_coord_hasCompactSupport {d : ℕ} {ψ : Vec d → ℝ}
    (hψc : HasCompactSupport ψ) (i : Fin d) :
    HasCompactSupport (fun x => spaceGradC1 ψ x i) := by
  apply hasCompactSupport_of_zero_off hψc.isCompact
  intro x hx
  have hD : fderiv ℝ ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
  simp [spaceGradC1, hD]

/-- For each smooth compactly supported spatial test, the Lions tensor-test identity is the
corresponding scalar weak time identity, including the initial datum. The integrals defining the
pairings are Bochner integrals; no choice of values on exceptional time slices is made here. -/
theorem domain_pairing_testIdentity_flux {d : ℕ} (U : Set (Vec d)) {s T : ℝ}
    (f : Vec d → ℝ) (u : CauchyX d s T) {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθT : θ T = 0) :
    ∫ t in Icc s T,
      (-(cauchyValuePairing u ψ t * deriv θ t) +
        fieldPairing Q ψ t * θ t) =
      θ s * ∫ x, f x * ψ x := by
  have hθdC : Continuous (deriv θ) := hθ.continuous_deriv (by norm_num)
  have hθdK := cauchyTimeDeriv_hasCompactSupport hθc
  have hψC : Continuous ψ := hψ.continuous
  have hψdC : Continuous (spaceGradC1 ψ) := by
    exact continuous_pi fun i => (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hψdK : ∀ i : Fin d, HasCompactSupport (fun x => spaceGradC1 ψ x i) :=
    fun i => cauchySpaceGrad_coord_hasCompactSupport hψc i
  have htimeTestC : Continuous (fun z : Vec d × ℝ => deriv θ z.2 * ψ z.1) :=
    (hθdC.comp continuous_snd).mul (hψC.comp continuous_fst)
  have htimeTestK : HasCompactSupport (fun z : Vec d × ℝ => deriv θ z.2 * ψ z.1) :=
    PDE.Parabolic.WeakSlice.hasCompactSupport_prod hθdK hψc
  have htimeTest : MemLp (fun z : Vec d × ℝ => deriv θ z.2 * ψ z.1) 2
      (slabMeasure d s T) :=
    (htimeTestC.memLp_of_hasCompactSupport htimeTestK).mono_measure Measure.restrict_le_self
  have htimeInt : Integrable
      (fun z => cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) (slabMeasure d s T) :=
    (cauchyEnergyValue_memLp u).integrable_mul htimeTest
  have hfluxTestMem : ∀ i : Fin d,
      MemLp (fun z : Vec d × ℝ => θ z.2 * spaceGradC1 ψ z.1 i) 2 (slabMeasure d s T) := by
    intro i
    have hc : Continuous (fun z : Vec d × ℝ => θ z.2 * spaceGradC1 ψ z.1 i) :=
      (hθ.continuous.comp continuous_snd).mul
        ((continuous_apply i).comp (hψdC.comp continuous_fst))
    have hk : HasCompactSupport (fun z : Vec d × ℝ => θ z.2 * spaceGradC1 ψ z.1 i) := by
      let K : Set (Vec d × ℝ) := tsupport (fun x => spaceGradC1 ψ x i) ×ˢ tsupport θ
      have hK : IsCompact K := (hψdK i).isCompact.prod hθc.isCompact
      apply hasCompactSupport_of_zero_off hK
      intro z hz
      by_cases ht : z.2 ∈ tsupport θ
      · have hx : z.1 ∉ tsupport (fun x => spaceGradC1 ψ x i) := by
          intro hx
          exact hz ⟨hx, ht⟩
        simp [image_eq_zero_of_notMem_tsupport hx]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    exact (hc.memLp_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self
  have hfluxInt : Integrable
      (fun z => vecDot (Q z)
        (θ z.2 • spaceGradC1 ψ z.1)) (slabMeasure d s T) := by
    have hsum : Integrable (fun z => ∑ i : Fin d,
        Q z i *
          (θ z.2 * spaceGradC1 ψ z.1 i)) (slabMeasure d s T) :=
      integrable_finsetSum Finset.univ fun i _ =>
        (hQ i).integrable_mul (hfluxTestMem i)
    exact hsum.congr (Filter.Eventually.of_forall fun z => by
      simp [vecDot, Pi.smul_apply, smul_eq_mul]
      )
  have hmeasure : slabMeasure d s T =
      (volume : Measure (Vec d)).prod (volume.restrict (Icc s T)) := slabMeasure_eq_prod s T
  have htimeIntProd : Integrable
      (fun z : Vec d × ℝ => cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by
    rw [← hmeasure]
    exact htimeInt
  have hfluxIntProd : Integrable
      (fun z : Vec d × ℝ => vecDot (Q z)
        (θ z.2 • spaceGradC1 ψ z.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by
    rw [← hmeasure]
    exact hfluxInt
  have htimeFubini := integral_prod_symm _ htimeIntProd
  have hfluxFubini := integral_prod_symm _ hfluxIntProd
  have htensor := domain_tensorTestIdentity_flux U f u hid ψ hψ hψc hψU θ hθ hθc hθT
  have htimeFactor : ∀ t : ℝ,
      ∫ x, cauchyEnergyValue u (x, t) * (deriv θ t * ψ x) =
        deriv θ t * cauchyValuePairing u ψ t := by
    intro t
    rw [cauchyValuePairing, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  have hfluxFactor : ∀ t : ℝ,
      ∫ x, vecDot (Q (x, t))
        (θ t • spaceGradC1 ψ x) = θ t * fieldPairing Q ψ t := by
    intro t
    rw [fieldPairing, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [vecDot, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  have htimeFubini' :
      ∫ z, cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1) ∂slabMeasure d s T =
        ∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t := by
    calc
      ∫ z, cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1) ∂slabMeasure d s T =
          ∫ z, cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)
            ∂((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by rw [hmeasure]
      _ = ∫ t in Icc s T, ∫ x, cauchyEnergyValue u (x, t) * (deriv θ t * ψ x) := htimeFubini
      _ = ∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by simpa using htimeFactor t
  have hfluxFubini' :
      ∫ z, vecDot (Q z)
        (θ z.2 • spaceGradC1 ψ z.1) ∂slabMeasure d s T =
        ∫ t in Icc s T, θ t * fieldPairing Q ψ t := by
    calc
      ∫ z, vecDot (Q z)
          (θ z.2 • spaceGradC1 ψ z.1) ∂slabMeasure d s T =
        ∫ z, vecDot (Q z)
          (θ z.2 • spaceGradC1 ψ z.1)
          ∂((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by rw [hmeasure]
      _ = ∫ t in Icc s T,
          ∫ x, vecDot (Q (x, t))
            (θ t • spaceGradC1 ψ x) := hfluxFubini
      _ = ∫ t in Icc s T, θ t * fieldPairing Q ψ t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by simpa using hfluxFactor t
  have htimeNeg :
      ∫ z, -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) ∂slabMeasure d s T =
        ∫ t in Icc s T, -(cauchyValuePairing u ψ t * deriv θ t) := by
    calc
      _ = -(∫ z, cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1) ∂slabMeasure d s T) :=
        integral_neg _
      _ = -(∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t) := by rw [htimeFubini']
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by ring
  have hslabIdentity :
      ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
        (-(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
          vecDot (Q z)
            (θ z.2 • spaceGradC1 ψ z.1)) =
      ∫ t in Icc s T,
        (-(cauchyValuePairing u ψ t * deriv θ t) +
          fieldPairing Q ψ t * θ t) := by
    change ∫ z, _ ∂slabMeasure d s T = _
    have htimePair : Integrable (fun t : ℝ => cauchyValuePairing u ψ t * deriv θ t)
        (volume.restrict (Icc s T)) := by
      have h := htimeIntProd.integral_prod_right
      have heq : (fun t : ℝ =>
          ∫ x, cauchyEnergyValue u (x, t) * (deriv θ t * ψ x)) =
          fun t => deriv θ t * cauchyValuePairing u ψ t := by
        funext t
        exact htimeFactor t
      rw [heq] at h
      exact h.congr (Filter.Eventually.of_forall fun t => by ring)
    have hfluxPair : Integrable (fun t : ℝ => θ t * fieldPairing Q ψ t)
        (volume.restrict (Icc s T)) := by
      have h := hfluxIntProd.integral_prod_right
      have heq : (fun t : ℝ =>
          ∫ x, vecDot (Q (x, t))
            (θ t • spaceGradC1 ψ x)) =
          fun t => θ t * fieldPairing Q ψ t := by
        funext t
        exact hfluxFactor t
      rw [heq] at h
      exact h
    calc
      ∫ z, (-(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
          vecDot (Q z)
            (θ z.2 • spaceGradC1 ψ z.1)) ∂slabMeasure d s T =
        (∫ z, -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) ∂slabMeasure d s T) +
          ∫ z, vecDot (Q z)
            (θ z.2 • spaceGradC1 ψ z.1) ∂slabMeasure d s T :=
        integral_add htimeInt.neg hfluxInt
      _ = (∫ t in Icc s T, -(cauchyValuePairing u ψ t * deriv θ t)) +
          ∫ t in Icc s T, θ t * fieldPairing Q ψ t := by rw [htimeNeg, hfluxFubini']
      _ = ∫ t in Icc s T,
          (-(cauchyValuePairing u ψ t * deriv θ t) +
            fieldPairing Q ψ t * θ t) := by
        calc
          _ = ∫ t in Icc s T,
              (-(cauchyValuePairing u ψ t * deriv θ t) +
                θ t * fieldPairing Q ψ t) :=
              (integral_add htimePair.neg hfluxPair).symm
          _ = _ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => by ring
  have htensor' :
      ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
        (-(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
          vecDot (Q z)
            (θ z.2 • spaceGradC1 ψ z.1)) =
      θ s * ∫ x, f x * ψ x := by
    calc
      _ = ∫ x, f x * (θ s * ψ x) := by
        simpa only [PDE.Parabolic.WeakSlice.vecDot_smul_right'] using htensor
      _ = θ s * ∫ x, f x * ψ x := by
        calc
          ∫ x, f x * (θ s * ψ x) = ∫ x, θ s * (f x * ψ x) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by ring
          _ = θ s * ∫ x, f x * ψ x := integral_const_mul _ _
  rw [hslabIdentity] at htensor'
  exact htensor'

/-- For each smooth compactly supported spatial test, the Lions tensor-test identity is the
corresponding scalar weak time identity, including the initial datum. The integrals defining the
pairings are Bochner integrals; no choice of values on exceptional time slices is made here. -/
theorem domain_pairing_testIdentity {d : ℕ} (U : Set (Vec d)) {lam Lam s T : ℝ} {a : ParCoeffField d}
    (ha : IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθT : θ T = 0) :
    ∫ t in Icc s T,
      (-(cauchyValuePairing u ψ t * deriv θ t) +
        cauchyFluxPairing a u ψ t * θ t) =
      θ s * ∫ x, f x * ψ x :=
  domain_pairing_testIdentity_flux U f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity ψ hψ hψc
    hψU θ hθ hθc hθT

/-- The spatially tested value of the Lions field has weak time derivative equal to minus
the corresponding flux pairing. This is the interior-time consequence of the tensor identity. -/
theorem domain_pairing_hasWeakDerivOnIoo_flux
    {d : ℕ} (U : Set (Vec d)) {s T : ℝ}
    (f : Vec d → ℝ) (u : CauchyX d s T) {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    PDE.HasWeakDerivOnIoo s T (cauchyValuePairing u ψ)
      (fun t => -fieldPairing Q ψ t) := by
  unfold PDE.HasWeakDerivOnIoo
  intro φ hφsmooth hφcompact hφsupport
  let θ : ℝ → ℝ := PDE.scalarPullbackOne φ
  have hθsmooth : ContDiff ℝ 1 θ := PDE.ContDiff.scalarPullbackOne (hφsmooth.of_le (by simp))
  have hθsupport : tsupport θ ⊆ Ioo s T :=
    PDE.tsupport_scalarPullbackOne_subset_Ioo hφsupport
  have hθcompact : HasCompactSupport θ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc s T) isCompact_Icc ?_
    intro t ht
    have ht' : t ∈ tsupport θ := subset_tsupport _ ht
    exact ⟨(hθsupport ht').1.le, (hθsupport ht').2.le⟩
  have hθT : θ T = 0 := by
    have hT : T ∉ tsupport θ := by
      intro hT
      exact (not_lt_of_ge le_rfl) (hθsupport hT).2
    exact image_eq_zero_of_notMem_tsupport hT
  have hθs : θ s = 0 := by
    have hs : s ∉ tsupport θ := by
      intro hs
      exact (not_lt_of_ge le_rfl) (hθsupport hs).1
    exact image_eq_zero_of_notMem_tsupport hs
  have hθdC : Continuous (deriv θ) := hθsmooth.continuous_deriv (by norm_num)
  have hθdcompact := cauchyTimeDeriv_hasCompactSupport hθcompact
  have hψC : Continuous ψ := hψ.continuous
  have hψdC : Continuous (spaceGradC1 ψ) := by
    exact continuous_pi fun i => (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hψdcompact : ∀ i : Fin d, HasCompactSupport (fun x => spaceGradC1 ψ x i) :=
    fun i => cauchySpaceGrad_coord_hasCompactSupport hψc i
  have htimeTestC : Continuous (fun z : Vec d × ℝ => deriv θ z.2 * ψ z.1) :=
    (hθdC.comp continuous_snd).mul (hψC.comp continuous_fst)
  have htimeTestK : HasCompactSupport (fun z : Vec d × ℝ => deriv θ z.2 * ψ z.1) :=
    PDE.Parabolic.WeakSlice.hasCompactSupport_prod hθdcompact hψc
  have htimeTest : MemLp (fun z : Vec d × ℝ => deriv θ z.2 * ψ z.1) 2
      (slabMeasure d s T) :=
    (htimeTestC.memLp_of_hasCompactSupport htimeTestK).mono_measure Measure.restrict_le_self
  have htimeInt : Integrable
      (fun z => cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) (slabMeasure d s T) :=
    (cauchyEnergyValue_memLp u).integrable_mul htimeTest
  have hfluxTestMem : ∀ i : Fin d,
      MemLp (fun z : Vec d × ℝ => θ z.2 * spaceGradC1 ψ z.1 i) 2 (slabMeasure d s T) := by
    intro i
    have hc : Continuous (fun z : Vec d × ℝ => θ z.2 * spaceGradC1 ψ z.1 i) :=
      (hθsmooth.continuous.comp continuous_snd).mul
        ((continuous_apply i).comp (hψdC.comp continuous_fst))
    have hk : HasCompactSupport (fun z : Vec d × ℝ => θ z.2 * spaceGradC1 ψ z.1 i) := by
      let K : Set (Vec d × ℝ) := tsupport (fun x => spaceGradC1 ψ x i) ×ˢ tsupport θ
      have hK : IsCompact K := (hψdcompact i).isCompact.prod hθcompact.isCompact
      apply hasCompactSupport_of_zero_off hK
      intro z hz
      by_cases ht : z.2 ∈ tsupport θ
      · have hx : z.1 ∉ tsupport (fun x => spaceGradC1 ψ x i) := by
          intro hx
          exact hz ⟨hx, ht⟩
        simp [image_eq_zero_of_notMem_tsupport hx]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    exact (hc.memLp_of_hasCompactSupport hk).mono_measure Measure.restrict_le_self
  have hfluxInt : Integrable
      (fun z => vecDot (Q z)
        (θ z.2 • spaceGradC1 ψ z.1)) (slabMeasure d s T) := by
    have hsum : Integrable (fun z => ∑ i : Fin d,
        Q z i *
          (θ z.2 * spaceGradC1 ψ z.1 i)) (slabMeasure d s T) :=
      integrable_finsetSum Finset.univ fun i _ =>
        (hQ i).integrable_mul (hfluxTestMem i)
    exact hsum.congr (Filter.Eventually.of_forall fun z => by
      simp [vecDot, Pi.smul_apply, smul_eq_mul])
  have hmeasure : slabMeasure d s T =
      (volume : Measure (Vec d)).prod (volume.restrict (Icc s T)) := slabMeasure_eq_prod s T
  have htimeIntProd : Integrable
      (fun z : Vec d × ℝ => cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by
    rw [← hmeasure]
    exact htimeInt
  have hfluxIntProd : Integrable
      (fun z : Vec d × ℝ => vecDot (Q z)
        (θ z.2 • spaceGradC1 ψ z.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by
    rw [← hmeasure]
    exact hfluxInt
  have htimeFubini := integral_prod_symm _ htimeIntProd
  have hfluxFubini := integral_prod_symm _ hfluxIntProd
  have htimeFactor : ∀ t : ℝ,
      ∫ x, cauchyEnergyValue u (x, t) * (deriv θ t * ψ x) =
        deriv θ t * cauchyValuePairing u ψ t := by
    intro t
    rw [cauchyValuePairing, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  have hfluxFactor : ∀ t : ℝ,
      ∫ x, vecDot (Q (x, t))
        (θ t • spaceGradC1 ψ x) = θ t * fieldPairing Q ψ t := by
    intro t
    rw [fieldPairing, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [vecDot, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  have htimePairInt : Integrable
      (fun t : ℝ => deriv θ t * cauchyValuePairing u ψ t)
      (volume.restrict (Icc s T)) := by
    have h := htimeIntProd.integral_prod_right
    have heq : (fun t : ℝ =>
        ∫ x, cauchyEnergyValue u (x, t) * (deriv θ t * ψ x)) =
        fun t => deriv θ t * cauchyValuePairing u ψ t := by
      funext t
      exact htimeFactor t
    rw [heq] at h
    exact h
  have hfluxPairInt : Integrable
      (fun t : ℝ => θ t * fieldPairing Q ψ t)
      (volume.restrict (Icc s T)) := by
    have h := hfluxIntProd.integral_prod_right
    have heq : (fun t : ℝ =>
        ∫ x, vecDot (Q (x, t))
          (θ t • spaceGradC1 ψ x)) =
        fun t => θ t * fieldPairing Q ψ t := by
      funext t
      exact hfluxFactor t
    rw [heq] at h
    exact h
  have htensor := domain_pairing_testIdentity_flux U f u hQ hid ψ hψ hψc hψU
    θ hθsmooth hθcompact hθT
  have hzero : ∫ t in Icc s T,
      (-(cauchyValuePairing u ψ t * deriv θ t) +
        fieldPairing Q ψ t * θ t) = 0 := by
    simpa [hθs] using htensor
  have hpairEq : ∫ t in Icc s T, cauchyValuePairing u ψ t * deriv θ t =
      ∫ t in Icc s T, fieldPairing Q ψ t * θ t := by
    have hzeroSum :
        ∫ t in Icc s T, (-(deriv θ t * cauchyValuePairing u ψ t) +
          θ t * fieldPairing Q ψ t) =
          -(∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t) +
            ∫ t in Icc s T, θ t * fieldPairing Q ψ t := by
      calc
        _ = (∫ t in Icc s T, -(deriv θ t * cauchyValuePairing u ψ t)) +
            ∫ t in Icc s T, θ t * fieldPairing Q ψ t :=
          integral_add htimePairInt.neg hfluxPairInt
        _ = _ := by rw [integral_neg]
    have heq :
        ∫ t in Icc s T, (-(cauchyValuePairing u ψ t * deriv θ t) +
          fieldPairing Q ψ t * θ t) =
          ∫ t in Icc s T, (-(deriv θ t * cauchyValuePairing u ψ t) +
            θ t * fieldPairing Q ψ t) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    rw [heq, hzeroSum] at hzero
    have hcomm : ∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t =
        ∫ t in Icc s T, cauchyValuePairing u ψ t * deriv θ t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    have hcomm' : ∫ t in Icc s T, θ t * fieldPairing Q ψ t =
        ∫ t in Icc s T, fieldPairing Q ψ t * θ t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    rw [hcomm, hcomm'] at hzero
    linarith
  have hpairEqIoo : ∫ t in Ioo s T, cauchyValuePairing u ψ t * deriv θ t =
      ∫ t in Ioo s T, fieldPairing Q ψ t * θ t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hpairEq
  have hφOne : ContDiff ℝ 1 φ := hφsmooth.of_le (by simp)
  have hleft :
      (fun x => PDE.liftOneDimensional (cauchyValuePairing u ψ) x *
        (fderiv ℝ φ x) (basisVec (0 : Fin 1))) =
      PDE.liftOneDimensional (fun t => cauchyValuePairing u ψ t * deriv θ t) := by
    funext x
    simp only [PDE.liftOneDimensional]
    rw [← PDE.scalarToVecOne_vecOneCoordinate x]
    dsimp [θ]
    rw [PDE.deriv_scalarPullbackOne_eq_native_directional hφOne
      (PDE.vecOneCoordinate x)]
  have hright :
      (fun x => PDE.liftOneDimensional (fun t => fieldPairing Q ψ t) x * φ x) =
        PDE.liftOneDimensional
          (fun t => fieldPairing Q ψ t * θ t) := by
    funext x
    simp only [PDE.liftOneDimensional, θ, PDE.scalarPullbackOne]
    rw [PDE.scalarToVecOne_vecOneCoordinate]
  calc
    (∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional (cauchyValuePairing u ψ) x *
          (fderiv ℝ φ x) (basisVec (0 : Fin 1))) =
        ∫ t in Ioo s T, cauchyValuePairing u ψ t * deriv θ t := by
      rw [hleft]
      exact PDE.setIntegral_axisBox_one_eq_setIntegral_Ioo s T
    _ = ∫ t in Ioo s T, fieldPairing Q ψ t * θ t := hpairEqIoo
    _ = ∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional
          (fun t => fieldPairing Q ψ t * θ t) x := by
      symm
      exact PDE.setIntegral_axisBox_one_eq_setIntegral_Ioo s T
    _ = ∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional (fun t => fieldPairing Q ψ t) x * φ x := by
      congr 1
      funext x
      exact congrFun hright.symm x
    _ = -∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional (fun t => -fieldPairing Q ψ t) x * φ x := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [PDE.liftOneDimensional]
        ring

/-- The spatially tested value of the Lions field has weak time derivative equal to minus
the corresponding flux pairing. This is the interior-time consequence of the tensor identity. -/
theorem domain_pairing_hasWeakDerivOnIoo
    {d : ℕ} (U : Set (Vec d)) {lam Lam s T : ℝ} {a : ParCoeffField d}
    (ha : IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    PDE.HasWeakDerivOnIoo s T (cauchyValuePairing u ψ)
      (fun t => -cauchyFluxPairing a u ψ t) :=
  domain_pairing_hasWeakDerivOnIoo_flux U f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity ψ hψ
    hψc hψU

/-- Every smooth compactly supported spatial pairing of the Lions field has a continuous scalar
time representative on the closed horizon, whose initial value is the corresponding pairing of
the datum. -/
theorem exists_domain_scalar_pairing_representative_flux
    {d : ℕ} (U : Set (Vec d)) {s T : ℝ}
    (hsT : s < T)
    (f : Vec d → ℝ) (u : CauchyX d s T) {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc s T) ∧
      cauchyValuePairing u ψ =ᵐ[volume.restrict (Icc s T)] v ∧
      v s = ∫ x, f x * ψ x ∧
      ∀ x ∈ Icc s T, ∀ y ∈ Icc s T,
        v y - v x = ∫ t in x..y, -fieldPairing Q ψ t := by
  have hvalueLp : MemLp (cauchyValuePairing u ψ) 2 (volume.restrict (Icc s T)) :=
    cauchySpatialPairing_memLp (cauchyEnergyValue_memLp u)
      (memLp_space_of_continuous_compact hψ.continuous hψc)
  have hfluxLp : MemLp (fieldPairing Q ψ) 2 (volume.restrict (Icc s T)) :=
    fieldPairing_memLp hQ hψ hψc
  have hvalueOpen : MemLp (cauchyValuePairing u ψ) 2 (volume.restrict (Ioo s T)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hvalueLp
  have hweak := domain_pairing_hasWeakDerivOnIoo_flux U f u hQ hid ψ hψ hψc hψU
  obtain ⟨θ, hθ, hθc, hθs, hθT⟩ := exists_cauchy_endpoint_test hsT
  have hBg : fieldPairing Q ψ =ᵐ[volume.restrict (Icc s T)]
      fun t => -(-fieldPairing Q ψ t) := by
    exact Filter.Eventually.of_forall fun _ => by ring
  have htrace : ∫ t in Icc s T,
      (-(cauchyValuePairing u ψ t * deriv θ t) +
        fieldPairing Q ψ t * θ t) = ∫ x, f x * ψ x := by
    simpa [hθs] using
      domain_pairing_testIdentity_flux U f u hQ hid ψ hψ hψc hψU θ hθ hθc hθT
  obtain ⟨v, hvcont, hvAe, hvInit, hvInc⟩ :=
    exists_scalar_time_representative_with_initial_value hsT hvalueOpen hfluxLp.neg
      hweak hBg θ hθ hθT hθs htrace
  refine ⟨v, hvcont, hvAe, ?_, hvInc⟩
  simpa using hvInit

/-- Every smooth compactly supported spatial pairing of the Lions field has a continuous scalar
time representative on the closed horizon, whose initial value is the corresponding pairing of
the datum. -/
theorem exists_domain_scalar_pairing_representative
    {d : ℕ} (U : Set (Vec d)) {lam Lam s T : ℝ} {a : ParCoeffField d}
    (hsT : s < T) (ha : IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc s T) ∧
      cauchyValuePairing u ψ =ᵐ[volume.restrict (Icc s T)] v ∧
      v s = ∫ x, f x * ψ x ∧
      ∀ x ∈ Icc s T, ∀ y ∈ Icc s T,
        v y - v x = ∫ t in x..y, -cauchyFluxPairing a u ψ t :=
  exists_domain_scalar_pairing_representative_flux U hsT f u (isSlabFlux_energyFlux ha u)
    hrep.fluxIdentity ψ hψ hψc hψU

end QSH.CauchyDirichlet
