import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices
import EllipticRegularity.Parabolic.Cauchy.Lions.PairingTrace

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
  have h := domain_testIdentity U ha f hf u hrep ⟨Φ, hΦU⟩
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
          vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
            (parSpaceGrad (Φ : Vec d × ℝ → ℝ) z)) =
      (fun z => -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
        θ z.2 * vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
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
      (fun z => vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
        (θ z.2 • spaceGradC1 ψ z.1)) (slabMeasure d s T) := by
    have hsum : Integrable (fun z => ∑ i : Fin d,
        matVecMul (a z) (cauchyEnergyGradient u z) i *
          (θ z.2 * spaceGradC1 ψ z.1 i)) (slabMeasure d s T) :=
      integrable_finsetSum Finset.univ fun i _ =>
        (cauchyEnergyFlux_coord_memLp ha u i).integrable_mul (hfluxTestMem i)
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
      (fun z : Vec d × ℝ => vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
        (θ z.2 • spaceGradC1 ψ z.1))
      ((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by
    rw [← hmeasure]
    exact hfluxInt
  have htimeFubini := integral_prod_symm _ htimeIntProd
  have hfluxFubini := integral_prod_symm _ hfluxIntProd
  have htensor := domain_tensorTestIdentity U ha f hf u hrep ψ hψ hψc hψU θ hθ hθc hθT
  have htimeFactor : ∀ t : ℝ,
      ∫ x, cauchyEnergyValue u (x, t) * (deriv θ t * ψ x) =
        deriv θ t * cauchyValuePairing u ψ t := by
    intro t
    rw [cauchyValuePairing, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  have hfluxFactor : ∀ t : ℝ,
      ∫ x, vecDot (matVecMul (a (x, t)) (cauchyEnergyGradient u (x, t)))
        (θ t • spaceGradC1 ψ x) = θ t * cauchyFluxPairing a u ψ t := by
    intro t
    rw [cauchyFluxPairing, ← integral_const_mul]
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
      ∫ z, vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
        (θ z.2 • spaceGradC1 ψ z.1) ∂slabMeasure d s T =
        ∫ t in Icc s T, θ t * cauchyFluxPairing a u ψ t := by
    calc
      ∫ z, vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
          (θ z.2 • spaceGradC1 ψ z.1) ∂slabMeasure d s T =
        ∫ z, vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
          (θ z.2 • spaceGradC1 ψ z.1)
          ∂((volume : Measure (Vec d)).prod (volume.restrict (Icc s T))) := by rw [hmeasure]
      _ = ∫ t in Icc s T,
          ∫ x, vecDot (matVecMul (a (x, t)) (cauchyEnergyGradient u (x, t)))
            (θ t • spaceGradC1 ψ x) := hfluxFubini
      _ = ∫ t in Icc s T, θ t * cauchyFluxPairing a u ψ t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by simpa using hfluxFactor t
  have htimeNeg :
      ∫ z, -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) ∂slabMeasure d s T =
        ∫ t in Icc s T, -(cauchyValuePairing u ψ t * deriv θ t) := by
    calc
      _ = -(∫ z, cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1) ∂slabMeasure d s T) :=
        integral_neg _
      _ = -(∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t) := by rw [htimeFubini']
      _ = _ := by rw [← integral_neg]; apply integral_congr_ae; exact Filter.Eventually.of_forall fun t => by ring
  have hslabIdentity :
      ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
        (-(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
          vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
            (θ z.2 • spaceGradC1 ψ z.1)) =
      ∫ t in Icc s T,
        (-(cauchyValuePairing u ψ t * deriv θ t) +
          cauchyFluxPairing a u ψ t * θ t) := by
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
    have hfluxPair : Integrable (fun t : ℝ => θ t * cauchyFluxPairing a u ψ t)
        (volume.restrict (Icc s T)) := by
      have h := hfluxIntProd.integral_prod_right
      have heq : (fun t : ℝ =>
          ∫ x, vecDot (matVecMul (a (x, t)) (cauchyEnergyGradient u (x, t)))
            (θ t • spaceGradC1 ψ x)) =
          fun t => θ t * cauchyFluxPairing a u ψ t := by
        funext t
        exact hfluxFactor t
      rw [heq] at h
      exact h
    calc
      ∫ z, (-(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
          vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
            (θ z.2 • spaceGradC1 ψ z.1)) ∂slabMeasure d s T =
        (∫ z, -(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) ∂slabMeasure d s T) +
          ∫ z, vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
            (θ z.2 • spaceGradC1 ψ z.1) ∂slabMeasure d s T :=
        integral_add htimeInt.neg hfluxInt
      _ = (∫ t in Icc s T, -(cauchyValuePairing u ψ t * deriv θ t)) +
          ∫ t in Icc s T, θ t * cauchyFluxPairing a u ψ t := by rw [htimeNeg, hfluxFubini']
      _ = ∫ t in Icc s T,
          (-(cauchyValuePairing u ψ t * deriv θ t) +
            cauchyFluxPairing a u ψ t * θ t) := by
        calc
          _ = ∫ t in Icc s T,
              (-(cauchyValuePairing u ψ t * deriv θ t) +
                θ t * cauchyFluxPairing a u ψ t) :=
              (integral_add htimePair.neg hfluxPair).symm
          _ = _ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => by ring
  have htensor' :
      ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
        (-(cauchyEnergyValue u z * (deriv θ z.2 * ψ z.1)) +
          vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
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
      (fun t => -cauchyFluxPairing a u ψ t) := by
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
      (fun z => vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
        (θ z.2 • spaceGradC1 ψ z.1)) (slabMeasure d s T) := by
    have hsum : Integrable (fun z => ∑ i : Fin d,
        matVecMul (a z) (cauchyEnergyGradient u z) i *
          (θ z.2 * spaceGradC1 ψ z.1 i)) (slabMeasure d s T) :=
      integrable_finsetSum Finset.univ fun i _ =>
        (cauchyEnergyFlux_coord_memLp ha u i).integrable_mul (hfluxTestMem i)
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
      (fun z : Vec d × ℝ => vecDot (matVecMul (a z) (cauchyEnergyGradient u z))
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
      ∫ x, vecDot (matVecMul (a (x, t)) (cauchyEnergyGradient u (x, t)))
        (θ t • spaceGradC1 ψ x) = θ t * cauchyFluxPairing a u ψ t := by
    intro t
    rw [cauchyFluxPairing, ← integral_const_mul]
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
      (fun t : ℝ => θ t * cauchyFluxPairing a u ψ t)
      (volume.restrict (Icc s T)) := by
    have h := hfluxIntProd.integral_prod_right
    have heq : (fun t : ℝ =>
        ∫ x, vecDot (matVecMul (a (x, t)) (cauchyEnergyGradient u (x, t)))
          (θ t • spaceGradC1 ψ x)) =
        fun t => θ t * cauchyFluxPairing a u ψ t := by
      funext t
      exact hfluxFactor t
    rw [heq] at h
    exact h
  have htensor := domain_pairing_testIdentity U ha f hf u hrep ψ hψ hψc hψU
    θ hθsmooth hθcompact hθT
  have hzero : ∫ t in Icc s T,
      (-(cauchyValuePairing u ψ t * deriv θ t) +
        cauchyFluxPairing a u ψ t * θ t) = 0 := by
    simpa [hθs] using htensor
  have hpairEq : ∫ t in Icc s T, cauchyValuePairing u ψ t * deriv θ t =
      ∫ t in Icc s T, cauchyFluxPairing a u ψ t * θ t := by
    have hzeroSum :
        ∫ t in Icc s T, (-(deriv θ t * cauchyValuePairing u ψ t) +
          θ t * cauchyFluxPairing a u ψ t) =
          -(∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t) +
            ∫ t in Icc s T, θ t * cauchyFluxPairing a u ψ t := by
      calc
        _ = (∫ t in Icc s T, -(deriv θ t * cauchyValuePairing u ψ t)) +
            ∫ t in Icc s T, θ t * cauchyFluxPairing a u ψ t :=
          integral_add htimePairInt.neg hfluxPairInt
        _ = _ := by rw [integral_neg]
    have heq :
        ∫ t in Icc s T, (-(cauchyValuePairing u ψ t * deriv θ t) +
          cauchyFluxPairing a u ψ t * θ t) =
          ∫ t in Icc s T, (-(deriv θ t * cauchyValuePairing u ψ t) +
            θ t * cauchyFluxPairing a u ψ t) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    rw [heq, hzeroSum] at hzero
    have hcomm : ∫ t in Icc s T, deriv θ t * cauchyValuePairing u ψ t =
        ∫ t in Icc s T, cauchyValuePairing u ψ t * deriv θ t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    have hcomm' : ∫ t in Icc s T, θ t * cauchyFluxPairing a u ψ t =
        ∫ t in Icc s T, cauchyFluxPairing a u ψ t * θ t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    rw [hcomm, hcomm'] at hzero
    linarith
  have hpairEqIoo : ∫ t in Ioo s T, cauchyValuePairing u ψ t * deriv θ t =
      ∫ t in Ioo s T, cauchyFluxPairing a u ψ t * θ t := by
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
      (fun x => PDE.liftOneDimensional (fun t => cauchyFluxPairing a u ψ t) x * φ x) =
        PDE.liftOneDimensional
          (fun t => cauchyFluxPairing a u ψ t * θ t) := by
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
    _ = ∫ t in Ioo s T, cauchyFluxPairing a u ψ t * θ t := hpairEqIoo
    _ = ∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional
          (fun t => cauchyFluxPairing a u ψ t * θ t) x := by
      symm
      exact PDE.setIntegral_axisBox_one_eq_setIntegral_Ioo s T
    _ = ∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional (fun t => cauchyFluxPairing a u ψ t) x * φ x := by
      congr 1
      funext x
      exact congrFun hright.symm x
    _ = -∫ x in PDE.oneDimensionalAxisBox s T,
        PDE.liftOneDimensional (fun t => -cauchyFluxPairing a u ψ t) x * φ x := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [PDE.liftOneDimensional]
        ring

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
        v y - v x = ∫ t in x..y, -cauchyFluxPairing a u ψ t := by
  have hvalueLp : MemLp (cauchyValuePairing u ψ) 2 (volume.restrict (Icc s T)) :=
    cauchySpatialPairing_memLp (cauchyEnergyValue_memLp u)
      (memLp_space_of_continuous_compact hψ.continuous hψc)
  have hfluxLp : MemLp (cauchyFluxPairing a u ψ) 2 (volume.restrict (Icc s T)) :=
    cauchyFluxPairing_memLp ha u hψ hψc
  have hvalueOpen : MemLp (cauchyValuePairing u ψ) 2 (volume.restrict (Ioo s T)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hvalueLp
  have hweak := domain_pairing_hasWeakDerivOnIoo U ha f hf u hrep ψ hψ hψc hψU
  obtain ⟨θ, hθ, hθc, hθs, hθT⟩ := exists_cauchy_endpoint_test hsT
  have hBg : cauchyFluxPairing a u ψ =ᵐ[volume.restrict (Icc s T)]
      fun t => -(-cauchyFluxPairing a u ψ t) := by
    exact Filter.Eventually.of_forall fun _ => by ring
  have htrace : ∫ t in Icc s T,
      (-(cauchyValuePairing u ψ t * deriv θ t) +
        cauchyFluxPairing a u ψ t * θ t) = ∫ x, f x * ψ x := by
    simpa [hθs] using
      domain_pairing_testIdentity U ha f hf u hrep ψ hψ hψc hψU θ hθ hθc hθT
  obtain ⟨v, hvcont, hvAe, hvInit, hvInc⟩ :=
    exists_scalar_time_representative_with_initial_value hsT hvalueOpen hfluxLp.neg
      hweak hBg θ hθ hθT hθs htrace
  refine ⟨v, hvcont, hvAe, ?_, hvInc⟩
  simpa using hvInit

end QSH.CauchyDirichlet
