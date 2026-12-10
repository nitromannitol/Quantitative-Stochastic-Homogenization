import QuantitativeStochasticHomogenization.AppE.CauchyDirichletLocalBound
import EllipticRegularity.Parabolic.Cauchy.LionsRep.TimeSlice
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Differentiation

/-!
# The Cauchy–Dirichlet problem on `U`: the every-time representative

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), third piece of the representative (card 3 of the route of
`AppE/CauchyDirichletMollified.lean`).

* `ae_tendsto_wholeSpaceMollify`: the library mollifications of a locally integrable function
  converge to it almost everywhere (Lebesgue differentiation, as Mathlib's
  `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`).
* `domainTrace`: the continuous pairing `t ↦ v_ψ(t)` of
  `exists_domain_scalar_pairing_representative`, chosen once for every test `ψ` of `U`; it is
  linear in `ψ` at every time (`domainTrace_add`, `domainTrace_smul`) and bounded on compacts
  (`domainTrace_bound`, from `AppE/CauchyDirichletLocalBound.lean`).
* `exists_domain_slice`: at every time, the pairings on a compact `K ⊆ U` are given by an `L²`
  function (Riesz).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (ParCoeffField IsParabolicCoeff)
open PDE.Parabolic.Energy (kern mollT)

variable {d : ℕ}

/-! ## Almost everywhere convergence of the mollifications -/

/-- **The mollifications converge almost everywhere** (Lebesgue differentiation): for `g` locally
integrable and scales `ε n → 0`, `g * k_{ε n} → g` almost everywhere. -/
theorem ae_tendsto_wholeSpaceMollify {g : Vec d → ℝ} (hg : LocallyIntegrable g volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      Tendsto (fun n => PDE.wholeSpaceMollify (ε n) g x) atTop (𝓝 (g x)) := by
  set ρ : Vec d → ℝ := PDE.unitConvexApproxKernel (d := d) with hρdef
  have hρ : PDE.IsConvexApproxKernel ρ := PDE.isConvexApproxKernel_unitConvexApproxKernel
  obtain ⟨Cρ, hCρ⟩ := hρ.smooth.continuous.bounded_above_of_compact_support hρ.compactSupport
  set c1 : ℝ := (volume : Measure (Vec d)).real (closedBall (0 : Vec d) 1) with hc1def
  have hfin : Module.finrank ℝ (Vec d) = d := Module.finrank_fin_fun ℝ
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (Vec d))).ae_tendsto_average_norm_sub
    hg] with x h₀
  simp only [PDE.wholeSpaceMollify, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have hε' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have hav := (h₀.comp (Besicovitch.tendsto_filterAt volume x)).comp hε'
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (Cρ * c1) hav
  · filter_upwards with i using hg.integrableOn_isCompact (isCompact_closedBall _ _)
  · refine tendsto_const_nhds.congr fun i => ?_
    rw [integral_sub_left_eq_self (fun y => PDE.scaledConvexApproxKernel ρ (ε i) y) volume x]
    exact (PDE.integral_scaledConvexApproxKernel hρ (hε i)).symm
  · filter_upwards with i
    intro y hy
    by_contra hny
    apply hy
    apply PDE.scaledUnitKernel_eq_zero_of_lt_norm (hε i)
    rw [mem_closedBall, not_le, dist_eq_norm] at hny
    rwa [norm_sub_rev]
  · filter_upwards with i y
    rw [Measure.addHaar_real_closedBall' volume x (hε i).le, hfin]
    simp only [PDE.scaledConvexApproxKernel]
    have hpos : 0 < ε i ^ d := pow_pos (hε i) d
    have hc1 : 0 < c1 := by
      rw [hc1def, measureReal_def]
      exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
        measure_closedBall_lt_top.ne
    rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
    have hb : |ρ ((ε i)⁻¹ • (x - y))| ≤ Cρ := by
      simpa [Real.norm_eq_abs] using hCρ ((ε i)⁻¹ • (x - y))
    calc (ε i ^ d)⁻¹ * |ρ ((ε i)⁻¹ • (x - y))| ≤ (ε i ^ d)⁻¹ * Cρ :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hpos.le)
      _ = Cρ * c1 / (ε i ^ d * c1) := by field_simp

/-! ## The continuous pairings, chosen for every test of `U` -/

/-- The tests of `U`: `C¹`, compactly supported, with support in `U`. -/
def IsDomainTest (U : Set (Vec d)) (ψ : Vec d → ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U

/-- **The continuous pairing** `t ↦ v_ψ(t)` of `exists_domain_scalar_pairing_representative`, for a
test `ψ` of `U` (`0` otherwise). -/
def domainTrace_flux (U : Set (Vec d)) {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) (ψ : Vec d → ℝ) : ℝ → ℝ := by
  classical
  exact if h : IsDomainTest U ψ then
    Classical.choose (exists_domain_scalar_pairing_representative_flux U hsT f u hQ hid ψ h.1 h.2.1
      h.2.2)
  else fun _ => 0

/-- The source-free case `Q = a∇u` of `domainTrace_flux`. -/
def domainTrace (U : Set (Vec d)) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) (ψ : Vec d → ℝ) : ℝ → ℝ :=
  domainTrace_flux U hsT f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity ψ

/-- The defining properties of `domainTrace`. -/
theorem domainTrace_spec_flux (U : Set (Vec d)) {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {ψ : Vec d → ℝ} (hψ : IsDomainTest U ψ) :
    ContinuousOn (domainTrace_flux U hsT f u hQ hid ψ) (Icc s T) ∧
      cauchyValuePairing u ψ =ᵐ[volume.restrict (Icc s T)] domainTrace_flux U hsT f u hQ hid ψ ∧
      domainTrace_flux U hsT f u hQ hid ψ s = ∫ x, f x * ψ x ∧
      ∀ x ∈ Icc s T, ∀ y ∈ Icc s T,
        domainTrace_flux U hsT f u hQ hid ψ y - domainTrace_flux U hsT f u hQ hid ψ x =
          ∫ t in x..y, -fieldPairing Q ψ t := by
  have h := Classical.choose_spec
    (exists_domain_scalar_pairing_representative_flux U hsT f u hQ hid ψ hψ.1 hψ.2.1 hψ.2.2)
  simp only [domainTrace_flux, hψ, ↓reduceDIte]
  exact h

/-- The source-free case `Q = a∇u` of `domainTrace_spec_flux`. -/
theorem domainTrace_spec (U : Set (Vec d)) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) {ψ : Vec d → ℝ} (hψ : IsDomainTest U ψ) :
    ContinuousOn (domainTrace U hsT ha f hf u hrep ψ) (Icc s T) ∧
      cauchyValuePairing u ψ =ᵐ[volume.restrict (Icc s T)] domainTrace U hsT ha f hf u hrep ψ ∧
      domainTrace U hsT ha f hf u hrep ψ s = ∫ x, f x * ψ x ∧
      ∀ x ∈ Icc s T, ∀ y ∈ Icc s T,
        domainTrace U hsT ha f hf u hrep ψ y - domainTrace U hsT ha f hf u hrep ψ x =
          ∫ t in x..y, -cauchyFluxPairing A u ψ t :=
  domainTrace_spec_flux U hsT f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hψ

theorem IsDomainTest.memLp {U : Set (Vec d)} {ψ : Vec d → ℝ} (hψ : IsDomainTest U ψ) :
    MemLp ψ 2 (volume : Measure (Vec d)) :=
  hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1

theorem IsDomainTest.add {U : Set (Vec d)} {ψ χ : Vec d → ℝ} (hψ : IsDomainTest U ψ)
    (hχ : IsDomainTest U χ) : IsDomainTest U (ψ + χ) :=
  ⟨hψ.1.add hχ.1, hψ.2.1.add hχ.2.1,
    (tsupport_add ψ χ).trans (union_subset hψ.2.2 hχ.2.2)⟩

theorem IsDomainTest.smul {U : Set (Vec d)} {ψ : Vec d → ℝ} (hψ : IsDomainTest U ψ) (c : ℝ) :
    IsDomainTest U (c • ψ) :=
  ⟨hψ.1.const_smul c, hψ.2.1.smul_left, (tsupport_smul_subset_right (fun _ : Vec d => c) ψ).trans
    hψ.2.2⟩

/-- The pairing of the Lions field with a sum, at almost every time. -/
theorem cauchyValuePairing_add_ae {s T : ℝ} (u : CauchyX d s T) {ψ χ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (volume : Measure (Vec d))) (hχ : MemLp χ 2 (volume : Measure (Vec d))) :
    ∀ᵐ t ∂(volume.restrict (Icc s T)),
      cauchyValuePairing u (ψ + χ) t = cauchyValuePairing u ψ t + cauchyValuePairing u χ t := by
  filter_upwards [cauchyEnergyValue_ae_sliceMemLp u] with t ht
  simp only [cauchyValuePairing, Pi.add_apply, mul_add]
  exact integral_add (ht.integrable_mul hψ) (ht.integrable_mul hχ)

theorem domainTrace_add_flux (U : Set (Vec d)) {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {ψ χ : Vec d → ℝ} (hψ : IsDomainTest U ψ)
    (hχ : IsDomainTest U χ) {t : ℝ} (ht : t ∈ Icc s T) :
    domainTrace_flux U hsT f u hQ hid (ψ + χ) t =
      domainTrace_flux U hsT f u hQ hid ψ t + domainTrace_flux U hsT f u hQ hid χ t := by
  obtain ⟨h1c, h1e, -⟩ := domainTrace_spec_flux U hsT f u hQ hid (hψ.add hχ)
  obtain ⟨h2c, h2e, -⟩ := domainTrace_spec_flux U hsT f u hQ hid hψ
  obtain ⟨h3c, h3e, -⟩ := domainTrace_spec_flux U hsT f u hQ hid hχ
  have hae : domainTrace_flux U hsT f u hQ hid (ψ + χ) =ᵐ[volume.restrict (Icc s T)]
      fun t => domainTrace_flux U hsT f u hQ hid ψ t + domainTrace_flux U hsT f u hQ hid χ t := by
    filter_upwards [h1e, h2e, h3e, cauchyValuePairing_add_ae u hψ.memLp hχ.memLp]
      with t e1 e2 e3 e4
    rw [← e1, e4, e2, e3]
  exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hae h1c (h2c.add h3c) ht

/-- The source-free case `Q = a∇u` of `domainTrace_add_flux`. -/
theorem domainTrace_add (U : Set (Vec d)) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) {ψ χ : Vec d → ℝ} (hψ : IsDomainTest U ψ)
    (hχ : IsDomainTest U χ) {t : ℝ} (ht : t ∈ Icc s T) :
    domainTrace U hsT ha f hf u hrep (ψ + χ) t =
      domainTrace U hsT ha f hf u hrep ψ t + domainTrace U hsT ha f hf u hrep χ t :=
  domainTrace_add_flux U hsT f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hψ hχ ht

theorem domainTrace_smul_flux (U : Set (Vec d)) {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {ψ : Vec d → ℝ} (hψ : IsDomainTest U ψ) (c : ℝ)
    {t : ℝ} (ht : t ∈ Icc s T) :
    domainTrace_flux U hsT f u hQ hid (c • ψ) t = c * domainTrace_flux U hsT f u hQ hid ψ t := by
  obtain ⟨h1c, h1e, -⟩ := domainTrace_spec_flux U hsT f u hQ hid (hψ.smul c)
  obtain ⟨h2c, h2e, -⟩ := domainTrace_spec_flux U hsT f u hQ hid hψ
  have hae : domainTrace_flux U hsT f u hQ hid (c • ψ) =ᵐ[volume.restrict (Icc s T)]
      fun t => c * domainTrace_flux U hsT f u hQ hid ψ t := by
    filter_upwards [h1e, h2e] with t e1 e2
    rw [← e1, ← e2]
    simp only [cauchyValuePairing, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hae h1c (continuousOn_const.mul h2c)
    ht

/-- The source-free case `Q = a∇u` of `domainTrace_smul_flux`. -/
theorem domainTrace_smul (U : Set (Vec d)) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) {ψ : Vec d → ℝ} (hψ : IsDomainTest U ψ) (c : ℝ)
    {t : ℝ} (ht : t ∈ Icc s T) :
    domainTrace U hsT ha f hf u hrep (c • ψ) t = c * domainTrace U hsT ha f hf u hrep ψ t :=
  domainTrace_smul_flux U hsT f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hψ c ht

/-- **The pairings are bounded on a compact at every time** (`domain_pairing_bound`). -/
theorem domainTrace_bound_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsDomainTest U ψ → tsupport ψ ⊆ K →
      ∀ t ∈ Icc s T,
        |domainTrace_flux U hsT f u hQ hid ψ t| ≤ C * (eLpNorm ψ 2 volume).toReal := by
  obtain ⟨M, hM, hbd⟩ := domain_pairing_bound_flux hU hsT f hf u hclose hQ hid hK hKU
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun ψ hψ hψK t ht => ?_⟩
  obtain ⟨hc, he, -⟩ := domainTrace_spec_flux U hsT f u hQ hid hψ
  exact hbd ψ hψ.memLp (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hψK h)) _
    hc he t ht

/-- The source-free case `Q = a∇u` of `domainTrace_bound_flux`. -/
theorem domainTrace_bound {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsDomainTest U ψ → tsupport ψ ⊆ K →
      ∀ t ∈ Icc s T,
        |domainTrace U hsT ha f hf u hrep ψ t| ≤ C * (eLpNorm ψ 2 volume).toReal :=
  domainTrace_bound_flux hU hsT f hf u hclose (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hK hKU

/-! ## The slice on a compact, at every time -/

/-- **The slice of the Lions field on a compact `K ⊆ U` at every time** (Riesz): there is
`g ∈ L²` with `∫ g ψ = v_ψ(t)` for every `C¹` test `ψ` supported in `K`. The functional
`φ ↦ v_{χφ}(t)` (a cutoff `χ = 1` near `K`) is bounded by `domainTrace_bound`, extended to `L²` and
represented by the library's `BoundedSmoothTrace.extend` and `hilbertDualRepresentative`; the
bound `‖g‖ ≤ C` holds with `C` independent of `t`. -/
theorem exists_domain_slice_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T, ∃ g : Vec d → ℝ, MemLp g 2 (volume : Measure (Vec d)) ∧
      (eLpNorm g 2 volume).toReal ≤ C ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        ∫ x, g x * ψ x = domainTrace_flux U hsT f u hQ hid ψ t := by
  obtain ⟨χ, hχs, hχc, hχU, hχ01, hχ1⟩ := exists_cutoff_of_isCompact hU hK hKU
  obtain ⟨C, hC0, hC⟩ := domainTrace_bound_flux hU hsT f hf u hclose hQ hid hχc hχU
  refine ⟨C, hC0, fun t ht => ?_⟩
  have hχ1' : ContDiff ℝ 1 χ := hχs.of_le (by exact_mod_cast le_top)
  have htest : ∀ φ : PDE.Parabolic.LionsRep.smoothCompactSubmodule d,
      IsDomainTest U (χ * (φ : Vec d → ℝ)) := fun φ =>
    ⟨hχ1'.mul φ.property.2, φ.property.1.mul_left, tsupport_mul_subset_left.trans hχU⟩
  let L : PDE.Parabolic.LionsRep.smoothCompactSubmodule d →ₗ[ℝ] ℝ :=
    { toFun := fun φ => domainTrace_flux U hsT f u hQ hid (χ * (φ : Vec d → ℝ)) t
      map_add' := fun φ φ' => by
        simp only [Submodule.coe_add, mul_add]
        exact domainTrace_add_flux U hsT f u hQ hid (htest φ) (htest φ') ht
      map_smul' := fun c φ => by
        simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        rw [mul_smul_comm]
        exact domainTrace_smul_flux U hsT f u hQ hid (htest φ) c ht }
  have hbound : ∀ φ, ‖L φ‖ ≤ C * ‖PDE.Parabolic.LionsRep.smoothCompactEmbedding d φ‖ := by
    intro φ
    have h1 := hC _ (htest φ) tsupport_mul_subset_left t ht
    have h2 : eLpNorm (χ * (φ : Vec d → ℝ)) 2 volume ≤ eLpNorm (φ : Vec d → ℝ) 2 volume := by
      refine eLpNorm_mono
        (hχ1'.continuous.mul (φ.property.2.continuous)).aestronglyMeasurable fun x => ?_
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      have hx := hχ01 x
      exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg hx.1]; exact hx.2)
    have h3 : ‖PDE.Parabolic.LionsRep.smoothCompactEmbedding d φ‖ =
        (eLpNorm (φ : Vec d → ℝ) 2 volume).toReal := by
      simp [PDE.Parabolic.LionsRep.smoothCompactEmbedding, Lp.norm_toLp]
    rw [h3, Real.norm_eq_abs]
    show |domainTrace_flux U hsT f u hQ hid (χ * (φ : Vec d → ℝ)) t| ≤ _
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact ENNReal.toReal_mono (PDE.Parabolic.LionsRep.smoothCompact_memLp φ).eLpNorm_ne_top h2
  let F : PDE.Parabolic.LionsRep.BoundedSmoothTrace d := ⟨L, C, hbound⟩
  set G : Lp ℝ 2 (volume : Measure (Vec d)) :=
    PDE.Parabolic.LionsRep.hilbertDualRepresentative F.extend with hG
  have hFn : ‖F.extend‖ ≤ C := by
    unfold PDE.Parabolic.LionsRep.BoundedSmoothTrace.extend
    exact LinearMap.opNorm_extendOfNorm_le
      (PDE.Parabolic.LionsRep.smoothCompactEmbedding_denseRange d) hC0 hbound
  have hGn : (eLpNorm G 2 volume).toReal ≤ C := by
    rw [← Lp.norm_def, hG, PDE.Parabolic.LionsRep.hilbertDualRepresentative,
      LinearIsometryEquiv.norm_map]
    exact hFn
  refine ⟨G, Lp.memLp G, hGn, fun ψ hψ1 hψc hψK => ?_⟩
  let φ : PDE.Parabolic.LionsRep.smoothCompactSubmodule d := ⟨ψ, hψc, hψ1⟩
  have hpair := PDE.Parabolic.LionsRep.hilbertDualRepresentative_pairing F.extend
    (PDE.Parabolic.LionsRep.smoothCompactEmbedding d φ)
  rw [PDE.Parabolic.LionsRep.BoundedSmoothTrace.extend_apply] at hpair
  have hχψ : χ * ψ = ψ := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · simp [(hχ1 x (hψK hx)).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hinner : inner ℝ G (PDE.Parabolic.LionsRep.smoothCompactEmbedding d φ) =
      ∫ x, G x * ψ x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(PDE.Parabolic.LionsRep.smoothCompact_memLp φ).coeFn_toLp] with x hx
    change inner ℝ (G x)
      (((PDE.Parabolic.LionsRep.smoothCompact_memLp φ).toLp (φ : Vec d → ℝ)) x) = _
    rw [hx, Real.inner_apply]
  rw [← hinner, hpair]
  change domainTrace_flux U hsT f u hQ hid (χ * ψ) t = _
  rw [hχψ]

/-- The source-free case `Q = a∇u` of `exists_domain_slice_flux`. -/
theorem exists_domain_slice {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T, ∃ g : Vec d → ℝ, MemLp g 2 (volume : Measure (Vec d)) ∧
      (eLpNorm g 2 volume).toReal ≤ C ∧
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        ∫ x, g x * ψ x = domainTrace U hsT ha f hf u hrep ψ t :=
  exists_domain_slice_flux hU hsT f hf u hclose (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hK
      hKU

/-! ## The mollified field is the pairing with the kernel test, at every time -/

/-- The whole-space time-slice mollification is the pairing with the kernel test. -/
theorem mollT_univ_eq_cauchyValuePairing {s T : ℝ} (u : CauchyX d s T) (a : ℝ) (x : Vec d)
    (t : ℝ) :
    mollT a univ (cauchyEnergyValue u) (x, t) = cauchyValuePairing u (cauchyKernelTest a x) t := by
  rw [PDE.Parabolic.Energy.mollT_eq]
  simp only [indicator_univ, cauchyValuePairing, cauchyKernelTest]
  congr 1
  funext y
  ring

/-- For `x ∈ U_a` the kernel `k_a(x - ·)` is a test of `U`. -/
theorem isDomainTest_cauchyKernelTest {U : Set (Vec d)} {a : ℝ} (haε : 0 < a) {x : Vec d}
    (hx : x ∈ interiorSet U a) : IsDomainTest U (cauchyKernelTest a x) :=
  ⟨cauchyKernelTest_contDiff_one a x, cauchyKernelTest_hasCompactSupport haε x,
    (cauchyKernelTest_tsupport_subset haε x).trans hx⟩

/-- **The joint representative of `u_a` is the pairing with the kernel test at every time**: a
field with continuous time sections, equal to `u_a(x, ·)` at almost every time, equals
`v_{k_a(x - ·)}` on `[s, T]`. -/
theorem eq_domainTrace_cauchyKernelTest_flux (U : Set (Vec d)) {s T : ℝ} (hsT : s < T) (f : Vec d
    → ℝ)
    (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {a : ℝ} (haε : 0 < a) {w : Vec d × ℝ → ℝ}
    {x : Vec d} (hx : x ∈ interiorSet U a) (hwcont : ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hwsec : (fun t => mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[volume.restrict (Icc s T)]
      (fun t => w (x, t))) {t : ℝ} (ht : t ∈ Icc s T) :
    w (x, t) = domainTrace_flux U hsT f u hQ hid (cauchyKernelTest a x) t := by
  obtain ⟨hc, he, -⟩ := domainTrace_spec_flux U hsT f u hQ hid (isDomainTest_cauchyKernelTest haε
      hx)
  have hae : (fun t => w (x, t)) =ᵐ[volume.restrict (Icc s T)]
      domainTrace_flux U hsT f u hQ hid (cauchyKernelTest a x) := by
    filter_upwards [hwsec, he] with t h1 h2
    rw [← h1, mollT_univ_eq_cauchyValuePairing, h2]
  exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hae hwcont hc ht

/-- The source-free case `Q = a∇u` of `eq_domainTrace_cauchyKernelTest_flux`. -/
theorem eq_domainTrace_cauchyKernelTest (U : Set (Vec d)) {lam Lam s T : ℝ} {A : ParCoeffField d}
    (hsT : s < T) (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) {a : ℝ} (haε : 0 < a) {w : Vec d × ℝ → ℝ}
    {x : Vec d} (hx : x ∈ interiorSet U a) (hwcont : ContinuousOn (fun t => w (x, t)) (Icc s T))
    (hwsec : (fun t => mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[volume.restrict (Icc s T)]
      (fun t => w (x, t))) {t : ℝ} (ht : t ∈ Icc s T) :
    w (x, t) = domainTrace U hsT ha f hf u hrep (cauchyKernelTest a x) t :=
  eq_domainTrace_cauchyKernelTest_flux U hsT f u (isSlabFlux_energyFlux ha u) hrep.fluxIdentity
      haε hx hwcont hwsec ht

/-- **The time-slice mollifications converge almost everywhere on a slab**, when almost every
slice is locally integrable. -/
theorem ae_tendsto_mollT {m : Vec d × ℝ → ℝ} (hm : Measurable m) {J : Set ℝ}
    (hslice : ∀ᵐ t ∂(volume.restrict J), LocallyIntegrable (fun x => m (x, t)) volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ z ∂(volume.restrict ((univ : Set (Vec d)) ×ˢ J)),
      Tendsto (fun n => mollT (ε n) univ m z) atTop (𝓝 (m z)) := by
  have h1 : ∀ n, Measurable (fun z => mollT (ε n) univ m z - m z) := fun n =>
    (PDE.Parabolic.Energy.stronglyMeasurable_mollT MeasurableSet.univ hm (ε n)).measurable.sub hm
  have hset : {z : Vec d × ℝ | Tendsto (fun n => mollT (ε n) univ m z) atTop (𝓝 (m z))} =
      {z | Tendsto (fun n => mollT (ε n) univ m z - m z) atTop (𝓝 0)} := by
    ext z
    exact tendsto_sub_nhds_zero_iff.symm
  have hmeas : MeasurableSet
      {z : Vec d × ℝ | Tendsto (fun n => mollT (ε n) univ m z) atTop (𝓝 (m z))} := by
    rw [hset]
    exact measurableSet_tendsto (𝓝 (0 : ℝ)) h1
  rw [PDE.Parabolic.Energy.volume_restrict_prod, Measure.restrict_univ]
  refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
  refine (Measure.ae_ae_comm (p := fun x t =>
    Tendsto (fun n => mollT (ε n) univ m (x, t)) atTop (𝓝 (m (x, t)))) hmeas).2 ?_
  filter_upwards [hslice] with t ht
  filter_upwards [ae_tendsto_wholeSpaceMollify ht hε hε0] with x hx
  simpa [mollT, indicator_univ] using hx

/-! ## The every-time representative -/

/-- **The every-time representative of the Lions field on `U`**: a measurable `v` such that at
every time `t ∈ [s, T]` the slice `v(·, t)` pairs with every test `ψ` of `U` as `v_ψ(t)`, and is
locally `L²` on `U`, uniformly in time on compacts; `v` is the Lions field almost everywhere on
`U × [s, T]`. It is
`limsup_n u_{ε_n}` (the representatives of `exists_domain_mollified_joint_representative`,
`ε_n = 1/(n+1)`); on a compact `K` at time `t`, `u_{ε_n}(x, t)` is the mollification of the Riesz
slice of `exists_domain_slice`, which converges almost everywhere (`ae_tendsto_wholeSpaceMollify`).
Almost everywhere on the slab, `u_{ε_n}` is the mollification of the Lions field
(`ae_tendsto_mollT`). -/
theorem exists_domain_representative_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) :
    ∃ v : Vec d × ℝ → ℝ, Measurable v ∧
      (∀ ψ : Vec d → ℝ, IsDomainTest U ψ → ∀ t ∈ Icc s T,
        ∫ x, v (x, t) * ψ x = domainTrace_flux U hsT f u hQ hid ψ t) ∧
      (∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∀ t ∈ Icc s T,
        MemLp (fun x => v (x, t)) 2 (volume.restrict K)) ∧
      (∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T,
        (eLpNorm (fun x => v (x, t)) 2 (volume.restrict K)).toReal ≤ C) ∧
      ∀ᵐ z ∂(volume.restrict (U ×ˢ Icc s T)), v z = cauchyEnergyValue u z := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : ∀ n, ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ x ∈ interiorSet U (ε n),
        (fun t => mollT (ε n) univ (cauchyEnergyValue u) (x, t)) =ᵐ[
          volume.restrict (Icc s T)] (fun t => w (x, t))) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U (ε n) ×ˢ Icc s T)),
        w z = mollT (ε n) univ (cauchyEnergyValue u) z) := fun n =>
    exists_domain_mollified_joint_representative_flux hU hsT (hε n) f u hQ hid
  choose w hwm hwcont hwsec hwae using hw
  set v : Vec d × ℝ → ℝ := fun z => limsup (fun n => w n z) atTop with hvdef
  have hvm : Measurable v := Measurable.limsup hwm
  -- on the interior of a compact, `v(·, t)` is the Riesz slice almost everywhere
  have hloc : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T,
      ∃ g : Vec d → ℝ, MemLp g 2 (volume : Measure (Vec d)) ∧
        (eLpNorm g 2 volume).toReal ≤ C ∧
        (∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          ∫ x, g x * ψ x = domainTrace_flux U hsT f u hQ hid ψ t) ∧
        ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ interior K → v (x, t) = g x := by
    intro K hK hKU
    obtain ⟨C, hC0, hslice⟩ := exists_domain_slice_flux hU hsT f hf u hclose hQ hid hK hKU
    refine ⟨C, hC0, fun t ht => ?_⟩
    obtain ⟨g, hg, hgC, hgψ⟩ := hslice t ht
    refine ⟨g, hg, hgC, hgψ, ?_⟩
    filter_upwards [ae_tendsto_wholeSpaceMollify (hg.locallyIntegrable (by norm_num)) hε hε0]
      with x hx hxK
    obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 isOpen_interior x hxK
    have hev : ∀ᶠ n in atTop, Metric.closedBall x (ε n) ⊆ K := by
      filter_upwards [(tendsto_order.1 hε0).2 r hr] with n hn
      exact (Metric.closedBall_subset_ball hn).trans (hrK.trans interior_subset)
    have heq : ∀ᶠ n in atTop, w n (x, t) = PDE.wholeSpaceMollify (ε n) g x := by
      filter_upwards [hev] with n hn
      have hxU : x ∈ interiorSet U (ε n) := hn.trans hKU
      rw [eq_domainTrace_cauchyKernelTest_flux U hsT f u hQ hid (hε n) hxU (hwcont n x)
        (hwsec n x hxU) ht, ← integral_mul_cauchyKernelTest_eq]
      exact (hgψ _ (cauchyKernelTest_contDiff_one _ x) (cauchyKernelTest_hasCompactSupport (hε n) x)
        ((cauchyKernelTest_tsupport_subset (hε n) x).trans hn)).symm
    exact (hx.congr' (heq.mono fun n hn => hn.symm)).limsup_eq
  -- a compact neighbourhood in `U` of a compact of `U`
  have hnbhd : ∀ K : Set (Vec d), IsCompact K → K ⊆ U →
      ∃ K' : Set (Vec d), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' := by
    intro K hK hKU
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
    refine ⟨cthickening δ K, hK.cthickening, hδU, ?_⟩
    exact (self_subset_thickening hδ K).trans
      (interior_maximal (thickening_subset_cthickening δ K) isOpen_thickening)
  -- on a compact `K`, `v(·, t)` is the slice of a neighbourhood almost everywhere
  have hKslice : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T,
      ∃ g : Vec d → ℝ, MemLp g 2 (volume : Measure (Vec d)) ∧
        (eLpNorm g 2 volume).toReal ≤ C ∧
        (fun x => v (x, t)) =ᵐ[volume.restrict K] g := by
    intro K hK hKU
    obtain ⟨K', hK', hK'U, hsub⟩ := hnbhd K hK hKU
    obtain ⟨C, hC0, hK'loc⟩ := hloc K' hK' hK'U
    refine ⟨C, hC0, fun t ht => ?_⟩
    obtain ⟨g, hg, hgC, -, hvg⟩ := hK'loc t ht
    refine ⟨g, hg, hgC, ?_⟩
    rw [EventuallyEq, ae_restrict_iff' hK.measurableSet]
    filter_upwards [hvg] with x hx hxK
    exact hx (hsub hxK)
  refine ⟨v, hvm, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ t ht
    obtain ⟨K', hK', hK'U, hsub⟩ := hnbhd (tsupport ψ) hψ.2.1 hψ.2.2
    obtain ⟨_, -, hK'loc⟩ := hloc K' hK' hK'U
    obtain ⟨g, -, -, hgψ, hvg⟩ := hK'loc t ht
    rw [← hgψ ψ hψ.1 hψ.2.1 (hsub.trans interior_subset)]
    refine integral_congr_ae ?_
    filter_upwards [hvg] with x hx
    by_cases hxψ : x ∈ tsupport ψ
    · rw [hx (hsub hxψ)]
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  · intro K hK hKU t ht
    obtain ⟨_, -, hKs⟩ := hKslice K hK hKU
    obtain ⟨g, hg, -, hvg⟩ := hKs t ht
    exact (hg.restrict K).ae_eq hvg.symm
  · intro K hK hKU
    obtain ⟨C, hC0, hKs⟩ := hKslice K hK hKU
    refine ⟨C, hC0, fun t ht => ?_⟩
    obtain ⟨g, hg, hgC, hvg⟩ := hKs t ht
    rw [eLpNorm_congr_ae hvg]
    exact (ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hgC
  · have hconv := ae_tendsto_mollT (cauchyEnergyValue_stronglyMeasurable u).measurable
      (J := Icc s T) ((cauchyEnergyValue_ae_sliceMemLp u).mono fun t ht =>
        ht.locallyIntegrable (by norm_num)) hε hε0
    have hconvU : ∀ᵐ z ∂(volume.restrict (U ×ˢ Icc s T)),
        Tendsto (fun n => mollT (ε n) univ (cauchyEnergyValue u) z) atTop
          (𝓝 (cauchyEnergyValue u z)) :=
      ae_mono (Measure.restrict_mono (prod_mono (subset_univ U) subset_rfl) le_rfl) hconv
    have hwn : ∀ n, ∀ᵐ z ∂(volume.restrict (U ×ˢ Icc s T)),
        z ∈ interiorSet U (ε n) ×ˢ Icc s T →
          w n z = mollT (ε n) univ (cauchyEnergyValue u) z := fun n =>
      ae_restrict_of_ae ((ae_restrict_iff'
        ((measurableSet_interiorSet hU (hε n).le).prod measurableSet_Icc)).1 (hwae n))
    filter_upwards [hconvU, ae_all_iff.2 hwn,
      ae_restrict_mem (hU.measurableSet.prod measurableSet_Icc)] with z hz hzw hzU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z.1 hzU.1
    have heq : ∀ᶠ n in atTop, w n z = mollT (ε n) univ (cauchyEnergyValue u) z := by
      filter_upwards [(tendsto_order.1 hε0).2 r hr] with n hn
      exact hzw n ⟨(Metric.closedBall_subset_ball hn).trans hrU, hzU.2⟩
    exact (hz.congr' (heq.mono fun n hn => hn.symm)).limsup_eq

/-- The source-free case `Q = a∇u` of `exists_domain_representative_flux`. -/
theorem exists_domain_representative {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) :
    ∃ v : Vec d × ℝ → ℝ, Measurable v ∧
      (∀ ψ : Vec d → ℝ, IsDomainTest U ψ → ∀ t ∈ Icc s T,
        ∫ x, v (x, t) * ψ x = domainTrace U hsT ha f hf u hrep ψ t) ∧
      (∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∀ t ∈ Icc s T,
        MemLp (fun x => v (x, t)) 2 (volume.restrict K)) ∧
      (∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T,
        (eLpNorm (fun x => v (x, t)) 2 (volume.restrict K)).toReal ≤ C) ∧
      ∀ᵐ z ∂(volume.restrict (U ×ˢ Icc s T)), v z = cauchyEnergyValue u z :=
  exists_domain_representative_flux hU hsT f hf u hclose (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity

end QSH.CauchyDirichlet
