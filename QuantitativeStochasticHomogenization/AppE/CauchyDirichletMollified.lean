import QuantitativeStochasticHomogenization.AppE.CauchyDirichletEnergy
import EllipticRegularity.Parabolic.Cauchy.Lions.MollifiedLocalBound

/-!
# The Cauchy–Dirichlet problem on `U`: the interior fixed-scale mollified field

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667). For the Lions pair `u` over the tests of an open set `U` (`DomainRepresents`) and a
fixed scale `a > 0`, the spatial mollification `u_a(x, t) = ∫ k_a(x - y) u(y, t) dy` is studied at
the interior points
`x ∈ U_a := {x | Metric.closedBall x a ⊆ U}` (sup norm; `interiorSet`), where the centered
kernel `k_a(x - ·)` is a test of `U`. These are copies of the library's whole-space lemmas
`exists_cauchy_mollified_time_representative`, `exists_cauchy_mollified_joint_representative` and
`exists_cauchy_mollified_global_pointwise_bound` (`PDE.Parabolic.Lions`) with `DomainRepresents`
and the centers restricted to `U_a`:

* `exists_domain_mollified_time_representative`: at `x ∈ U_a`, `t ↦ u_a(x, t)` has a continuous
  representative on `[s, T]` with initial value `∫ f k_a(x - ·)` and increments given by the flux;
* `exists_domain_mollified_joint_representative`: a jointly measurable `w` with continuous time
  sections, equal to `u_a` at almost every time for each `x ∈ U_a`, and almost everywhere on
  `U_a × [s, T]`;
* `exists_domain_mollified_pointwise_bound`: in addition `|w(x, t)| ≤ B` for every `x ∈ U_a` and
  every `t ∈ [s, T]`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (ParCoeffField IsParabolicCoeff)

variable {d : ℕ}

/-- The centers `x` whose closed sup-norm ball `Metric.closedBall x a` (a cube; the support of
the library kernel `cauchyKernelTest a x`) lies in `U`. Not `QSH.ball`, which is Euclidean. -/
def interiorSet (U : Set (Vec d)) (a : ℝ) : Set (Vec d) := {x | Metric.closedBall x a ⊆ U}

/-- For an open `U` and `a ≥ 0`, the interior set `U_a` is open. -/
theorem isOpen_interiorSet {U : Set (Vec d)} (hU : IsOpen U) {a : ℝ} (ha : 0 ≤ a) :
    IsOpen (interiorSet U a) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x a).exists_cthickening_subset_open hU hx
  refine ⟨δ, hδ, fun y hy => ?_⟩
  intro z hz
  apply hsub
  rw [cthickening_closedBall hδ.le ha]
  have hyx : dist y x < δ := hy
  have hzy : dist z y ≤ a := hz
  change dist z x ≤ δ + a
  linarith [dist_triangle z y x]

theorem measurableSet_interiorSet {U : Set (Vec d)} (hU : IsOpen U) {a : ℝ} (ha : 0 ≤ a) :
    MeasurableSet (interiorSet U a) :=
  (isOpen_interiorSet hU ha).measurableSet

/-- **The mollified field at an interior center** (copy of
`exists_cauchy_mollified_time_representative` with `DomainRepresents`): for `x ∈ U_a` the time
section of the spatial mollification has a continuous representative on `[s, T]`, with initial
value `∫ f k_a(x - ·)` and increments `-∫ F`, `F` the flux pairing with `k_a(x - ·)`. -/
theorem exists_domain_mollified_time_representative_flux (U : Set (Vec d)) {s T a : ℝ}
    (hsT : s < T) (haε : 0 < a) (f : Vec d → ℝ) (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {x : Vec d}
    (hx : x ∈ interiorSet U a) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc s T) ∧
      (fun t => PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[
        volume.restrict (Icc s T)] v ∧
      v s = ∫ y, f y * cauchyKernelTest a x y ∧
      ∀ p ∈ Icc s T, ∀ q ∈ Icc s T,
        v q - v p = ∫ t in p..q, -fieldPairing Q (cauchyKernelTest a x) t := by
  obtain ⟨v, hvcont, hvae, hvis, hvinc⟩ :=
    exists_domain_scalar_pairing_representative_flux U hsT f u hQ hid (cauchyKernelTest a x)
      (cauchyKernelTest_contDiff_one a x) (cauchyKernelTest_hasCompactSupport haε x)
      ((cauchyKernelTest_tsupport_subset haε x).trans hx)
  refine ⟨v, hvcont, ?_, hvis, hvinc⟩
  filter_upwards [hvae] with t ht
  rw [cauchyValuePairing_kernelTest_eq_mollT] at ht
  exact ht

/-- The source-free case `Q = a∇u` of `exists_domain_mollified_time_representative_flux`. -/
theorem exists_domain_mollified_time_representative (U : Set (Vec d)) {lam Lam s T a : ℝ}
    {A : ParCoeffField d} (hsT : s < T) (ha : IsParabolicCoeff lam Lam A univ (Icc s T))
    (haε : 0 < a) (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T) (hrep : DomainRepresents U ha f hf u) {x : Vec d}
    (hx : x ∈ interiorSet U a) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc s T) ∧
      (fun t => PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[
        volume.restrict (Icc s T)] v ∧
      v s = ∫ y, f y * cauchyKernelTest a x y ∧
      ∀ p ∈ Icc s T, ∀ q ∈ Icc s T,
        v q - v p = ∫ t in p..q, -cauchyFluxPairing A u (cauchyKernelTest a x) t :=
  exists_domain_mollified_time_representative_flux U hsT haε f u (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity hx

/-- **Joint representative of the interior mollified field** (copy of
`exists_cauchy_mollified_joint_representative`): a measurable `w` with continuous time sections at
every center, equal to the mollification at almost every time for each `x ∈ U_a`, and almost
everywhere on `U_a × [s, T]`. -/
theorem exists_domain_mollified_joint_representative_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T a : ℝ} (hsT : s < T)
    (haε : 0 < a) (f : Vec d → ℝ)
    (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) :
    ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ x ∈ interiorSet U a,
        (fun t => PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[
          volume.restrict (Icc s T)] (fun t => w (x, t))) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U a ×ˢ Icc s T)),
        w z = PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) z) := by
  set S := interiorSet U a with hSdef
  have hSm : MeasurableSet S := measurableSet_interiorSet hU haε.le
  let m : Vec d × ℝ → ℝ := PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u)
  have hm : StronglyMeasurable m :=
    PDE.Parabolic.Energy.stronglyMeasurable_mollT MeasurableSet.univ
      (cauchyEnergyValue_stronglyMeasurable u).measurable a
  let g : Vec d × ℝ → ℝ := (S ×ˢ (univ : Set ℝ)).indicator m
  have hg : StronglyMeasurable g := hm.indicator (hSm.prod MeasurableSet.univ)
  have hgS : ∀ x ∈ S, ∀ t, g (x, t) = m (x, t) := fun x hx t =>
    indicator_of_mem (mem_prod.2 ⟨hx, mem_univ t⟩) m
  have hgN : ∀ x ∉ S, ∀ t, g (x, t) = 0 := fun x hx t =>
    indicator_of_notMem (fun h => hx (mem_prod.1 h).1) m
  have hpoint : ∀ x : Vec d, ∃ v : ℝ → ℝ,
      ContinuousOn v (Icc s T) ∧ (fun t => g (x, t)) =ᵐ[volume.restrict (Icc s T)] v := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨v, hv, hae, -, -⟩ :=
        exists_domain_mollified_time_representative_flux U hsT haε f u hQ hid hx
      refine ⟨v, hv, ?_⟩
      filter_upwards [hae] with t ht
      rw [hgS x hx t]
      exact ht
    · exact ⟨fun _ => 0, continuousOn_const,
        Filter.Eventually.of_forall fun t => hgN x hx t⟩
  obtain ⟨w, hwm, hwcont, hwsec⟩ := exists_measurable_continuousOn_timeRepresentative hsT hg hpoint
  refine ⟨w, hwm, hwcont, fun x hx => ?_, ?_⟩
  · filter_upwards [hwsec x] with t ht
    rw [← ht, hgS x hx t]
  · have hmeasEq : MeasurableSet {z : Vec d × ℝ | w z = m z} :=
      measurableSet_eq_fun hwm hm.measurable
    rw [PDE.Parabolic.Energy.volume_restrict_prod, Measure.ae_prod_iff_ae_ae hmeasEq]
    filter_upwards [ae_restrict_mem hSm] with x hx
    filter_upwards [hwsec x] with t ht
    change w (x, t) = m (x, t)
    rw [← ht, hgS x hx t]

/-- The source-free case `Q = a∇u` of `exists_domain_mollified_joint_representative_flux`. -/
theorem exists_domain_mollified_joint_representative {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T a : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (haε : 0 < a) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) :
    ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ x ∈ interiorSet U a,
        (fun t => PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[
          volume.restrict (Icc s T)] (fun t => w (x, t))) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U a ×ˢ Icc s T)),
        w z = PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) z) :=
  exists_domain_mollified_joint_representative_flux hU hsT haε f u (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity

private theorem abs_intervalIntegral_flux_le {s T t : ℝ} (ht : t ∈ Icc s T) {F : ℝ → ℝ}
    (hF : Integrable F (volume.restrict (Icc s T))) :
    |∫ r in s..t, -F r| ≤ ∫ r, |F r| ∂(volume.restrict (Icc s T)) := by
  have hFOn : IntegrableOn F (Icc s T) volume := hF
  have hsub : Ioc s t ⊆ Icc s T := fun r hr => ⟨le_of_lt hr.1, hr.2.trans ht.2⟩
  have hIocAbs : IntegrableOn (fun r => |F r|) (Ioc s t) volume := (hFOn.mono_set hsub).abs
  have hnorm : ‖∫ r in Ioc s t, -F r‖ ≤ ∫ r in Ioc s t, |F r| := by
    apply norm_integral_le_of_norm_le hIocAbs
    filter_upwards [] with r
    simp [Real.norm_eq_abs]
  have hmono := setIntegral_mono_set hFOn.abs
    (Filter.Eventually.of_forall fun r => abs_nonneg (F r) :
      0 ≤ᵐ[volume.restrict (Icc s T)] fun r => |F r|)
    (Filter.Eventually.of_forall fun r hr => hsub hr : Ioc s t ≤ᵐ[volume] Icc s T)
  calc |∫ r in s..t, -F r| = ‖∫ r in Ioc s t, -F r‖ := by
        rw [intervalIntegral.integral_of_le ht.1, Real.norm_eq_abs]
    _ ≤ ∫ r in Ioc s t, |F r| := hnorm
    _ ≤ ∫ r, |F r| ∂(volume.restrict (Icc s T)) := by
        simpa [MeasureTheory.integral_def] using hmono

/-- **Every-time bound of the interior mollified field** (copy of
`exists_cauchy_mollified_global_pointwise_bound`): the joint representative of
`exists_domain_mollified_joint_representative` satisfies `|w(x, t)| ≤ B` for every `x ∈ U_a` and
every `t ∈ [s, T]`, with `B = ‖f‖ ‖k_a‖ + Σ_i ‖∂_i k_a‖ ∫ ‖(A∇u)_i(·, t)‖_{L²} dt` independent of
the center and of the time. -/
theorem exists_domain_mollified_pointwise_bound_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T a : ℝ} (hsT : s < T)
    (haε : 0 < a) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) :
    ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ x ∈ interiorSet U a,
        (fun t => PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[
          volume.restrict (Icc s T)] (fun t => w (x, t))) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U a ×ˢ Icc s T)),
        w z = PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) z) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ interiorSet U a, ∀ t ∈ Icc s T, |w (x, t)| ≤ B := by
  obtain ⟨w, hwm, hwcont, hwsec, hwae⟩ :=
    exists_domain_mollified_joint_representative_flux hU hsT haε f u hQ hid
  let hkernel0 : MemLp (cauchyKernelTest a (0 : Vec d)) 2 (volume : Measure (Vec d)) :=
    cauchyKernelTest_memLp haε 0
  let Cflux : ℝ := ∑ i : Fin d,
      ‖cauchyGradientTestLp
        (cauchyKernelTest_contDiff_one a (0 : Vec d))
        (cauchyKernelTest_hasCompactSupport haε (0 : Vec d)) i‖ *
        ∫ t, Real.sqrt (∫ y, (Q (y, t) i) ^ 2)
          ∂(volume.restrict (Icc s T))
  let B : ℝ := ‖hf.toLp f‖ * ‖hkernel0.toLp (cauchyKernelTest a (0 : Vec d))‖ + Cflux
  have hCflux : 0 ≤ Cflux := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (norm_nonneg _)
    apply integral_nonneg_of_ae
    filter_upwards [] with t
    exact Real.sqrt_nonneg _
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hCflux
  refine ⟨w, hwm, hwcont, hwsec, hwae, B, hB, ?_⟩
  intro x hx t ht
  obtain ⟨v, hvcont, hvAe, hv0, hvinc⟩ :=
    exists_domain_mollified_time_representative_flux U hsT haε f u hQ hid hx
  have hwv : (fun r => w (x, r)) =ᵐ[volume.restrict (Icc s T)] v := (hwsec x hx).symm.trans hvAe
  have heq : EqOn (fun r => w (x, r)) v (Icc s T) :=
    MeasureTheory.Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hwv (hwcont x) hvcont
  have hkernelx : MemLp (cauchyKernelTest a x) 2 (volume : Measure (Vec d)) :=
    cauchyKernelTest_memLp haε x
  have hkernelNorm : ‖hkernelx.toLp (cauchyKernelTest a x)‖ =
      ‖hkernel0.toLp (cauchyKernelTest a (0 : Vec d))‖ :=
    cauchyKernelTest_norm_eq x hkernelx hkernel0
  have hv0bound : |v s| ≤ ‖hf.toLp f‖ * ‖hkernel0.toLp (cauchyKernelTest a (0 : Vec d))‖ := by
    rw [hv0, ← hkernelNorm]
    exact cauchyKernelInitialPairing_abs_le hf x hkernelx
  have hfluxInt : Integrable (fieldPairing Q (cauchyKernelTest a x))
      (volume.restrict (Icc s T)) :=
    (fieldPairing_memLp hQ (cauchyKernelTest_contDiff_one _ x)
      (cauchyKernelTest_hasCompactSupport haε x)).integrable (by norm_num)
  have hfluxFull : (∫ r, |fieldPairing Q (cauchyKernelTest a x) r|
      ∂(volume.restrict (Icc s T))) ≤ Cflux := by
    simpa [Cflux] using fieldKernelPairing_integral_abs_le hQ haε x
  have hvDiff : |v t - v s| ≤ Cflux := by
    rw [hvinc s ⟨le_rfl, hsT.le⟩ t ht]
    exact (abs_intervalIntegral_flux_le ht hfluxInt).trans hfluxFull
  have hwt : w (x, t) = v t := heq ht
  rw [hwt]
  calc |v t| = |(v t - v s) + v s| := by rw [sub_add_cancel]
    _ ≤ |v t - v s| + |v s| := abs_add_le _ _
    _ ≤ Cflux + ‖hf.toLp f‖ * ‖hkernel0.toLp (cauchyKernelTest a (0 : Vec d))‖ :=
        add_le_add hvDiff hv0bound
    _ = B := add_comm _ _

/-- The source-free case `Q = a∇u` of `exists_domain_mollified_pointwise_bound_flux`. -/
theorem exists_domain_mollified_pointwise_bound {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T a : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (haε : 0 < a) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T)
    (hrep : DomainRepresents U ha f hf u) :
    ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
      (∀ x, ContinuousOn (fun t => w (x, t)) (Icc s T)) ∧
      (∀ x ∈ interiorSet U a,
        (fun t => PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) (x, t)) =ᵐ[
          volume.restrict (Icc s T)] (fun t => w (x, t))) ∧
      (∀ᵐ z ∂(volume.restrict (interiorSet U a ×ˢ Icc s T)),
        w z = PDE.Parabolic.Energy.mollT a univ (cauchyEnergyValue u) z) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ interiorSet U a, ∀ t ∈ Icc s T, |w (x, t)| ≤ B :=
  exists_domain_mollified_pointwise_bound_flux hU hsT haε f hf u (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity

end QSH.CauchyDirichlet
