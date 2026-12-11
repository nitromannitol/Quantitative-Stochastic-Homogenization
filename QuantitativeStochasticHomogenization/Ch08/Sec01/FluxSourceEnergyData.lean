import EllipticRegularity.Parabolic.Energy.Fubini

/-!
# The abstract energy identity with a scalar source: data, pointwise identity, Fubini step

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, the energy inequality (8.88) for `∂ₜw = ∇·(a∇w + F) + f` in the proof of Lemma 8.25.
The book computes `∂ₜ ½ ∫ w² ψ` pointwise in time and integrates. The library's abstract energy
identity (`PDE.Parabolic.Energy.Data`, the proof of Lemma 5.6 of the parabolic part of the
elliptic regularity library) treats `∂ₜu = ∇·G`. This file and `FluxSourceEnergyLimit.lean` give
the same argument for `∂ₜu = ∇·G + f` with a square-integrable scalar `f`:

* `FluxSourceData d` is `Data d` with the source `f`; its mollified weak time-slice identity has
  the extra term `∫∫ k_a(x - y) f(y, σ)`;
* the mollified time derivative is `D̂_a + F̂_a`, where `F̂_a(x, σ) = ∫_{K1} k_a(x - y) f(y, σ) dy`
  is the mollified source (`Dh`, `Df`);
* `pointwise_identity`: the absolutely continuous chain rule in time at fixed `x ∈ K`;
* `energy_spacetime`: the same identity integrated over `K` (Fubini), with the three integrands
  `φ ∂ₜφ v²`, `φ² v D̂_a` and `φ² v F̂_a`.

Each step follows the corresponding file of the library (`Energy/Pointwise`, `Energy/Bounds`,
`Energy/Fubini`) with `D̂_a + F̂_a` in place of `D̂_a`.
-/

open MeasureTheory Set Filter Topology Metric
open PDE (Vec basisVec parTimeDeriv parSpaceGrad wholeSpaceMollify)
open PDE.Parabolic.Energy

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The data of the abstract energy identity for `∂ₜu = ∇·G + f`: those of
`PDE.Parabolic.Energy.Data` with a square-integrable source `f`, whose mollified weak time-slice
identity carries the source term. -/
structure FluxSourceData (d : ℕ) where
  K : Set (Vec d)
  hK : IsCompact K
  δ0 : ℝ
  hδ0 : 0 < δ0
  hδ1 : δ0 ≤ 1
  s : ℝ
  t : ℝ
  hst : s < t
  u : Vec d × ℝ → ℝ
  Du : Vec d × ℝ → Vec d
  G : Vec d × ℝ → Vec d
  f : Vec d × ℝ → ℝ
  φ : Vec d × ℝ → ℝ
  hφ : ContDiff ℝ 1 φ
  hφK : ∀ x τ, τ ∈ Icc s t → x ∈ cthickening (2 * δ0) K → x ∉ K → φ (x, τ) = 0
  hDum : ∀ i, Measurable fun z => Du z i
  hGm : ∀ i, Measurable fun z => G z i
  hfm : Measurable f
  hu2 : MemLp u 2 (volume.restrict (cthickening δ0 K ×ˢ Ioc s t))
  hDu2 : ∀ i, MemLp (fun z => Du z i) 2 (volume.restrict (cthickening δ0 K ×ˢ Ioc s t))
  hG2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (cthickening δ0 K ×ˢ Ioc s t))
  hf2 : MemLp f 2 (volume.restrict (cthickening δ0 K ×ˢ Ioc s t))
  hus : ∀ τ ∈ Icc s t, MemLp (fun y => u (y, τ)) 2 (volume.restrict (cthickening δ0 K))
  hwg : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), ∀ a : ℝ, 0 < a → a ≤ δ0 → ∀ x ∈ K, ∀ i,
    ∫ y in cthickening δ0 K, fderiv ℝ (kern a) (x - y) (basisVec i) * u (y, τ) =
      ∫ y in cthickening δ0 K, kern a (x - y) * Du (y, τ) i
  hslice : ∀ a : ℝ, 0 < a → a ≤ δ0 → ∀ x ∈ K, ∀ τ1 τ2 : ℝ, s ≤ τ1 → τ1 ≤ τ2 → τ2 ≤ t →
    (∫ y in cthickening δ0 K, kern a (x - y) * u (y, τ2)) -
        (∫ y in cthickening δ0 K, kern a (x - y) * u (y, τ1)) =
      ∫ z in cthickening δ0 K ×ˢ Ioc τ1 τ2,
        (∑ i, G z i * fderiv ℝ (kern a) (x - z.1) (basisVec i) + kern a (x - z.1) * f z)

namespace FluxSourceData

variable (D : FluxSourceData d)

/-- The collar `K1 = cthickening δ0 K` (compact). -/
abbrev K1 : Set (Vec d) := cthickening D.δ0 D.K

theorem K1_compact : IsCompact D.K1 := D.hK.cthickening

theorem K1_measurable : MeasurableSet D.K1 := D.K1_compact.measurableSet

theorem K_subset_K1 : D.K ⊆ D.K1 := self_subset_cthickening _

theorem K_measurable : MeasurableSet D.K := D.hK.measurableSet

/-- The mollified `u`. -/
def v (a : ℝ) : Vec d × ℝ → ℝ := mollT a D.K1 D.u

/-- The mollified flux part of the time derivative, `D̂_a(x,σ) = ∫_{K1} G(y,σ)·∇k_a(x-y) dy`. -/
def Dh (a : ℝ) (x : Vec d) (σ : ℝ) : ℝ :=
  ∫ y in D.K1, ∑ i, D.G (y, σ) i * fderiv ℝ (kern a) (x - y) (basisVec i)

/-- The mollified source, `F̂_a(x,σ) = ∫_{K1} k_a(x-y) f(y,σ) dy`. -/
def Df (a : ℝ) (x : Vec d) (σ : ℝ) : ℝ :=
  ∫ y in D.K1, kern a (x - y) * D.f (y, σ)

/-- The mollified time derivative `D̂_a + F̂_a`. -/
def Dt (a : ℝ) (x : Vec d) (σ : ℝ) : ℝ := D.Dh a x σ + D.Df a x σ

theorem measure_slab_lt_top (p q : ℝ) : volume (D.K1 ×ˢ Ioc p q) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top D.K1_compact.measure_lt_top (by simp)

instance (p q : ℝ) : IsFiniteMeasure (volume.restrict (D.K1 ×ˢ Ioc p q)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.measure_slab_lt_top p q⟩

theorem integrableOn_G (i : Fin d) :
    IntegrableOn (fun z => D.G z i) (D.K1 ×ˢ Ioc D.s D.t) :=
  (D.hG2 i).integrable (by norm_num)

theorem integrableOn_f : IntegrableOn D.f (D.K1 ×ˢ Ioc D.s D.t) :=
  D.hf2.integrable (by norm_num)

/-! ### The pointwise-in-`x` identity (as `Energy/Pointwise`) -/

/-- The flux integrand of the time-slice identity. -/
def Phi (a : ℝ) (x : Vec d) (z : Vec d × ℝ) : ℝ :=
  ∑ i, D.G z i * fderiv ℝ (kern a) (x - z.1) (basisVec i)

/-- The source integrand of the time-slice identity. -/
def Psi (a : ℝ) (x : Vec d) (z : Vec d × ℝ) : ℝ := kern a (x - z.1) * D.f z

theorem Phi_integrableOn {a : ℝ} (ha : 0 < a) (x : Vec d) {p q : ℝ} (hp : D.s ≤ p)
    (hq : q ≤ D.t) : IntegrableOn (D.Phi a x) (D.K1 ×ˢ Ioc p q) := by
  have hsub : D.K1 ×ˢ Ioc p q ⊆ D.K1 ×ˢ Ioc D.s D.t :=
    prod_mono subset_rfl (Ioc_subset_Ioc hp hq)
  unfold Phi
  refine integrable_finsetSum _ fun i _ => ?_
  obtain ⟨C, hC⟩ := kern_fderiv_bound (d := d) ha (basisVec i)
  refine Integrable.mul_bdd ((D.integrableOn_G i).mono_set hsub) ?_ (c := C) ?_
  · exact ((kern_fderiv_continuous a (basisVec i)).comp
      (continuous_const.sub continuous_fst)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by simpa using hC (x - z.1)

theorem Psi_integrableOn {a : ℝ} (ha : 0 < a) (x : Vec d) {p q : ℝ} (hp : D.s ≤ p)
    (hq : q ≤ D.t) : IntegrableOn (D.Psi a x) (D.K1 ×ˢ Ioc p q) := by
  have hsub : D.K1 ×ˢ Ioc p q ⊆ D.K1 ×ˢ Ioc D.s D.t :=
    prod_mono subset_rfl (Ioc_subset_Ioc hp hq)
  obtain ⟨C, hC⟩ := kern_bound (d := d) ha
  refine Integrable.bdd_mul (D.integrableOn_f.mono_set hsub) ?_ (c := C) ?_
  · exact ((kern_continuous a).comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by simpa using hC (x - z.1)

theorem integral_Phi_eq {a : ℝ} (ha : 0 < a) (x : Vec d) {p q : ℝ} (hp : D.s ≤ p)
    (hq : q ≤ D.t) :
    ∫ z in D.K1 ×ˢ Ioc p q, D.Phi a x z = ∫ σ in Ioc p q, D.Dh a x σ := by
  have hint := D.Phi_integrableOn ha x hp hq
  unfold IntegrableOn at hint
  rw [volume_restrict_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  rfl

theorem integral_Psi_eq {a : ℝ} (ha : 0 < a) (x : Vec d) {p q : ℝ} (hp : D.s ≤ p)
    (hq : q ≤ D.t) :
    ∫ z in D.K1 ×ˢ Ioc p q, D.Psi a x z = ∫ σ in Ioc p q, D.Df a x σ := by
  have hint := D.Psi_integrableOn ha x hp hq
  unfold IntegrableOn at hint
  rw [volume_restrict_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  rfl

theorem Dh_integrableOn {a : ℝ} (ha : 0 < a) (x : Vec d) {p q : ℝ} (hp : D.s ≤ p)
    (hq : q ≤ D.t) : IntegrableOn (D.Dh a x) (Ioc p q) := by
  have hint := D.Phi_integrableOn ha x hp hq
  unfold IntegrableOn at hint ⊢
  rw [volume_restrict_prod] at hint
  exact hint.integral_prod_right

theorem Df_integrableOn {a : ℝ} (ha : 0 < a) (x : Vec d) {p q : ℝ} (hp : D.s ≤ p)
    (hq : q ≤ D.t) : IntegrableOn (D.Df a x) (Ioc p q) := by
  have hint := D.Psi_integrableOn ha x hp hq
  unfold IntegrableOn at hint ⊢
  rw [volume_restrict_prod] at hint
  exact hint.integral_prod_right

theorem v_eq (a : ℝ) (x : Vec d) (τ : ℝ) :
    D.v a (x, τ) = ∫ y in D.K1, kern a (x - y) * D.u (y, τ) := by
  unfold v
  rw [mollT_eq, ← integral_indicator D.K1_measurable]
  congr 1; funext y
  by_cases hy : y ∈ D.K1 <;> simp [hy]

/-- The mollified source is the slice-wise mollification of `f`. -/
theorem Df_eq_mollT (a : ℝ) (x : Vec d) (σ : ℝ) :
    D.Df a x σ = mollT a D.K1 D.f (x, σ) := by
  unfold Df
  rw [mollT_eq, ← integral_indicator D.K1_measurable]
  congr 1; funext y
  by_cases hy : y ∈ D.K1 <;> simp [hy]

theorem v_rep {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) {x : Vec d} (hx : x ∈ D.K) {τ : ℝ}
    (hτ : τ ∈ Icc D.s D.t) :
    D.v a (x, τ) = D.v a (x, D.s) + ∫ σ in D.s..τ, D.Dt a x σ := by
  have h : (∫ y in D.K1, kern a (x - y) * D.u (y, τ)) -
      (∫ y in D.K1, kern a (x - y) * D.u (y, D.s)) =
      ∫ z in D.K1 ×ˢ Ioc D.s τ, (D.Phi a x z + D.Psi a x z) :=
    D.hslice a ha haδ x hx D.s τ le_rfl hτ.1 hτ.2
  rw [integral_add (D.Phi_integrableOn ha x le_rfl hτ.2) (D.Psi_integrableOn ha x le_rfl hτ.2),
    D.integral_Phi_eq ha x le_rfl hτ.2, D.integral_Psi_eq ha x le_rfl hτ.2,
    ← integral_add (D.Dh_integrableOn ha x le_rfl hτ.2) (D.Df_integrableOn ha x le_rfl hτ.2)] at h
  rw [intervalIntegral.integral_of_le hτ.1, D.v_eq, D.v_eq]
  unfold Dt
  linarith

theorem Dt_intervalIntegrable {a : ℝ} (ha : 0 < a) (x : Vec d) :
    IntervalIntegrable (D.Dt a x) volume D.s D.t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le D.hst.le).2
    ((D.Dh_integrableOn ha x le_rfl le_rfl).add (D.Df_integrableOn ha x le_rfl le_rfl))

theorem contDiff_timeSlice (x : Vec d) : ContDiff ℝ 1 fun τ => D.φ (x, τ) :=
  D.hφ.comp (contDiff_const.prodMk contDiff_id)

theorem deriv_timeSlice (x : Vec d) (τ : ℝ) :
    deriv (fun τ => D.φ (x, τ)) τ = parTimeDeriv D.φ (x, τ) := by
  have h1 : HasFDerivAt D.φ (fderiv ℝ D.φ (x, τ)) (x, τ) :=
    ((D.hφ.differentiable (by simp)) (x, τ)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => ((x, τ) : Vec d × ℝ)) ((0 : Vec d), (1 : ℝ)) τ :=
    (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
  exact (h1.comp_hasDerivAt τ h2).deriv

/-- The pointwise (in `x ∈ K`) energy identity for the mollified solution, with the mollified
time derivative `D̂_a + F̂_a`. -/
theorem pointwise_identity {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) {x : Vec d} (hx : x ∈ D.K) :
    (1 / 2 : ℝ) * D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2 -
        (1 / 2 : ℝ) * D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2 =
      ∫ σ in D.s..D.t, (D.φ (x, σ) * parTimeDeriv D.φ (x, σ) * D.v a (x, σ) ^ 2 +
        D.φ (x, σ) ^ 2 * D.v a (x, σ) * D.Dt a x σ) := by
  have := time_energy_identity D.hst.le (v := fun τ => D.v a (x, τ)) (D := D.Dt a x)
    (ψ := fun τ => D.φ (x, τ)) (D.Dt_intervalIntegrable ha x)
    (fun τ hτ => D.v_rep ha haδ hx hτ) (D.contDiff_timeSlice x)
  simp only [D.deriv_timeSlice] at this
  exact this

/-! ### Bounds (as `Energy/Bounds`) -/

instance : IsFiniteMeasure (volume.restrict D.K1) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.K1_compact.measure_lt_top⟩

/-- The slice `σ ↦ ∫_{K1} (∑ |G_i(y,σ)| + |f(y,σ)|) dy`. -/
def gG (σ : ℝ) : ℝ := ∫ y in D.K1, (∑ i, |D.G (y, σ) i| + |D.f (y, σ)|)

theorem integrable_sumAbsG :
    Integrable (fun z => ∑ i, |D.G z i| + |D.f z|)
      ((volume.restrict D.K1).prod (volume.restrict (Ioc D.s D.t))) := by
  rw [← volume_restrict_prod]
  exact (integrable_finsetSum _ fun i _ => (D.integrableOn_G i).abs).add D.integrableOn_f.abs

theorem gG_integrableOn : IntegrableOn D.gG (Ioc D.s D.t) :=
  D.integrable_sumAbsG.integral_prod_right

theorem gG_nonneg (σ : ℝ) : 0 ≤ D.gG σ :=
  setIntegral_nonneg D.K1_measurable fun _ _ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

theorem exists_Dh_le {a : ℝ} (ha : 0 < a) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧
      ∀ᵐ σ ∂(volume.restrict (Ioc D.s D.t)), ∀ x, |D.Dh a x σ| ≤ C1 * D.gG σ := by
  choose C hC using fun i : Fin d => kern_fderiv_bound (d := d) ha (basisVec i)
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  filter_upwards [D.integrable_sumAbsG.prod_left_ae] with σ hσ x
  set C1 := ∑ i, |C i| with hC1
  have hC10 : 0 ≤ C1 := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hle : ∀ i, |C i| ≤ C1 := fun i =>
    Finset.single_le_sum (f := fun i => |C i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  unfold Dh gG
  have h1 : ‖∫ y in D.K1, ∑ i, D.G (y, σ) i * fderiv ℝ (kern a) (x - y) (basisVec i)‖ ≤
      ∫ y in D.K1, C1 * (∑ i, |D.G (y, σ) i| + |D.f (y, σ)|) := by
    refine norm_integral_le_of_norm_le (hσ.const_mul C1) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |D.G (y, σ) i * fderiv ℝ (kern a) (x - y) (basisVec i)|
        ≤ ∑ i, C1 * |D.G (y, σ) i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hC i (x - y)).trans ((le_abs_self _).trans (hle i)))
            (abs_nonneg _)
      _ ≤ C1 * (∑ i, |D.G (y, σ) i| + |D.f (y, σ)|) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hC10
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  exact h1

theorem exists_Df_le {a : ℝ} (ha : 0 < a) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧
      ∀ᵐ σ ∂(volume.restrict (Ioc D.s D.t)), ∀ x, |D.Df a x σ| ≤ C1 * D.gG σ := by
  obtain ⟨C, hC⟩ := kern_bound (d := d) ha
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [D.integrable_sumAbsG.prod_left_ae] with σ hσ x
  unfold Df gG
  have h1 : ‖∫ y in D.K1, kern a (x - y) * D.f (y, σ)‖ ≤
      ∫ y in D.K1, |C| * (∑ i, |D.G (y, σ) i| + |D.f (y, σ)|) := by
    refine norm_integral_le_of_norm_le (hσ.const_mul |C|)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((hC (x - y)).trans (le_abs_self _))
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)
      (abs_nonneg _)
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  exact h1

theorem exists_Dt_le {a : ℝ} (ha : 0 < a) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧
      ∀ᵐ σ ∂(volume.restrict (Ioc D.s D.t)), ∀ x, |D.Dt a x σ| ≤ C1 * D.gG σ := by
  obtain ⟨C2, hC2, h2⟩ := D.exists_Dh_le ha
  obtain ⟨C3, hC3, h3⟩ := D.exists_Df_le ha
  refine ⟨C2 + C3, add_nonneg hC2 hC3, ?_⟩
  filter_upwards [h2, h3] with σ hσ2 hσ3 x
  unfold Dt
  calc |D.Dh a x σ + D.Df a x σ| ≤ |D.Dh a x σ| + |D.Df a x σ| := abs_add_le _ _
    _ ≤ C2 * D.gG σ + C3 * D.gG σ := add_le_add (hσ2 x) (hσ3 x)
    _ = (C2 + C3) * D.gG σ := by ring

theorem exists_v_bound {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) :
    ∃ B : ℝ, ∀ x ∈ D.K, ∀ τ ∈ Icc D.s D.t, |D.v a (x, τ)| ≤ B := by
  obtain ⟨Ck, hCk⟩ := kern_bound (d := d) ha
  obtain ⟨C1, hC1, hDt⟩ := D.exists_Dt_le ha
  refine ⟨Ck * (∫ y in D.K1, |D.u (y, D.s)|) + C1 * (∫ σ in Ioc D.s D.t, D.gG σ), ?_⟩
  intro x hx τ hτ
  have hs : D.s ∈ Icc D.s D.t := ⟨le_rfl, D.hst.le⟩
  have hu_int : Integrable (fun y => D.u (y, D.s)) (volume.restrict D.K1) :=
    (D.hus D.s hs).integrable (by norm_num)
  have h1 : |D.v a (x, D.s)| ≤ Ck * ∫ y in D.K1, |D.u (y, D.s)| := by
    rw [D.v_eq, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hu_int.abs.const_mul Ck)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hCk _) (abs_nonneg _)
  have h2 : |∫ σ in D.s..τ, D.Dt a x σ| ≤ C1 * ∫ σ in Ioc D.s D.t, D.gG σ := by
    rw [intervalIntegral.integral_of_le hτ.1, ← Real.norm_eq_abs]
    have hsub : Ioc D.s τ ⊆ Ioc D.s D.t := Ioc_subset_Ioc le_rfl hτ.2
    have hint : IntegrableOn D.gG (Ioc D.s τ) := D.gG_integrableOn.mono_set hsub
    calc ‖∫ σ in Ioc D.s τ, D.Dt a x σ‖ ≤ ∫ σ in Ioc D.s τ, C1 * D.gG σ :=
          norm_integral_le_of_norm_le (hint.const_mul C1)
            (by
              have := ae_restrict_of_ae_restrict_of_subset hsub hDt
              filter_upwards [this] with σ hσ
              rw [Real.norm_eq_abs]; exact hσ x)
      _ = C1 * ∫ σ in Ioc D.s τ, D.gG σ := integral_const_mul _ _
      _ ≤ C1 * ∫ σ in Ioc D.s D.t, D.gG σ := by
          refine mul_le_mul_of_nonneg_left ?_ hC1
          exact setIntegral_mono_set D.gG_integrableOn (Filter.Eventually.of_forall D.gG_nonneg)
            (Filter.Eventually.of_forall hsub)
  rw [D.v_rep ha haδ hx hτ]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### The Fubini step (as `Energy/Fubini`) -/

/-- The space-time measure on `K × (s,t]`. -/
abbrev μP : Measure (Vec d × ℝ) := volume.restrict (D.K ×ˢ Ioc D.s D.t)

theorem μP_eq : D.μP = (volume.restrict D.K).prod (volume.restrict (Ioc D.s D.t)) :=
  volume_restrict_prod _ _

instance : IsFiniteMeasure D.μP :=
  ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top D.hK.measure_lt_top (by simp)⟩

instance : IsFiniteMeasure (volume.restrict D.K) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact D.hK.measure_lt_top⟩

theorem phi_continuous : Continuous D.φ := D.hφ.continuous

theorem parTimeDeriv_continuous : Continuous (parTimeDeriv D.φ) :=
  (D.hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem parSpaceGrad_continuous (i : Fin d) : Continuous fun z => parSpaceGrad D.φ z i :=
  (D.hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem bound_on_slab {g : Vec d × ℝ → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, ∀ z ∈ D.K ×ˢ Icc D.s D.t, |g z| ≤ M := by
  obtain ⟨M, hM⟩ := (D.hK.prod isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M, fun z hz => by simpa using hM z hz⟩

theorem ae_bound_on_slab {g : Vec d × ℝ → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, ∀ᵐ z ∂D.μP, |g z| ≤ M := by
  obtain ⟨M, hM⟩ := D.bound_on_slab hg
  refine ⟨M, ?_⟩
  exact (ae_restrict_iff' (D.K_measurable.prod measurableSet_Ioc)).2
    (Filter.Eventually.of_forall fun z hz => hM z ⟨hz.1, Ioc_subset_Icc_self hz.2⟩)

theorem stronglyMeasurable_Dh (a : ℝ) :
    StronglyMeasurable fun z : Vec d × ℝ => D.Dh a z.1 z.2 := by
  have hF : Measurable fun p : (Vec d × ℝ) × Vec d =>
      ∑ i, D.G (p.2, p.1.2) i * fderiv ℝ (kern a) (p.1.1 - p.2) (basisVec i) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Measurable.mul ?_ ?_
    · exact (D.hGm i).comp (measurable_snd.prodMk measurable_fst.snd)
    · exact (kern_fderiv_continuous a (basisVec i)).measurable.comp
        (measurable_fst.fst.sub measurable_snd)
  exact hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D.K1)

theorem Df_eq_mollT' (a : ℝ) : (fun z : Vec d × ℝ => D.Df a z.1 z.2) = mollT a D.K1 D.f :=
  funext fun z => D.Df_eq_mollT a z.1 z.2

theorem v_aestronglyMeasurable (a : ℝ) : AEStronglyMeasurable (D.v a) D.μP :=
  aestronglyMeasurable_mollT D.K1_measurable D.K D.hu2.aestronglyMeasurable a

theorem ae_v_bound {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) :
    ∃ B : ℝ, ∀ᵐ z ∂D.μP, |D.v a z| ≤ B := by
  obtain ⟨B, hB⟩ := D.exists_v_bound ha haδ
  exact ⟨B, (ae_restrict_iff' (D.K_measurable.prod measurableSet_Ioc)).2
    (Filter.Eventually.of_forall fun z hz => hB z.1 hz.1 z.2 ⟨hz.2.1.le, hz.2.2⟩)⟩

/-- First integrand: `φ ∂ₜφ v²`. -/
def H1 (a : ℝ) (z : Vec d × ℝ) : ℝ := D.φ z * parTimeDeriv D.φ z * D.v a z ^ 2

/-- Second integrand: `φ² v D̂`. -/
def H2 (a : ℝ) (z : Vec d × ℝ) : ℝ := D.φ z ^ 2 * D.v a z * D.Dh a z.1 z.2

/-- Third integrand (the source): `φ² v F̂`. -/
def H3 (a : ℝ) (z : Vec d × ℝ) : ℝ := D.φ z ^ 2 * D.v a z * D.Df a z.1 z.2

theorem H1_integrable {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) : Integrable (D.H1 a) D.μP := by
  obtain ⟨B, hB⟩ := D.ae_v_bound ha haδ
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab (D.phi_continuous.mul D.parTimeDeriv_continuous)
  refine Integrable.of_bound (C := M * B ^ 2) ?_ ?_
  · exact ((D.phi_continuous.mul D.parTimeDeriv_continuous).aestronglyMeasurable).mul
      ((D.v_aestronglyMeasurable a).pow 2)
  · filter_upwards [hB, hM] with z hz1 hz2
    rw [Real.norm_eq_abs]
    unfold H1
    rw [abs_mul, abs_pow]
    have h0 : 0 ≤ |D.v a z| := abs_nonneg _
    exact mul_le_mul hz2 (pow_le_pow_left₀ h0 hz1 2) (by positivity) ((abs_nonneg _).trans hz2)

theorem H2_integrable {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) : Integrable (D.H2 a) D.μP := by
  obtain ⟨B, hB⟩ := D.ae_v_bound ha haδ
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab (D.phi_continuous.pow 2)
  obtain ⟨C1, hC1, hDh⟩ := D.exists_Dh_le ha
  have hDh' : ∀ᵐ z ∂((volume.restrict D.K).prod (volume.restrict (Ioc D.s D.t))),
      |D.Dh a z.1 z.2| ≤ C1 * D.gG z.2 :=
    ae_prod_of_ae_slice (P := fun x σ => |D.Dh a x σ| ≤ C1 * D.gG σ) (by
      filter_upwards [hDh] with σ hσ x using hσ x)
  have hint : Integrable (fun z : Vec d × ℝ => (M * B * C1) * D.gG z.2) D.μP := by
    rw [μP_eq]
    exact (integrable_const (M * B * C1)).mul_prod D.gG_integrableOn
  refine hint.mono' ?_ ?_
  · exact (((D.phi_continuous.pow 2).aestronglyMeasurable).mul (D.v_aestronglyMeasurable a)).mul
      ((D.stronglyMeasurable_Dh a).aestronglyMeasurable)
  · have hDh'' : ∀ᵐ z ∂D.μP, |D.Dh a z.1 z.2| ≤ C1 * D.gG z.2 := by
      rw [μP_eq]; exact hDh'
    filter_upwards [hB, hM, hDh''] with z hz1 hz2 hz3
    rw [Real.norm_eq_abs]
    unfold H2
    rw [abs_mul, abs_mul, abs_pow]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hz2
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hz1
    have h1 : |D.φ z| ^ 2 ≤ M := by rw [← abs_pow]; exact hz2
    calc |D.φ z| ^ 2 * |D.v a z| * |D.Dh a z.1 z.2|
        ≤ M * B * (C1 * D.gG z.2) :=
          mul_le_mul (mul_le_mul h1 hz1 (abs_nonneg _) hM0) hz3 (abs_nonneg _) (by positivity)
      _ = M * B * C1 * D.gG z.2 := by ring

theorem memLp_v {a : ℝ} (ha : 0 < a) : MemLp (D.v a) 2 D.μP :=
  memLp_mollT D.K1_compact D.hu2 ha

theorem memLp_mollf {a : ℝ} (ha : 0 < a) : MemLp (mollT a D.K1 D.f) 2 D.μP :=
  memLp_mollT D.K1_compact D.hf2 ha

theorem H3_integrable {a : ℝ} (ha : 0 < a) : Integrable (D.H3 a) D.μP := by
  have hw : Continuous fun z : Vec d × ℝ => D.φ z ^ 2 := D.phi_continuous.pow 2
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab hw
  have h := integrable_weight_mul hw.aestronglyMeasurable hM (D.memLp_v ha) (D.memLp_mollf ha)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [H3, D.Df_eq_mollT]

theorem slice_memLp {τ : ℝ} (hτ : τ ∈ Icc D.s D.t) :
    MemLp (D.K1.indicator fun y => D.u (y, τ)) 2 volume :=
  (memLp_indicator_iff_restrict D.K1_measurable).2 (D.hus τ hτ)

theorem v_contDiff {a : ℝ} (ha : 0 < a) {τ : ℝ} (hτ : τ ∈ Icc D.s D.t) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => D.v a (x, τ) :=
  moll_contDiff ha ((D.slice_memLp hτ).locallyIntegrable (by norm_num))

theorem energy_integrableOn {a : ℝ} (ha : 0 < a) {τ : ℝ} (hτ : τ ∈ Icc D.s D.t) :
    IntegrableOn (fun x => D.φ (x, τ) ^ 2 * D.v a (x, τ) ^ 2) D.K := by
  have h1 : Continuous fun x => D.φ (x, τ) :=
    D.phi_continuous.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun x => D.v a (x, τ) := (D.v_contDiff ha hτ).continuous
  exact ((h1.pow 2).mul (h2.pow 2)).continuousOn.integrableOn_compact D.hK

/-- The mollified energy identity with a source, in space-time form. -/
theorem energy_spacetime {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) :
    (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2) -
        (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2) =
      (∫ z, D.H1 a z ∂D.μP) + (∫ z, D.H2 a z ∂D.μP) + ∫ z, D.H3 a z ∂D.μP := by
  have ht : D.t ∈ Icc D.s D.t := ⟨D.hst.le, le_rfl⟩
  have hs : D.s ∈ Icc D.s D.t := ⟨le_rfl, D.hst.le⟩
  have hI1 := D.energy_integrableOn ha ht
  have hI2 := D.energy_integrableOn ha hs
  have hlhs : (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2) -
        (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2) =
      ∫ x in D.K, ((1 / 2 : ℝ) * (D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2) -
        (1 / 2 : ℝ) * (D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2)) := by
    rw [integral_sub (hI1.const_mul (1 / 2 : ℝ)) (hI2.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul]
  rw [hlhs]
  have h12 : Integrable (fun z => D.H1 a z + D.H2 a z) D.μP :=
    (D.H1_integrable ha haδ).add (D.H2_integrable ha haδ)
  have hH : Integrable (fun z => D.H1 a z + D.H2 a z + D.H3 a z) D.μP :=
    h12.add (D.H3_integrable ha)
  rw [← integral_add (D.H1_integrable ha haδ) (D.H2_integrable ha haδ),
    ← integral_add h12 (D.H3_integrable ha)]
  have hH' : Integrable (fun z => D.H1 a z + D.H2 a z + D.H3 a z)
      ((volume.restrict D.K).prod (volume.restrict (Ioc D.s D.t))) := by
    rw [← μP_eq]; exact hH
  rw [μP_eq, integral_prod _ hH']
  refine setIntegral_congr_fun D.K_measurable fun x hx => ?_
  have hpt := D.pointwise_identity ha haδ hx
  rw [intervalIntegral.integral_of_le D.hst.le] at hpt
  have e1 : (1 / 2 : ℝ) * (D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2) -
        (1 / 2 : ℝ) * (D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2) =
      (1 / 2 : ℝ) * D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2 -
        (1 / 2 : ℝ) * D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2 := by ring
  show _ = ∫ σ in Ioc D.s D.t, (D.H1 a (x, σ) + D.H2 a (x, σ) + D.H3 a (x, σ))
  rw [e1, hpt]
  refine setIntegral_congr_fun measurableSet_Ioc fun σ _ => ?_
  simp only [H1, H2, H3, Dt]
  ring

end FluxSourceData

end QSH
