import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.FluxEnergy

/-!
# The energy estimate for the Cauchy–Dirichlet problem with zero data

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the energy argument in the proof of Lemma 8.5. Let `I = (t₀, t₁)`, let
`z ∈ H¹_par,⊔(I × U)` (`IsParabolicDirichletZero`: slices in `H¹₀(U)`, zero initial trace) and
let `∂ₜz = ∇·G` weakly with `G ∈ L²(U × I; ℝ^d)`.

* `parabolicDirichletZero_flux_pairing_nonpos_statement`: `∫_{U × I} G · ∇z ≤ 0`, the weak form of
  `∫_I ⟨∂ₜz, z⟩ = ½ ‖z(t₁)‖²_{L²(U)} ≥ 0`;
* `integral_euclideanSq_grad_le_of_flux_pairing_nonpos`: the first lines of the printed proof of
  Lemma 8.5: if moreover `|∇z|² ≤ (G - F) · ∇z` almost everywhere (the case `G = a∇z + F` with
  `a ≥ Id`), then `∫_{U × I} |∇z|² ≤ -∫_{U × I} F · ∇z`; the bound by the `L²(I; H⁻¹(U))` norm and
  the Poincaré inequality are the next lines of that proof;
* `integral_slice_mul_eq_neg_integral_flux`: for `ζ ∈ C¹_c(U)` and `t ∈ I`,
  `∫_U z(t) ζ = -∫_{t₀}^t ∫_U G · ∇ζ`, the weak slice identity of Section 8.1 from the initial
  time, through the zero initial trace.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The sign of `∫_I ⟨∂ₜz, z⟩`** for `z ∈ H¹_par,⊔(I × U)`: if `∂ₜz = ∇·G` weakly with
`G ∈ L²`, then `∫_{U × I} G · ∇z ≤ 0`. This is the weak form of `∫_I ⟨∂ₜz, z⟩ ≥ 0`. -/
def parabolicDirichletZero_flux_pairing_nonpos_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsOpen U → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
  ∀ (z : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) z G →
    ∫ w in U ×ˢ Ioo t₀ t₁, dot (G w) (z.grad w) ≤ 0

private theorem integrable_dot_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → Vec d}
    (hf : ∀ i, MemLp (fun w => f w i) 2 μ) (hg : ∀ i, MemLp (fun w => g w i) 2 μ) :
    Integrable (fun w => dot (f w) (g w)) μ := by
  unfold dot
  exact integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

/-- **The first lines of the proof of Lemma 8.5** (AKM, Section 8.2): for `z ∈ H¹_par,⊔(I × U)`
with `∂ₜz - ∇·a∇z = ∇·F` weakly, written `∂ₜz = ∇·G` with `G = a∇z + F`, and `a ≥ Id`, written
`|∇z|² ≤ (G - F) · ∇z` almost everywhere,
`∫ |∇z|² ≤ ∫ ∇z · a∇z ≤ ∫ z (∂ₜ - ∇·a∇) z = -∫ F · ∇z`, in weak form. The middle inequality is
`∫_I ⟨∂ₜz, z⟩ ≥ 0`, the hypothesis `hsign`. -/
theorem integral_euclideanSq_grad_le_of_flux_pairing_nonpos
    (hsign : parabolicDirichletZero_flux_pairing_nonpos_statement) {U : Set (Vec d)}
    (hU : IsOpen U) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (z : PDE.ParH1Function U (Ioo t₀ t₁))
    {G F : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hF : ∀ i, MemLp (fun w => F w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z G)
    (hell : ∀ᵐ w ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      euclideanSq (z.grad w) ≤ dot (G w - F w) (z.grad w)) :
    ∫ w in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad w) ≤
      -∫ w in U ×ˢ Ioo t₀ t₁, dot (F w) (z.grad w) := by
  have h0 := hsign d U hU t₀ t₁ ht z G hG hz hsol
  have hiG := integrable_dot_of_memLp hG z.gradMemL2
  have hiF := integrable_dot_of_memLp hF z.gradMemL2
  have hiz : Integrable (fun w => euclideanSq (z.grad w))
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    integrable_dot_of_memLp z.gradMemL2 z.gradMemL2
  have hpt : ∀ᵐ w ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      euclideanSq (z.grad w) ≤ dot (G w) (z.grad w) - dot (F w) (z.grad w) := by
    filter_upwards [hell] with w hw
    have e1 : dot (G w - F w) (z.grad w) = dot (G w) (z.grad w) - dot (F w) (z.grad w) := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e1] at hw
    exact hw
  have hint : ∫ w in U ×ˢ Ioo t₀ t₁, euclideanSq (z.grad w) ≤
      ∫ w in U ×ˢ Ioo t₀ t₁, (dot (G w) (z.grad w) - dot (F w) (z.grad w)) :=
    integral_mono_ae hiz (hiG.sub hiF) hpt
  rw [integral_sub hiG hiF] at hint
  linarith

/-- **The weak slice identity from the initial time** for `z ∈ H¹_par,⊔(I × U)` with
`∂ₜz = ∇·G`: for `ζ ∈ C¹_c(U)` and `t ∈ I`, `∫_U z(t) ζ = -∫_{t₀}^t ∫_U G · ∇ζ`. -/
theorem integral_slice_mul_eq_neg_integral_flux {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    (z : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z G) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    ∫ x in U, z.toFun (x, t) * ζ x =
      -∫ w in U ×ˢ Ioc t₀ t, dot (G w) (PDE.spaceGradC1 ζ w.1) := by
  set f : Vec d × ℝ → ℝ := fun w => dot (G w) (PDE.spaceGradC1 ζ w.1) with hf
  have hJ : Ioc t₀ t ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  have hfi : IntegrableOn f (U ×ˢ Ioc t₀ t) :=
    integrableOn_dot_spaceGradC1 hG hU.measurableSet hζ hζc hζU hJ measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  -- the initial trace
  have hL2c : PDE.IsL2c U ζ := by
    refine ⟨?_, tsupport ζ, hζc, hζU, fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
    exact ((hζ.continuous.memLp_of_hasCompactSupport (μ := volume) hζc)).restrict U
  have htr := hz.2 ζ hL2c
  -- the right side as `s ↓ t₀`
  have hR : Tendsto (fun s => ∫ w in U ×ˢ Ioc s t, f w) (𝓝[>] t₀)
      (𝓝 (∫ w in U ×ˢ Ioc t₀ t, f w)) := by
    have e : ∀ s, t₀ ≤ s → ∫ w in U ×ˢ Ioc s t, f w =
        ∫ w in U ×ˢ Ioc t₀ t, (U ×ˢ Ioc s t).indicator f w := by
      intro s hs
      rw [integral_indicator (hU.measurableSet.prod measurableSet_Ioc),
        Measure.restrict_restrict_of_subset
          (prod_mono subset_rfl (Ioc_subset_Ioc_left hs))]
    have hev : ∀ᶠ s in 𝓝[>] t₀, ∫ w in U ×ˢ Ioc s t, f w =
        ∫ w in U ×ˢ Ioc t₀ t, (U ×ˢ Ioc s t).indicator f w :=
      eventually_nhdsWithin_of_forall fun s hs => e s (le_of_lt hs)
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖f w‖) ?_ ?_ hfi.norm ?_
    · exact Eventually.of_forall fun s =>
        (hfi.aestronglyMeasurable.indicator (hU.measurableSet.prod measurableSet_Ioc))
    · exact Eventually.of_forall fun s => Eventually.of_forall fun w => by
        rw [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun _ _ => norm_nonneg _) w
    · refine (ae_restrict_mem (hU.measurableSet.prod measurableSet_Ioc)).mono fun w hw => ?_
      have hev' : ∀ᶠ s in 𝓝[>] t₀, (U ×ˢ Ioc s t).indicator f w = f w := by
        have : ∀ᶠ s in 𝓝[>] t₀, s < w.2 :=
          (nhdsWithin_le_nhds (gt_mem_nhds hw.2.1))
        filter_upwards [this] with s hs
        exact indicator_of_mem (show w ∈ U ×ˢ Ioc s t from ⟨hw.1, hs, hw.2.2⟩) f
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev')
  -- the identity for `s ∈ (t₀, t)`
  have hid : ∀ᶠ s in 𝓝[>] t₀, (∫ x in U, z.toFun (x, t) * ζ x) =
      (∫ x in U, z.toFun (x, s) * ζ x) - ∫ w in U ×ˢ Ioc s t, f w := by
    have : ∀ᶠ s in 𝓝[>] t₀, s ∈ Ioo t₀ t := Ioo_mem_nhdsGT ht.1
    filter_upwards [this] with s hs
    obtain ⟨-, h⟩ := fluxWeakSlice hU ordConnected_Ioo z hG hsol hζ hζc hζU
      ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
    linarith
  have hlim : Tendsto (fun s => (∫ x in U, z.toFun (x, s) * ζ x) - ∫ w in U ×ˢ Ioc s t, f w)
      (𝓝[>] t₀) (𝓝 (0 - ∫ w in U ×ˢ Ioc t₀ t, f w)) := htr.sub hR
  rw [zero_sub] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hid) hlim

private theorem restrict_prod_eq {U : Set (Vec d)} {J : Set ℝ} :
    volume.restrict (U ×ˢ J) = (volume.restrict U).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem integral_comp_fst_prod {U : Set (Vec d)} {J : Set ℝ} (h : Vec d → ℝ) :
    ∫ p in U ×ˢ J, h p.1 = (volume J).toReal * ∫ x in U, h x := by
  rw [restrict_prod_eq, integral_fun_fst, smul_eq_mul]
  simp [Measure.real]

/-- **The weak slice identity from the initial time, tested against `H¹₀(U)`**: for
`z ∈ H¹_par,⊔(I × U)` with `∂ₜz = ∇·G`, `t ∈ I` with `z(t) ∈ L²(U)`, and `w ∈ H¹₀(U)` with
gradient `Dw`, `∫_U z(t) w = -∫_{t₀}^t ∫_U G · Dw`. -/
theorem integral_slice_mul_eq_neg_integral_flux_of_H01 {U : Set (Vec d)} (hU : IsOpen U)
    {t₀ t₁ : ℝ} (z : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun w => G w i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hz : IsParabolicDirichletZero U t₀ t₁ z.toFun z.grad)
    (hsol : IsParabolicFluxSolution U (Ioo t₀ t₁) z G) {t : ℝ} (ht : t ∈ Ioo t₀ t₁)
    (hzt : MemLp (fun x => z.toFun (x, t)) 2 (volume.restrict U)) {w : Vec d → ℝ}
    {Dw : Vec d → Vec d} (hw : H01 U w Dw) :
    ∫ x in U, z.toFun (x, t) * w x = -∫ p in U ×ˢ Ioc t₀ t, dot (G p) (Dw p.1) := by
  obtain ⟨hw2, hDw2, -, v, hv, hvL, hvG⟩ := hw
  set J := Ioc t₀ t with hJdef
  have hJ : J ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  have hJv : volume J < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hvC1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hv n).1.of_le (by exact_mod_cast le_top)
  have hvn : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    ((hv n).1.continuous.memLp_of_hasCompactSupport (μ := volume) (hv n).2.1).restrict U
  -- the left side
  have hL : Tendsto (fun n => ∫ x in U, z.toFun (x, t) * v n x) atTop
      (𝓝 (∫ x in U, z.toFun (x, t) * w x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ n, ‖(∫ x in U, z.toFun (x, t) * v n x) - ∫ x in U, z.toFun (x, t) * w x‖ ≤
        Real.sqrt (∫ x in U, z.toFun (x, t) ^ 2) * Real.sqrt (∫ x in U, (v n x - w x) ^ 2) := by
      intro n
      rw [← integral_sub (f := fun x => z.toFun (x, t) * v n x)
        (g := fun x => z.toFun (x, t) * w x) (hzt.integrable_mul (hvn n))
        (hzt.integrable_mul hw2), Real.norm_eq_abs]
      have e : (fun x => z.toFun (x, t) * v n x - z.toFun (x, t) * w x) =
          fun x => z.toFun (x, t) * (v n x - w x) := by ext x; ring
      rw [e]
      exact abs_integral_mul_le_sqrt_mul_sqrt hzt ((hvn n).sub hw2)
    refine squeeze_zero (fun n => norm_nonneg _) hb ?_
    have h1 : Tendsto (fun n => Real.sqrt (∫ x in U, z.toFun (x, t) ^ 2) *
        Real.sqrt (∫ x in U, (v n x - w x) ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ x in U, z.toFun (x, t) ^ 2) * Real.sqrt 0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp hvL).const_mul _
    simpa using h1
  -- the right side
  have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.2 hJv.ne
  have hGJ : ∀ i, MemLp (fun p => G p i) 2 (volume.restrict (U ×ˢ J)) := fun i =>
    (hG i).mono_measure (Measure.restrict_mono (prod_mono subset_rfl hJ) le_rfl)
  have hDwi : ∀ i, MemLp (fun x => Dw x i) 2 (volume.restrict U) := fun i => hDw2.eval i
  have hgv : ∀ n i, MemLp (fun x => gradient (v n) x i) 2 (volume.restrict U) := by
    intro n i
    have hc : Continuous fun x => fderiv ℝ (v n) x (unitVector i) :=
      ((hvC1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport fun x => fderiv ℝ (v n) x (unitVector i) :=
      ((hv n).2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector i))
        (by simp)
    exact (hc.memLp_of_hasCompactSupport (μ := volume) hcs).restrict U
  have lift : ∀ {h : Vec d → ℝ}, MemLp h 2 (volume.restrict U) →
      MemLp (fun p : Vec d × ℝ => h p.1) 2 (volume.restrict (U ×ˢ J)) := fun hh => by
    rw [restrict_prod_eq]; exact hh.comp_fst _
  have hR : Tendsto (fun n => ∫ p in U ×ˢ J, dot (G p) (gradient (v n) p.1)) atTop
      (𝓝 (∫ p in U ×ˢ J, dot (G p) (Dw p.1))) := by
    set A : ℝ := ∑ i, Real.sqrt (∫ p in U ×ˢ J, G p i ^ 2) with hA
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ n, ‖(∫ p in U ×ˢ J, dot (G p) (gradient (v n) p.1)) -
        ∫ p in U ×ˢ J, dot (G p) (Dw p.1)‖ ≤
        A * Real.sqrt ((volume J).toReal *
          ∫ x in U, euclideanSq (gradient (v n) x - Dw x)) := by
      intro n
      rw [← integral_sub (integrable_dot_of_memLp hGJ fun i => lift (hgv n i))
        (integrable_dot_of_memLp hGJ fun i => lift (hDwi i))]
      have e : ∀ p : Vec d × ℝ, dot (G p) (gradient (v n) p.1) - dot (G p) (Dw p.1) =
          ∑ i, G p i * (gradient (v n) p.1 i - Dw p.1 i) := by
        intro p; unfold dot; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [e]
      rw [integral_finsetSum (f := fun i p => G p i * (gradient (v n) p.1 i - Dw p.1 i)) _
        (fun i _ => (hGJ i).integrable_mul (lift ((hgv n i).sub (hDwi i))))]
      refine (norm_sum_le _ _).trans ?_
      rw [hA, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      refine (abs_integral_mul_le_sqrt_mul_sqrt (hGJ i) (lift ((hgv n i).sub (hDwi i)))).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      refine (le_of_eq (integral_comp_fst_prod (U := U) (J := J)
        (fun x => (gradient (v n) x i - Dw x i) ^ 2))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsq : Integrable (fun x => euclideanSq (gradient (v n) x - Dw x))
          (volume.restrict U) :=
        integrable_dot_of_memLp (fun j => (hgv n j).sub (hDwi j)) (fun j => (hgv n j).sub (hDwi j))
      refine integral_mono ((hgv n i).sub (hDwi i)).integrable_sq hsq fun x => ?_
      have := Finset.single_le_sum (f := fun j => (gradient (v n) x - Dw x) j *
        (gradient (v n) x - Dw x) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [euclideanSq, dot, sq] using this
    refine squeeze_zero (fun n => norm_nonneg _) hb ?_
    have h1 : Tendsto (fun n => A * Real.sqrt ((volume J).toReal *
        ∫ x in U, euclideanSq (gradient (v n) x - Dw x))) atTop
        (𝓝 (A * Real.sqrt ((volume J).toReal * 0))) :=
      ((Real.continuous_sqrt.tendsto _).comp (hvG.const_mul _)).const_mul A
    simpa using h1
  have hn : ∀ n, ∫ x in U, z.toFun (x, t) * v n x =
      -∫ p in U ×ˢ J, dot (G p) (gradient (v n) p.1) := fun n =>
    integral_slice_mul_eq_neg_integral_flux hU z hG hz hsol (hvC1 n) (hv n).2.1 (hv n).2.2 ht
  have h2 : Tendsto (fun n => ∫ x in U, z.toFun (x, t) * v n x) atTop
      (𝓝 (-∫ p in U ×ˢ J, dot (G p) (Dw p.1))) := by
    simp_rw [hn]; exact hR.neg
  exact tendsto_nhds_unique hL h2

end QSH
