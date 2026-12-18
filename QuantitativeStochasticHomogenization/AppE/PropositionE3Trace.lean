import QuantitativeStochasticHomogenization.AppE.PropositionE3Energy

/-!
# Proposition E.3: the initial trace of `(u - k)₊` and the cylinders reaching the initial time

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (p. 501). Filled gap: the book
proves E.3 in one sentence by the De Giorgi–Nash–Moser theory, which near `t = t₀` uses the zero
initial value of `(u - k)₊` (for `ψ ≤ k`) in the strong `L²` sense. The weak formulation
(`IsParabolicDirichletZero`) only gives `∫ (u - ψ)(·, σ) φ → 0` for `φ ∈ L²_c(U)`. Here:

* `linear_slab_identity`, `pairing_sub_eq`: `∫ ξ u(σ) - ∫ ξ u(s) = ∫_σ^s ∫ a∇u·∇ξ` for a
  time-independent `ξ ∈ C¹_c(U)`;
* `pairing_le_of_trace`: for `φ ∈ H¹₀(U)` with `φ (ψ - k) ≤ 0` and `ψ` bounded,
  `∫ φ (u(s) - k) ≤ ½ ∫_{t₀}^s ∫ |a∇u|² + (s - t₀) ∫ |∇φ|²` (test with the `H¹₀` approximations
  of `φ`, then `σ ↓ t₀` in the weak trace);
* `exists_small_slice_near_initial`: for `ψ ≤ k` where `w ∈ C_c^∞`, `0 ≤ w ≤ 1`, is positive,
  `∫_U w (u(σ) - k)₊² ≤ ε` for some `σ` arbitrarily close to `t₀`, so that
  `lim inf_{σ↓t₀} ∫_U w (u(σ) - k)₊² = 0`. This lower limit is all the energy inequality of
  the cylinders reaching `t₀` uses: the Caccioppoli inequality bounds the later slices by an
  earlier one.

CORRESPONDENCE: no line of AKM states these lemmas. They make precise the initial condition
`u = ψ` on `{t₀} × U` of (E.12) (p. 501) in the energy inequality behind the
De Giorgi–Nash–Moser proof (p. 501), with `φ = ζ² (u(s) - k)₊`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

open MaximumPrinciple E7

variable {d : ℕ} {Λ : ℝ}

/-! ## The weak equation with a time-independent test -/

/-- **The linear slab identity**: for `ξ ∈ C¹_c(U)` (not necessarily a square),
`∫_U ξ u(·, 0) - ∫_U ξ u(·, t) = ∫_0^t ∫_U a∇u·∇ξ`; the continuity of the moment is the weak
continuity of `u`. -/
theorem linear_slab_identity (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) {ξ : Vec d → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) {t : ℝ}
    (ht : t ∈ Icc 0 T) (h0t : 0 < t) :
    moment u (fun r => r) ξ 0 - moment u (fun r => r) ξ t =
      ∫ τ in Ioo 0 t, ∫ x in U, remainder a u (fun r => r) ξ (x, τ) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hL2c : PDE.IsL2c U ξ :=
    ⟨(hξ.continuous.memLp_of_hasCompactSupport hξc).restrict U, tsupport ξ, hξc, hξU,
      fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hm₀ : ContinuousOn (moment u (fun r => r) ξ) (Icc 0 T) := by
    refine (u.weakCont ξ hL2c).congr fun τ _ => ?_
    simp only [moment]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hF : ContDiff ℝ 2 (fun r : ℝ => r) := contDiff_id
  have hF' : ∃ C : NNReal, ∀ s, |deriv (fun r : ℝ => r) s| ≤ C := ⟨1, fun s => by simp⟩
  have hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv (fun r : ℝ => r)) s| ≤ C :=
    ⟨0, fun s => by simp⟩
  let clip : ℝ → ℝ := fun τ => max 0 (min T τ)
  have hclipCont : Continuous clip := by fun_prop
  have hclipRange (τ : ℝ) : clip τ ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclipEq (τ : ℝ) (hτ : τ ∈ Icc 0 T) : clip τ = τ := by
    simp only [clip]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let m : ℝ → ℝ := fun τ => moment u (fun r => r) ξ (clip τ)
  have hm : Continuous m :=
    continuousOn_univ.mp (hm₀.comp hclipCont.continuousOn fun τ _ => hclipRange τ)
  have hrem := integrableOn_remainder hΛ a hUfin u hF hF' hF'' hξ hξc ht.2
  have hg : IntegrableOn (fun τ => ∫ x in U, remainder a u (fun r => r) ξ (x, τ)) (Ioo 0 t) :=
    (PDE.Parabolic.WeakSlice.integral_prod_slices hrem).1.mono_set Ioo_subset_Ioc_self
  have hid := PDE.Parabolic.WeakSlice.dubois_reymond h0t m _ hm hg fun θ hθ hθc hθsupport => by
    calc
      _ = ∫ τ in Ioo 0 t, moment u (fun r => r) ξ τ * deriv θ τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
        simp only [m]
        rw [hclipEq τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩]
      _ = _ := moment_test_identity a hU u hu hF ⟨1, LipschitzWith.id⟩ hF' hF'' hξ hξc hξU
          ht h0t hrem hθ hθc hθsupport
  simp only [m, hclipEq 0 ⟨le_rfl, hT⟩, hclipEq t ht] at hid
  exact hid

theorem setIntegral_Ioo_comp_add (G : ℝ → ℝ) (a b c : ℝ) :
    ∫ τ in Ioo a b, G (τ + c) = ∫ τ in Ioo (a + c) (b + c), G τ := by
  have hmp := (measurePreserving_add_right volume c).restrict_preimage_emb
    (measurableEmbedding_addRight c) (Ioo (a + c) (b + c))
  rw [preimage_add_const_Ioo, add_sub_cancel_right, add_sub_cancel_right] at hmp
  exact hmp.integral_comp (measurableEmbedding_addRight c) G

/-- **The weak equation with a time-independent test** `ξ ∈ C¹_c(U)`, between two times
`t₀ < σ < s < t₁`: `∫_U ξ u(σ) - ∫_U ξ u(s) = ∫_σ^s ∫_U a∇u·∇ξ`. -/
theorem pairing_sub_eq (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {t₀ t₁ : ℝ} (u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0)) {ξ : Vec d → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) {σ s : ℝ}
    (hσ : t₀ < σ) (hσs : σ < s) (hs : s < t₁) :
    (∫ x in U, ξ x * u.toFun (x, σ)) - ∫ x in U, ξ x * u.toFun (x, s) =
      ∫ τ in Ioo σ s, ∫ x in U,
        PDE.vecDot (PDE.matVecMul (a x) (u.grad (x, τ))) (PDE.spaceGradC1 ξ x) := by
  have hJI : Icc 0 (s - σ) ⊆ (fun r => r + σ) ⁻¹' Ioo t₀ t₁ := fun r hr =>
    show t₀ < r + σ ∧ r + σ < t₁ from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let uS := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJI (shiftParH1 σ u)
  have huS : IsParabolicSolution a U (Icc 0 (s - σ)) uS (fun _ => 0) :=
    isParabolicSolution_restrict subset_rfl hJI (isParabolicSolution_shift a σ hu)
  have h := linear_slab_identity hΛ a hU hUfin uS huS hξ hξc hξU
    ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [moment, remainder, deriv_id'', deriv_const', zero_mul, zero_add, one_mul] at h
  have e1 : ∫ x in U, ξ x * u.toFun (x, σ) = ∫ x in U, ξ x * uS.toFun (x, 0) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ξ x * u.toFun (x, σ) = ξ x * u.toFun (x, 0 + σ)
    rw [zero_add]
  have e2 : ∫ x in U, ξ x * u.toFun (x, s) = ∫ x in U, ξ x * uS.toFun (x, s - σ) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ξ x * u.toFun (x, s) = ξ x * u.toFun (x, s - σ + σ)
    rw [sub_add_cancel]
  rw [e1, e2, h]
  have e3 := setIntegral_Ioo_comp_add (fun τ => ∫ x in U,
    PDE.vecDot (PDE.matVecMul (a x) (u.grad (x, τ))) (PDE.spaceGradC1 ξ x)) 0 (s - σ) σ
  rw [zero_add, sub_add_cancel] at e3
  exact e3

/-! ## Bounds for the pairing -/

theorem abs_vecDot_le_half (f g : Vec d) :
    |PDE.vecDot f g| ≤ 1 / 2 * euclideanSq f + 1 / 2 * euclideanSq g := by
  unfold PDE.vecDot euclideanSq dot
  calc |∑ i, f i * g i| ≤ ∑ i, |f i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1 / 2 * (f i * f i) + 1 / 2 * (g i * g i)) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        nlinarith [sq_nonneg (|f i| - |g i|), sq_abs (f i), sq_abs (g i)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- `|∫_J ∫_U f·g| ≤ ½ ∫_J ∫_U |f|² + ½ |J| ∫_U |g|²` for a time-independent `g`. -/
theorem enorm_setIntegral_vecDot_le {U : Set (Vec d)} {J : Set ℝ} (f : Vec d × ℝ → Vec d)
    {g : Vec d → Vec d} (hg : Measurable g) :
    ‖∫ τ in J, ∫ x in U, PDE.vecDot (f (x, τ)) (g x)‖ₑ ≤
      (∫⁻ τ in J, ∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (f (x, τ)))) +
        volume J * ∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (g x)) := by
  have hgm : Measurable fun x => ENNReal.ofReal (1 / 2 * euclideanSq (g x)) :=
    (measurable_const.mul (continuous_euclideanSq.measurable.comp hg)).ennreal_ofReal
  calc ‖∫ τ in J, ∫ x in U, PDE.vecDot (f (x, τ)) (g x)‖ₑ
      ≤ ∫⁻ τ in J, ‖∫ x in U, PDE.vecDot (f (x, τ)) (g x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ τ in J, ∫⁻ x in U, ‖PDE.vecDot (f (x, τ)) (g x)‖ₑ :=
        lintegral_mono fun τ => enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ τ in J, ∫⁻ x in U, (ENNReal.ofReal (1 / 2 * euclideanSq (f (x, τ))) +
          ENNReal.ofReal (1 / 2 * euclideanSq (g x))) :=
        lintegral_mono fun τ => lintegral_mono fun x => by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add
            (mul_nonneg (by norm_num) (euclideanSq_nonneg' _))
            (mul_nonneg (by norm_num) (euclideanSq_nonneg' _))]
          exact ENNReal.ofReal_le_ofReal (abs_vecDot_le_half _ _)
    _ = ∫⁻ τ in J, ((∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (f (x, τ)))) +
          ∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (g x))) :=
        lintegral_congr fun τ => lintegral_add_right' _ hgm.aemeasurable
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]

/-- The pairing of a slice with a continuous function with compact support in `U` is
integrable on `U`. -/
theorem integrableOn_test_mul_slice {U : Set (Vec d)} (hU : IsOpen U) {I : Set ℝ}
    (w : PDE.ParH1Function U I) {θ : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθU : tsupport θ ⊆ U) {σ : ℝ} (hσ : σ ∈ I) :
    IntegrableOn (fun x => θ x * w.toFun (x, σ)) U := by
  obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support hθc
  have hK : IsCompact (tsupport θ) := hθc
  have : IsFiniteMeasure (volume.restrict (tsupport θ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hKi : IntegrableOn (fun x => θ x * w.toFun (x, σ)) (tsupport θ) :=
    ((w.sliceL2loc σ hσ _ hθc hθU).integrable one_le_two).bdd_mul hθ.aestronglyMeasurable
      (c := C) (Eventually.of_forall fun x => hC x)
  exact hKi.of_forall_sdiff_eq_zero hU.measurableSet fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx.2, zero_mul]

theorem integrable_euclideanSq' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → Vec d} (hg : ∀ i, MemLp (fun z => g z i) 2 μ) :
    Integrable (fun z => euclideanSq (g z)) μ := by
  have e : (fun z => euclideanSq (g z)) = fun z => ∑ i, g z i * g z i := rfl
  rw [e]
  exact integrable_finsetSum _ fun i _ => by simpa [sq] using (hg i).integrable_sq

theorem memLp_gradient_test {U : Set (Vec d)} {θ : Vec d → ℝ} (hθ : IsSpatialTest U θ)
    (i : Fin d) : MemLp (fun x => gradient θ x i) 2 (volume.restrict U) :=
  (((hθ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hθ.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector i))
      (by simp))).restrict U

/-- The real form of `enorm_setIntegral_vecDot_le` on `U × (σ, s)`. -/
theorem abs_setIntegral_vecDot_le {U : Set (Vec d)} {σ s : ℝ} (hσs : σ ≤ s)
    (f : Vec d × ℝ → Vec d) (hf : ∀ i, MemLp (fun z => f z i) 2 (volume.restrict (U ×ˢ Ioo σ s)))
    {g : Vec d → Vec d} (hg : Measurable g)
    (hg2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) :
    |∫ τ in Ioo σ s, ∫ x in U, PDE.vecDot (f (x, τ)) (g x)| ≤
      1 / 2 * (∫⁻ z in U ×ˢ Ioo σ s, ENNReal.ofReal (euclideanSq (f z))).toReal +
        (s - σ) / 2 * ∫ x in U, euclideanSq (g x) := by
  have E := enorm_setIntegral_vecDot_le (U := U) (J := Ioo σ s) f hg
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (1 / 2 * euclideanSq (f z)))
      (volume.restrict (U ×ˢ Ioo σ s)) :=
    ((integrable_euclideanSq' hf).const_mul (1 / 2)).aemeasurable.ennreal_ofReal
  have hm : ∫⁻ z in U ×ˢ Ioo σ s, ENNReal.ofReal (1 / 2 * euclideanSq (f z)) =
      ∫⁻ τ in Ioo σ s, ∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (f (x, τ))) :=
    lintegral_prod_restrict_eq _ hmeas
  have h1 : ∫⁻ τ in Ioo σ s, ∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (f (x, τ))) =
      ENNReal.ofReal (1 / 2) * ∫⁻ z in U ×ˢ Ioo σ s, ENNReal.ofReal (euclideanSq (f z)) := by
    rw [← hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
  have hgi : Integrable (fun x => euclideanSq (g x)) (volume.restrict U) :=
    integrable_euclideanSq' hg2
  have hG0 : 0 ≤ ∫ x in U, euclideanSq (g x) := integral_nonneg fun x => euclideanSq_nonneg' _
  have h2 : ∫⁻ x in U, ENNReal.ofReal (1 / 2 * euclideanSq (g x)) =
      ENNReal.ofReal (1 / 2 * ∫ x in U, euclideanSq (g x)) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _)
      (ae_of_all _ fun x => mul_nonneg (by norm_num) (euclideanSq_nonneg' _))).symm
  rw [h1, h2, Real.volume_Ioo] at E
  have hfin := lintegral_euclideanSq_ne_top hf
  calc |∫ τ in Ioo σ s, ∫ x in U, PDE.vecDot (f (x, τ)) (g x)|
      = (‖∫ τ in Ioo σ s, ∫ x in U, PDE.vecDot (f (x, τ)) (g x)‖ₑ).toReal := by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ ≤ (ENNReal.ofReal (1 / 2) * (∫⁻ z in U ×ˢ Ioo σ s, ENNReal.ofReal (euclideanSq (f z))) +
          ENNReal.ofReal (s - σ) * ENNReal.ofReal (1 / 2 * ∫ x in U, euclideanSq (g x))).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) E
    _ = _ := by
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.toReal_ofReal (sub_nonneg.2 hσs),
          ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hG0)]
        ring

/-! ## The trace inequality at a fixed time -/

/-- **The trace inequality at a fixed time `s`**: for `φ ∈ H¹₀(U)` with `φ (ψ - k) ≤ 0` on
`U × (t₀, s)` and `|ψ| ≤ M`, the weak initial trace of `u - ψ` and the weak equation tested with
the `H¹₀` approximations of `φ` give
`∫_U φ (u(s) - k) ≤ ½ ∫_{t₀}^s ∫_U |a∇u|² + (s - t₀) ∫_U |∇φ|²`. -/
theorem pairing_le_of_trace (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {M k : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ M) {s : ℝ} (hs₀ : t₀ < s)
    (hs₁ : s < t₁) (hus : MemLp (fun x => u.toFun (x, s)) 2 (volume.restrict U))
    {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} (hφ : H01 U φ Dφ)
    (hφψ : ∀ y ∈ U, ∀ σ ∈ Ioo t₀ s, φ y * (ψ.toFun (y, σ) - k) ≤ 0) :
    (∫ x in U, φ x * (u.toFun (x, s) - k)) ≤
      1 / 2 * (∫⁻ z in U ×ˢ Ioo t₀ s, ENNReal.ofReal (euclideanSq (flux a u z))).toReal +
        (s - t₀) * ∫ x in U, euclideanSq (Dφ x) := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUfin⟩
  have hUm : MeasurableSet U := hU.measurableSet
  set Ae := ∫⁻ z in U ×ˢ Ioo t₀ s, ENNReal.ofReal (euclideanSq (flux a u z)) with hAe
  have hsub : U ×ˢ Ioo t₀ s ⊆ U ×ˢ Ioo t₀ t₁ := prod_mono subset_rfl (Ioo_subset_Ioo_right hs₁.le)
  have hfluxL2 : ∀ i, MemLp (fun z => flux a u z i) 2 (volume.restrict (U ×ˢ Ioo t₀ s)) :=
    fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hAfin : Ae ≠ ⊤ := lintegral_euclideanSq_ne_top hfluxL2
  set A := Ae.toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  set G := ∫ x in U, euclideanSq (Dφ x) with hG
  have hDφ : ∀ i, MemLp (fun x => Dφ x i) 2 (volume.restrict U) := fun i => hφ.2.1.eval i
  have hG0 : 0 ≤ G := integral_nonneg fun x => euclideanSq_nonneg' _
  set Mk := |M| + |k| with hMk
  have hMk0 : 0 ≤ Mk := by positivity
  set W := ∫ x in U, (u.toFun (x, s) - k) ^ 2 with hW
  have huk : MemLp (fun x => u.toFun (x, s) - k) 2 (volume.restrict U) := hus.sub (memLp_const k)
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  set X := W + Mk ^ 2 * (volume U).toReal with hX
  have hX0 : 0 ≤ X := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set lam := ε / (X + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamX : lam / 2 * X ≤ ε / 2 := by
    calc lam / 2 * X = ε / 2 * (X / (X + 1)) := by rw [hlam]; ring
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith))
          (by linarith)
      _ = ε / 2 := mul_one _
  obtain ⟨θ, hθt, hθ1, hθ2⟩ := hφ.2.2.2
  have hlim : Tendsto (fun n => 1 / lam * (∫ x in U, (θ n x - φ x) ^ 2) +
      (s - t₀) * ∫ x in U, euclideanSq (gradient (θ n) x - Dφ x)) atTop (𝓝 0) := by
    simpa using (hθ1.const_mul (1 / lam)).add (hθ2.const_mul (s - t₀))
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  -- the test function `θ m`
  obtain ⟨hθs, hθc, hθU⟩ := hθt m
  set ϑ := θ m with hϑ
  have hϑL2 : MemLp ϑ 2 (volume.restrict U) :=
    (hθs.continuous.memLp_of_hasCompactSupport hθc).restrict U
  have hϑφ : MemLp (fun x => ϑ x - φ x) 2 (volume.restrict U) := hϑL2.sub hφ.1
  have hgradϑ : ∀ i, MemLp (fun x => gradient ϑ x i) 2 (volume.restrict U) :=
    memLp_gradient_test (hθt m)
  set Gϑ := ∫ x in U, euclideanSq (PDE.spaceGradC1 ϑ x) with hGϑ
  -- the energy of `ϑ` against that of `φ`
  have hK5 : Gϑ ≤ 2 * G + 2 * ∫ x in U, euclideanSq (gradient ϑ x - Dφ x) := by
    have h1 : Integrable (fun x => euclideanSq (gradient ϑ x - Dφ x)) (volume.restrict U) :=
      integrable_euclideanSq' fun i => (hgradϑ i).sub (hDφ i)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_euclideanSq' hDφ).const_mul _) (h1.const_mul _)]
    refine integral_mono (integrable_euclideanSq' hgradϑ) (((integrable_euclideanSq' hDφ).const_mul
      _).add (h1.const_mul _)) fun x => ?_
    have e : PDE.spaceGradC1 ϑ x = (1 : ℝ) • Dφ x + (1 : ℝ) • (gradient ϑ x - Dφ x) := by
      rw [one_smul, one_smul, add_sub_cancel]; rfl
    rw [e]
    have := euclideanSq_smul_add_le (1 : ℝ) 1 (Dφ x) (gradient ϑ x - Dφ x)
    simpa using this
  have key : ∀ p q : ℝ, p * q ≤ 1 / (2 * lam) * p ^ 2 + lam / 2 * q ^ 2 := fun p q => by
    have e : 1 / (2 * lam) * p ^ 2 + lam / 2 * q ^ 2 - p * q =
        1 / (2 * lam) * (p - lam * q) ^ 2 := by
      field_simp; ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * lam)) (sq_nonneg (p - lam * q))]
  -- Young's inequality for the two pairings
  have hK2 : (∫ x in U, (φ x - ϑ x) * (u.toFun (x, s) - k)) ≤
      1 / (2 * lam) * (∫ x in U, (ϑ x - φ x) ^ 2) + lam / 2 * W := by
    rw [← integral_const_mul, hW, ← integral_const_mul, ← integral_add
      (hϑφ.integrable_sq.const_mul _) (huk.integrable_sq.const_mul _)]
    refine integral_mono ((hφ.1.sub hϑL2).integrable_mul huk)
      ((hϑφ.integrable_sq.const_mul _).add (huk.integrable_sq.const_mul _)) fun x => ?_
    have := key (φ x - ϑ x) (u.toFun (x, s) - k)
    rw [show (ϑ x - φ x) ^ 2 = (φ x - ϑ x) ^ 2 by ring]
    exact this
  have hK4 : Mk * (∫ x in U, |ϑ x - φ x|) ≤
      1 / (2 * lam) * (∫ x in U, (ϑ x - φ x) ^ 2) + lam / 2 * (Mk ^ 2 * (volume U).toReal) := by
    have hc : ∫ x in U, Mk ^ 2 = Mk ^ 2 * (volume U).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    rw [← hc, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hϑφ.integrable_sq.const_mul _) ((integrable_const _).const_mul _)]
    refine integral_mono ((hϑφ.integrable one_le_two).abs.const_mul _)
      ((hϑφ.integrable_sq.const_mul _).add ((integrable_const _).const_mul _)) fun x => ?_
    have ha := sq_abs (ϑ x - φ x)
    show Mk * |ϑ x - φ x| ≤ 1 / (2 * lam) * (ϑ x - φ x) ^ 2 + lam / 2 * Mk ^ 2
    rw [← ha]
    linarith [key |ϑ x - φ x| Mk, mul_comm Mk |ϑ x - φ x|]
  -- the pairing at a time `σ ∈ (t₀, s)`
  have hL2c : PDE.IsL2c U ϑ := ⟨hϑL2, tsupport ϑ, hθc, hθU,
    fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  set b : ℝ → ℝ := fun σ => ∫ x in U, (u.toFun (x, σ) - ψ.toFun (x, σ)) * ϑ x with hbdef
  have hb : Tendsto b (𝓝[>] t₀) (𝓝 0) := hD.2 ϑ hL2c
  have hϑi : IntegrableOn ϑ U := hϑL2.integrable one_le_two
  have hGϑ0 : 0 ≤ Gϑ := integral_nonneg fun x => euclideanSq_nonneg' _
  have hgm : Measurable (PDE.spaceGradC1 ϑ) := (continuous_classicalGradient hθs).measurable
  have hmain : ∀ σ ∈ Ioo t₀ s, (∫ x in U, φ x * (u.toFun (x, s) - k)) ≤
      1 / 2 * A + (s - t₀) * G + ε + b σ := by
    intro σ hσ
    have hσI : σ ∈ Ioo t₀ t₁ := ⟨hσ.1, hσ.2.trans hs₁⟩
    have hsI : s ∈ Ioo t₀ t₁ := ⟨hs₀, hs₁⟩
    have hpair := pairing_sub_eq hΛ a hU hUfin u hu (hθs.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hθc hθU hσ.1 hσ.2 hs₁
    set P := ∫ τ in Ioo σ s, ∫ x in U,
      PDE.vecDot (PDE.matVecMul (a x) (u.grad (x, τ))) (PDE.spaceGradC1 ϑ x) with hP
    have hfl : ∀ i, MemLp (fun z => flux a u z i) 2 (volume.restrict (U ×ˢ Ioo σ s)) :=
      fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure (Measure.restrict_mono
        (prod_mono subset_rfl (Ioo_subset_Ioo hσ.1.le hs₁.le)) le_rfl)
    have hPb : |P| ≤ 1 / 2 * (∫⁻ z in U ×ˢ Ioo σ s,
        ENNReal.ofReal (euclideanSq (flux a u z))).toReal + (s - σ) / 2 * Gϑ :=
      abs_setIntegral_vecDot_le hσ.2.le (flux a u) hfl hgm hgradϑ
    have hAσ : (∫⁻ z in U ×ˢ Ioo σ s, ENNReal.ofReal (euclideanSq (flux a u z))).toReal ≤ A :=
      ENNReal.toReal_mono hAfin (lintegral_mono_set
        (prod_mono subset_rfl (Ioo_subset_Ioo_left hσ.1.le)))
    have hGϑ' : (s - σ) / 2 * Gϑ ≤ (s - t₀) * G +
        (s - t₀) * ∫ x in U, euclideanSq (gradient ϑ x - Dφ x) := by
      calc (s - σ) / 2 * Gϑ ≤ (s - t₀) / 2 * Gϑ :=
            mul_le_mul_of_nonneg_right (by linarith [hσ.1]) hGϑ0
        _ ≤ (s - t₀) / 2 * (2 * G + 2 * ∫ x in U, euclideanSq (gradient ϑ x - Dφ x)) :=
            mul_le_mul_of_nonneg_left hK5 (by linarith)
        _ = _ := by ring
    -- the integrals of the decomposition
    have Iuσ := integrableOn_test_mul_slice hU u hθs.continuous hθc hθU hσI
    have Iψσ := integrableOn_test_mul_slice hU ψ hθs.continuous hθc hθU hσI
    have Ius := integrableOn_test_mul_slice hU u hθs.continuous hθc hθU hsI
    have e1 : ∫ x in U, ϑ x * u.toFun (x, σ) = b σ + ∫ x in U, ϑ x * ψ.toFun (x, σ) := by
      rw [hbdef, ← integral_add (Iuσ.sub Iψσ |>.congr (ae_of_all _ fun x => by
        show ϑ x * u.toFun (x, σ) - ϑ x * ψ.toFun (x, σ) =
          (u.toFun (x, σ) - ψ.toFun (x, σ)) * ϑ x
        ring)) Iψσ]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have e2 : (∫ x in U, ϑ x * ψ.toFun (x, σ)) - k * ∫ x in U, ϑ x ≤
        Mk * ∫ x in U, |ϑ x - φ x| := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub Iψσ (hϑi.const_mul k)]
      refine setIntegral_mono_on (Iψσ.sub (hϑi.const_mul k))
        ((hϑφ.integrable one_le_two).abs.const_mul _) hU.measurableSet fun y hy => ?_
      have h1 := hφψ y hy σ hσ
      have h2 : |ψ.toFun (y, σ) - k| ≤ Mk := by
        have := hM (y, σ) ⟨hy, hσI⟩
        calc |ψ.toFun (y, σ) - k| ≤ |ψ.toFun (y, σ)| + |k| := abs_sub _ _
          _ ≤ Mk := by rw [hMk]; linarith [le_abs_self M]
      have h3 : (ϑ y - φ y) * (ψ.toFun (y, σ) - k) ≤ |ϑ y - φ y| * Mk := by
        calc (ϑ y - φ y) * (ψ.toFun (y, σ) - k) ≤ |(ϑ y - φ y) * (ψ.toFun (y, σ) - k)| :=
              le_abs_self _
          _ = |ϑ y - φ y| * |ψ.toFun (y, σ) - k| := abs_mul _ _
          _ ≤ |ϑ y - φ y| * Mk := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have : ϑ y * ψ.toFun (y, σ) - k * ϑ y =
          φ y * (ψ.toFun (y, σ) - k) + (ϑ y - φ y) * (ψ.toFun (y, σ) - k) := by ring
      rw [this]
      linarith [mul_comm Mk |ϑ y - φ y|]
    have e3 : (∫ x in U, φ x * (u.toFun (x, s) - k)) =
        (∫ x in U, (φ x - ϑ x) * (u.toFun (x, s) - k)) +
          ((∫ x in U, ϑ x * u.toFun (x, s)) - k * ∫ x in U, ϑ x) := by
      have i1 : Integrable (fun x => (φ x - ϑ x) * (u.toFun (x, s) - k)) (volume.restrict U) :=
        (hφ.1.sub hϑL2).integrable_mul huk
      have i2 : Integrable (fun x => ϑ x * u.toFun (x, s) - k * ϑ x) (volume.restrict U) :=
        Ius.sub (hϑi.const_mul k)
      rw [← integral_const_mul, ← integral_sub Ius (hϑi.const_mul k), ← integral_add i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hhalf : 1 / (2 * lam) * (∫ x in U, (ϑ x - φ x) ^ 2) +
        1 / (2 * lam) * (∫ x in U, (ϑ x - φ x) ^ 2) = 1 / lam * ∫ x in U, (ϑ x - φ x) ^ 2 := by
      field_simp; ring
    have hP' := neg_abs_le P
    have hA2 : 1 / 2 * (∫⁻ z in U ×ˢ Ioo σ s,
        ENNReal.ofReal (euclideanSq (flux a u z))).toReal ≤ 1 / 2 * A := by linarith
    rw [e3]
    linarith
  have hlim2 := hb.const_add (1 / 2 * A + (s - t₀) * G + ε)
  rw [add_zero] at hlim2
  refine ge_of_tendsto hlim2 ?_
  filter_upwards [Ioo_mem_nhdsGT hs₀] with σ hσ
  exact hmain σ hσ

/-! ## Small initial slices -/

theorem euclideanSq_zero' : euclideanSq (0 : Vec d) = 0 := by
  simp [euclideanSq, dot]

/-- **The weak initial trace in the strong sense along a sequence of times**: if `ψ ≤ k` where
the weight `w ∈ C_c^∞`, `0 ≤ w ≤ 1`, is positive, on `U × (t₀, τ₀)`, then for every `ε > 0` and
`τ ∈ (t₀, τ₀]` some `σ ∈ (t₀, τ)` has `∫_U w (u(σ) - k)₊² ≤ ε`. The time `σ` is a time where
`|∇(w (u - k)₊)(σ)|²` is at most its average over `(t₀, t₀ + δ)`, and `pairing_le_of_trace`
applies to `φ = w (u(σ) - k)₊`. -/
theorem exists_small_slice_near_initial (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : IsOpen U) (hUfin : volume U < ⊤) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {M k : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ M) {w : Vec d → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w) (hw01 : ∀ y, 0 ≤ w y ∧ w y ≤ 1)
    {τ₀ : ℝ} (hτ₀ : τ₀ ≤ t₁) (hψ : ∀ y ∈ U, w y ≠ 0 → ∀ σ ∈ Ioo t₀ τ₀, ψ.toFun (y, σ) ≤ k)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : τ ∈ Ioc t₀ τ₀) :
    ∃ σ ∈ Ioo t₀ τ, ∫⁻ y in U, ENNReal.ofReal (w y * max (u.toFun (y, σ) - k) 0 ^ 2) ≤
      ENNReal.ofReal ε := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hUt : volume U ≠ ⊤ := hUfin.ne
  obtain ⟨L, hL0, hLip⟩ := exists_eucLip_of_contDiff hw hwc
  have hw1 : ∀ y, |w y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hw01 y).1], (hw01 y).2⟩
  -- the gradient bound of `w`
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, euclideanSq (PDE.spaceGradC1 w y) ≤ C := by
    have hc : Continuous fun y => euclideanSq (PDE.spaceGradC1 w y) :=
      continuous_euclideanSq.comp (continuous_classicalGradient hw)
    have hcc : HasCompactSupport fun y => euclideanSq (PDE.spaceGradC1 w y) :=
      hwc.mono' fun y hy => by
        by_contra h
        exact hy (show euclideanSq (PDE.spaceGradC1 w y) = 0 by
          rw [spaceGradC1_eq_zero_of_notMem h]; exact euclideanSq_zero')
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcc
    exact ⟨C, fun y => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hC y)⟩
  have hC0 : 0 ≤ C := (euclideanSq_nonneg' _).trans (hC 0)
  -- the density dominating `|∇(w (u - k)₊)|²`
  set h : Vec d × ℝ → ℝ := fun z => 2 * euclideanSq (u.grad z) + 2 * ((u.toFun z - k) ^ 2 * C)
    with hhdef
  have hfinU : IsFiniteMeasure (volume.restrict (U ×ˢ Ioo t₀ t₁)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hUfin (by simp)⟩
  have hhint : Integrable h (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    ((integrable_euclideanSq' u.gradMemL2).const_mul 2).add
      ((((u.memL2.sub (memLp_const k)).integrable_sq).mul_const C).const_mul 2)
  have hJ2 : ∫⁻ z in U ×ˢ Ioo t₀ t₁, ENNReal.ofReal (h z) ≠ ⊤ := hhint.lintegral_lt_top.ne
  have hJ1 : ∫⁻ z in U ×ˢ Ioo t₀ t₁, ENNReal.ofReal (euclideanSq (flux a u z)) ≠ ⊤ :=
    lintegral_euclideanSq_ne_top (MaximumPrinciple.memLp_flux hΛ a u)
  -- the choice of `δ`
  have hl : Tendsto ((volume.restrict (U ×ˢ Ioo t₀ t₁)) ∘ fun δ => U ×ˢ Ioo t₀ (t₀ + δ))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun δ : ℝ => volume U * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)))
        (Or.inr hUt)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun δ => ?_
    refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
    simp only
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, add_sub_cancel_left]
  have hT1 := tendsto_setLIntegral_zero hJ1 hl
  have hT2 := tendsto_setLIntegral_zero hJ2 hl
  have hT := hT1.add hT2
  rw [add_zero] at hT
  obtain ⟨δ, hδε, hδ⟩ := ((hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < τ - t₀ by linarith [hτ.1]))).exists
  have hδ0 : 0 < δ := hδ.1
  have hδτ : t₀ + δ < τ := by linarith [hδ.2]
  have hδ1 : t₀ + δ ≤ t₁ := by linarith [hτ.2]
  have hR : ∀ g : Vec d × ℝ → ℝ≥0∞,
      ∫⁻ z in U ×ˢ Ioo t₀ (t₀ + δ), g z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)) =
        ∫⁻ z in U ×ˢ Ioo t₀ (t₀ + δ), g z := fun g => by
    rw [Measure.restrict_restrict (hUm.prod measurableSet_Ioo),
      inter_eq_left.2 (prod_mono subset_rfl (Ioo_subset_Ioo_right hδ1))]
  simp only [hR] at hδε
  -- the good times
  set μ' := volume.restrict (Ioo t₀ (t₀ + δ)) with hμ'
  have hsubδ : U ×ˢ Ioo t₀ (t₀ + δ) ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right hδ1)
  have hmono : μ' ≤ volume.restrict (Ioo t₀ t₁) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right hδ1) le_rfl
  have hsl := PDE.Parabolic.Energy.ae_slice_memLp hUm u.memL2
  have hslg (i : Fin d) := PDE.Parabolic.Energy.ae_slice_memLp hUm (u.gradMemL2 i)
  have hgood : ∀ᵐ σ ∂μ', σ ∈ Ioo t₀ (t₀ + δ) ∧
      MemLp (U.indicator fun y => u.toFun (y, σ)) 2 volume ∧
      (∀ i, MemLp (U.indicator fun y => u.grad (y, σ) i) 2 volume) ∧
      PDE.HasWeakGradientOn U (PDE.parSlice u.toFun σ) (PDE.parSlice u.grad σ) ∧
      H01 U (PDE.parSlice (fun z => u.toFun z - ψ.toFun z) σ)
        (PDE.parSlice (fun z => u.grad z - ψ.grad z) σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hmono hsl,
      ae_mono hmono (ae_all_iff.2 hslg), ae_mono hmono u.sliceWeakGradient, ae_mono hmono hD.1]
      with σ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  -- a time where the slice energy is at most its average
  have hhm' : AEMeasurable (fun z => ENNReal.ofReal (h z))
      (volume.restrict (U ×ˢ Ioo t₀ (t₀ + δ))) :=
    (hhint.aemeasurable.mono_measure (Measure.restrict_mono hsubδ le_rfl)).ennreal_ofReal
  have hHm : AEMeasurable (fun σ => ∫⁻ y in U, ENNReal.ofReal (h (y, σ))) μ' := by
    have hhm : AEMeasurable (fun z => ENNReal.ofReal (h z)) ((volume.restrict U).prod μ') := by
      rw [hμ', Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hhm'
    exact hhm.lintegral_prod_left'
  have hμ'0 : μ' ≠ 0 := fun h0 => by
    have h1 := congrArg (fun μ : Measure ℝ => μ univ) h0
    simp [hμ', Real.volume_Ioo] at h1
    linarith
  obtain ⟨σ, hσN, hσH⟩ := exists_notMem_null_le_laverage hμ'0 hHm (ae_iff.1 hgood)
  simp only [mem_ofPred_eq, not_not] at hσN
  obtain ⟨hσ, h2, h3, h4, h5⟩ := hσN
  rw [laverage_eq, hμ', Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left,
    ← lintegral_prod_restrict_eq _ hhm'] at hσH
  have hδH : ENNReal.ofReal δ * ∫⁻ y in U, ENNReal.ofReal (h (y, σ)) ≤
      ∫⁻ z in U ×ˢ Ioo t₀ (t₀ + δ), ENNReal.ofReal (h z) :=
    (mul_le_mul_of_nonneg_left hσH zero_le).trans_eq
      (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hδ0).ne' ENNReal.ofReal_ne_top)
  -- the slice `φ = w (u(σ) - k)₊` is in `H¹₀(U)`
  have hστ₀ : σ < τ₀ := (hσ.2.trans hδτ).trans_le hτ.2
  have hσI : σ ∈ Ioo t₀ t₁ := ⟨hσ.1, hσ.2.trans_le hδ1⟩
  let ut : PDE.H1Function U :=
    ⟨PDE.parSlice u.toFun σ, PDE.parSlice u.grad σ, (memLp_indicator_iff_restrict hUm).1 h2,
      fun i => (memLp_indicator_iff_restrict hUm).1 (h3 i), h4⟩
  let up := PDE.Ch4Infra.positivePartOpen hU ut k
    (PDE.Ch4Infra.memL2On_positivePart_of_finite ut hUt k)
  let um := PDE.Ch4Infra.mulLip hU up hLip hL0 hw1
  have hdomσ : ∀ y ∈ U, um.toFun y ≤ |u.toFun (y, σ) - ψ.toFun (y, σ)| := fun y hy => by
    show w y * max (u.toFun (y, σ) - k) 0 ≤ _
    by_cases hw0 : w y = 0
    · rw [hw0, zero_mul]; exact abs_nonneg _
    · have hk := hψ y hy hw0 σ ⟨hσ.1, hστ₀⟩
      calc w y * max (u.toFun (y, σ) - k) 0 ≤ 1 * max (u.toFun (y, σ) - k) 0 :=
            mul_le_mul_of_nonneg_right (hw01 y).2 (le_max_right _ _)
        _ ≤ |u.toFun (y, σ) - ψ.toFun (y, σ)| := by
            rw [one_mul]
            exact max_le (by linarith [le_abs_self (u.toFun (y, σ) - ψ.toFun (y, σ))])
              (abs_nonneg _)
  have hH : H01 U um.toFun um.grad := H01_of_nonneg_of_le hU hUt um (H01_abs hU hUt h5)
    (ae_of_all _ fun y => mul_nonneg (hw01 y).1 (le_max_right _ _))
    (ae_restrict_of_forall_mem hUm hdomσ)
  have hφψ : ∀ y ∈ U, ∀ σ' ∈ Ioo t₀ σ, um.toFun y * (ψ.toFun (y, σ') - k) ≤ 0 :=
    fun y hy σ' hσ' => by
      show w y * max (u.toFun (y, σ) - k) 0 * (ψ.toFun (y, σ') - k) ≤ 0
      by_cases hw0 : w y = 0
      · rw [hw0, zero_mul, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw01 y).1 (le_max_right _ _))
          (sub_nonpos.2 (hψ y hy hw0 σ' ⟨hσ'.1, hσ'.2.trans hστ₀⟩))
  have hus : MemLp (fun x => u.toFun (x, σ)) 2 (volume.restrict U) :=
    (memLp_indicator_iff_restrict hUm).1 h2
  have htr := pairing_le_of_trace hΛ a hU hUfin ψ u hu hD hM hσ.1 hσI.2 hus hH hφψ
  -- the gradient of `φ`
  have hgr : ∀ y ∈ U, euclideanSq (um.grad y) ≤ h (y, σ) := fun y hy => by
    have e : um.grad y = cutExtGrad U w u.toFun u.grad k (y, σ) := by
      simp only [cutExtGrad, indicator_of_mem hy]; rfl
    rw [e]
    refine (euclideanSq_cutExtGrad_le (y, σ)).trans ?_
    have h1 : (if 0 < u.toFun (y, σ) - k then (1 : ℝ) else 0) * w y ^ 2 ≤ 1 := by
      have hw2 : w y ^ 2 ≤ 1 := by nlinarith [hw01 y]
      have := sq_nonneg (w y)
      split_ifs <;> linarith
    have h2' : max (u.toFun (y, σ) - k) 0 ^ 2 ≤ (u.toFun (y, σ) - k) ^ 2 := by
      rcases le_total (u.toFun (y, σ) - k) 0 with hn | hn
      · rw [max_eq_right hn, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hn]
    have h3' : euclideanNorm (PDE.spaceGradC1 w (y, σ).1) ^ 2 ≤ C := by
      rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg' _)]; exact hC y
    have hE := euclideanSq_nonneg' (u.grad (y, σ))
    have i1 := mul_le_mul_of_nonneg_right h1 hE
    have i2 := mul_le_mul h2' h3' (sq_nonneg _) (sq_nonneg _)
    show _ ≤ 2 * euclideanSq (u.grad (y, σ)) + 2 * ((u.toFun (y, σ) - k) ^ 2 * C)
    linarith
  -- assembly
  have hfinU' : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUfin⟩
  have hφint : Integrable (fun x => um.toFun x * (u.toFun (x, σ) - k)) (volume.restrict U) :=
    hH.1.integrable_mul (hus.sub (memLp_const k))
  have eX : ∫⁻ y in U, ENNReal.ofReal (w y * max (u.toFun (y, σ) - k) 0 ^ 2) =
      ENNReal.ofReal (∫ x in U, um.toFun x * (u.toFun (x, σ) - k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφint (ae_of_all _ fun x => ?_)]
    · refine lintegral_congr fun x => ?_
      show ENNReal.ofReal (w x * max (u.toFun (x, σ) - k) 0 ^ 2) =
        ENNReal.ofReal (w x * max (u.toFun (x, σ) - k) 0 * (u.toFun (x, σ) - k))
      congr 1
      rcases le_total (u.toFun (x, σ) - k) 0 with hn | hn
      · rw [max_eq_right hn]; ring
      · rw [max_eq_left hn]; ring
    · show 0 ≤ w x * max (u.toFun (x, σ) - k) 0 * (u.toFun (x, σ) - k)
      rcases le_total (u.toFun (x, σ) - k) 0 with hn | hn
      · rw [max_eq_right hn]; simp
      · exact mul_nonneg (mul_nonneg (hw01 x).1 (le_max_right _ _)) hn
  refine ⟨σ, ⟨hσ.1, hσ.2.trans hδτ⟩, ?_⟩
  rw [eX]
  set Gφ := ∫ x in U, euclideanSq (um.grad x) with hGφ
  have hGφ0 : 0 ≤ Gφ := integral_nonneg fun x => euclideanSq_nonneg' _
  have hG1 : ENNReal.ofReal Gφ ≤ ∫⁻ y in U, ENNReal.ofReal (h (y, σ)) := by
    rw [hGφ, ofReal_integral_eq_lintegral_ofReal (integrable_euclideanSq' hH.2.1.eval)
      (ae_of_all _ fun x => euclideanSq_nonneg' _)]
    exact setLIntegral_mono' hUm fun y hy => ENNReal.ofReal_le_ofReal (hgr y hy)
  have hA1 : ENNReal.ofReal ((∫⁻ z in U ×ˢ Ioo t₀ σ,
      ENNReal.ofReal (euclideanSq (flux a u z))).toReal) ≤
      ∫⁻ z in U ×ˢ Ioo t₀ (t₀ + δ), ENNReal.ofReal (euclideanSq (flux a u z)) :=
    ENNReal.ofReal_toReal_le.trans (lintegral_mono_set
      (prod_mono subset_rfl (Ioo_subset_Ioo_right hσ.2.le)))
  refine (ENNReal.ofReal_le_ofReal htr).trans ?_
  refine (ENNReal.ofReal_add_le).trans ?_
  refine le_trans (add_le_add ?_ ?_) hδε.le
  · refine (ENNReal.ofReal_le_ofReal ?_).trans hA1
    have := (ENNReal.toReal_nonneg (a := ∫⁻ z in U ×ˢ Ioo t₀ σ,
      ENNReal.ofReal (euclideanSq (flux a u z))))
    linarith
  · rw [ENNReal.ofReal_mul (by linarith [hσ.1])]
    refine le_trans ?_ hδH
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [hσ.2])) hG1

end E3

end QSH
