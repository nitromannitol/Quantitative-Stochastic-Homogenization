import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeMixed
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData

/-!
# The weak divergence in the `DDG` clause of Theorem 8.16

Armstrong–Kuusi–Mourrat, Section 8.5, (8.49) and the identification of the derivatives of `G` as time
integrals of those of `P` (AKM.txt 20070, the pattern of (8.53)). Plan task M10 (part b), after
`GreenEllipticBridgeMixed.lean`.

For a.e. pole `x` and every `i`, `y ↦ ∂_{x_i} P(t, x, y)` solves `∂_t v = ∇·(a∇v)` in the half space
`ℝ^d × (0, ∞)` with gradient `DDP(t, x, y)_{i·}` (`IsParabolicGreenRegular`). Testing with
`φ(y) η(t)` gives `∫ g η' = ∫ h η` for `g(t) = ∫ ∂_{x_i} P(t, x, y) φ(y) dy` and
`h(t) = ∫ a ∇_y ∂_{x_i} P(t, x, y) · ∇φ(y) dy`, so `∫_0^∞ h = 0`
(`setIntegral_Ioi_eq_zero_of_weakDeriv`), which is `∫ a DDG(x, ·)_{i·} · ∇φ = 0` by Fubini.

Filled gap: the book takes the equation for `∇_x G(x, ·)` off the pole for granted ("an integration
in time"). The vanishing of the boundary term at `t = 0` uses the weighted bound
`∫_A ∫_0^∞ |∂_{x_i} P(t, x, w)| / t dt dw < ∞` on the annuli `A` around the pole.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Joint measurability -/

/-- **The joint measurability of `∇_y ∇_x P`** in `(x, y, t)` on `ℝ^d × ℝ^d × (0, ∞)`. The Green
function of Proposition E.1 satisfies it by its construction (to be bridged with Appendix E).
`IsParabolicGreenRegular` gives `DDP` only through weak gradients at a.e. pole, which does not
determine a jointly measurable choice. -/
def GreenMixedJointMeasurable (DDP : ℝ → Vec d → Vec d → Mat d) : Prop :=
  ∀ i j : Fin d, AEStronglyMeasurable (fun p : (Vec d × Vec d) × ℝ => DDP p.2 p.1.1 p.1.2 i j)
    ((volume : Measure (Vec d × Vec d)).prod (volume.restrict (Ioi (0 : ℝ))))

/-- **`DDG` is jointly a.e.-strongly measurable** under `GreenMixedJointMeasurable`. -/
theorem aestronglyMeasurable_greenMixedOf_of_joint {DDP : ℝ → Vec d → Vec d → Mat d}
    (h : GreenMixedJointMeasurable DDP) :
    AEStronglyMeasurable (fun q : Vec d × Vec d => greenMixedOf DDP q.1 q.2) volume :=
  aestronglyMeasurable_greenMixedOf h

/-! ## Product test functions `φ(y) η(t)` -/

section ProductTest

variable {φ : Vec d → ℝ} {η : ℝ → ℝ}

theorem hasFDerivAt_prodTest (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (z : Vec d × ℝ) :
    HasFDerivAt (fun z : Vec d × ℝ => φ z.1 * η z.2)
      (φ z.1 • ((fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ (Vec d) ℝ)) +
        η z.2 • ((fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ))) z := by
  have hA : HasFDerivAt (fun z : Vec d × ℝ => φ z.1)
      ((fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) z :=
    (hφ.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hB : HasFDerivAt (fun z : Vec d × ℝ => η z.2)
      ((fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ (Vec d) ℝ)) z :=
    (hη.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  exact hA.mul hB

theorem parTimeDeriv_prodTest (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun z : Vec d × ℝ => φ z.1 * η z.2) z = φ z.1 * deriv η z.2 := by
  rw [PDE.parTimeDeriv, (hasFDerivAt_prodTest hφ hη z).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul, mul_zero,
    add_zero]
  rfl

theorem parSpaceGrad_prodTest (hφ : ContDiff ℝ 1 φ) (hη : ContDiff ℝ 1 η) (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun z : Vec d × ℝ => φ z.1 * η z.2) z =
      fun k => η z.2 * coordinateDerivative k φ z.1 := by
  funext k
  rw [PDE.parSpaceGrad, (hasFDerivAt_prodTest hφ hη z).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul, mul_zero,
    zero_add]
  rfl

theorem tsupport_prodTest_subset :
    tsupport (fun z : Vec d × ℝ => φ z.1 * η z.2) ⊆ tsupport φ ×ˢ tsupport η := by
  refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport φ).prod (isClosed_tsupport η))
  have h1 : φ z.1 ≠ 0 := fun h => hz (by simp [h])
  have h2 : η z.2 ≠ 0 := fun h => hz (by simp [h])
  exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩

end ProductTest

/-! ## The weak form in time -/

private theorem dot_smul_right_gm (w g : Vec d) (c : ℝ) :
    dot w (fun k => c * g k) = c * dot w g := by
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A compact subset of `(0, ∞)` lies in some `(t₀, t₁)` with `t₀ > 0`. -/
theorem exists_Ioo_of_isCompact_Ioi {T : Set ℝ} (hT : IsCompact T) (hT0 : T ⊆ Ioi 0) :
    ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ < t₁ ∧ T ⊆ Ioo t₀ t₁ := by
  rcases T.eq_empty_or_nonempty with h | hne
  · exact ⟨1, 2, one_pos, by norm_num, by simp [h]⟩
  obtain ⟨m, hm, hmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨M, -, hmax⟩ := hT.exists_isMaxOn hne continuous_id.continuousOn
  have hm0 : 0 < m := hT0 hm
  refine ⟨m / 2, M + 1, half_pos hm0, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have : m ≤ M := hmax hm
    linarith
  · have : m ≤ t := hmin ht
    linarith
  · have : t ≤ M := hmax ht
    linarith

/-- A compact subset of `ℝ^d` lies in some ball `B_R(0)`. -/
theorem exists_ball_of_isCompact_gm {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ ball 0 R := by
  have hc : Continuous (euclideanNorm : Vec d → ℝ) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun w hw => ?_⟩
  show euclideanNorm (w - 0) < _
  rw [sub_zero]
  have := hC w hw
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self (euclideanNorm w), le_max_left C 0]

/-- **The weak form in time of a half-space solution.** If `(v, Dv)` solves `∂_t v = ∇·(a∇v)` in
`ℝ^d × (0, ∞)`, then for `φ ∈ C¹_c(ℝ^d)` and `η ∈ C¹_c((0, ∞))`,
`∫ (∫ v(·, t) φ) η'(t) dt = ∫ (∫ a ∇v(·, t) · ∇φ) η(t) dt`: the equation tested with `φ(y) η(t)`
on a cylinder containing the support, and Fubini. -/
theorem halfSpace_time_identity {Λ : ℝ} {a : CoefficientField d Λ} {v : Vec d × ℝ → ℝ}
    {Dv : Vec d × ℝ → Vec d} (h : IsHalfSpaceParabolicSolution a v Dv) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hηs : HasCompactSupport η) (hη0 : tsupport η ⊆ Ioi 0) :
    ∫ t, (∫ y, v (y, t) * φ y) * deriv η t =
      ∫ t, (∫ y, dot ((a y).mulVec (Dv (y, t))) (gradient φ y)) * η t := by
  obtain ⟨R, hR, hφR⟩ := exists_ball_of_isCompact_gm hφs.isCompact
  obtain ⟨t₀, t₁, ht₀, ht₀₁, hηt⟩ := exists_Ioo_of_isCompact_Ioi hηs.isCompact hη0
  obtain ⟨u, hu, hsol⟩ := h R hR t₀ t₁ ht₀ ht₀₁
  set S : Set (Vec d × ℝ) := ball (0 : Vec d) R ×ˢ Icc t₀ t₁ with hS
  have hSm : MeasurableSet S := (measurableSet_ball' _ _).prod measurableSet_Icc
  have hK : tsupport (fun z : Vec d × ℝ => φ z.1 * η z.2) ⊆ ball 0 R ×ˢ interior (Icc t₀ t₁) := by
    rw [interior_Icc]
    exact tsupport_prodTest_subset.trans (prod_mono hφR hηt)
  let ψ : PDE.ParTestFunction (ball (0 : Vec d) R) (interior (Icc t₀ t₁)) :=
    ⟨fun z => φ z.1 * η z.2, (hφ.comp contDiff_fst).mul (hη.comp contDiff_snd),
      HasCompactSupport.of_support_subset_isCompact (hφs.isCompact.prod hηs.isCompact)
        ((subset_tsupport _).trans tsupport_prodTest_subset), hK⟩
  obtain ⟨hint, heq⟩ := hsol ψ
  -- the integrand with `v` and `Dv`
  set I : Vec d × ℝ → ℝ := fun z => -(v z * (φ z.1 * deriv η z.2)) +
    η z.2 * dot ((a z.1).mulVec (Dv z)) (gradient φ z.1) with hI
  have hgrad0 : ∀ y, y ∉ tsupport φ → gradient φ y = 0 := by
    intro y hy
    funext k
    have h0 : fderiv ℝ φ y = 0 := by
      by_contra hne
      exact hy (support_fderiv_subset ℝ hne)
    show fderiv ℝ φ y (unitVector k) = 0
    rw [h0]
    rfl
  have hI0 : ∀ z, z ∉ tsupport φ ×ˢ tsupport η → I z = 0 := by
    intro z hz
    rw [mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · simp [hI, image_eq_zero_of_notMem_tsupport hz, hgrad0 z.1 hz, dot]
    · have hd : deriv η z.2 = 0 := by
        by_contra hne
        exact hz (support_deriv_subset hne)
      simp [hI, image_eq_zero_of_notMem_tsupport hz, hd]
  have hKS : tsupport φ ×ˢ tsupport η ⊆ S :=
    (prod_mono hφR hηt).trans (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hIS : ∀ z, z ∉ S → I z = 0 := fun z hz => hI0 z fun h => hz (hKS h)
  have hcongr : EqOn (fun z => -(u.toFun z * PDE.parTimeDeriv ψ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad ψ.toFun z)) I S := by
    intro z hz
    show -(u.toFun z * PDE.parTimeDeriv (fun z : Vec d × ℝ => φ z.1 * η z.2) z) +
      dot ((a z.1).mulVec (u.grad z) + 0)
        (PDE.parSpaceGrad (fun z : Vec d × ℝ => φ z.1 * η z.2) z) = I z
    rw [parTimeDeriv_prodTest hφ hη, parSpaceGrad_prodTest hφ hη, (hu z hz).1, (hu z hz).2,
      add_zero, dot_smul_right_gm]
    rfl
  have hIint : Integrable I := by
    refine (integrableOn_iff_integrable_of_support_subset (s := S) fun z hz => ?_).1
      ((hint.congr_fun hcongr hSm))
    by_contra hzS
    exact hz (hIS z hzS)
  have hI0' : ∫ z, I z = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hIS, ← setIntegral_congr_fun hSm hcongr]
    exact heq
  -- the time-derivative term
  set A : Vec d × ℝ → ℝ := fun z => v z * (φ z.1 * deriv η z.2) with hA
  have hfin : volume S ≠ ∞ := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_ball_lt_top 0 R).ne measure_Icc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have hvS : IntegrableOn v S := by
    have hm : MemLp v 2 (volume.restrict S) := by
      refine u.memL2.ae_eq ?_
      filter_upwards [ae_restrict_mem hSm] with z hz
      exact (hu z hz).1
    exact hm.integrable one_le_two
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  obtain ⟨Cη, hCη⟩ := (hη.continuous_deriv le_rfl).bounded_above_of_compact_support hηs.deriv
  have hAint : Integrable A := by
    have hAS : IntegrableOn A S := by
      refine hvS.mul_bdd (c := Cφ * Cη) (((hφ.continuous.comp continuous_fst).mul
        ((hη.continuous_deriv le_rfl).comp continuous_snd)).aestronglyMeasurable) ?_
      refine ae_of_all _ fun z => ?_
      rw [norm_mul]
      exact mul_le_mul (hCφ _) (hCη _) (norm_nonneg _) ((norm_nonneg _).trans (hCφ z.1))
    refine (integrableOn_iff_integrable_of_support_subset (s := S) fun z hz => ?_).1 hAS
    by_contra hzS
    have hz' : z ∉ tsupport φ ×ˢ tsupport η := fun h => hzS (hKS h)
    rw [mem_prod, not_and_or] at hz'
    apply hz
    rcases hz' with hz' | hz'
    · simp [hA, image_eq_zero_of_notMem_tsupport hz']
    · have hd : deriv η z.2 = 0 := by
        by_contra hne
        exact hz' (support_deriv_subset hne)
      simp [hA, hd]
  set Bf : Vec d × ℝ → ℝ := fun z => η z.2 * dot ((a z.1).mulVec (Dv z)) (gradient φ z.1)
    with hBf
  have hIAB : I = fun z => -A z + Bf z := rfl
  have hBint : Integrable Bf := by
    have : Bf = fun z => I z + A z := by funext z; simp [hIAB]
    rw [this]
    exact hIint.add hAint
  have hAB : ∫ z, A z = ∫ z, Bf z := by
    have h : ∫ z, (-A z + Bf z) = 0 := hI0'
    have hnA : Integrable (fun z => -A z) := hAint.neg
    rw [integral_add hnA hBint, integral_neg] at h
    linarith
  rw [Measure.volume_eq_prod] at hAint hBint hAB
  rw [integral_prod_symm _ hAint, integral_prod_symm _ hBint] at hAB
  calc ∫ t, (∫ y, v (y, t) * φ y) * deriv η t = ∫ t, ∫ y, A (y, t) :=
        integral_congr_ae (ae_of_all _ fun t => by
          show (∫ y, v (y, t) * φ y) * deriv η t = ∫ y, A (y, t)
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun y => by simp only [hA]; ring))
    _ = ∫ t, ∫ y, Bf (y, t) := hAB
    _ = _ := integral_congr_ae (ae_of_all _ fun t => by
          show ∫ y, Bf (y, t) = (∫ y, dot ((a y).mulVec (Dv (y, t))) (gradient φ y)) * η t
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun y => by simp only [hBf]; ring))

/-! ## The weak divergence of `a ∇_y DDG(x, ·)` -/

/-- `F(t, w) ψ(w)` is integrable on `ℝ^d × (0, ∞)` when `ψ` is a.e.-strongly measurable, bounded
and zero off `S`, and `∫_S ∫_0^∞ |F| dt < ∞`. -/
theorem integrable_prod_mul_ae_gm {F : ℝ → Vec d → ℝ}
    (hF : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))))
    {ψ : Vec d → ℝ} (hψ : AEStronglyMeasurable ψ volume) {S : Set (Vec d)} (hS : MeasurableSet S)
    {B : ℝ} (hψ0 : ∀ w, w ∉ S → ψ w = 0) (hb : ∀ w, |ψ w| ≤ B)
    (hT : ∫⁻ w in S, ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ ≠ ∞) :
    Integrable (fun z : Vec d × ℝ => F z.2 z.1 * ψ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => F z.2 z.1 * ψ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hF.mul hψ.comp_fst
  refine ⟨hmeas, ?_⟩
  show ∫⁻ z, ‖F z.2 z.1 * ψ z.1‖ₑ
    ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) < ∞
  rw [lintegral_prod _ hmeas.enorm]
  have hpt : ∀ w, ∫⁻ t in Ioi (0 : ℝ), ‖F t w * ψ w‖ₑ ≤
      S.indicator (fun w => ENNReal.ofReal (max B 0) * ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      calc ∫⁻ t in Ioi (0 : ℝ), ‖F t w * ψ w‖ₑ
          = ∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ * ‖ψ w‖ₑ := by simp only [enorm_mul]
        _ = (∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) * ‖ψ w‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ ≤ (∫⁻ t in Ioi (0 : ℝ), ‖F t w‖ₑ) * ENNReal.ofReal (max B 0) := by
            gcongr
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal ((hb w).trans (le_max_left _ _))
        _ = _ := mul_comm _ _
    · have h0 : (fun t => ‖F t w * ψ w‖ₑ) = fun _ => 0 := by
        funext t
        rw [hψ0 w hw, mul_zero, enorm_zero]
      rw [h0, lintegral_zero]
      exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.lt_top

/-- The weighted bound at the pole `x`: `∫_A ∫_0^∞ |∂_{x_i} P(t, x, w)| / t dt dw < ∞` on the
annuli `A = B_M(x) \ B_δ(x)`, `δ > 0`. -/
def MixedTimeWeighted (DxP : ℝ → Vec d → Vec d → Vec d) (x : Vec d) : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∀ i : Fin d,
    ∫⁻ w in mixedAnnulus x δ M, ∫⁻ t in Ioi (0 : ℝ), ‖DxP t x w i / t‖ₑ ≠ ∞

private theorem dot_mulVec_eq_gm {Λ : ℝ} (a : CoefficientField d Λ) (w : Vec d) (φ : Vec d → ℝ)
    (y : Vec d) :
    dot ((a y).mulVec w) (gradient φ y) =
      ∑ l, w l * ∑ k, a y k l * coordinateDerivative k φ y := by
  simp only [dot, gradient, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The weak divergence of `a ∇_y DDG(x, ·)_{i·}` on `ℝ^d \ {x}`**: `∇_y·(a ∇_y ∂_{x_i} G(x, ·)) = 0`
off the pole, from the half-space equations for `∂_{x_i} P(·, x, ·)`, the space-time bounds
`MixedTimeSq` and the weighted bound `MixedTimeWeighted` at `x`. Filled gap (see the module
docstring). -/
theorem hasWeakDivergence_greenMixedOf (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {DxP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d} {x : Vec d}
    (hsol : ∀ i : Fin d, IsHalfSpaceParabolicSolution a (fun z => DxP z.2 x z.1 i)
      (fun z j => DDP z.2 x z.1 i j))
    (hT : MixedTimeSq DxP DDP x) (hW : MixedTimeWeighted DxP x) (i : Fin d) :
    HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => greenMixedOf DDP x y i j))
      (fun _ => 0) := by
  have hm := aestronglyMeasurable_of_halfSpace (hsol i)
  have hL1 : ∀ δ M : ℝ, 0 < δ → ∀ l : Fin d,
      ∫⁻ w in mixedAnnulus x δ M, ∫⁻ t in Ioi (0 : ℝ), ‖DDP t x w i l‖ₑ ≠ ∞ :=
    fun δ M hδ l =>
      lintegral_ne_top_of_sq_gm (volume_mixedAnnulus_ne_top x δ M) (hT.2 δ M hδ i l)
  have haM : ∀ k l : Fin d, AEStronglyMeasurable (fun y => a y k l) volume :=
    fun k l => (a.locally_integrable k l).aestronglyMeasurable
  refine ⟨fun k => ?_, ?_, fun φ hφ => ?_⟩
  · -- local integrability of the flux
    refine locallyIntegrableOn_compl_of_mixedAnnulus fun δ M hδ => ?_
    have he : (fun y => (a y).mulVec (fun j => greenMixedOf DDP x y i j) k) =
        fun y => ∑ l, a y k l * greenMixedOf DDP x y i l := by
      funext y
      simp only [Matrix.mulVec, dotProduct]
    rw [he]
    refine integrable_finsetSum _ fun l _ => ?_
    exact (integrableOn_timeIntegral_gm (F := fun t y => DDP t x y i l) (hm.2 l)
      (hL1 δ M hδ l)).bdd_mul (c := Λ) (haM k l).restrict
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_coefficient_entry_le a y k l)
  · exact (integrable_zero _ _ _).locallyIntegrable.locallyIntegrableOn _
  -- the equation
  set T := tsupport φ with hTdef
  have hTc : IsCompact T := hφ.2.1
  obtain ⟨δ, M, hδ, hsub⟩ := exists_mixedAnnulus_of_isCompact hTc
    (fun h => hφ.2.2 h (mem_singleton x))
  have hAm : MeasurableSet (mixedAnnulus x δ M) := measurableSet_mixedAnnulus x δ M
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  have hφc : Continuous φ := hφ.1.continuous
  have hdφc : ∀ k : Fin d, Continuous fun y => coordinateDerivative k φ y := by
    intro k
    have h1 : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hdφ0 : ∀ k : Fin d, ∀ y, y ∉ T → coordinateDerivative k φ y = 0 := by
    intro k y hy
    have h0 : fderiv ℝ φ y = 0 := by
      by_contra h
      exact hy (support_fderiv_subset ℝ h)
    show fderiv ℝ φ y (unitVector k) = 0
    rw [h0]
    rfl
  have hφ0 : ∀ y, y ∉ T → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  -- the coefficients `c_l = (aᵀ ∇φ)_l`
  set c : Fin d → Vec d → ℝ := fun l y => ∑ k, a y k l * coordinateDerivative k φ y with hc
  have hcM : ∀ l, AEStronglyMeasurable (c l) volume := fun l =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (haM k l).mul (hdφc k).aestronglyMeasurable
  have hc0 : ∀ l y, y ∉ mixedAnnulus x δ M → c l y = 0 := fun l y hy => by
    simp only [hc]
    exact Finset.sum_eq_zero fun k _ => by
      rw [hdφ0 k y fun h => hy (hsub h), mul_zero]
  have hB : ∀ k : Fin d, ∃ Bk : ℝ, ∀ y, |coordinateDerivative k φ y| ≤ Bk := fun k =>
    exists_abs_le_of_zero_off_compact_gm (hdφc k) hTc (hdφ0 k)
  choose Bk hBk using hB
  have hcb : ∀ l y, |c l y| ≤ ∑ k, Λ * Bk k := by
    intro l y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_coefficient_entry_le a y k l) (hBk k y) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_coefficient_entry_le a y k l))
  -- the integrand `F(y, t) = ∑_l ∂_{y_l} ∂_{x_i} P(t, x, y) c_l(y)`
  have hFl : ∀ l, Integrable (fun z : Vec d × ℝ => DDP z.2 x z.1 i l * c l z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := fun l =>
    integrable_prod_mul_ae_gm (F := fun t y => DDP t x y i l) (hm.2 l) (hcM l) hAm (hc0 l)
      (hcb l) (hL1 δ M hδ l)
  have hF : Integrable (fun z : Vec d × ℝ => ∑ l, DDP z.2 x z.1 i l * c l z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_finsetSum _ fun l _ => hFl l
  -- `g` and `h`
  set g : ℝ → ℝ := fun t => ∫ y, DxP t x y i * φ y with hg
  set h : ℝ → ℝ := fun t => ∫ y, dot ((a y).mulVec (fun j => DDP t x y i j)) (gradient φ y)
    with hh
  have hhF : h = fun t => ∫ y, ∑ l, DDP t x y i l * c l y := by
    funext t
    simp only [hh, hc]
    exact integral_congr_ae (ae_of_all _ fun y => dot_mulVec_eq_gm a _ φ y)
  obtain ⟨Bφ, hBφ⟩ := exists_abs_le_of_zero_off_compact_gm hφc hTc hφ0
  have hG1 : Integrable (fun z : Vec d × ℝ => DxP z.2 x z.1 i * φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_prod_mul_gm (F := fun t y => DxP t x y i) hm.1 hφc hAm
      (fun y hy => hφ0 y fun h => hy (hsub h)) hBφ
      (lintegral_ne_top_of_sq_gm (volume_mixedAnnulus_ne_top x δ M) (hT.1 δ M hδ i))
  have hmW : AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 x z.1 i / z.2)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (hm.1.aemeasurable.div measurable_snd.aemeasurable).aestronglyMeasurable
  have hG2 : Integrable (fun z : Vec d × ℝ => DxP z.2 x z.1 i / z.2 * φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_prod_mul_gm (F := fun t y => DxP t x y i / t) hmW hφc hAm
      (fun y hy => hφ0 y fun h => hy (hsub h)) hBφ (hW δ M hδ i)
  have hgI : IntegrableOn g (Ioi 0) := hG1.integral_prod_right
  have hgI' : IntegrableOn (fun t => g t / t) (Ioi 0) := by
    refine hG2.integral_prod_right.congr (ae_of_all _ fun t => ?_)
    show ∫ y, DxP t x y i / t * φ y = (∫ y, DxP t x y i * φ y) / t
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have hhI : IntegrableOn h (Ioi 0) := by
    rw [hhF]
    exact hF.integral_prod_right
  -- the weak time derivative
  have hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
      ∫ t in Ioi (0 : ℝ), g t * deriv η t = ∫ t in Ioi (0 : ℝ), h t * η t := by
    intro η hη hηs hη0
    have hη00 : ∀ t, t ∉ Ioi (0 : ℝ) → η t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h' => ht (hη0 h')
    have hd00 : ∀ t, t ∉ Ioi (0 : ℝ) → deriv η t = 0 := fun t ht => by
      by_contra hne
      exact ht (hη0 (support_deriv_subset hne))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hd00 t ht, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hη00 t ht, mul_zero])]
    exact halfSpace_time_identity (hsol i) hφ1 hφ.2.1 hη hηs hη0
  have hzero : ∫ t in Ioi (0 : ℝ), h t = 0 :=
    setIntegral_Ioi_eq_zero_of_weakDeriv hgI hgI' hhI hw
  -- Fubini
  have hae : ∀ᵐ y, ∀ l, Integrable (fun t => DDP t x y i l * c l y) (volume.restrict (Ioi 0)) :=
    ae_all_iff.2 fun l => (hFl l).prod_right_ae
  rw [restrict_compl_singleton_gm hd x]
  simp only [zero_mul, integral_zero, neg_zero]
  calc ∫ y, dot ((a y).mulVec (fun j => greenMixedOf DDP x y i j)) (gradient φ y)
      = ∫ y, ∫ t in Ioi (0 : ℝ), ∑ l, DDP t x y i l * c l y := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [dot_mulVec_eq_gm, integral_finsetSum _ fun l _ => hy l]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [greenMixedOf, hc]
        rw [integral_mul_const]
    _ = ∫ t in Ioi (0 : ℝ), ∫ y, ∑ l, DDP t x y i l * c l y :=
        integral_integral_swap (f := fun y t => ∑ l, DDP t x y i l * c l y) hF
    _ = ∫ t in Ioi (0 : ℝ), h t := by rw [hhF]
    _ = 0 := hzero

/-! ## The `DDG` clause of Theorem 8.16 -/

/-- **The `DDG` clause of `theorem_8_16_statement`** for `DDG = greenMixedOf DDP`: for a.e. pole
`x`, `DDG(x, ·)_{i·}` is the weak gradient of `DG(x, ·)_i` and `a DDG(x, ·)_{i·}` is weakly
divergence free on `ℝ^d \ {x}`, and `DDG(x, ·) ∈ L²(B_R(y'))` for `R < |y' - x|`. -/
theorem greenMixedOf_clause (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    {DDP : ℝ → Vec d → Vec d → Mat d} (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    {DG : Vec d → Vec d → Vec d}
    (hDG : ∀ (x y : Vec d) (i : Fin d), DG x y i = ∫ t in Ioi (0 : ℝ), DxP t x y i)
    (hT : ∀ᵐ x, MixedTimeSq DxP DDP x) (hW : ∀ᵐ x, MixedTimeWeighted DxP x) :
    ∀ᵐ x, (∀ i : Fin d,
        HasWeakGradient {x}ᶜ (fun y => DG x y i) (fun y j => greenMixedOf DDP x y i j) ∧
        HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => greenMixedOf DDP x y i j))
          (fun _ => 0)) ∧
      ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
        ∀ i j : Fin d, MemLp (fun y => greenMixedOf DDP x y i j) 2 (volume.restrict (ball y' R)) := by
  filter_upwards [greenMixedOf_gradient_clause hd hR hDG hT, hR.2.2, hT, hW]
    with x hx hxR hTx hWx
  exact ⟨fun i => ⟨hx.1 i, hasWeakDivergence_greenMixedOf hd (fun i => (hxR i).2) hTx hWx i⟩,
    hx.2⟩

end QSH
