import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# The flux-corrector divergence (6.6)

Armstrong–Kuusi–Mourrat, Lemma 6.1, (6.6), Step 4 of the proof (p. 249): the rows of
the flux corrector have weak divergence `a(e + ∇φ_e) - ā e`, for the homogenized matrix `ā` of
the given homogenization data. The term `g_e·∇∂_iΦ` vanishes since `g_e` is solenoidal (the trace
identity of the truncations of (6.7),
`tendsto_integral_mul_heatConv_succ_of_isHeatSelectedFluxGradient`).
For the other term, `g_e = a(e + ∇φ_e) - ā e` has zero mean, and
`∫_0^∞ ∂_t ∫ g_{e,i}(y) Φ(t, y - x) dy dt = -g_{e,i}(x)`: the large-time endpoint `Φ(t) * g_e`
vanishes, by the decay of the Gaussian averages of `g_e` (Theorem 4.1, (4.3),
`exists_corrector_flux_gaussian_average_bound_homogenized`). Tested against `ψ`, the endpoint
`∫ g_{e,i} (Φ(n+1) * ψ)` tends to `0` in `L¹(P)`, so the almost sure limit of the truncations is
zero for each test; a countable family of bumps (`bumpTest`) and the Lebesgue differentiation
theorem give it for all tests at once.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## A countable family of tests -/

section BumpTests

/-- The bump of radii `1/(n+2) < 1/(n+1)` centered at the origin. -/
def unitBump (d : ℕ) (n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := ((n : ℝ) + 2)⁻¹
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith

/-- The normalized bump `y ↦ φ_n(x - y)`. -/
def bumpTest (d n : ℕ) (x y : Vec d) : ℝ :=
  (unitBump d n).normed volume (x - y)

theorem isSpatialTest_bumpTest (n : ℕ) (x : Vec d) :
    IsSpatialTest Set.univ (bumpTest d n x) := by
  refine ⟨(unitBump d n).contDiff_normed.comp (contDiff_const.sub contDiff_id), ?_,
    subset_univ _⟩
  exact (unitBump d n).hasCompactSupport_normed.comp_isClosedEmbedding
    (Homeomorph.subLeft x).isClosedEmbedding

theorem integral_bumpTest_mul_eq_convolution (n : ℕ) (h : Vec d → ℝ) (x : Vec d) :
    ∫ y, bumpTest d n x y * h y =
      convolution ((unitBump d n).normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  rw [convolution_eq_swap]
  simp only [bumpTest, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- A locally integrable function whose integrals against the bumps `bumpTest n x` vanish for
every `n` and every `x` of a dense set vanishes almost everywhere (Lebesgue differentiation). -/
theorem ae_eq_zero_of_integral_bumpTest_mul_eq_zero {h : Vec d → ℝ}
    (hh : LocallyIntegrable h volume) {D : Set (Vec d)} (hD : Dense D)
    (hzero : ∀ x ∈ D, ∀ n : ℕ, ∫ y, bumpTest d n x y * h y = 0) : h =ᵐ[volume] 0 := by
  have hconv : ∀ (n : ℕ) (x : Vec d), convolution ((unitBump d n).normed volume) h
      (ContinuousLinearMap.lsmul ℝ ℝ) volume x = 0 := by
    intro n
    have hc : Continuous (convolution ((unitBump d n).normed volume) h
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
      (unitBump d n).hasCompactSupport_normed.continuous_convolution_left _
        (unitBump d n).continuous_normed hh
    have hEq := hc.ext_on hD continuous_const fun x hx => by
      rw [← integral_bumpTest_mul_eq_convolution]
      exact hzero x hx n
    exact fun x => congrFun hEq x
  have hrout : Tendsto (fun n : ℕ => (unitBump d n).rOut) atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    show 1 / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹
    rw [one_div]
  have hratio : ∀ᶠ n : ℕ in atTop, (unitBump d n).rOut ≤ 2 * (unitBump d n).rIn :=
    Eventually.of_forall fun n => by
      show ((n : ℝ) + 1)⁻¹ ≤ 2 * ((n : ℝ) + 2)⁻¹
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [show 2 * ((n : ℝ) + 2)⁻¹ = 2 / ((n : ℝ) + 2) by ring, inv_eq_one_div,
        div_le_div_iff₀ h1 h2]
      linarith
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Vec d))) hrout hratio hh
  filter_upwards [hlim] with x hx
  simp only [hconv] at hx
  exact (tendsto_nhds_unique tendsto_const_nhds hx).symm

/-- The integrals of such a function against every test vanish. -/
theorem integral_mul_eq_zero_of_integral_bumpTest_mul_eq_zero {h : Vec d → ℝ}
    (hh : LocallyIntegrable h volume) {D : Set (Vec d)} (hD : Dense D)
    (hzero : ∀ x ∈ D, ∀ n : ℕ, ∫ y, bumpTest d n x y * h y = 0) (ψ : Vec d → ℝ) :
    ∫ y, ψ y * h y = 0 := by
  have h0 := ae_eq_zero_of_integral_bumpTest_mul_eq_zero hh hD hzero
  exact integral_eq_zero_of_ae (h0.mono fun y hy => by simp [hy])

end BumpTests

/-! ## The large-time endpoint -/

/-- The Gaussian average of `g_j - c_j`, for a field `g` satisfying the hypotheses of the heat
formula and `F = g - c` almost everywhere, is the `j`-th entry of the Gaussian average of `F` in the
notation of Chapter 4. -/
theorem heatConv_sub_eq_eval_integral_heatKernel {g F : Vec d → Vec d}
    (hg : HeatFormulaHypotheses g) {c : Vec d} (hgF : ∀ i, ∀ᵐ y ∂volume, F y i = g y i - c i)
    {t : ℝ} (ht : 0 < t) (x : Vec d) (j : Fin d) :
    Integrable (fun y => heatKernel x (Real.sqrt t) y • F y) ∧
      heatConv t (fun y => g y j) x - c j =
        (∫ y, heatKernel x (Real.sqrt t) y • F y) j := by
  have hk : ∀ y, heatKernel x (Real.sqrt t) y = euclideanHeatKernel t (x - y) := fun y => by
    rw [heatKernel, Real.sq_sqrt ht.le, ← euclideanHeatKernel_neg, neg_sub]
  have hkm : Measurable fun y : Vec d => euclideanHeatKernel t (x - y) :=
    (measurable_euclideanHeatKernel_joint (d := d)).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))
  have hint : ∀ (f : Vec d → ℝ), Measurable f → HasGaussianMoments f →
      Integrable fun y => euclideanHeatKernel t (x - y) * f y := by
    intro f hfm hmom
    obtain ⟨B, hB⟩ := hmom t ht (euclideanNorm x)
    refine (hB x le_rfl).1.mono' (hkm.mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun y => le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
  have hint_i : ∀ i, Integrable fun y => (heatKernel x (Real.sqrt t) y • F y) i := by
    intro i
    refine (hint _ ((hg.measurable i).sub measurable_const)
      ((hg.moments i).sub_const (hg.measurable i) (c i))).congr ?_
    filter_upwards [hgF i] with y hy
    rw [Pi.smul_apply, smul_eq_mul, hk, hy]
    rfl
  refine ⟨Integrable.of_eval hint_i, ?_⟩
  rw [eval_integral hint_i j]
  have e1 : (fun y => (heatKernel x (Real.sqrt t) y • F y) j) =ᵐ[volume]
      fun y => euclideanHeatKernel t (x - y) * g y j -
        euclideanHeatKernel t (x - y) * c j := by
    filter_upwards [hgF j] with y hy
    rw [Pi.smul_apply, smul_eq_mul, hk, hy, mul_sub]
  rw [integral_congr_ae e1, integral_sub (hint _ (hg.measurable j) (hg.moments j))
    ((integrable_euclideanHeatKernel_sub ht x).mul_const _), integral_mul_const,
    integral_euclideanHeatKernel_sub ht x, one_mul]
  rfl

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- **The large-time endpoint of (6.6), for one test**: almost surely,
`∫ g_j ψ - Σ_k ∫ ∂_k S_{jk} ψ = (ā e - E[∫_□ a(e + ∇φ_e)])_j ∫ ψ`, where `g` is the flux centered
by its mean. The left side is the limit of `∫ g_j (Φ(n+1) * ψ)` (the trace identity), and
`∫ (g_j - c_j)(Φ(n+1) * ψ) = ∫ ψ (Φ(n+1) * (a(e + ∇φ_e) - ā e))_j` tends to `0` in `L¹(P)` by the
decay of the Gaussian averages of `a(e + ∇φ_e) - ā e` (Theorem 4.1, (4.3)). -/
theorem FluxCorrector.ae_trace_identity_of_test (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (H : HomogenizationData P) {e : Vec d} (he : euclideanNorm e = 1)
    {φ : Corrector P e} (S : FluxCorrector φ) (j : Fin d) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) :
    ∀ᵐ a ∂P, (∫ y, representativeFlux φ a y j * ψ y) -
        ∑ k, ∫ x, S.grad a j k x k * ψ x =
      (H.homogenized.mulVec e - meanFlux φ) j * ∫ x, ψ x := by
  have : IsProbabilityMeasure P := hP.1
  have hψs : IsSmoothCompact ψ := ⟨hψ.1, hψ.2.1⟩
  have hψint : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  obtain ⟨Cf, hCf, hflux⟩ := exists_corrector_flux_gaussian_average_bound_homogenized d hd Λ 1
    hΛ one_pos one_lt_two
  set c : Vec d := H.homogenized.mulVec e - meanFlux φ with hc
  set F : CoefficientField d Λ → Vec d → Vec d := fun a y =>
    (a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e with hF
  have hgF : ∀ a i, ∀ᵐ y ∂(volume : Measure (Vec d)),
      F a y i = representativeFlux φ a y i - c i := fun a i => by
    filter_upwards [coefficientRepresentative_ae_eq a] with y hy
    simp only [hF, representativeFlux, hc, Pi.sub_apply, hy]
    ring
  -- the almost sure hypotheses of the heat formula
  have hgood : ∀ᵐ a ∂P, HeatFormulaHypotheses (representativeFlux φ a) ∧
      HasWeakDivergence Set.univ (representativeFlux φ a) (fun _ => 0) ∧
      IsHeatSelectedFluxGradient (representativeFlux φ a) (S.grad a) := by
    filter_upwards [ae_heatFormulaHypotheses_representativeFlux_printed hd hΛ hP he φ, S.heat_selected,
      φ.harmonic] with a hg hS hharm
    refine ⟨hg, ?_, isHeatSelectedFluxGradient_congr_ae (representativeFlux_ae_eq φ a).symm hS⟩
    have h1 := hasWeakDivergence_add hharm (hasWeakDivergence_const (-meanFlux φ))
    refine h1.congr_ae ?_ (Eventually.of_forall fun x => by simp)
    filter_upwards [coefficientRepresentative_ae_eq a] with x hx
    simp only [representativeFlux, hx, sub_eq_add_neg]
  -- the tested endpoints
  set Y : ℕ → CoefficientField d Λ → ℝ := fun n a =>
    ∫ y, representativeFlux φ a y j * heatConv ((n + 1 : ℕ) : ℝ) ψ y with hY
  have hYm : ∀ n, Measurable (Y n) := by
    intro n
    have hjoint : StronglyMeasurable fun p : Vec d × Vec d =>
        euclideanHeatKernel ((n + 1 : ℕ) : ℝ) (p.1 - p.2) * ψ p.2 :=
      (((measurable_euclideanHeatKernel_joint (d := d)).comp (measurable_const.prodMk
        (measurable_fst.sub measurable_snd))).mul
        (hψ.1.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    have hΦψ : Measurable (heatConv ((n + 1 : ℕ) : ℝ) ψ) :=
      hjoint.integral_prod_right'.measurable
    have hm : Measurable fun p : CoefficientField d Λ × Vec d =>
        representativeFlux φ p.1 p.2 j * heatConv ((n + 1 : ℕ) : ℝ) ψ p.2 :=
      (measurable_representativeFlux φ j).mul (hΦψ.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  -- the bound of the endpoint in `L¹(P)`
  set θ : ℕ → ℝ := fun n => 2 * (Cf * Real.sqrt ((n + 1 : ℕ) : ℝ) ^ (-((d : ℝ) / 2))) with hθ
  have hbound : ∀ n, ∫⁻ a, ENNReal.ofReal |Y n a - c j * ∫ x, ψ x| ∂P ≤
      ENNReal.ofReal (θ n) * ∫⁻ x, ENNReal.ofReal |ψ x| := by
    intro n
    set t : ℝ := ((n + 1 : ℕ) : ℝ) with ht_def
    have ht : 0 < t := by positivity
    have hr : 1 ≤ Real.sqrt t := by
      rw [Real.one_le_sqrt, ht_def]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    set N : CoefficientField d Λ → Vec d → ℝ := fun a x =>
      euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • F a y) with hN
    set Nv : CoefficientField d Λ → Vec d → ℝ := fun a x =>
      euclideanNorm (fun i => ∫ y, heatKernel x (Real.sqrt t) y *
        (representativeFlux φ a y i - c i)) with hNv
    have hNNv : ∀ᵐ a ∂P, ∀ x, N a x = Nv a x := by
      filter_upwards [hgood] with a ha
      intro x
      have hi := (heatConv_sub_eq_eval_integral_heatKernel ha.1 (hgF a) ht x j).1
      simp only [hN, hNv]
      congr 1
      funext i
      rw [eval_integral (fun i => hi.eval i) i]
      refine integral_congr_ae ?_
      filter_upwards [hgF a i] with y hy
      rw [Pi.smul_apply, smul_eq_mul, hy]
    have hNvm : Measurable fun p : CoefficientField d Λ × Vec d => Nv p.1 p.2 := by
      have hkm : Measurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
          heatKernel q.1.2 (Real.sqrt t) q.2 := by
        simp only [heatKernel]
        exact (measurable_euclideanHeatKernel_joint (d := d)).comp
          (measurable_const.prodMk (measurable_snd.sub (measurable_snd.comp measurable_fst)))
      have hcomp : ∀ i, Measurable fun p : CoefficientField d Λ × Vec d =>
          ∫ y, heatKernel p.2 (Real.sqrt t) y * (representativeFlux φ p.1 y i - c i) := by
        intro i
        have hf : StronglyMeasurable fun q : (CoefficientField d Λ × Vec d) × Vec d =>
            heatKernel q.1.2 (Real.sqrt t) q.2 * (representativeFlux φ q.1.1 q.2 i - c i) :=
          (hkm.mul (((measurable_representativeFlux φ i).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            measurable_const)).stronglyMeasurable
        exact (hf.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
      simp only [hNv, euclideanNorm, euclideanSq, dot]
      exact (Finset.measurable_sum _ fun i _ => (hcomp i).mul (hcomp i)).sqrt
    -- the expectation of the Gaussian average at each point
    have hEN : ∀ x, ∫⁻ a, ENNReal.ofReal (Nv a x) ∂P ≤
        ENNReal.ofReal (2 * (Cf * Real.sqrt t ^ (-((d : ℝ) / 2)))) := by
      intro x
      have hos := (hflux P hP H e he.le φ x (Real.sqrt t) hr).2
      obtain ⟨hNi, hNle⟩ := hos.integrable_and_integral_le le_rfl
        (fun a => euclideanNorm_nonneg _)
      have e1 : (fun a => ENNReal.ofReal (Nv a x)) =ᵐ[P] fun a => ENNReal.ofReal (N a x) :=
        hNNv.mono fun a ha => by
          show ENNReal.ofReal (Nv a x) = ENNReal.ofReal (N a x)
          rw [ha x]
      rw [lintegral_congr_ae e1, ← ofReal_integral_eq_lintegral_ofReal hNi
        (Eventually.of_forall fun a => euclideanNorm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hNle
    -- the pathwise bound
    have hpath : ∀ᵐ a ∂P, ENNReal.ofReal |Y n a - c j * ∫ x, ψ x| ≤
        ∫⁻ x, ENNReal.ofReal |ψ x| * ENNReal.ofReal (Nv a x) := by
      filter_upwards [hgood, hNNv] with a ha hNa
      obtain ⟨hg, -, -⟩ := ha
      obtain ⟨hcomm1, hcomm⟩ := integral_mul_heatConv_comm (hg.measurable j) (hg.moments j)
        hψs ht
      have hid : ∀ x, ψ x * heatConv t (fun y => representativeFlux φ a y j) x - c j * ψ x =
          ψ x * (∫ y, heatKernel x (Real.sqrt t) y • F a y) j := fun x => by
        rw [← (heatConv_sub_eq_eval_integral_heatKernel hg (hgF a) ht x j).2]
        ring
      have e2 : Y n a - c j * ∫ x, ψ x =
          ∫ x, ψ x * (∫ y, heatKernel x (Real.sqrt t) y • F a y) j := by
        simp only [hY]
        rw [hcomm, ← integral_const_mul, ← integral_sub hcomm1 (hψint.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall hid)
      rw [e2, ← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
      rw [Real.enorm_eq_ofReal_abs, abs_mul, ← hNa x,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (abs_apply_le_euclideanNorm _ j) (abs_nonneg _))
    calc ∫⁻ a, ENNReal.ofReal |Y n a - c j * ∫ x, ψ x| ∂P
        ≤ ∫⁻ a, (∫⁻ x, ENNReal.ofReal |ψ x| * ENNReal.ofReal (Nv a x)) ∂P :=
          lintegral_mono_ae hpath
      _ = ∫⁻ x, (∫⁻ a, ENNReal.ofReal |ψ x| * ENNReal.ofReal (Nv a x) ∂P) :=
          lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (hψ.1.continuous.measurable.comp measurable_snd))).mul
            (ENNReal.measurable_ofReal.comp hNvm)).aemeasurable)
      _ = ∫⁻ x, ENNReal.ofReal |ψ x| * (∫⁻ a, ENNReal.ofReal (Nv a x) ∂P) := by
          refine lintegral_congr fun x => ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ x, ENNReal.ofReal |ψ x| * ENNReal.ofReal (θ n) :=
          lintegral_mono fun x => by gcongr; exact hEN x
      _ = ENNReal.ofReal (θ n) * ∫⁻ x, ENNReal.ofReal |ψ x| := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  -- the bound tends to zero
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (d : ℝ) / 2)).comp
      (Real.tendsto_sqrt_atTop.comp h1)
    have h3 := (h2.const_mul Cf).const_mul 2
    simp only [mul_zero] at h3
    exact h3
  have hI : ∫⁻ x, ENNReal.ofReal |ψ x| ≠ ∞ := hψint.abs.lintegral_lt_top.ne
  have hb0 : Tendsto (fun n => ENNReal.ofReal (θ n) * ∫⁻ x, ENNReal.ofReal |ψ x|) atTop
      (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hθ0) (Or.inr hI)
    simpa only [ENNReal.ofReal_zero, zero_mul] using h
  -- Fatou
  set Z : ℕ → CoefficientField d Λ → ℝ≥0∞ := fun n a =>
    ENNReal.ofReal |Y n a - c j * ∫ x, ψ x| with hZ
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hYm n).sub measurable_const))
  have hfatou : ∫⁻ a, liminf (fun n => Z n a) atTop ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ a, liminf (fun n => Z n a) atTop ∂P
        ≤ liminf (fun n => ∫⁻ a, Z n a ∂P) atTop := lintegral_liminf_le hZm
      _ ≤ liminf (fun n => ENNReal.ofReal (θ n) * ∫⁻ x, ENNReal.ofReal |ψ x|) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ = 0 := hb0.liminf_eq
  have hzero := (lintegral_eq_zero_iff (Measurable.liminf hZm)).mp hfatou
  filter_upwards [hzero, hgood] with a ha hga
  obtain ⟨hg, hdiv, hGsel⟩ := hga
  have hlim := tendsto_integral_mul_heatConv_succ_of_isHeatSelectedFluxGradient hg hdiv hGsel j
    hψ
  have hZlim : Tendsto (fun n => Z n a) atTop (𝓝 (ENNReal.ofReal
      |((∫ y, representativeFlux φ a y j * ψ y) - ∑ k, ∫ x, S.grad a j k x k * ψ x) -
        c j * ∫ x, ψ x|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (hlim.sub_const _))
  have h0 : ENNReal.ofReal
      |((∫ y, representativeFlux φ a y j * ψ y) - ∑ k, ∫ x, S.grad a j k x k * ψ x) -
        c j * ∫ x, ψ x| = 0 := by
    rw [← hZlim.liminf_eq]
    exact ha
  rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at h0
  exact h0

/-- **Lemma 6.1, (6.6).** The rows of the given flux corrector have divergence equal to the
corrected flux centered by the homogenized matrix of the given homogenization data. -/
theorem FluxCorrector.ae_hasWeakDivergence_homogenized (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (H : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
      (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  have : Countable D := hDc.to_subtype
  set c : Vec d := H.homogenized.mulVec e - meanFlux φ with hc
  have hall : ∀ᵐ a ∂P, ∀ j : Fin d, ∀ x : D, ∀ n : ℕ,
      (∫ y, representativeFlux φ a y j * bumpTest d n x y) -
          ∑ k, ∫ z, S.grad a j k z k * bumpTest d n x z =
        c j * ∫ z, bumpTest d n x z := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    intro n
    exact S.ae_trace_identity_of_test hd hΛ hP H he j (isSpatialTest_bumpTest n (x : Vec d))
  filter_upwards [hall, ae_heatFormulaHypotheses_representativeFlux_printed hd hΛ hP he φ,
    S.weak_gradient] with a ha hg hwS
  intro j
  have hloc_g : LocallyIntegrable (fun y => representativeFlux φ a y j) volume :=
    locallyIntegrable_of_memLp_ball (hg.memLp_ball j)
  have hloc_G : ∀ k, LocallyIntegrable (fun y => S.grad a j k y k) volume := fun k => by
    have h := ((hwS j k) k).2.1
    rwa [locallyIntegrableOn_univ] at h
  set h : Vec d → ℝ := fun y =>
    representativeFlux φ a y j - c j - ∑ k, S.grad a j k y k with hh_def
  have hh : LocallyIntegrable h volume :=
    (hloc_g.sub (locallyIntegrable_const _)).sub
      (locallyIntegrable_finsetSum _ fun k _ => hloc_G k)
  have hint : ∀ (f : Vec d → ℝ), LocallyIntegrable f volume → ∀ ψ : Vec d → ℝ,
      IsSpatialTest Set.univ ψ → Integrable fun y => f y * ψ y := fun f hf ψ hψ => by
    have h := integrableOn_mul_spatialTest (hf.locallyIntegrableOn Set.univ) hψ
    rwa [integrableOn_univ] at h
  have hsplit : ∀ ψ : Vec d → ℝ, IsSpatialTest Set.univ ψ →
      ∫ y, ψ y * h y = ((∫ y, representativeFlux φ a y j * ψ y) - c j * ∫ y, ψ y) -
        ∑ k, ∫ y, S.grad a j k y k * ψ y := by
    intro ψ hψ
    have hψint : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
    have e1 : (fun y => ψ y * h y) = fun y =>
        (representativeFlux φ a y j * ψ y - c j * ψ y) - ∑ k, S.grad a j k y k * ψ y := by
      funext y
      simp only [hh_def]
      rw [← Finset.sum_mul]
      ring
    have i1 : Integrable fun y => representativeFlux φ a y j * ψ y - c j * ψ y :=
      (hint _ hloc_g ψ hψ).sub (hψint.const_mul _)
    have i2 : Integrable fun y => ∑ k, S.grad a j k y k * ψ y :=
      integrable_finsetSum _ fun k _ => hint _ (hloc_G k) ψ hψ
    have i3 : Integrable fun y => c j * ψ y := hψint.const_mul _
    rw [e1, integral_sub i1 i2, integral_sub (hint _ hloc_g ψ hψ) i3, integral_const_mul,
      integral_finsetSum _ fun k _ => hint _ (hloc_G k) ψ hψ]
  have hzero : ∀ x ∈ D, ∀ n : ℕ, ∫ y, bumpTest d n x y * h y = 0 := fun x hx n => by
    rw [hsplit _ (isSpatialTest_bumpTest n x)]
    have := ha j ⟨x, hx⟩ n
    linarith
  have key : ∀ ψ : Vec d → ℝ, IsSpatialTest Set.univ ψ →
      ∑ k, ∫ x, S.grad a j k x k * ψ x =
        (∫ y, representativeFlux φ a y j * ψ y) - c j * ∫ x, ψ x := fun ψ hψ => by
    have h0 := integral_mul_eq_zero_of_integral_bumpTest_mul_eq_zero hh hD hzero ψ
    rw [hsplit ψ hψ] at h0
    linarith
  have hdivj := hasWeakDivergence_row_of_integral_eq hg (σ := S.potential a) hwS c j key
  refine hdivj.congr_ae (Eventually.of_forall fun x => rfl) ?_
  filter_upwards [coefficientRepresentative_ae_eq a] with x hx
  simp only [representativeFlux, hc, Pi.sub_apply, hx]
  ring

end QSH
