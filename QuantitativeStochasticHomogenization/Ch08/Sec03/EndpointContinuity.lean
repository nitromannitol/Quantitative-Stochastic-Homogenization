import QuantitativeStochasticHomogenization.Ch08.Sec01.FluxEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Weak continuity up to the top time

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3. The proof of Theorem 8.7 applies Lemma 8.9 to the solution `w` of Theorem 8.3,
which lives on an open time interval `(t₀, t₁)`, while Lemma 8.9 asks for an energy function on
`(t₀, t₁]`, weakly continuous up to the top time. The book uses without comment the inclusion
`H¹_par ⊆ C(Ī; L²)` for solutions of `∂ₜw = ∇·G` with `G ∈ L²`.

**Filled gap.** `QSH.exists_parH1Function_Ioc`: a weak solution `w ∈ H¹_par(U × (t₀, t₁))` of
`∂ₜw = ∇·G` with `G ∈ L²(U × (t₀, t₁))` extends to an energy function on `U × (t₀, t₁]`, equal to
`w` off the top time and with the same gradient. The proof:

1. `exists_sliceBound`: the energy identity (`fluxEnergyIdentity`) with a cutoff `η(x)θ(t)`, `θ = 1`
   on `[s₀, t]`, bounds `∫_U η² w(t)²` uniformly for `t ∈ (s₀, t₁)`;
2. `tendsto_integral_slice_mul_of_contDiff`: for `ζ ∈ C¹_c(U)` the weak slice identity
   (`fluxWeakSlice`) writes `∫_U w(t) ζ` as `∫_U w(s₀) ζ - ∫_{s₀}^t ∫_U G · ∇ζ`, which has a limit
   as `t → t₁⁻`;
3. `tendsto_integral_slice_mul_of_isL2c`: by step 1 and the density of smooth functions in `L²`,
   the limit exists for every `ψ ∈ L²_c(U)`;
4. `exists_terminalSlice_on`: on a compact `K ⊆ U` the limit is a bounded linear functional on
   `L²(K)`, represented by the Riesz theorem;
5. `exists_terminalSlice`: the representatives on a compact exhaustion of `U` agree almost
   everywhere and glue to the terminal slice `v ∈ L²_loc(U)`;
6. `exists_parH1Function_Ioc`: `w` with the slice at `t₁` replaced by `v`.
-/

open MeasureTheory Set Filter Topology Metric
open PDE.Parabolic.WeakSlice PDE.Parabolic.Energy
open scoped InnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)} {t₀ t₁ : ℝ}

/-! ### Step 1: a uniform local `L²` bound up to the top time -/

/-- A smooth time cutoff, equal to one near `[a, b]` and compactly supported in `(t₀, t₁)`. -/
theorem exists_timeCutoff {a b : ℝ} (h0 : t₀ < a) (h1 : b < t₁) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 1 θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo t₀ t₁ ∧
      ∀ τ ∈ Icc a b, θ =ᶠ[𝓝 τ] fun _ => 1 := by
  set c := (t₀ + a) / 2
  set e := (b + t₁) / 2
  obtain ⟨θ, hθ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_Ioo (a := c) (b := e)) (isClosed_Icc (a := (c + a) / 2) (b := (b + e) / 2))
    (Icc_subset_Ioo (by simp only [c]; linarith) (by simp only [e]; linarith))
  have hts : tsupport θ ⊆ Icc c e := by
    rw [tsupport, hsupp]; exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  refine ⟨θ, hθ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hts,
    hts.trans (Icc_subset_Ioo (by simp only [c]; linarith) (by simp only [e]; linarith)),
    fun τ hτ => ?_⟩
  filter_upwards [Ioo_mem_nhds (show (c + a) / 2 < τ by simp only [c]; linarith [hτ.1])
    (show τ < (b + e) / 2 by simp only [e]; linarith [hτ.2])] with σ hσ
  exact (hone σ).1 (Ioo_subset_Icc_self hσ)

/-- Where the time factor is locally one, the product cutoff `η(x)θ(t)` has no time derivative
and spatial gradient `∇η`. -/
theorem prodCutoff_deriv {η : Vec d → ℝ} {θ : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {z : Vec d × ℝ}
    (hθ : θ =ᶠ[𝓝 z.2] fun _ => 1) :
    PDE.parTimeDeriv (fun z : Vec d × ℝ => η z.1 * θ z.2) z = 0 ∧
      ∀ i, PDE.parSpaceGrad (fun z : Vec d × ℝ => η z.1 * θ z.2) z i = PDE.spaceGradC1 η z.1 i := by
  have heq : (fun z : Vec d × ℝ => η z.1 * θ z.2) =ᶠ[𝓝 z] fun z => η z.1 := by
    filter_upwards [(continuous_snd.tendsto z).eventually hθ] with y hy
    simp [hy]
  have hd : HasFDerivAt (fun z : Vec d × ℝ => η z.1)
      ((fderiv ℝ η z.1).comp (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) z :=
    ((hη.differentiable one_ne_zero) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  refine ⟨?_, fun i => ?_⟩
  · simp only [PDE.parTimeDeriv, heq.fderiv_eq, hd.fderiv]; simp
  · simp only [PDE.parSpaceGrad, PDE.spaceGradC1, heq.fderiv_eq, hd.fderiv]; simp

/-- The product cutoff `η(x)θ(t)` as a cutoff of `U × (t₀, t₁)`. -/
def prodCutoff {η : Vec d → ℝ} {θ : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθI : tsupport θ ⊆ Ioo t₀ t₁) : PDE.ParCutoff U (Ioo t₀ t₁) where
  toFun z := η z.1 * θ z.2
  contDiff := (hη.comp contDiff_fst).mul (hθ.comp contDiff_snd)
  compact_support := by
    refine ⟨tsupport η ×ˢ tsupport θ, hηc.prod hθc, prod_mono hηU hθI, fun z _ hz => ?_⟩
    by_cases h : z.1 ∈ tsupport η
    · have h2 : z.2 ∉ tsupport θ := fun h2 => hz ⟨h, h2⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h]

/-- The flux term of the energy identity for the cutoff `η`. -/
def cutoffFluxTerm (w : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d)
    (η : Vec d → ℝ) (z : Vec d × ℝ) : ℝ :=
  ∑ i, G z i * (η z.1 ^ 2 * w.grad z i + 2 * η z.1 * w.toFun z * PDE.spaceGradC1 η z.1 i)

theorem integrableOn_cutoffFluxTerm (w : PDE.ParH1Function U (Ioo t₀ t₁))
    {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    IntegrableOn (cutoffFluxTerm w G η) (U ×ˢ Ioo t₀ t₁) := by
  obtain ⟨A, hA⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨B, -, hB⟩ := spaceGradC1_bound hη hηc
  have hηm : AEStronglyMeasurable (fun z : Vec d × ℝ => η z.1)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    (hη.continuous.comp continuous_fst).aestronglyMeasurable
  have hgm : ∀ i, AEStronglyMeasurable (fun z : Vec d × ℝ => PDE.spaceGradC1 η z.1 i)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun i =>
    ((spaceGradC1_continuous hη i).comp continuous_fst).aestronglyMeasurable
  refine integrable_finsetSum _ fun i _ => integrable_mul_of_memLp_two (hG i) ?_
  refine MemLp.add ?_ ?_
  · refine (w.gradMemL2 i).of_le_mul ((hηm.pow 2).mul (w.gradMemL2 i).aestronglyMeasurable) ?_ (c := A ^ 2)
    refine ae_of_all _ fun z => ?_
    have h1 : |η z.1| ≤ A := by simpa using hA z.1
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    gcongr
  · refine w.memL2.of_le_mul (((hηm.const_mul 2).mul w.memL2.aestronglyMeasurable).mul (hgm i)) ?_
      (c := 2 * A * B)
    refine ae_of_all _ fun z => ?_
    have h1 : |η z.1| ≤ A := by simpa using hA z.1
    have h2 := hB i z.1
    simp only [norm_mul, Real.norm_eq_abs, abs_two]
    have hA0 : 0 ≤ A := (abs_nonneg _).trans h1
    calc 2 * |η z.1| * |w.toFun z| * |PDE.spaceGradC1 η z.1 i|
        = 2 * |η z.1| * |PDE.spaceGradC1 η z.1 i| * |w.toFun z| := by ring
      _ ≤ 2 * A * B * |w.toFun z| := by gcongr

/-- **Step 1.** For `η ∈ C¹_c(U)`, the energy identity with the cutoff `η(x)θ(t)`, `θ = 1` near
`[s₀, t]`, bounds `∫_U η² w(t)²` uniformly for `t ∈ (s₀, t₁)`: the time derivative of the cutoff
vanishes on `(s₀, t]`, and the flux term is bounded by its integral over `U × (t₀, t₁)`. -/
theorem exists_sliceBound (hU : IsOpen U) (h01 : t₀ < t₁) (w : PDE.ParH1Function U (Ioo t₀ t₁))
    {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ∃ s₀ ∈ Ioo t₀ t₁, ∃ M : ℝ, ∀ t ∈ Ioo s₀ t₁,
      ∫ x in U, η x ^ 2 * w.toFun (x, t) ^ 2 ≤ M := by
  set s₀ := (t₀ + t₁) / 2
  have hs₀ : s₀ ∈ Ioo t₀ t₁ := ⟨by simp only [s₀]; linarith, by simp only [s₀]; linarith⟩
  have hF := integrableOn_cutoffFluxTerm w hG hη hηc
  refine ⟨s₀, hs₀, (∫ x in U, η x ^ 2 * w.toFun (x, s₀) ^ 2) +
    2 * ∫ z in U ×ˢ Ioo t₀ t₁, |cutoffFluxTerm w G η z|, fun t ht => ?_⟩
  have htI : t ∈ Ioo t₀ t₁ := ⟨hs₀.1.trans ht.1, ht.2⟩
  obtain ⟨θ, hθ, hθc, hθI, hone⟩ := exists_timeCutoff hs₀.1 ht.2
  set φ := prodCutoff hη hηc hηU hθ hθc hθI
  obtain ⟨-, -, heq⟩ := fluxEnergyIdentity hU ordConnected_Ioo w hG hw φ hs₀ htI ht.1
  have hθs : θ s₀ = 1 := (hone s₀ ⟨le_rfl, ht.1.le⟩).self_of_nhds
  have hθt : θ t = 1 := (hone t ⟨ht.1.le, le_rfl⟩).self_of_nhds
  have hφ : ∀ x τ, φ.toFun (x, τ) = η x * θ τ := fun _ _ => rfl
  have hmeas : MeasurableSet (U ×ˢ Ioc s₀ t) := hU.measurableSet.prod measurableSet_Ioc
  have hwin : ∀ z ∈ U ×ˢ Ioc s₀ t, θ =ᶠ[𝓝 z.2] fun _ => 1 := fun z hz =>
    hone z.2 ⟨hz.2.1.le, hz.2.2⟩
  have h0 : ∫ z in U ×ˢ Ioc s₀ t, w.toFun z ^ 2 * φ.toFun z * PDE.parTimeDeriv φ.toFun z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      rw [show PDE.parTimeDeriv φ.toFun z = 0 from (prodCutoff_deriv hη (hwin z hz)).1, mul_zero]
  have h1 : ∫ z in U ×ˢ Ioc s₀ t, ∑ i, G z i * (φ.toFun z ^ 2 * w.grad z i +
      2 * φ.toFun z * w.toFun z * PDE.parSpaceGrad φ.toFun z i) =
      ∫ z in U ×ˢ Ioc s₀ t, cutoffFluxTerm w G η z := by
    refine setIntegral_congr_fun hmeas fun z hz => ?_
    have hθz : θ z.2 = 1 := (hwin z hz).self_of_nhds
    have hgr := (prodCutoff_deriv hη (hwin z hz)).2
    simp only [cutoffFluxTerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show φ.toFun z = η z.1 * θ z.2 from rfl, hθz, mul_one]
    rw [show PDE.parSpaceGrad φ.toFun z i = PDE.spaceGradC1 η z.1 i from hgr i]
  rw [h0, h1, zero_sub] at heq
  simp only [hφ, hθs, hθt, mul_one] at heq
  have hsub : U ×ˢ Ioc s₀ t ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono subset_rfl fun τ hτ => ⟨hs₀.1.trans hτ.1, hτ.2.trans_lt ht.2⟩
  have hle : |∫ z in U ×ˢ Ioc s₀ t, cutoffFluxTerm w G η z| ≤
      ∫ z in U ×ˢ Ioo t₀ t₁, |cutoffFluxTerm w G η z| :=
    (abs_integral_le_integral_abs).trans
      (setIntegral_mono_set hF.abs (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallyLE)
  linarith [neg_abs_le (∫ z in U ×ˢ Ioc s₀ t, cutoffFluxTerm w G η z)]

/-! ### Step 2: limits of smooth pairings at the top time -/

/-- **Step 2.** For `ζ ∈ C¹_c(U)`, the weak slice identity `fluxWeakSlice` gives
`∫_U w(t) ζ = ∫_U w(s₀) ζ - ∫_{s₀}^t ∫_U G · ∇ζ`; the right side has a limit as `t → t₁⁻` since
`G · ∇ζ` is integrable on `U × (s₀, t₁)`. -/
theorem tendsto_integral_slice_mul_of_contDiff (hU : IsOpen U) (h01 : t₀ < t₁)
    (w : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) :
    ∃ L : ℝ, Tendsto (fun t => ∫ x in U, w.toFun (x, t) * ζ x) (𝓝[<] t₁) (𝓝 L) := by
  set s₀ := (t₀ + t₁) / 2
  have hs₀ : s₀ ∈ Ioo t₀ t₁ := ⟨by simp only [s₀]; linarith, by simp only [s₀]; linarith⟩
  set Φ : Vec d × ℝ → ℝ := fun z => dot (G z) (PDE.spaceGradC1 ζ z.1)
  have hΦ : IntegrableOn Φ (U ×ˢ Ioo s₀ t₁) :=
    integrableOn_dot_spaceGradC1 hG hU.measurableSet hζ hζc hζU
      (fun τ hτ => ⟨hs₀.1.trans hτ.1, hτ.2⟩) measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  set h : ℝ → ℝ := fun τ => ∫ x in U, Φ (x, τ)
  have hh : IntervalIntegrable h volume s₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀.2.le]
    exact (integral_prod_slices hΦ).1
  have hcont := intervalIntegral.continuousOn_primitive_interval' hh left_mem_uIcc
  have hlim : Tendsto (fun t => ∫ τ in s₀..t, h τ) (𝓝[<] t₁) (𝓝 (∫ τ in s₀..t₁, h τ)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hs₀.2]
    refine (hcont t₁ right_mem_uIcc).tendsto.mono_left (nhdsWithin_mono _ ?_)
    rw [uIcc_of_le hs₀.2.le]; exact Ioo_subset_Icc_self
  refine ⟨(∫ x in U, w.toFun (x, s₀) * ζ x) - ∫ τ in s₀..t₁, h τ,
    (tendsto_const_nhds.sub hlim).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with t ht
  obtain ⟨hint, heq⟩ := fluxWeakSlice hU ordConnected_Ioo w hG hw hζ hζc hζU hs₀
    ⟨hs₀.1.trans ht.1, ht.2⟩ ht.1
  have hprim : ∫ z in U ×ˢ Ioc s₀ t, dot (G z) (PDE.spaceGradC1 ζ z.1) =
      ∫ τ in s₀..t, h τ := by
    rw [intervalIntegral.integral_of_le ht.1.le]; exact (integral_prod_slices hint).2
  rw [hprim] at heq
  linarith

/-! ### Step 3: limits of `L²_c` pairings at the top time -/

/-- A cutoff times a function in `L²` of the cutoff's support is in `L²`. -/
theorem memLp_cutoff_mul {η f : Vec d → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hf : MemLp f 2 (volume.restrict (tsupport η))) :
    MemLp (fun x => η x * f x) 2 volume := by
  obtain ⟨A, hA⟩ := hη.bounded_above_of_compact_support hηc
  have hm : MeasurableSet (tsupport η) := (isClosed_tsupport η).measurableSet
  have hind : (fun x => η x * f x) = (tsupport η).indicator (fun x => η x * f x) := by
    funext x
    by_cases hx : x ∈ tsupport η
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [hind, memLp_indicator_iff_restrict hm]
  refine hf.of_le_mul (hη.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_) (c := A)
  rw [norm_mul]; gcongr; exact hA x

/-- The pairing of the slices with `ψ` at the top time, as a limit from below. -/
def terminalPairing (w : PDE.ParH1Function U (Ioo t₀ t₁)) (ψ : Vec d → ℝ) : ℝ :=
  limUnder (𝓝[<] t₁) fun t => ∫ x in U, w.toFun (x, t) * ψ x

theorem terminalPairing_congr (w : PDE.ParH1Function U (Ioo t₀ t₁)) {ψ φ : Vec d → ℝ}
    (h : ψ =ᵐ[volume.restrict U] φ) : terminalPairing w ψ = terminalPairing w φ := by
  unfold terminalPairing
  congr 1; funext t
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- **Step 3.** For `ψ ∈ L²_c(U)`, `∫_U w(t) ψ` has a limit as `t → t₁⁻`: with `η = 1` on the
support of `ψ` and `ζ` smooth, `|∫_U w(t) ψ - ∫_U w(t) η ζ| ≤ ‖η w(t)‖_{L²} ‖ψ - ζ‖_{L²}`, which is
small uniformly in `t` by Step 1, and `∫_U w(t) η ζ` converges by Step 2. -/
theorem tendsto_integral_slice_mul_of_isL2c (hU : IsOpen U) (h01 : t₀ < t₁)
    (w : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) {ψ : Vec d → ℝ} (hψ : PDE.IsL2c U ψ) :
    Tendsto (fun t => ∫ x in U, w.toFun (x, t) * ψ x) (𝓝[<] t₁)
      (𝓝 (terminalPairing w ψ)) := by
  obtain ⟨hψ2, K, hK, hKU, hψK⟩ := hψ
  obtain ⟨η, hη, hηc, hηU, -, hη1⟩ := exists_cutoff_of_isCompact hU hK hKU
  have hη' : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  obtain ⟨s₀, hs₀, M, hM⟩ := exists_sliceBound hU h01 w hG hw hη' hηc hηU
  have hψη : ∀ x, ψ x = η x * ψ x := fun x => by
    by_cases hx : x ∈ K
    · simp [(hη1 x hx).self_of_nhds]
    · simp [hψK x hx]
  have hηw : ∀ t ∈ Ioo t₀ t₁, MemLp (fun x => η x * w.toFun (x, t)) 2 (volume.restrict U) :=
    fun t ht => (memLp_cutoff_mul hη.continuous hηc
      (w.sliceL2loc t ht _ hηc hηU)).restrict U
  have hnorm : ∀ t ∈ Ioo s₀ t₁,
      (eLpNorm (fun x => η x * w.toFun (x, t)) 2 (volume.restrict U)).toReal ≤ Real.sqrt M := by
    intro t ht
    have htI : t ∈ Ioo t₀ t₁ := ⟨hs₀.1.trans ht.1, ht.2⟩
    rw [← Lp.norm_toLp _ (hηw t htI), norm_toLp_eq_sqrt]
    refine Real.sqrt_le_sqrt ((le_of_eq ?_).trans (hM t ht))
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  have happrox : ∀ t ∈ Ioo s₀ t₁, ∀ ζ : Vec d → ℝ, MemLp ζ 2 (volume.restrict U) →
      |(∫ x in U, w.toFun (x, t) * ψ x) - ∫ x in U, w.toFun (x, t) * (η x * ζ x)| ≤
        Real.sqrt M * (eLpNorm (ψ - ζ) 2 (volume.restrict U)).toReal := by
    intro t ht ζ hζ
    have htI : t ∈ Ioo t₀ t₁ := ⟨hs₀.1.trans ht.1, ht.2⟩
    have h1 : (fun x => w.toFun (x, t) * ψ x) = fun x => (η x * w.toFun (x, t)) * ψ x := by
      funext x; conv_lhs => rw [hψη x]
      ring
    have h2 : (fun x => w.toFun (x, t) * (η x * ζ x)) =
        fun x => (η x * w.toFun (x, t)) * ζ x := by funext x; ring
    rw [h1, h2, ← integral_sub (integrable_mul_of_memLp_two (hηw t htI) hψ2)
      (integrable_mul_of_memLp_two (hηw t htI) hζ)]
    have h3 : (fun x => η x * w.toFun (x, t) * ψ x - η x * w.toFun (x, t) * ζ x) =
        fun x => (η x * w.toFun (x, t)) * (ψ - ζ) x := by funext x; simp only [Pi.sub_apply]; ring
    rw [h3]
    refine (abs_integral_mul_le_sqrt_mul_sqrt (hηw t htI) (hψ2.sub hζ)).trans ?_
    rw [← norm_toLp_eq_sqrt (hηw t htI), ← norm_toLp_eq_sqrt (hψ2.sub hζ), Lp.norm_toLp,
      Lp.norm_toLp]
    gcongr
    exact hnorm t ht
  set F := fun t => ∫ x in U, w.toFun (x, t) * ψ x
  have hC : Cauchy (map F (𝓝[<] t₁)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := ε / (4 * (Real.sqrt M + 1))
    have hδ : 0 < δ := by positivity
    have hMδ : Real.sqrt M * δ ≤ ε / 4 := by
      simp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg M]
    obtain ⟨ζ, hζc, hζ, hζε⟩ := hψ2.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
    have hζ2 : MemLp ζ 2 (volume.restrict U) :=
      (hζ.continuous.memLp_of_hasCompactSupport hζc).restrict U
    have hζδ : (eLpNorm (ψ - ζ) 2 (volume.restrict U)).toReal ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ.le hζε
    obtain ⟨L, hL⟩ := tendsto_integral_slice_mul_of_contDiff hU h01 w hG hw (ζ := fun x => η x * ζ x)
      (hη'.mul (hζ.of_le (by exact_mod_cast le_top))) hηc.mul_right
      ((tsupport_mul_subset_left).trans hηU)
    obtain ⟨S, hS, hSP⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT hs₀.2)).and
      (Metric.tendsto_nhds.1 hL (ε / 4) (by positivity))).exists_mem
    refine ⟨F '' S, image_mem_map hS, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨ha1, ha2⟩ := hSP a ha
    obtain ⟨hb1, hb2⟩ := hSP b hb
    have hpa := (happrox a ha1 ζ hζ2).trans (mul_le_mul_of_nonneg_left hζδ (Real.sqrt_nonneg M))
    have hpb := (happrox b hb1 ζ hζ2).trans (mul_le_mul_of_nonneg_left hζδ (Real.sqrt_nonneg M))
    rw [Real.dist_eq] at ha2 hb2 ⊢
    simp only [F]
    obtain ⟨hpa1, hpa2⟩ := abs_le.1 hpa
    obtain ⟨hpb1, hpb2⟩ := abs_le.1 hpb
    obtain ⟨ha3, ha4⟩ := abs_lt.1 ha2
    obtain ⟨hb3, hb4⟩ := abs_lt.1 hb2
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨L, hL⟩ := CompleteSpace.complete hC
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-! ### Step 4: the terminal slice on a compact set -/

/-- **Step 4.** On a compact `K ⊆ U`, `f ↦ lim_{t → t₁⁻} ∫_K w(t) f` is the pointwise limit of
the continuous linear functionals `f ↦ ⟨w(t), f⟩_{L²(K)}`, hence (Banach–Steinhaus) a continuous
linear functional on `L²(K)`; its Riesz representative `g` satisfies `∫_K g ψ = lim ∫_U w(t) ψ`
for every `ψ ∈ L²_c(U)` vanishing off `K`. -/
theorem exists_terminalSlice_on (hU : IsOpen U) (h01 : t₀ < t₁)
    (w : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ g : Vec d → ℝ, MemLp g 2 (volume.restrict K) ∧ ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ →
      (∀ x, x ∉ K → ψ x = 0) → ∫ x in K, g x * ψ x = terminalPairing w ψ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hext : ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict K) → PDE.IsL2c U (K.indicator f) :=
    fun f hf => ⟨((memLp_indicator_iff_restrict hKm).2 hf).restrict U, K, hK, hKU,
      fun x hx => indicator_of_notMem hx f⟩
  let W : ℝ → Lp ℝ 2 (volume.restrict K) := fun t =>
    if ht : t ∈ Ioo t₀ t₁ then (w.sliceL2loc t ht K hK hKU).toLp _ else 0
  have hpair : ∀ t ∈ Ioo t₀ t₁, ∀ f : Lp ℝ 2 (volume.restrict K),
      ⟪W t, f⟫_ℝ = ∫ x in U, w.toFun (x, t) * K.indicator f x := by
    intro t ht f
    simp only [W, dite_eq_left ht]
    have hind : (fun x => w.toFun (x, t) * K.indicator f x) =
        K.indicator (fun x => w.toFun (x, t) * f x) := by
      funext x; by_cases hx : x ∈ K <;> simp [hx]
    rw [hind, setIntegral_indicator hKm, inter_eq_right.2 hKU, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(w.sliceL2loc t ht K hK hKU).coeFn_toLp] with x hx
    rw [hx]
    simp [PDE.parSlice, mul_comm]
  have hlim : ∀ f : Lp ℝ 2 (volume.restrict K), Tendsto (fun t => innerSL ℝ (W t) f)
      (𝓝[<] t₁) (𝓝 (terminalPairing w (K.indicator f))) := by
    intro f
    refine (tendsto_integral_slice_mul_of_isL2c hU h01 w hG hw (hext f (Lp.memLp f))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h01] with t ht
    rw [innerSL_apply_apply, hpair t ht f]
  let ℓ : StrongDual ℝ (Lp ℝ 2 (volume.restrict K)) :=
    continuousLinearMapOfTendsto (fun t => innerSL ℝ (W t))
      (tendsto_pi_nhds.2 hlim)
  have hℓ : ∀ f, ℓ f = terminalPairing w (K.indicator f) := fun _ => rfl
  let g₀ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict K))).symm ℓ
  refine ⟨g₀, Lp.memLp g₀, fun ψ hψ hψK => ?_⟩
  have hψ2 : MemLp ψ 2 (volume.restrict K) :=
    hψ.1.mono_measure (Measure.restrict_mono hKU le_rfl)
  have h1 : ∫ x in K, g₀ x * ψ x = ⟪g₀, hψ2.toLp ψ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ2.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  rw [h1, InnerProductSpace.toDual_symm_apply, hℓ]
  refine terminalPairing_congr w (ae_restrict_of_ae ?_)
  have h := hψ2.coeFn_toLp
  rw [EventuallyEq, ae_restrict_iff' hKm] at h
  filter_upwards [h] with x hx
  by_cases hxK : x ∈ K
  · simp [hxK, hx hxK]
  · simp [hxK, hψK x hxK]

/-! ### Step 5: gluing the terminal slice -/

/-- A compact exhaustion of `U`: points of the ball of radius `n` at distance at least
`1/(n+1)` from the complement. -/
def exhaustion (U : Set (Vec d)) (n : ℕ) : Set (Vec d) :=
  closedBall 0 n ∩ {x | ∀ y, y ∉ U → ((n : ℝ) + 1)⁻¹ ≤ dist x y}

theorem isCompact_exhaustion (U : Set (Vec d)) (n : ℕ) : IsCompact (exhaustion U n) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  have : {x : Vec d | ∀ y, y ∉ U → ((n : ℝ) + 1)⁻¹ ≤ dist x y} =
      ⋂ y ∈ Uᶜ, {x | ((n : ℝ) + 1)⁻¹ ≤ dist x y} := by
    ext x; simp
  rw [this]
  exact isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem exhaustion_subset (U : Set (Vec d)) (n : ℕ) : exhaustion U n ⊆ U := by
  intro x hx
  by_contra h
  have := hx.2 x h
  rw [dist_self] at this
  exact absurd this (not_le.2 (by positivity))

theorem exhaustion_mono (U : Set (Vec d)) {n m : ℕ} (h : n ≤ m) :
    exhaustion U n ⊆ exhaustion U m := by
  intro x hx
  refine ⟨closedBall_subset_closedBall (by exact_mod_cast h) hx.1, fun y hy => ?_⟩
  refine le_trans ?_ (hx.2 y hy)
  gcongr

theorem exists_subset_exhaustion (hU : IsOpen U) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ n, K ⊆ exhaustion U n := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge (max R δ⁻¹)
  refine ⟨n, fun x hx => ⟨closedBall_subset_closedBall ((le_max_left _ _).trans hn) (hR hx),
    fun y hy => ?_⟩⟩
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h1 : ((n : ℝ) + 1)⁻¹ ≤ δ := by
    rw [inv_le_comm₀ (by positivity) hδ]
    linarith [le_max_right R δ⁻¹]
  exact hy (hδU (mem_cthickening_of_dist_le y x δ K hx (by rw [dist_comm]; linarith)))

/-- **Step 5.** The Riesz representatives of Step 4 on the exhaustion agree almost everywhere on
the smaller set (both represent the same functional), and glue to `v ∈ L²_loc(U)` with
`∫_U v ψ = lim_{t → t₁⁻} ∫_U w(t) ψ` for every `ψ ∈ L²_c(U)`. -/
theorem exists_terminalSlice (hU : IsOpen U) (h01 : t₀ < t₁)
    (w : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) :
    ∃ v : Vec d → ℝ, (∀ K, IsCompact K → K ⊆ U → MemLp v 2 (volume.restrict K)) ∧
      ∀ ψ : Vec d → ℝ, PDE.IsL2c U ψ → ∫ x in U, v x * ψ x = terminalPairing w ψ := by
  set E := exhaustion U
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (isCompact_exhaustion U n).isClosed.measurableSet
  choose g hg2 hgψ using fun n =>
    exists_terminalSlice_on hU h01 w hG hw (isCompact_exhaustion U n) (exhaustion_subset U n)
  have hcons : ∀ j n, j ≤ n → g j =ᵐ[volume.restrict (E j)] g n := by
    intro j n hjn
    have hjn' := exhaustion_mono U hjn
    have hgn : MemLp (g n) 2 (volume.restrict (E j)) :=
      (hg2 n).mono_measure (Measure.restrict_mono hjn' le_rfl)
    set ψ := (E j).indicator (g j - g n)
    have hψ : PDE.IsL2c U ψ := ⟨(((memLp_indicator_iff_restrict (hEm j)).2
      ((hg2 j).sub hgn)).restrict U), E j, isCompact_exhaustion U j, exhaustion_subset U j,
      fun x hx => indicator_of_notMem hx _⟩
    have h1 := hgψ j ψ hψ fun x hx => indicator_of_notMem hx _
    have h2 := hgψ n ψ hψ fun x hx => indicator_of_notMem (fun h => hx (hjn' h)) _
    have hres : ∀ k, E j ⊆ E k →
        ∫ x in E k, g k x * ψ x = ∫ x in E j, g k x * (g j - g n) x := by
      intro k hk
      have hind : (fun x => g k x * ψ x) = (E j).indicator (fun x => g k x * (g j - g n) x) := by
        funext x; by_cases hx : x ∈ E j <;> simp [ψ, hx]
      rw [hind, setIntegral_indicator (hEm j), inter_eq_right.2 hk]
    rw [hres j subset_rfl] at h1
    rw [hres n hjn'] at h2
    have hsq : ∫ x in E j, (g j - g n) x ^ 2 = 0 := by
      have h3 : ∫ x in E j, (g j - g n) x ^ 2 = (∫ x in E j, g j x * (g j - g n) x) -
          ∫ x in E j, g n x * (g j - g n) x := by
        rw [← integral_sub (integrable_mul_of_memLp_two (hg2 j) ((hg2 j).sub hgn))
          (integrable_mul_of_memLp_two hgn ((hg2 j).sub hgn))]
        congr 1; funext x; simp only [Pi.sub_apply]; ring
      rw [h3, h1, h2, sub_self]
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ((g j - g n) x))
      ((hg2 j).sub hgn).integrable_sq).1 hsq
    filter_upwards [hz] with x hx
    simpa [sub_eq_zero] using hx
  classical
  let v : Vec d → ℝ := fun x => if h : ∃ n, x ∈ E n then g (Nat.find h) x else 0
  have hv : ∀ n, v =ᵐ[volume.restrict (E n)] g n := by
    intro n
    have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ j, j ≤ n → x ∈ E j → g j x = g n x := by
      rw [ae_all_iff]; intro j
      by_cases hjn : j ≤ n
      · have h := hcons j n hjn
        rw [EventuallyEq, ae_restrict_iff' (hEm j)] at h
        exact h.mono fun x hx _ hxj => hx hxj
      · exact ae_of_all _ fun x h => absurd h hjn
    rw [EventuallyEq, ae_restrict_iff' (hEm n)]
    filter_upwards [hall] with x hx hxn
    have hex : ∃ k, x ∈ E k := ⟨n, hxn⟩
    simp only [v, dite_eq_left hex]
    exact hx _ (Nat.find_min' hex hxn) (Nat.find_spec hex)
  refine ⟨v, fun K hK hKU => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨n, hn⟩ := exists_subset_exhaustion hU hK hKU
    exact ((memLp_congr_ae (hv n)).2 (hg2 n)).mono_measure (Measure.restrict_mono hn le_rfl)
  · obtain ⟨n, hn⟩ := exists_subset_exhaustion hU hψ.2.choose_spec.1 hψ.2.choose_spec.2.1
    have hψn : ∀ x, x ∉ E n → ψ x = 0 := fun x hx =>
      hψ.2.choose_spec.2.2 x fun h => hx (hn h)
    rw [← hgψ n ψ hψ hψn]
    have hf : (fun x => v x * ψ x) = (E n).indicator (fun x => v x * ψ x) := by
      funext x
      by_cases hx : x ∈ E n
      · simp [hx]
      · simp [hx, hψn x hx]
    rw [hf, setIntegral_indicator (hEm n), inter_eq_right.2 (exhaustion_subset U n)]
    have h := hv n
    rw [EventuallyEq, ae_restrict_iff' (hEm n)] at h
    refine setIntegral_congr_ae (hEm n) ?_
    filter_upwards [h] with x hx hxn
    rw [hx hxn]

/-! ### Step 6: the extension to the top time -/

/-- **Filled gap** (`H¹_par ⊆ C(Ī; L²)`, used without comment in the proof of Theorem 8.7, where
Lemma 8.9 is applied to the solution of Theorem 8.3 on `U × (t₀, t₁]`). A weak solution
`w ∈ H¹_par(U × (t₀, t₁))` of `∂ₜw = ∇·G` with `G ∈ L²(U × (t₀, t₁))` extends to an energy
function on `U × (t₀, t₁]`: the slice at `t₁` is the terminal slice of Step 5, the other slices
and the gradient are those of `w`, and the weak continuity at `t₁` is the limit of Step 3. -/
theorem exists_parH1Function_Ioc (hU : IsOpen U) (h01 : t₀ < t₁)
    (w : PDE.ParH1Function U (Ioo t₀ t₁)) {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)))
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) :
    ∃ w' : PDE.ParH1Function U (Ioc t₀ t₁),
      (∀ z : Vec d × ℝ, z.2 ≠ t₁ → w'.toFun z = w.toFun z) ∧ w'.grad = w.grad := by
  obtain ⟨v, hv2, hvψ⟩ := exists_terminalSlice hU h01 w hG hw
  classical
  let u : Vec d × ℝ → ℝ := fun z => if z.2 = t₁ then v z.1 else w.toFun z
  have hu : ∀ z : Vec d × ℝ, z.2 ≠ t₁ → u z = w.toFun z := fun z hz => ite_eq_right hz
  have hu₁ : ∀ x, u (x, t₁) = v x := fun x => ite_eq_left rfl
  have hμt : (volume : Measure ℝ).restrict (Ioc t₀ t₁) = volume.restrict (Ioo t₀ t₁) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have hμ : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc t₀ t₁) =
      volume.restrict (U ×ˢ Ioo t₀ t₁) := by
    rw [volume_restrict_prod, volume_restrict_prod, hμt]
  have huae : u =ᵐ[volume.restrict (U ×ˢ Ioo t₀ t₁)] w.toFun :=
    (ae_restrict_mem (hU.measurableSet.prod measurableSet_Ioo)).mono fun z hz =>
      hu z (ne_of_lt hz.2.2)
  have hslice : ∀ t, t ≠ t₁ → PDE.parSlice u t = PDE.parSlice w.toFun t := fun t ht =>
    funext fun x => hu (x, t) ht
  refine ⟨⟨u, w.grad, ?_, ?_, ?_, ?_, ?_⟩, hu, rfl⟩
  · rw [hμ]; exact (memLp_congr_ae huae).2 w.memL2
  · intro i; rw [hμ]; exact w.gradMemL2 i
  · rw [hμt]
    filter_upwards [w.sliceWeakGradient, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [hslice t (ne_of_lt htI.2)]; exact ht
  · intro t ht K hK hKU
    by_cases h : t = t₁
    · have : PDE.parSlice u t = v := funext fun x => by rw [h]; exact hu₁ x
      rw [this]; exact hv2 K hK hKU
    · rw [hslice t h]; exact w.sliceL2loc t ⟨ht.1, lt_of_le_of_ne ht.2 h⟩ K hK hKU
  · intro ψ hψ
    rw [← Ioo_insert_right h01]
    intro t ht
    rcases ht with rfl | htI
    · refine continuousWithinAt_insert_self.2 ?_
      have hval : (∫ x in U, u (x, t) * ψ x) = terminalPairing w ψ := by
        simp only [hu₁]; exact hvψ ψ hψ
      unfold ContinuousWithinAt
      beta_reduce
      rw [hval, nhdsWithin_Ioo_eq_nhdsLT h01]
      refine (tendsto_integral_slice_mul_of_isL2c hU h01 w hG hw hψ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : ∀ x, u (x, s) = w.toFun (x, s) := fun x => hu (x, s) (ne_of_lt hs)
      simp only [hs']
    · have hc := (w.weakCont ψ hψ).continuousAt (Ioo_mem_nhds htI.1 htI.2)
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
      have hs' : ∀ x, u (x, s) = w.toFun (x, s) := fun x => hu (x, s) (ne_of_lt hs.2)
      simp only [hs']

end QSH
