import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521HeatDuality
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestProfile
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Step3Mesh
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Mesh

/-!
# Proposition 5.21: the heat tests depend continuously on the time

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21, Steps 1 and 3: the time integrals
(5.52) and (5.56) are integrals of random variables, and their `O₂` bounds (Lemma A.4,
`osBound_integral`) need the integrand jointly measurable in `(t, ω)`. This file gives it:
* the tests `χ Φ(t, · - x)` depend continuously on `(t, x)`, `t > 0`, in `𝓓_{B̄₂}`
  (`continuous_cutoffHeatK_exp`, written with `t = e^s`); the derivatives of every order of a
  jointly smooth family with supports in a fixed compact are continuous into the bounded continuous
  functions (`continuous_testDerivBCF_of_contDiff`);
* hence, for a random continuous linear functional `L_ω` on the tests which is measurable for every
  fixed test, `(s, ω) ↦ L_ω(χ Φ(e^s, · - c(s)))` is jointly measurable for every continuous path
  `c` (`measurable_map_cutoffHeatTest_exp`), by Carathéodory's criterion
  (`measurable_uncurry_of_continuous_of_measurable`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Families of tests depending smoothly on a parameter -/

section Param

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The partial derivatives in the second variable of a jointly smooth function are jointly
continuous. -/
theorem continuous_iteratedFDeriv_param {H : P × E → ℝ} (hH : ContDiff ℝ ∞ H) (i : ℕ) :
    Continuous fun q : P × E => iteratedFDeriv ℝ i (fun z => H (q.1, z)) q.2 := by
  have e : ∀ q : P × E, iteratedFDeriv ℝ i (fun z => H (q.1, z)) q.2 =
      (iteratedFDeriv ℝ i H q).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ P E := by
    intro q
    have h1 : (fun z => H (q.1, z)) =
        (fun w => H ((q.1, 0) + w)) ∘ ContinuousLinearMap.inr ℝ P E := by
      funext z
      simp
    have hc : ContDiff ℝ ∞ fun w : P × E => H ((q.1, 0) + w) :=
      hH.comp (contDiff_const.add contDiff_id)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc _ (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp
  simp_rw [e]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ : Fin i => ContinuousLinearMap.inr ℝ P E).continuous.comp
      (hH.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- **A jointly smooth family of tests in a fixed `𝓓_K` is continuous**: every derivative is
continuous into the bounded continuous functions (uniform continuity on the compact `K`, by the
tube lemma). -/
theorem continuous_testDerivBCF_of_contDiff {K : TopologicalSpace.Compacts E}
    {F : P → 𝓓_{K}(E, ℝ)} (hF : ContDiff ℝ ∞ fun q : P × E => F q.1 q.2) (i : ℕ) :
    Continuous fun p => testDerivBCF i (F p) := by
  have hg := continuous_iteratedFDeriv_param hF i
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ (K : Set E),
      dist (iteratedFDeriv ℝ i (F p) z) (iteratedFDeriv ℝ i (F p₀) z) < ε / 2 := by
    refine K.isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
    have h1 := (hg.tendsto (p₀, y)).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
    have h2 := ((hg.comp (continuous_const.prodMk continuous_snd :
      Continuous fun q : P × E => (p₀, q.2))).tendsto (p₀, y)).eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
    filter_upwards [h1, h2] with q hq1 hq2
    simp only [Function.comp_def] at hq1 hq2
    calc dist (iteratedFDeriv ℝ i (F q.1) q.2) (iteratedFDeriv ℝ i (F p₀) q.2)
        ≤ dist (iteratedFDeriv ℝ i (F q.1) q.2) (iteratedFDeriv ℝ i (F p₀) y) +
          dist (iteratedFDeriv ℝ i (F p₀) y) (iteratedFDeriv ℝ i (F p₀) q.2) :=
          dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hq1 (by rw [dist_comm]; exact hq2)
      _ = ε / 2 := by ring
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun p hp => lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
    (by positivity)).2 fun z => ?_) (half_lt_self hε)⟩
  rw [testDerivBCF_apply, testDerivBCF_apply]
  by_cases hz : z ∈ (K : Set E)
  · exact (hδ' hp z hz).le
  · rw [(F p).iteratedFDeriv_zero_on_compl hz, (F p₀).iteratedFDeriv_zero_on_compl hz]
    simp only [Pi.zero_apply, dist_self]
    positivity

/-- A jointly smooth family of tests in a fixed `𝓓_K` is continuous in `𝓓_K`. -/
theorem continuous_of_contDiff_uncurry {K : TopologicalSpace.Compacts E}
    {F : P → 𝓓_{K}(E, ℝ)} (hF : ContDiff ℝ ∞ fun q : P × E => F q.1 q.2) : Continuous F :=
  (ContDiffMapSupportedIn.continuous_iff_comp F).2 fun i =>
    continuous_testDerivBCF_of_contDiff hF i

end Param

/-! ## The heat tests `χ Φ(t, · - x)` -/

/-- `(s, v) ↦ Φ(e^s, v)` is smooth. -/
theorem contDiff_euclideanHeatKernel_exp :
    ContDiff ℝ ∞ fun q : ℝ × Vec d => euclideanHeatKernel (Real.exp q.1) q.2 := by
  unfold euclideanHeatKernel
  have he : ContDiff ℝ ∞ fun q : ℝ × Vec d => 4 * Real.pi * Real.exp q.1 :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)
  refine (he.rpow_const_of_ne fun q => by positivity).mul (Real.contDiff_exp.comp ?_)
  exact ((contDiff_euclideanSq.comp contDiff_snd).neg).div
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)) fun q => by positivity

/-- **The heat tests are continuous in `(s, x)`**: `(s, x) ↦ χ Φ(e^s, · - x)` is continuous into
`𝓓_{B̄₂}`. -/
theorem continuous_cutoffHeatK_exp :
    Continuous fun p : ℝ × Vec d => cutoffHeatK (Real.exp p.1) p.2 := by
  refine continuous_of_contDiff_uncurry ?_
  change ContDiff ℝ ∞ fun q : (ℝ × Vec d) × Vec d =>
    euclideanCutoff 1 q.2 * euclideanHeatKernel (Real.exp q.1.1) (q.2 - q.1.2)
  exact ((contDiff_euclideanCutoff 1).comp contDiff_snd).mul
    (contDiff_euclideanHeatKernel_exp.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))))

/-- For a continuous linear functional `L` and a continuous path `c`,
`s ↦ L(χ Φ(e^s, · - c(s)))` is continuous. -/
theorem continuous_map_cutoffHeatTest_exp (L : NoiseTest d →L[ℝ] ℝ) {c : ℝ → Vec d}
    (hc : Continuous c) : Continuous fun s => L (cutoffHeatTest (Real.exp s) (c s)) := by
  simp_rw [← restrictTwo_cutoffHeatK]
  exact (restrictTwo L).continuous.comp
    (continuous_cutoffHeatK_exp.comp (continuous_id.prodMk hc))

/-- **Joint measurability in `(s, ω)`** of `L_ω(χ Φ(e^s, · - c(s)))`, for a random continuous linear
functional measurable at every fixed test and a continuous path `c` (Carathéodory). -/
theorem measurable_map_cutoffHeatTest_exp {Ω : Type*} [MeasurableSpace Ω]
    (L : Ω → NoiseTest d →L[ℝ] ℝ) (hL : ∀ φ, Measurable fun o => L o φ) {c : ℝ → Vec d}
    (hc : Continuous c) :
    Measurable fun p : ℝ × Ω => L p.2 (cutoffHeatTest (Real.exp p.1) (c p.1)) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun s o => L o (cutoffHeatTest (Real.exp s) (c s)))
    (fun o => continuous_map_cutoffHeatTest_exp (L o) hc) fun _ => hL _

/-! ## The fields `∇_r(· e_j)` as continuous linear functionals -/

section Field

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

/-- The field `φ ↦ ∇_r(φ e_j) = W(χ_r P_ā (φ e_j))` as a continuous linear functional on scalar
tests. -/
def cutoffGradientFieldCLM {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (j : Fin d) :
    NoiseTest d →L[ℝ] ℝ :=
  ((∑ i, (w i).comp (ContinuousLinearMap.proj i)).comp (cutoffProjection hd hsym ha hr)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin d => NoiseTest d) j)

theorem cutoffGradientFieldCLM_apply {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (j : Fin d)
    (φ : NoiseTest d) :
    cutoffGradientFieldCLM hd hsym ha hr w j φ =
      cutoffGradientField hd hsym ha hr w (Pi.single j φ) := by
  simp only [cutoffGradientFieldCLM, cutoffGradientField, vecPairing,
    ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem measurable_cutoffGradientFieldCLM {r : ℝ} (hr : 0 < r) (j : Fin d) (φ : NoiseTest d) :
    Measurable fun w : VecNoiseSample d => cutoffGradientFieldCLM hd hsym ha hr w j φ := by
  simp_rw [cutoffGradientFieldCLM_apply]
  exact measurable_vecPairing _

/-- The annulus field `φ ↦ ∇_{2r}(φ e_j) − ∇_r(φ e_j)` as a continuous linear functional. -/
def annulusGradientFieldCLM {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (j : Fin d) :
    NoiseTest d →L[ℝ] ℝ :=
  cutoffGradientFieldCLM hd hsym ha (mul_pos two_pos hr) w j -
    cutoffGradientFieldCLM hd hsym ha hr w j

theorem annulusGradientFieldCLM_apply {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (j : Fin d)
    (φ : NoiseTest d) :
    annulusGradientFieldCLM hd hsym ha hr w j φ =
      annulusGradientField hd hsym ha hr w (Pi.single j φ) := by
  simp [annulusGradientFieldCLM, annulusGradientField, cutoffGradientFieldCLM_apply]

theorem measurable_annulusGradientFieldCLM {r : ℝ} (hr : 0 < r) (j : Fin d) (φ : NoiseTest d) :
    Measurable fun w : VecNoiseSample d => annulusGradientFieldCLM hd hsym ha hr w j φ := by
  simp_rw [annulusGradientFieldCLM_apply, annulusGradientField]
  exact (measurable_vecPairing _).sub (measurable_vecPairing _)

end Field

end QSH.WhiteNoise
