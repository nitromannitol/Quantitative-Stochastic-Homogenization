import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Sublevel sets of `C^{1,γ}` functions as one-sided charts (proof of Lemma 7.15)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15: the choice of the auxiliary set `Ũ` (AKM 18109-18113), which the
book asserts without proof. This module is step (v) of the construction of `Ũ` (plan
`plans/qsh-7-15-utilde.md`, §2.5 (v), row U7): near a point `x₀` with `H(x₀) = 0` and
`∇H(x₀) ≠ 0`, the sublevel set `{H < 0}` of a `C^{1,γ}` function is, after an orthogonal change of
variables, the region above the graph of a `C^{1,γ}` function, in the one-sided format of
Definition B.1 (`IsCkAlphaDomain`, `IsCkAlphaOpenSet`).

Filled gap (AKM 18109-18113; plan qsh-7-15-utilde §2.5 (v), ruling lc-coord 8 Dec): the print
selects `Ũ` without construction.

* `exists_levelSet_chart_of_partial_neg`: if `∂_i F(z₀) < 0`, the implicit function theorem
  (Mathlib's `implicitFunctionOfBivariate`, applied at every point of the chart) gives `h` with
  `{F < 0} = {h(z') < z_i}` on a cylinder around `z₀`. Uniqueness of the zero on each vertical
  segment comes from the strict monotonicity of `F` along `e_i`; the derivative is
  `∇h = -(∂_i F)^{-1} ∇'F ∘ (id, h)`, Hölder continuous as a product and composition of Hölder
  continuous functions, with `∂_i F` bounded away from `0` (plan §2.5 (v)).
* `exists_levelSet_oneSidedChart`: the general case, with the orthogonal change of variables
  `Q = ±1` that makes the `i`-th partial derivative negative.
* `isCkAlphaOpenSet_of_levelSets`: an open set which near every boundary point is the sublevel set
  of such a function is an open set with `C^{1,γ}` boundary.

The Hölder calculus is done by hand here (`holderOnWith_of_dist_le`, `holderOnWith_fderiv_iff`,
`norm_inv_smul_sub_inv_smul_le`).
-/

open Set Filter Topology
open scoped NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Hölder calculus -/

/-- A Hölder bound stated with `dist`. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  have h1 := h x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, coe_nndist,
    coe_nndist]
  exact h1

section FirstDerivative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem iteratedFDeriv_one_eq_symm_fderiv (f : E → G) (x : E) :
    iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ E G).symm (fderiv ℝ f x) := by
  ext m
  rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]

/-- A Hölder bound for the first derivative in the format `iteratedFDeriv ℝ 1` of
`IsCkAlphaOn` is a Hölder bound for `fderiv`. -/
theorem holderOnWith_fderiv_iff {C r : ℝ≥0} {f : E → G} {s : Set E} :
    HolderOnWith C r (iteratedFDeriv ℝ 1 f) s ↔ HolderOnWith C r (fderiv ℝ f) s := by
  have h : ∀ x y, edist (iteratedFDeriv ℝ 1 f x) (iteratedFDeriv ℝ 1 f y) =
      edist (fderiv ℝ f x) (fderiv ℝ f y) := fun x y => by
    rw [iteratedFDeriv_one_eq_symm_fderiv, iteratedFDeriv_one_eq_symm_fderiv,
      LinearIsometryEquiv.edist_map]
  unfold HolderOnWith
  simp only [h]

end FirstDerivative

/-- `c₁⁻¹ B₁ - c₂⁻¹ B₂`, for `|c₁|, |c₂| ≥ m > 0` and `‖B₂‖ ≤ M`. -/
theorem norm_inv_smul_sub_inv_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ m M : ℝ} {B₁ B₂ : E} (hm : 0 < m) (h₁ : m ≤ |c₁|) (h₂ : m ≤ |c₂|) (hB : ‖B₂‖ ≤ M) :
    ‖c₁⁻¹ • B₁ - c₂⁻¹ • B₂‖ ≤ m⁻¹ * ‖B₁ - B₂‖ + M * m⁻¹ ^ 2 * |c₁ - c₂| := by
  have hc₁ : c₁ ≠ 0 := fun h => by rw [h, abs_zero] at h₁; linarith
  have hc₂ : c₂ ≠ 0 := fun h => by rw [h, abs_zero] at h₂; linarith
  have e : c₁⁻¹ • B₁ - c₂⁻¹ • B₂ = c₁⁻¹ • (B₁ - B₂) + (c₁⁻¹ - c₂⁻¹) • B₂ := by
    rw [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm h₁) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hc₁ hc₂, abs_div, abs_mul, abs_sub_comm c₂ c₁]
    have hM : 0 ≤ M := (norm_nonneg _).trans hB
    have hmm : m * m ≤ |c₁| * |c₂| := mul_le_mul h₁ h₂ hm.le (abs_nonneg _)
    calc |c₁ - c₂| / (|c₁| * |c₂|) * ‖B₂‖ ≤ |c₁ - c₂| / (m * m) * M :=
          mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hmm) hB
            (norm_nonneg _) (div_nonneg (abs_nonneg _) (by positivity))
      _ = M * m⁻¹ ^ 2 * |c₁ - c₂| := by
          rw [div_eq_mul_inv, mul_inv]
          ring

/-! ## Horizontal and vertical coordinates -/

/-- The horizontal coordinates `(y_j)_{j ≠ i}`. -/
abbrev HorizontalCoords {d : ℕ} (i : Fin d) : Type := {j : Fin d // j ≠ i} → ℝ

/-- The embedding of the horizontal coordinates, with `i`-th coordinate `0`. -/
def horizontalEmbedding (i : Fin d) : HorizontalCoords i →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun j =>
    if h : j = i then 0
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {j : Fin d // j ≠ i} => ℝ) ⟨j, h⟩

theorem horizontalEmbedding_apply (i : Fin d) (z : HorizontalCoords i) (j : Fin d) :
    horizontalEmbedding i z j = if h : j = i then 0 else z ⟨j, h⟩ := by
  by_cases h : j = i <;> simp [horizontalEmbedding, h]

/-- The point with horizontal coordinates `z` and `i`-th coordinate `t`. -/
def verticalGlue (i : Fin d) (z : HorizontalCoords i) (t : ℝ) : Vec d :=
  horizontalEmbedding i z + t • (Pi.single i 1 : Vec d)

theorem verticalGlue_apply (i : Fin d) (z : HorizontalCoords i) (t : ℝ) (j : Fin d) :
    verticalGlue i z t j = if h : j = i then t else z ⟨j, h⟩ := by
  by_cases h : j = i
  · subst h
    simp [verticalGlue, horizontalEmbedding_apply]
  · simp [verticalGlue, horizontalEmbedding_apply, h]

theorem coordsExcept_verticalGlue (i : Fin d) (z : HorizontalCoords i) (t : ℝ) :
    coordsExcept i (verticalGlue i z t) = z := by
  funext j
  simp [coordsExcept, verticalGlue_apply, j.2]

theorem verticalGlue_coordsExcept (i : Fin d) (y : Vec d) :
    verticalGlue i (coordsExcept i y) (y i) = y := by
  funext j
  rw [verticalGlue_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem norm_horizontalEmbedding_apply_le (i : Fin d) (z : HorizontalCoords i) :
    ‖horizontalEmbedding i z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j => by
    rw [horizontalEmbedding_apply]
    split_ifs with h
    · simp
    · exact norm_le_pi_norm z ⟨j, h⟩

theorem norm_horizontalEmbedding_le (i : Fin d) : ‖horizontalEmbedding i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_horizontalEmbedding_apply_le i z

theorem norm_single_one_le (i : Fin d) : ‖(Pi.single i (1 : ℝ) : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem dist_verticalGlue_lt {i : Fin d} {z z' : HorizontalCoords i} {t t' r : ℝ} (hr : 0 < r)
    (hz : dist z z' < r) (ht : dist t t' < r) :
    dist (verticalGlue i z t) (verticalGlue i z' t') < r := by
  rw [dist_pi_lt_iff hr]
  intro j
  rw [verticalGlue_apply, verticalGlue_apply]
  split_ifs with h
  · exact ht
  · exact (dist_pi_lt_iff hr).1 hz ⟨j, h⟩

theorem continuous_verticalGlue (i : Fin d) :
    Continuous fun v : HorizontalCoords i × ℝ => verticalGlue i v.1 v.2 := by
  unfold verticalGlue
  exact ((horizontalEmbedding i).continuous.comp continuous_fst).add
    (continuous_snd.smul continuous_const)

theorem hasFDerivAt_verticalGlue_left (i : Fin d) (z : HorizontalCoords i) (t : ℝ) :
    HasFDerivAt (fun x => verticalGlue i x t) (horizontalEmbedding i) z := by
  unfold verticalGlue
  exact (horizontalEmbedding i).hasFDerivAt.add_const _

theorem hasFDerivAt_verticalGlue_right (i : Fin d) (z : HorizontalCoords i) (t : ℝ) :
    HasFDerivAt (fun s => verticalGlue i z s)
      (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)) t := by
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)).hasFDerivAt
    (x := t)).const_add (horizontalEmbedding i z)
  simpa [verticalGlue] using h

theorem hasDerivAt_verticalGlue (i : Fin d) (z : HorizontalCoords i) (t : ℝ) :
    HasDerivAt (fun s => verticalGlue i z s) (Pi.single i (1 : ℝ) : Vec d) t := by
  have h := ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Vec d)).const_add
    (horizontalEmbedding i z)
  simpa [verticalGlue] using h

/-! ## The chart when `∂_i F(z₀) < 0` -/

/-- **The implicit function as a one-sided chart.** Let `F` be `C^{1,γ}` on an open set `O`, with
`F(z₀) = 0` and `∂_i F(z₀) < 0`. Then on an open neighbourhood `N ⊆ O` of `z₀`,
`{F < 0} = {h(z') < z_i}` for a `C^{1,γ}` function `h` of the horizontal coordinates on an open
set `W`. -/
theorem exists_levelSet_chart_of_partial_neg {F : Vec d → ℝ} {O : Set (Vec d)} {γ : ℝ≥0}
    (hO : IsOpen O) (hF : IsCkAlphaOn 1 γ F O) {z₀ : Vec d} (hz₀ : z₀ ∈ O) (hF0 : F z₀ = 0)
    (i : Fin d) (hi : fderiv ℝ F z₀ (Pi.single i 1) < 0) :
    ∃ N : Set (Vec d), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ O ∧
      ∃ (h : HorizontalCoords i → ℝ) (W : Set (HorizontalCoords i)),
        IsOpen W ∧ MapsTo (coordsExcept i) N W ∧ IsCkAlphaOn 1 γ h W ∧
        ∀ z ∈ N, (F z < 0 ↔ h (coordsExcept i z) < z i) := by
  classical
  -- regularity of `F`
  have hFdiff : ∀ p ∈ O, DifferentiableAt ℝ F p := fun p hp =>
    (hF.1.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp)
  have hAcont : ContinuousOn (fderiv ℝ F) O := hF.1.continuousOn_fderiv_of_isOpen hO (by norm_num)
  obtain ⟨CA, hCA⟩ := hF.2
  have hAγ : HolderOnWith CA γ (fderiv ℝ F) O := holderOnWith_fderiv_iff.1 hCA
  -- constants
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = -(fderiv ℝ F z₀ (Pi.single i 1)) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = ‖fderiv ℝ F z₀‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM_def]; positivity
  -- a ball around `z₀` where `∂_i F < -a/2` and `‖∇F‖ < M`
  have hA0 : ContinuousAt (fderiv ℝ F) z₀ := hAcont.continuousAt (hO.mem_nhds hz₀)
  have hAe : ContinuousAt (fun p => fderiv ℝ F p (Pi.single i 1)) z₀ :=
    hA0.clm_apply continuousAt_const
  have hev : ∀ᶠ p in 𝓝 z₀, p ∈ O ∧ fderiv ℝ F p (Pi.single i 1) < -(a / 2) ∧
      ‖fderiv ℝ F p‖ < M :=
    (hO.eventually_mem hz₀).and ((hAe.eventually (Iio_mem_nhds (by linarith))).and
      (hA0.norm.eventually (Iio_mem_nhds (by linarith))))
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  have hz₀glue : verticalGlue i (coordsExcept i z₀) (z₀ i) = z₀ := verticalGlue_coordsExcept i z₀
  have hgl : ∀ z t, dist z (coordsExcept i z₀) < δ → dist t (z₀ i) < δ →
      verticalGlue i z t ∈ O ∧ fderiv ℝ F (verticalGlue i z t) (Pi.single i 1) < -(a / 2) ∧
        ‖fderiv ℝ F (verticalGlue i z t)‖ < M := fun z t hz ht =>
    hδP (by rw [← hz₀glue]; exact dist_verticalGlue_lt hδ hz ht)
  have hdistI : ∀ t ∈ Ioo (z₀ i - δ) (z₀ i + δ), dist t (z₀ i) < δ := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- `F` decreases strictly along the vertical segments
  have hderiv : ∀ z t, dist z (coordsExcept i z₀) < δ → dist t (z₀ i) < δ →
      HasDerivAt (fun s => F (verticalGlue i z s))
        (fderiv ℝ F (verticalGlue i z t) (Pi.single i 1)) t := fun z t hz ht =>
    (hFdiff _ (hgl z t hz ht).1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_verticalGlue i z t)
  have hanti : ∀ z, dist z (coordsExcept i z₀) < δ →
      StrictAntiOn (fun s => F (verticalGlue i z s)) (Ioo (z₀ i - δ) (z₀ i + δ)) := by
    intro z hz
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
    · intro t ht
      exact (hderiv z t hz (hdistI t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv z t hz (hdistI t ht)).deriv]
      linarith [(hgl z t hz (hdistI t ht)).2.1]
  -- signs at the ends of the vertical segment through `z₀`
  have hz₀δ : dist (coordsExcept i z₀) (coordsExcept i z₀) < δ := by rw [dist_self]; exact hδ
  have hhalf : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  have hhalf' : |-(δ / 2)| < δ := by rw [abs_neg]; exact hhalf
  have hmem0 : z₀ i ∈ Ioo (z₀ i - δ) (z₀ i + δ) := ⟨by linarith, by linarith⟩
  have hmemp : z₀ i + δ / 2 ∈ Ioo (z₀ i - δ) (z₀ i + δ) := ⟨by linarith, by linarith⟩
  have hmemm : z₀ i - δ / 2 ∈ Ioo (z₀ i - δ) (z₀ i + δ) := ⟨by linarith, by linarith⟩
  have hplus : F (verticalGlue i (coordsExcept i z₀) (z₀ i + δ / 2)) < 0 := by
    have h : F (verticalGlue i (coordsExcept i z₀) (z₀ i + δ / 2)) <
        F (verticalGlue i (coordsExcept i z₀) (z₀ i)) :=
      hanti _ hz₀δ hmem0 hmemp (by linarith)
    rwa [hz₀glue, hF0] at h
  have hminus : 0 < F (verticalGlue i (coordsExcept i z₀) (z₀ i - δ / 2)) := by
    have h : F (verticalGlue i (coordsExcept i z₀) (z₀ i)) <
        F (verticalGlue i (coordsExcept i z₀) (z₀ i - δ / 2)) :=
      hanti _ hz₀δ hmemm hmem0 (by linarith)
    rwa [hz₀glue, hF0] at h
  have hcont_left : ∀ s, dist s (z₀ i) < δ →
      ContinuousAt (fun z => F (verticalGlue i z s)) (coordsExcept i z₀) := fun s hs =>
    ContinuousAt.comp (f := fun z => verticalGlue i z s) (hFdiff _ (hgl _ s hz₀δ hs).1).continuousAt
      ((continuous_verticalGlue i).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hd1 : dist (z₀ i + δ / 2) (z₀ i) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left]; exact hhalf
  have hd2 : dist (z₀ i - δ / 2) (z₀ i) < δ := by
    rw [Real.dist_eq, sub_sub_cancel_left]; exact hhalf'
  have hev2 : ∀ᶠ z in 𝓝 (coordsExcept i z₀), F (verticalGlue i z (z₀ i + δ / 2)) < 0 ∧
      0 < F (verticalGlue i z (z₀ i - δ / 2)) :=
    ((hcont_left _ hd1).eventually (Iio_mem_nhds hplus)).and
      ((hcont_left _ hd2).eventually (Ioi_mem_nhds hminus))
  obtain ⟨ρ₁, hρ₁, hρ₁P⟩ := Metric.eventually_nhds_iff.1 hev2
  obtain ⟨ρ, hρ, hρρ₁, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ δ :=
    ⟨min ρ₁ δ, lt_min hρ₁ hδ, min_le_left _ _, min_le_right _ _⟩
  have hWδ : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, dist z (coordsExcept i z₀) < δ :=
    fun z hz => lt_of_lt_of_le hz hρδ
  have hIδ : ∀ s ∈ Ioo (z₀ i - δ / 2) (z₀ i + δ / 2), s ∈ Ioo (z₀ i - δ) (z₀ i + δ) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the zero on each vertical segment
  have hex : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ,
      ∃ s ∈ Ioo (z₀ i - δ / 2) (z₀ i + δ / 2), F (verticalGlue i z s) = 0 := by
    intro z hz
    have hz1 := hρ₁P (lt_of_lt_of_le hz hρρ₁)
    have hcont : ContinuousOn (fun s => F (verticalGlue i z s))
        (Icc (z₀ i - δ / 2) (z₀ i + δ / 2)) := fun s hs =>
      (hderiv z s (hWδ z hz) (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2])).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo' (by linarith) hcont ⟨hz1.1, hz1.2⟩
    exact ⟨s, hs, hs0⟩
  choose! g hgI hg0 using hex
  have huniq : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ∀ s ∈ Ioo (z₀ i - δ / 2) (z₀ i + δ / 2),
      F (verticalGlue i z s) = 0 → s = g z := fun z hz s hs hs0 =>
    (hanti z (hWδ z hz)).injOn (hIδ s hs) (hIδ _ (hgI z hz)) (by
      show F (verticalGlue i z s) = F (verticalGlue i z (g z))
      rw [hs0, hg0 z hz])
  have hsign : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ∀ s ∈ Ioo (z₀ i - δ / 2) (z₀ i + δ / 2),
      (F (verticalGlue i z s) < 0 ↔ g z < s) := fun z hz s hs => by
    have h : F (verticalGlue i z s) < F (verticalGlue i z (g z)) ↔ g z < s :=
      (hanti z (hWδ z hz)).lt_iff_gt (hIδ s hs) (hIδ _ (hgI z hz))
    rwa [hg0 z hz] at h
  -- the graph map and the candidate derivative
  obtain ⟨P, hP⟩ : ∃ P : HorizontalCoords i → Vec d, ∀ z, P z = verticalGlue i z (g z) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D : HorizontalCoords i → (HorizontalCoords i →L[ℝ] ℝ), ∀ z,
      D z = -((fderiv ℝ F (P z) (Pi.single i 1))⁻¹ •
        (fderiv ℝ F (P z)).comp (horizontalEmbedding i)) := ⟨_, fun _ => rfl⟩
  have hPW : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, P z ∈ O ∧
      fderiv ℝ F (P z) (Pi.single i 1) < -(a / 2) ∧ ‖fderiv ℝ F (P z)‖ < M := fun z hz => by
    rw [hP]
    exact hgl z (g z) (hWδ z hz) (hdistI _ (hIδ _ (hgI z hz)))
  -- the implicit function theorem at each point of the chart
  have hD : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, HasFDerivAt g (D z) z := by
    intro z hz
    have hPz := hgl z (g z) (hWδ z hz) (hdistI _ (hIδ _ (hgI z hz)))
    have hnear : ∀ᶠ v in 𝓝 ((z, g z) : HorizontalCoords i × ℝ), verticalGlue i v.1 v.2 ∈ O :=
      (continuous_verticalGlue i).continuousAt.preimage_mem_nhds (hO.mem_nhds hPz.1)
    have df₁ : ∀ᶠ v in 𝓝 ((z, g z) : HorizontalCoords i × ℝ),
        HasFDerivAt (fun x => F (verticalGlue i x v.2))
          ((fderiv ℝ F (verticalGlue i v.1 v.2)).comp (horizontalEmbedding i)) v.1 :=
      hnear.mono fun v hv =>
        (hFdiff _ hv).hasFDerivAt.comp v.1 (hasFDerivAt_verticalGlue_left i v.1 v.2)
    have df₂ : ∀ᶠ v in 𝓝 ((z, g z) : HorizontalCoords i × ℝ),
        HasFDerivAt (fun t => F (verticalGlue i v.1 t))
          ((fderiv ℝ F (verticalGlue i v.1 v.2)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d))) v.2 :=
      hnear.mono fun v hv =>
        (hFdiff _ hv).hasFDerivAt.comp v.2 (hasFDerivAt_verticalGlue_right i v.1 v.2)
    have hAu : ContinuousAt (fun v : HorizontalCoords i × ℝ => fderiv ℝ F (verticalGlue i v.1 v.2))
        (z, g z) :=
      ContinuousAt.comp (f := fun v : HorizontalCoords i × ℝ => verticalGlue i v.1 v.2)
        (hAcont.continuousAt (hO.mem_nhds hPz.1)) (continuous_verticalGlue i).continuousAt
    have cf₁ : ContinuousAt (Function.uncurry fun (x : HorizontalCoords i) (t : ℝ) =>
        (fderiv ℝ F (verticalGlue i x t)).comp (horizontalEmbedding i)) (z, g z) :=
      hAu.clm_comp continuousAt_const
    have cf₂ : ContinuousAt (Function.uncurry fun (x : HorizontalCoords i) (t : ℝ) =>
        (fderiv ℝ F (verticalGlue i x t)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d))) (z, g z) :=
      hAu.clm_comp continuousAt_const
    have hc : fderiv ℝ F (verticalGlue i z (g z)) (Pi.single i 1) ≠ 0 :=
      ne_of_lt (by linarith [hPz.2.1])
    have hf₂ : (fderiv ℝ F (verticalGlue i z (g z))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)) =
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hc) : ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.ext_ring (by simp)
    have if₂ : ((fderiv ℝ F (verticalGlue i z (g z))).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d))).IsInvertible :=
      ⟨_, hf₂.symm⟩
    have hsymm : ∀ y : ℝ, (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hc)).symm y =
        y * (fderiv ℝ F (verticalGlue i z (g z)) (Pi.single i 1))⁻¹ := fun y => by
      rw [ContinuousLinearEquiv.symm_apply_eq, ContinuousLinearEquiv.unitsEquivAut_apply,
        Units.val_mk0, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    have hψ := (hasStrictFDerivAt_implicitFunctionOfBivariate
      (f := fun x t => F (verticalGlue i x t))
      (f₁ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp (horizontalEmbedding i))
      (f₂ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)))
      df₁ df₂ cf₁ cf₂ if₂).hasFDerivAt
    have hψt := tendsto_implicitFunctionOfBivariate
      (f := fun x t => F (verticalGlue i x t))
      (f₁ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp (horizontalEmbedding i))
      (f₂ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)))
      df₁ df₂ cf₁ cf₂ if₂
    have hψ0 := eventually_apply_implicitFunctionOfBivariate
      (f := fun x t => F (verticalGlue i x t))
      (f₁ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp (horizontalEmbedding i))
      (f₂ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)))
      df₁ df₂ cf₁ cf₂ if₂
    have heq : g =ᶠ[𝓝 z] implicitFunctionOfBivariate
        (f := fun x t => F (verticalGlue i x t))
        (f₁ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp (horizontalEmbedding i))
        (f₂ := fun x t => (fderiv ℝ F (verticalGlue i x t)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i (1 : ℝ) : Vec d)))
        df₁ df₂ cf₁ cf₂ if₂ := by
      filter_upwards [hψt.eventually (isOpen_Ioo.mem_nhds (hgI z hz)), hψ0,
        Metric.isOpen_ball.mem_nhds hz] with w hwI hw0 hwW
      refine (huniq w hwW _ hwI ?_).symm
      rw [hw0]
      exact hg0 z hz
    refine (hψ.congr_of_eventuallyEq heq).congr_fderiv ?_
    rw [hD_def, hP]
    ext v
    simp only [hf₂, ContinuousLinearMap.inverse_equiv, _root_.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm, _root_.smul_apply,
      smul_eq_mul]
    ring
  -- bounds on the chart
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = (a / 2)⁻¹ * M := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL_def]; exact mul_pos (inv_pos.2 (half_pos ha)) hM0
  have hcabs : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ,
      a / 2 ≤ |fderiv ℝ F (P z) (Pi.single i 1)| := fun z hz => by
    have h := (hPW z hz).2.1
    rw [abs_of_neg (by linarith)]
    linarith
  have hBbound : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ,
      ‖(fderiv ℝ F (P z)).comp (horizontalEmbedding i)‖ ≤ M := fun z hz =>
    ((fderiv ℝ F (P z)).opNorm_comp_le _).trans (by
      calc ‖fderiv ℝ F (P z)‖ * ‖horizontalEmbedding i‖ ≤ M * 1 :=
            mul_le_mul (hPW z hz).2.2.le (norm_horizontalEmbedding_le i) (norm_nonneg _) hM0.le
        _ = M := mul_one M)
  have hDbound : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ‖D z‖ ≤ L := fun z hz => by
    rw [hD_def, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, hL_def]
    exact mul_le_mul (inv_anti₀ (half_pos ha) (hcabs z hz)) (hBbound z hz) (norm_nonneg _)
      (inv_nonneg.2 (half_pos ha).le)
  have hglip : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ∀ w ∈ Metric.ball (coordsExcept i z₀) ρ,
      ‖g z - g w‖ ≤ L * ‖z - w‖ := fun z hz w hw =>
    (convex_ball (coordsExcept i z₀) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hD x hx).differentiableAt)
      (fun x hx => by rw [(hD x hx).fderiv]; exact hDbound x hx) hw hz
  have hPsub : ∀ z w, P z - P w =
      horizontalEmbedding i (z - w) + (g z - g w) • (Pi.single i 1 : Vec d) := fun z w => by
    rw [hP, hP]
    simp only [verticalGlue, map_sub, sub_smul]
    abel
  have hPlip : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ∀ w ∈ Metric.ball (coordsExcept i z₀) ρ,
      dist (P z) (P w) ≤ (1 + L) * dist z w := fun z hz w hw => by
    rw [dist_eq_norm, dist_eq_norm, hPsub]
    calc ‖horizontalEmbedding i (z - w) + (g z - g w) • (Pi.single i 1 : Vec d)‖
        ≤ ‖horizontalEmbedding i (z - w)‖ + ‖(g z - g w) • (Pi.single i 1 : Vec d)‖ :=
          norm_add_le _ _
      _ ≤ ‖z - w‖ + L * ‖z - w‖ := by
          refine add_le_add (norm_horizontalEmbedding_apply_le i _) ?_
          rw [norm_smul]
          calc ‖g z - g w‖ * ‖(Pi.single i 1 : Vec d)‖ ≤ (L * ‖z - w‖) * 1 :=
                mul_le_mul (hglip z hz w hw) (norm_single_one_le i) (norm_nonneg _)
                  (mul_nonneg hL0.le (norm_nonneg _))
            _ = L * ‖z - w‖ := mul_one _
      _ = (1 + L) * ‖z - w‖ := by ring
  have hAP : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ∀ w ∈ Metric.ball (coordsExcept i z₀) ρ,
      dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) ≤
        CA * (1 + L) ^ (γ : ℝ) * dist z w ^ (γ : ℝ) := fun z hz w hw => by
    calc dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) ≤ CA * dist (P z) (P w) ^ (γ : ℝ) :=
          hAγ.dist_le (hPW z hz).1 (hPW w hw).1
      _ ≤ CA * ((1 + L) * dist z w) ^ (γ : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (hPlip z hz w hw) γ.coe_nonneg) CA.coe_nonneg
      _ = CA * (1 + L) ^ (γ : ℝ) * dist z w ^ (γ : ℝ) := by
          rw [Real.mul_rpow (by linarith) dist_nonneg]
          ring
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ,
      K = ((a / 2)⁻¹ + M * (a / 2)⁻¹ ^ 2) * (CA * (1 + L) ^ (γ : ℝ)) := ⟨_, rfl⟩
  have hK1 : 0 ≤ (a / 2)⁻¹ + M * (a / 2)⁻¹ ^ 2 := by
    have := inv_pos.2 (half_pos ha)
    positivity
  have hK0 : 0 ≤ K := by
    rw [hK_def]
    exact mul_nonneg hK1 (mul_nonneg CA.coe_nonneg (Real.rpow_nonneg (by linarith) _))
  have hDhol : ∀ z ∈ Metric.ball (coordsExcept i z₀) ρ, ∀ w ∈ Metric.ball (coordsExcept i z₀) ρ,
      dist (D z) (D w) ≤ K * dist z w ^ (γ : ℝ) := fun z hz w hw => by
    rw [hD_def, hD_def, dist_neg_neg, dist_eq_norm]
    have h1 := norm_inv_smul_sub_inv_smul_le (half_pos ha) (hcabs z hz) (hcabs w hw)
      (hBbound w hw) (B₁ := (fderiv ℝ F (P z)).comp (horizontalEmbedding i))
    have hB : ‖(fderiv ℝ F (P z)).comp (horizontalEmbedding i) -
        (fderiv ℝ F (P w)).comp (horizontalEmbedding i)‖ ≤
          dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) := by
      rw [← ContinuousLinearMap.sub_comp, dist_eq_norm]
      calc ‖(fderiv ℝ F (P z) - fderiv ℝ F (P w)).comp (horizontalEmbedding i)‖
          ≤ ‖fderiv ℝ F (P z) - fderiv ℝ F (P w)‖ * ‖horizontalEmbedding i‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ F (P z) - fderiv ℝ F (P w)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) (norm_horizontalEmbedding_le i)
    have hc : |fderiv ℝ F (P z) (Pi.single i 1) - fderiv ℝ F (P w) (Pi.single i 1)| ≤
        dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      show ‖(fderiv ℝ F (P z) - fderiv ℝ F (P w)) (Pi.single i 1)‖ ≤ _
      exact ((fderiv ℝ F (P z) - fderiv ℝ F (P w)).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_single_one_le i))
    have hΔ := hAP z hz w hw
    have hinv : 0 ≤ (a / 2)⁻¹ := inv_nonneg.2 (half_pos ha).le
    calc _ ≤ (a / 2)⁻¹ * ‖(fderiv ℝ F (P z)).comp (horizontalEmbedding i) -
          (fderiv ℝ F (P w)).comp (horizontalEmbedding i)‖ +
          M * (a / 2)⁻¹ ^ 2 * |fderiv ℝ F (P z) (Pi.single i 1) -
            fderiv ℝ F (P w) (Pi.single i 1)| := h1
      _ ≤ (a / 2)⁻¹ * dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) +
          M * (a / 2)⁻¹ ^ 2 * dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) :=
          add_le_add (mul_le_mul_of_nonneg_left hB hinv)
            (mul_le_mul_of_nonneg_left hc (by positivity))
      _ = ((a / 2)⁻¹ + M * (a / 2)⁻¹ ^ 2) * dist (fderiv ℝ F (P z)) (fderiv ℝ F (P w)) := by
          ring
      _ ≤ ((a / 2)⁻¹ + M * (a / 2)⁻¹ ^ 2) * (CA * (1 + L) ^ (γ : ℝ) * dist z w ^ (γ : ℝ)) :=
          mul_le_mul_of_nonneg_left hΔ hK1
      _ = K * dist z w ^ (γ : ℝ) := by
          rw [hK_def]
          ring
  -- continuity of the derivative
  have hgcont : ContinuousOn g (Metric.ball (coordsExcept i z₀) ρ) := fun z hz =>
    (hD z hz).continuousAt.continuousWithinAt
  have hPcont : ContinuousOn P (Metric.ball (coordsExcept i z₀) ρ) := by
    have e : P = fun z => horizontalEmbedding i z + g z • (Pi.single i 1 : Vec d) :=
      funext fun z => by rw [hP]; rfl
    rw [e]
    exact (horizontalEmbedding i).continuous.continuousOn.add (hgcont.smul continuousOn_const)
  have hAPc : ContinuousOn (fun z => fderiv ℝ F (P z)) (Metric.ball (coordsExcept i z₀) ρ) :=
    hAcont.comp hPcont fun z hz => (hPW z hz).1
  have hDcont : ContinuousOn D (Metric.ball (coordsExcept i z₀) ρ) := by
    have e : D = fun z => -((fderiv ℝ F (P z) (Pi.single i 1))⁻¹ •
        (fderiv ℝ F (P z)).comp (horizontalEmbedding i)) := funext hD_def
    rw [e]
    exact (((hAPc.clm_apply continuousOn_const).inv₀ fun z hz =>
      ne_of_lt (by linarith [(hPW z hz).2.1])).smul (hAPc.clm_comp continuousOn_const)).neg
  have hgC1 : ContDiffOn ℝ (0 + 1) g (Metric.ball (coordsExcept i z₀) ρ) :=
    (contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball).2
      ⟨fun z hz => (hD z hz).differentiableAt.differentiableWithinAt, fun h0 => by simp at h0,
        contDiffOn_zero.2 (hDcont.congr fun z hz => (hD z hz).fderiv)⟩
  have hHol : HolderOnWith (Real.toNNReal K) γ (fderiv ℝ g) (Metric.ball (coordsExcept i z₀) ρ) :=
    holderOnWith_of_dist_le fun z hz w hw => by
      rw [Real.coe_toNNReal _ hK0, (hD z hz).fderiv, (hD w hw).fderiv]
      exact hDhol z hz w hw
  -- the chart
  refine ⟨{z | coordsExcept i z ∈ Metric.ball (coordsExcept i z₀) ρ ∧
      z i ∈ Ioo (z₀ i - δ / 2) (z₀ i + δ / 2)},
    (Metric.isOpen_ball.preimage (continuous_coordsExcept i)).inter
      (isOpen_Ioo.preimage (continuous_apply i)),
    ⟨Metric.mem_ball_self hρ, by linarith, by linarith⟩, fun z hz => ?_, g,
    Metric.ball (coordsExcept i z₀) ρ, Metric.isOpen_ball, fun z hz => hz.1,
    ⟨by simpa using hgC1, Real.toNNReal K, holderOnWith_fderiv_iff.2 hHol⟩, fun z hz => ?_⟩
  · have h := (hgl (coordsExcept i z) (z i) (hWδ _ hz.1) (hdistI _ (hIδ _ hz.2))).1
    rwa [verticalGlue_coordsExcept] at h
  · have h := hsign _ hz.1 _ hz.2
    rwa [verticalGlue_coordsExcept] at h

/-! ## The general case -/

/-- **A `C^{1,γ}` sublevel set is a one-sided chart** (plan §2.5 (v)). Let `H` be `C^{1,γ}` on an
open set `O` with `H(x₀) = 0` and `∇H(x₀) ≠ 0`, and let `U ∩ O = {H < 0} ∩ O`. Then `x₀` has the
one-sided orthogonal chart of Definition B.1 for `U`, with a `C^{1,γ}` graph. The change of
variables is `Q = ±1`, chosen so that `∂_i (H ∘ Q)(Q x₀) < 0` for a coordinate `i` with
`∂_i H(x₀) ≠ 0`. -/
theorem exists_levelSet_oneSidedChart {H : Vec d → ℝ} {O : Set (Vec d)} {γ : ℝ≥0}
    (hO : IsOpen O) (hH : IsCkAlphaOn 1 γ H O) {x₀ : Vec d} (hx₀ : x₀ ∈ O) (hH0 : H x₀ = 0)
    (hHd : fderiv ℝ H x₀ ≠ 0) {U : Set (Vec d)} (hU : U ∩ O = {y ∈ O | H y < 0}) :
    ∃ N : Set (Vec d), IsOpen N ∧ x₀ ∈ N ∧ N ⊆ O ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
        (h : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (W : Set ({j : Fin d // j ≠ i} → ℝ)),
        IsOpen W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧ IsCkAlphaOn 1 γ h W ∧
        U ∩ N = {y ∈ N | h (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := by
  classical
  -- a coordinate with nonzero partial derivative
  obtain ⟨i, hi⟩ : ∃ i : Fin d, fderiv ℝ H x₀ (Pi.single i 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hHd
    have hlin : (fderiv ℝ H x₀ : Vec d →ₗ[ℝ] ℝ) = 0 :=
      LinearMap.pi_ext' fun j => LinearMap.ext_ring (by simpa using hall j)
    ext v
    have h := congrArg (fun f : Vec d →ₗ[ℝ] ℝ => f v) hlin
    simpa using h
  -- the sign
  obtain ⟨σ, hσσ, hσc⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ σ * fderiv ℝ H x₀ (Pi.single i 1) < 0 := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hσn : ‖σ‖ = 1 := by
    rcases mul_self_eq_one_iff.1 hσσ with h | h <;> simp [h]
  have hσσy : ∀ y : Vec d, σ • σ • y = y := fun y => by rw [smul_smul, hσσ, one_smul]
  obtain ⟨Lσ, hLσ⟩ : ∃ L : Vec d →L[ℝ] Vec d, ∀ y, L y = σ • y :=
    ⟨σ • ContinuousLinearMap.id ℝ (Vec d), fun _ => rfl⟩
  -- `F = H ∘ Lσ`
  have hHdiff : ∀ y ∈ O, DifferentiableAt ℝ H y := fun y hy =>
    (hH.1.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hy)
  have hFd : ∀ z ∈ Lσ ⁻¹' O, HasFDerivAt (H ∘ Lσ) ((fderiv ℝ H (Lσ z)).comp Lσ) z :=
    fun z hz => (hHdiff _ hz).hasFDerivAt.comp z Lσ.hasFDerivAt
  have hLσn : ‖Lσ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [hLσ, norm_smul, hσn]
  obtain ⟨C, hC⟩ := hH.2
  have hHγ : HolderOnWith C γ (fderiv ℝ H) O := holderOnWith_fderiv_iff.1 hC
  have hFγ : HolderOnWith C γ (fderiv ℝ (H ∘ Lσ)) (Lσ ⁻¹' O) :=
    holderOnWith_of_dist_le fun z hz w hw => by
      rw [(hFd z hz).fderiv, (hFd w hw).fderiv, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      have hd : dist (Lσ z) (Lσ w) ≤ dist z w := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (Lσ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hLσn)
      calc ‖(fderiv ℝ H (Lσ z) - fderiv ℝ H (Lσ w)).comp Lσ‖
          ≤ ‖fderiv ℝ H (Lσ z) - fderiv ℝ H (Lσ w)‖ * ‖Lσ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ H (Lσ z) - fderiv ℝ H (Lσ w)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hLσn
        _ = dist (fderiv ℝ H (Lσ z)) (fderiv ℝ H (Lσ w)) := (dist_eq_norm _ _).symm
        _ ≤ C * dist (Lσ z) (Lσ w) ^ (γ : ℝ) := hHγ.dist_le hz hw
        _ ≤ C * dist z w ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd γ.coe_nonneg)
              C.coe_nonneg
  have hF : IsCkAlphaOn 1 γ (H ∘ Lσ) (Lσ ⁻¹' O) :=
    ⟨hH.1.comp_continuousLinearMap Lσ, C, holderOnWith_fderiv_iff.2 hFγ⟩
  have hz₀ : σ • x₀ ∈ Lσ ⁻¹' O := by
    show Lσ (σ • x₀) ∈ O
    rw [hLσ, hσσy]
    exact hx₀
  have hF0 : (H ∘ Lσ) (σ • x₀) = 0 := by
    show H (Lσ (σ • x₀)) = 0
    rw [hLσ, hσσy, hH0]
  have hFi : fderiv ℝ (H ∘ Lσ) (σ • x₀) (Pi.single i 1) < 0 := by
    rw [(hFd _ hz₀).fderiv, ContinuousLinearMap.comp_apply, hLσ (σ • x₀), hσσy, hLσ, map_smul,
      smul_eq_mul]
    exact hσc
  obtain ⟨N', hN'o, hz₀N', hN'O, g, W, hWo, hmaps, hg, hsign⟩ :=
    exists_levelSet_chart_of_partial_neg (hO.preimage Lσ.continuous) hF hz₀ hF0 i hFi
  -- the orthogonal matrix `Q = σ`
  have hQ : ∀ y : Vec d, Matrix.diagonal (fun _ : Fin d => σ) *ᵥ y = σ • y := fun y => by
    funext j
    rw [Matrix.mulVec_diagonal]
    rfl
  have hQo : Matrix.diagonal (fun _ : Fin d => σ) ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      hσσ, Matrix.diagonal_one]
  have hNO : ∀ y ∈ Lσ ⁻¹' N', y ∈ O := fun y hy => by
    have h : Lσ (Lσ y) ∈ O := hN'O hy
    rwa [hLσ, hLσ, hσσy] at h
  refine ⟨Lσ ⁻¹' N', hN'o.preimage Lσ.continuous, ?_, hNO, Matrix.diagonal (fun _ => σ), hQo, i,
    g, W, hWo, fun y hy => ?_, hg, ?_⟩
  · show Lσ x₀ ∈ N'
    rw [hLσ]
    exact hz₀N'
  · show coordsExcept i (Matrix.diagonal (fun _ => σ) *ᵥ y) ∈ W
    rw [hQ, ← hLσ]
    exact hmaps hy
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    have key : y ∈ Lσ ⁻¹' N' →
        (y ∈ U ↔ g (coordsExcept i (Matrix.diagonal (fun _ => σ) *ᵥ y)) <
          (Matrix.diagonal (fun _ => σ) *ᵥ y) i) := fun hy => by
      have hyO := hNO y hy
      have hUy : y ∈ U ↔ H y < 0 := by
        have h1 := Set.ext_iff.1 hU y
        simp only [mem_inter_iff, mem_ofPred_eq] at h1
        exact ⟨fun hyU => (h1.1 ⟨hyU, hyO⟩).2, fun hy' => (h1.2 ⟨hyO, hy'⟩).1⟩
      rw [hUy, hQ]
      have h2 := hsign (Lσ y) hy
      rw [Function.comp_apply, hLσ (Lσ y), hLσ y, hσσy] at h2
      exact h2
    exact ⟨fun h => ⟨h.2, (key h.2).1 h.1⟩, fun h => ⟨(key h.1).2 h.2, h.1⟩⟩

/-- **An open set which is a `C^{1,γ}` sublevel set near each of its boundary points has
`C^{1,γ}` boundary** (`IsCkAlphaOpenSet 1 γ`). -/
theorem isCkAlphaOpenSet_of_levelSets {U : Set (Vec d)} {γ : ℝ≥0} (hUo : IsOpen U)
    (hU : ∀ x ∈ frontier U, ∃ (O : Set (Vec d)) (H : Vec d → ℝ), IsOpen O ∧ x ∈ O ∧
      IsCkAlphaOn 1 γ H O ∧ H x = 0 ∧ fderiv ℝ H x ≠ 0 ∧ U ∩ O = {y ∈ O | H y < 0}) :
    IsCkAlphaOpenSet 1 γ U := by
  refine ⟨hUo, fun x hx => ?_⟩
  obtain ⟨O, H, hO, hxO, hH, hH0, hHd, hUO⟩ := hU x hx
  obtain ⟨N, hNo, hxN, -, Q, hQ, i, g, W, hWo, hmaps, hg, hUN⟩ :=
    exists_levelSet_oneSidedChart hO hH hxO hH0 hHd hUO
  exact ⟨N, hNo, hxN, Q, hQ, i, g, W, hWo, hmaps, hg, hUN⟩

end QSH
