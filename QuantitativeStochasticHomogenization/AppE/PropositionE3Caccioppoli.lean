import QuantitativeStochasticHomogenization.AppE.PropositionE3Extension

/-!
# Proposition E.3: the Caccioppoli inequality for `(u - k)₊` up to the lateral boundary

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: proved in
the book by the parabolic De Giorgi–Nash–Moser theory. This file passes to the limit in the
inequality `trunc_lintegral_le` of `PropositionE3Extension`, along `n = m`, `h = 1/(m+1)`:

* the cutoff term carrying `∇χ_h` is supported in the layer `{dist(·, Uᶜ) ≤ 3h}`, where
  `|∇χ_h| ≤ C/h`; it is split by Young's inequality with a parameter `δ`. One part is bounded by
  `16 δ C_P ∫∫ |∇F|²` with the layer Poincaré inequality (`exists_layerPoincare`), for a function
  `F` with `F(·, r) ∈ H¹₀(U)` dominating `η² (u - k)₊`; the other part tends to `0` by dominated
  convergence, since the layer shrinks to `∅` inside `U`;
* Fatou's lemma on the left (`χ_h → 1`, `P_n → s₊²`, `g_n → 2·1_{s>0}`).

The result, `caccioppoli_lintegral_le`, is the energy inequality between two times `σ < τ`:
`∫_U η²(u(τ) - k)₊² + 2 ∫∫ 1_{u>k} η² ∇u·a∇u ≤ ∫_U η²(u(σ) - k)₊² + ∫∫ (½ 1_{u>k} η² ∇u·a∇u
+ 8Λ (u - k)₊² |∇η|²)`.

CORRESPONDENCE: no line of AKM states these lemmas; they are the energy (Caccioppoli) inequality of
the De Giorgi–Nash–Moser theory behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

open MaximumPrinciple E7

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary facts -/

theorem add_le_of_le_liminf {x y : ℕ → ℝ≥0∞} {a b c : ℝ≥0∞} (hc : c ≠ ⊤)
    (ha : a ≤ liminf x atTop) (hb : b ≤ liminf y atTop) (h : ∀ᶠ m in atTop, x m + y m ≤ c) :
    a + b ≤ c := by
  have hy : ∀ᶠ m in atTop, y m ≤ c := h.mono fun m hm => le_add_self.trans hm
  have hx : ∀ᶠ m in atTop, x m ≤ c - y m := h.mono fun m hm =>
    ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hc (le_add_self.trans hm)) hm
  have h1 : liminf x atTop ≤ c - limsup y atTop := by
    rw [← ENNReal.liminf_const_sub atTop y hc]
    exact liminf_le_liminf hx
  have h2 : b ≤ limsup y atTop := hb.trans liminf_le_limsup
  have h3 : limsup y atTop ≤ c := limsup_le_of_le (by isBoundedDefault) hy
  have h4 : a ≤ c - b := ha.trans (h1.trans (tsub_le_tsub_left h2 c))
  exact (ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top hc (h2.trans h3))
    (h2.trans h3)).1 h4

theorem euclideanNorm_le_sum_abs (v : Vec d) : euclideanNorm v ≤ ∑ i, |v i| := by
  unfold euclideanNorm euclideanSq dot
  rw [show (∑ i, v i * v i) = ∑ i, |v i| ^ 2 from
    Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]]
  calc Real.sqrt (∑ i, |v i| ^ 2) ≤ Real.sqrt ((∑ i, |v i|) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _)
    _ = ∑ i, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

/-- `|∇χ_h| ≤ C(d)/h`. -/
theorem exists_norm_grad_layerChi_le : ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), MeasurableSet U →
    ∀ h : ℝ, 0 < h → ∀ x, euclideanNorm (PDE.spaceGradC1 (layerChi U h) x) ≤ C / h := by
  obtain ⟨C, hC, hCb⟩ := exists_abs_coordinateDerivative_boundaryLayerCutoff_le (d := d)
  refine ⟨d * C + 1, by positivity, fun U hU h hh x => ?_⟩
  refine (euclideanNorm_le_sum_abs _).trans ?_
  have hi : ∀ i, |PDE.spaceGradC1 (layerChi U h) x i| ≤ C / h := by
    intro i
    have e : PDE.spaceGradC1 (layerChi U h) x i =
        -coordinateDerivative i (boundaryLayerCutoff U h) x := by
      simp only [PDE.spaceGradC1, coordinateDerivative]
      rw [show layerChi U h = fun y => 1 - boundaryLayerCutoff U h y from rfl, fderiv_const_sub]
      rfl
    rw [e, abs_neg]
    exact hCb U hU h hh i x
  calc ∑ i, |PDE.spaceGradC1 (layerChi U h) x i| ≤ ∑ _i : Fin d, C / h :=
        Finset.sum_le_sum fun i _ => hi i
    _ = d * C / h := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (d * C + 1) / h := by gcongr; linarith

/-- `∇χ_h = 0` off the layer `{dist(·, Uᶜ) ≤ 3h}`. -/
theorem norm_grad_layerChi_eq_zero {U : Set (Vec d)} {h : ℝ} (hh : 0 < h) {x : Vec d}
    (hx : 3 * h < Metric.infDist x Uᶜ) :
    euclideanNorm (PDE.spaceGradC1 (layerChi U h) x) = 0 := by
  have h0 : PDE.spaceGradC1 (layerChi U h) x = 0 := by
    funext i
    simp only [PDE.spaceGradC1]
    rw [fderiv_layerChi_eq_zero hh hx]
    rfl
  rw [h0]
  simp [euclideanNorm, euclideanSq, dot]

/-- **Young's inequality for the layer term**: with `|∇χ| ≤ C/h`, `η² s ≤ |F|`,
`4√Λ η² s √q |∇χ| ≤ δ h⁻² F² + 4ΛC²δ⁻¹ q`. -/
theorem layer_term_le {Λ C h δ η s q F n : ℝ} (hΛ : 0 ≤ Λ) (hh : 0 < h)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hn0 : 0 ≤ n) (hn : n ≤ C / h) (hF : η ^ 2 * s ≤ |F|) :
    4 * Real.sqrt Λ * η ^ 2 * s * Real.sqrt q * n ≤
      δ / h ^ 2 * F ^ 2 + 4 * Λ * C ^ 2 / δ * q := by
  have hsΛ := Real.sqrt_nonneg Λ
  have hsq := Real.sqrt_nonneg q
  have h1 : 4 * Real.sqrt Λ * η ^ 2 * s * Real.sqrt q * n ≤
      (4 * Real.sqrt Λ * Real.sqrt q) * (|F| * (C / h)) := by
    have : η ^ 2 * s * n ≤ |F| * (C / h) := mul_le_mul hF hn hn0 (abs_nonneg _)
    calc 4 * Real.sqrt Λ * η ^ 2 * s * Real.sqrt q * n =
        (4 * Real.sqrt Λ * Real.sqrt q) * (η ^ 2 * s * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hA : 0 ≤ |F| / h := by positivity
  have key : 2 * (|F| / h) * (2 * Real.sqrt Λ * C * Real.sqrt q) ≤
      δ * (|F| / h) ^ 2 + (2 * Real.sqrt Λ * C * Real.sqrt q) ^ 2 / δ := by
    have e : δ * (|F| / h) ^ 2 + (2 * Real.sqrt Λ * C * Real.sqrt q) ^ 2 / δ -
        2 * (|F| / h) * (2 * Real.sqrt Λ * C * Real.sqrt q) =
        (δ * (|F| / h) - 2 * Real.sqrt Λ * C * Real.sqrt q) ^ 2 / δ := by
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (δ * (|F| / h) - 2 * Real.sqrt Λ * C * Real.sqrt q)) hδ.le]
  have e1 : (4 * Real.sqrt Λ * Real.sqrt q) * (|F| * (C / h)) =
      2 * (|F| / h) * (2 * Real.sqrt Λ * C * Real.sqrt q) := by
    field_simp
    ring
  have e2 : δ * (|F| / h) ^ 2 = δ / h ^ 2 * F ^ 2 := by
    rw [div_pow, sq_abs]
    ring
  have e3 : (2 * Real.sqrt Λ * C * Real.sqrt q) ^ 2 / δ = 4 * Λ * C ^ 2 / δ * q := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hΛ, Real.sq_sqrt hq]
    ring
  rw [e1] at h1
  rw [e2, e3] at key
  linarith

/-! ## The layer term -/

/-- **The layer Poincaré inequality in space-time**: for `F(·, r) ∈ H¹₀(U)` and a layer `L` of
`U` inside `{dist(·, ∂U) < h'}`, `∫∫ F² 1_L ≤ C_P ∫∫ |∇F|²`, `C_P` the constant of the layer. -/
theorem layer_sq_lintegral_le {U : Set (Vec d)} (hUm : MeasurableSet U) {CP h' : ℝ}
    (hCP : 0 ≤ CP) {σ τ : ℝ}
    {F : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d} {L : Set (Vec d)}
    (hL : U ∩ L ⊆ {x | Metric.infDist x (frontier U) < h'})
    (hP : ∀ (f : Vec d → ℝ) (g : Vec d → Vec d), H01 U f g →
      ∫ x in U ∩ {x | Metric.infDist x (frontier U) < h'}, f x ^ 2 ≤
        CP * ∫ x in U, euclideanSq (g x))
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo σ τ)), H01 U (fun x => F (x, r)) (fun x => G (x, r))) :
    ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (F z ^ 2 * L.indicator 1 z.1) ≤
      ENNReal.ofReal CP * ∫⁻ r in Ioo σ τ, ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r))) := by
  set S := {x : Vec d | Metric.infDist x (frontier U) < h'} with hSdef
  have hSm : MeasurableSet S :=
    (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hFH.mono fun r hr => ?_)
  simp only [Prod.swap_prod_mk]
  have hF2 : IntegrableOn (fun x => F (x, r) ^ 2) U := hr.1.integrable_sq
  have hG2 : IntegrableOn (fun x => euclideanSq (G (x, r))) U :=
    integrable_vecDot (fun i => hr.2.1.eval i) (fun i => hr.2.1.eval i)
  calc ∫⁻ x in U, ENNReal.ofReal (F (x, r) ^ 2 * L.indicator 1 x) ≤
        ∫⁻ x in U, S.indicator (fun x => ENNReal.ofReal (F (x, r) ^ 2)) x := by
        refine lintegral_mono_ae ((ae_restrict_mem hUm).mono fun x hx => ?_)
        by_cases hxL : x ∈ L
        · have hxS : x ∈ S := hL ⟨hx, hxL⟩
          simp [Set.indicator_of_mem hxL, Set.indicator_of_mem hxS]
        · simp [Set.indicator_of_notMem hxL]
    _ = ∫⁻ x in U ∩ S, ENNReal.ofReal (F (x, r) ^ 2) := by
        rw [lintegral_indicator hSm, Measure.restrict_restrict hSm, inter_comm]
    _ = ENNReal.ofReal (∫ x in U ∩ S, F (x, r) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal (hF2.mono_set inter_subset_left)
          (Eventually.of_forall fun x => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (CP * ∫ x in U, euclideanSq (G (x, r))) :=
        ENNReal.ofReal_le_ofReal (hP _ _ hr)
    _ = ENNReal.ofReal CP * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r))) := by
        rw [ENNReal.ofReal_mul hCP, ofReal_integral_eq_lintegral_ofReal hG2
          (Eventually.of_forall fun x => euclideanSq_nonneg_mp _)]

/-- The layer `{dist(·, Uᶜ) ≤ 3h}`. -/
def layerSet (U : Set (Vec d)) (h : ℝ) : Set (Vec d) := {x | Metric.infDist x Uᶜ ≤ 3 * h}

theorem measurableSet_layerSet (U : Set (Vec d)) (h : ℝ) : MeasurableSet (layerSet U h) :=
  (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet

theorem inter_layerSet_subset {U : Set (Vec d)} (hU : IsOpen U) (hne : (Uᶜ).Nonempty) {h : ℝ}
    (hh : 0 < h) : U ∩ layerSet U h ⊆ {x | Metric.infDist x (frontier U) < 4 * h} := by
  rintro x ⟨hx, hxL⟩
  have := infDist_frontier_le_infDist_compl hU hx hne
  have h1 : Metric.infDist x Uᶜ ≤ 3 * h := hxL
  show Metric.infDist x (frontier U) < 4 * h
  linarith

/-- **The layer term vanishes**: `∫∫_{U × S} q 1_{layer} → 0` as `h = 1/(m+1) → 0`. -/
theorem tendsto_lintegral_layer {U : Set (Vec d)} (hU : IsOpen U) (hne : (Uᶜ).Nonempty)
    {S : Set ℝ} (hS : MeasurableSet S) {q : Vec d × ℝ → ℝ} (hq : IntegrableOn q (U ×ˢ S)) :
    Tendsto (fun m : ℕ => ∫⁻ z in U ×ˢ S, ENNReal.ofReal (q z *
      (layerSet U (1 / ((m : ℝ) + 1))).indicator 1 z.1)) atTop (𝓝 0) := by
  have hind : ∀ m : ℕ, Measurable fun z : Vec d × ℝ =>
      (layerSet U (1 / ((m : ℝ) + 1))).indicator (1 : Vec d → ℝ) z.1 := fun m =>
    (measurable_one.indicator (measurableSet_layerSet U _)).comp measurable_fst
  have key := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (U ×ˢ S))
    (F := fun (m : ℕ) z => ENNReal.ofReal (q z *
      (layerSet U (1 / ((m : ℝ) + 1))).indicator 1 z.1)) (f := fun _ => 0)
    (fun z => ENNReal.ofReal |q z|)
    (fun m => (hq.aemeasurable.mul (hind m).aemeasurable).ennreal_ofReal)
    (fun m => Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (by
      by_cases hz : z.1 ∈ layerSet U (1 / ((m : ℝ) + 1))
      · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
        exact le_abs_self _
      · rw [Set.indicator_of_notMem hz, mul_zero]
        exact abs_nonneg _))
    hq.abs.lintegral_lt_top.ne
    ((ae_restrict_mem (hU.measurableSet.prod hS)).mono fun z hz => ?_)
  · simpa using key
  have hpos : 0 < Metric.infDist z.1 Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hz.1
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / Metric.infDist z.1 Uᶜ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  have hm' : 3 / Metric.infDist z.1 Uᶜ < (m : ℝ) + 1 := by
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [div_lt_iff₀ hpos] at hm'
  have hz' : z.1 ∉ layerSet U (1 / ((m : ℝ) + 1)) := by
    show ¬ (Metric.infDist z.1 Uᶜ ≤ 3 * (1 / ((m : ℝ) + 1)))
    rw [not_le, mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  rw [Set.indicator_of_notMem hz', mul_zero, ENNReal.ofReal_zero]

/-- The slice term at a fixed time is a.e. measurable on `U`: it vanishes off the compact
support of `χ_h`, where the slice is in `L²`. -/
theorem aemeasurable_slice_term {U : Set (Vec d)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T)) (n : ℕ) (k : ℝ) {η : Vec d → ℝ}
    (hη : Continuous η) {h : ℝ} (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    AEMeasurable (fun x => ENNReal.ofReal ((η x * layerChi U h x) ^ 2 *
      profile (truncG n) (u.toFun (x, τ) - k))) (volume.restrict U) := by
  set K := tsupport (layerChi U h) with hKdef
  have hK : IsCompact K := layerChi_hasCompactSupport hb hh
  have hKU : K ⊆ U := tsupport_layerChi_subset hh
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have e : (fun x => ENNReal.ofReal ((η x * layerChi U h x) ^ 2 *
      profile (truncG n) (u.toFun (x, τ) - k))) = K.indicator (fun x => ENNReal.ofReal
        ((η x * layerChi U h x) ^ 2 * profile (truncG n) (u.toFun (x, τ) - k))) := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp
  rw [e, aemeasurable_indicator_iff hKm, Measure.restrict_restrict hKm, inter_eq_left.2 hKU]
  have hsl : AEMeasurable (fun x => u.toFun (x, τ)) (volume.restrict K) :=
    (u.sliceL2loc τ hτ K hK hKU).aestronglyMeasurable.aemeasurable
  have hχ : Continuous (layerChi U h) :=
    (layerChi_contDiff hU.measurableSet hh).continuous
  exact ((((hη.mul hχ).pow 2).aemeasurable).mul
    ((profile_contDiff (truncG_continuous n)).continuous.measurable.comp_aemeasurable
      (hsl.sub_const k))).ennreal_ofReal

theorem integrableOn_energyDensity (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T)) {J : Set ℝ} (hJ : J ⊆ Icc 0 T) :
    IntegrableOn (energyDensity a u) (U ×ˢ J) := by
  have hμ : volume.restrict (U ×ˢ J) ≤ volume.restrict (U ×ˢ Icc 0 T) :=
    Measure.restrict_mono (prod_mono subset_rfl hJ) le_rfl
  exact integrable_vecDot (fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμ)
    (fun i => (u.gradMemL2 i).mono_measure hμ)

theorem measurable_ind_pos : Measurable fun s : ℝ => if 0 < s then (1 : ℝ) else 0 :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_ind_pos_two : Measurable fun s : ℝ => if 0 < s then (2 : ℝ) else 0 :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem ind_pos_nonneg (s : ℝ) : 0 ≤ (if 0 < s then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

/-- **The Caccioppoli inequality between two times, up to the lateral boundary.** For `u` a
solution in `U × [0, T]`, a smooth `η` (whose support may cross `∂U`), and `F` with
`F(·, r) ∈ H¹₀(U)` dominating `η² (u - k)₊`:
`∫_U η²(u(τ) - k)₊² + ∫∫ 2·1_{u>k} η² ∇u·a∇u ≤
  ∫_U η²(u(σ) - k)₊² + ∫∫ (½ 1_{u>k} η² ∇u·a∇u + 8Λ (u - k)₊² |∇η|²)`. -/
theorem caccioppoli_lintegral_le (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {T : ℝ}
    (u : PDE.ParH1Function U (Icc 0 T)) (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0))
    (k : ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ)
    (hτ : τ ≤ T) {F : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d}
    (hFH : ∀ᵐ r ∂(volume.restrict (Ioo σ τ)), H01 U (fun x => F (x, r)) (fun x => G (x, r)))
    (hG : ∫⁻ r in Ioo σ τ, ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r))) ≠ ⊤)
    (hFdom : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo σ τ)),
      η z.1 ^ 2 * max (u.toFun z - k) 0 ≤ |F z|) :
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 2 else 0) *
        η z.1 ^ 2 * energyDensity a u z) ≤
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (1 / 2 * η z.1 ^ 2 *
        (if 0 < u.toFun z - k then 1 else 0) * energyDensity a u z +
        8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
  have hU : IsOpen U := hUL.1
  have hUm := hU.measurableSet
  have hne : (Uᶜ).Nonempty := by
    have : Nontrivial (Vec d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
    rw [hc] at hb
    exact NormedSpace.unbounded_univ ℝ (Vec d) hb
  obtain ⟨CP, h₀, hCP, hh₀, hP⟩ := exists_layerPoincare hd hUL hb
  obtain ⟨Cχ, hCχ, hχb⟩ := exists_norm_grad_layerChi_le (d := d)
  have hIcc : Ioo σ τ ⊆ Icc 0 T := fun r hr => ⟨(hσ.trans hr.1).le, hr.2.le.trans hτ⟩
  have hq : IntegrableOn (energyDensity a u) (U ×ˢ Ioo σ τ) :=
    integrableOn_energyDensity hΛ a u hIcc
  have hq0 : ∀ z, 0 ≤ energyDensity a u z := fun z => vecDot_flux_grad_nonneg a u z
  have hμle : volume.restrict (U ×ˢ Ioo σ τ) ≤ volume.restrict (U ×ˢ Icc 0 T) :=
    Measure.restrict_mono (prod_mono subset_rfl hIcc) le_rfl
  have hum : AEMeasurable u.toFun (volume.restrict (U ×ˢ Ioo σ τ)) :=
    (u.memL2.aestronglyMeasurable.mono_measure hμle).aemeasurable
  have hηc : Continuous η := hη.continuous
  have hgη : Continuous fun x => euclideanNorm (PDE.spaceGradC1 η x) :=
    continuous_euclideanNorm.comp
      (continuous_pi fun i => continuous_spaceGradC1 (hη.of_le (by simp)) i)
  have hAm : AEMeasurable (fun z => ENNReal.ofReal (1 / 2 * η z.1 ^ 2 *
      (if 0 < u.toFun z - k then 1 else 0) * energyDensity a u z +
      8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2))
      (volume.restrict (U ×ˢ Ioo σ τ)) :=
    (((((aemeasurable_const.mul ((hηc.comp continuous_fst).aemeasurable.pow_const 2)).mul
      (measurable_ind_pos.comp_aemeasurable (hum.sub_const k))).mul hq.aemeasurable).add
      ((aemeasurable_const.mul (((hum.sub_const k).max aemeasurable_const).pow_const 2)).mul
        ((hgη.comp continuous_fst).aemeasurable.pow_const 2)))).ennreal_ofReal
  have hτI : τ ∈ Icc 0 T := ⟨(hσ.trans hστ).le, hτ⟩
  -- Fatou on the left
  have hX : (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2)) ≤
      liminf (fun m : ℕ => ∫⁻ x in U,
        ENNReal.ofReal ((η x * layerChi U (1 / ((m : ℝ) + 1)) x) ^ 2 *
          profile (truncG m) (u.toFun (x, τ) - k))) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ((ae_restrict_mem hUm).mono fun x hx => ?_)))
      (lintegral_liminf_le' fun m => aemeasurable_slice_term hU hb u m k hηc (by positivity) hτI)
    have h1 := ((tendsto_const_nhds (x := η x)).mul (tendsto_layerChi hU hne hx)).pow 2
    have h2 := ENNReal.tendsto_ofReal (h1.mul (tendsto_profile_truncG (u.toFun (x, τ) - k)))
    rw [mul_one] at h2
    exact h2.liminf_eq.symm
  have hY : (∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal ((if 0 < u.toFun z - k then 2 else 0) *
        η z.1 ^ 2 * energyDensity a u z)) ≤
      liminf (fun m : ℕ => ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (truncG m (u.toFun z - k) *
        (η z.1 * layerChi U (1 / ((m : ℝ) + 1)) z.1) ^ 2 * energyDensity a u z)) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae
      ((ae_restrict_mem (hUm.prod measurableSet_Ioo)).mono fun z hz => ?_)))
      (lintegral_liminf_le' fun m => ?_)
    · have h1 := ((tendsto_const_nhds (x := η z.1)).mul (tendsto_layerChi hU hne hz.1)).pow 2
      have h2 := ENNReal.tendsto_ofReal (((tendsto_truncG (u.toFun z - k)).mul h1).mul
        (tendsto_const_nhds (x := energyDensity a u z)))
      rw [mul_one] at h2
      exact h2.liminf_eq.symm
    · exact ((((truncG_continuous m).measurable.comp_aemeasurable (hum.sub_const k)).mul
        ((((hηc.mul (layerChi_contDiff hUm (by positivity)).continuous).pow 2).comp
          continuous_fst).aemeasurable)).mul hq.aemeasurable).ennreal_ofReal
  -- the bound along the sequence, up to `ε`
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  refine add_le_of_le_liminf (ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.coe_ne_top⟩) hX hY ?_
  set KGr := (∫⁻ r in Ioo σ τ, ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r)))).toReal
    with hKGr
  have hKG0 : 0 ≤ KGr := ENNReal.toReal_nonneg
  have hεr : (0 : ℝ) < ε := hε
  set δ : ℝ := (ε : ℝ) / (2 * (16 * CP * KGr + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδb : 16 * CP * δ * KGr ≤ (ε : ℝ) / 2 := by
    have e : δ * (2 * (16 * CP * KGr + 1)) = ε := by
      rw [hδdef]; field_simp
    nlinarith [mul_nonneg hCP.le hKG0]
  set K : ℝ := 4 * Λ * Cχ ^ 2 / δ with hKdef
  have hK : 0 ≤ K := by positivity
  -- the vanishing layer term
  have hZ := ENNReal.Tendsto.const_mul (tendsto_lintegral_layer hU hne measurableSet_Ioo hq)
    (Or.inr (ENNReal.ofReal_ne_top (r := K)))
  rw [mul_zero] at hZ
  have hZev := (tendsto_order.1 hZ).2 (ENNReal.ofReal ((ε : ℝ) / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hhev : ∀ᶠ m : ℕ in atTop, 4 * (1 / ((m : ℝ) + 1)) ≤ h₀ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / h₀)
    filter_upwards [eventually_ge_atTop N] with m hm
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hh₀] at hN
    nlinarith
  filter_upwards [hZev, hhev] with m hmZ hm4
  set h : ℝ := 1 / ((m : ℝ) + 1) with hhdef
  have hh : 0 < h := by positivity
  have hmain := trunc_lintegral_le hΛ a hU hb u hu m k hη hh hσ hστ hτ
  refine hmain.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  -- split the cutoff term
  have hpt : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo σ τ)),
      ENNReal.ofReal (cutoffRHS a u k η (layerChi U h) z) ≤
        ENNReal.ofReal (1 / 2 * η z.1 ^ 2 * (if 0 < u.toFun z - k then 1 else 0) *
          energyDensity a u z + 8 * Λ * max (u.toFun z - k) 0 ^ 2 *
            euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) +
        (ENNReal.ofReal (δ / h ^ 2 * (F z ^ 2 * (layerSet U h).indicator 1 z.1)) +
          ENNReal.ofReal (K * (energyDensity a u z * (layerSet U h).indicator 1 z.1))) := by
    filter_upwards [hFdom] with z hz
    have hA0 : 0 ≤ 1 / 2 * η z.1 ^ 2 * (if 0 < u.toFun z - k then 1 else 0) *
        energyDensity a u z + 8 * Λ * max (u.toFun z - k) 0 ^ 2 *
          euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 := by
      have := ind_pos_nonneg (u.toFun z - k)
      have := hq0 z
      have : (0 : ℝ) ≤ Λ := by linarith
      positivity
    have hT3 : 4 * Real.sqrt Λ * η z.1 ^ 2 * max (u.toFun z - k) 0 *
        Real.sqrt (energyDensity a u z) * euclideanNorm (PDE.spaceGradC1 (layerChi U h) z.1) ≤
        δ / h ^ 2 * (F z ^ 2 * (layerSet U h).indicator 1 z.1) +
          K * (energyDensity a u z * (layerSet U h).indicator 1 z.1) := by
      by_cases hzL : z.1 ∈ layerSet U h
      · rw [Set.indicator_of_mem hzL, Pi.one_apply, mul_one, mul_one]
        exact layer_term_le (by linarith) hh hδ (hq0 z) (Real.sqrt_nonneg _)
          (hχb U hUm h hh z.1) hz
      · have hgt : 3 * h < Metric.infDist z.1 Uᶜ := by
          have := hzL
          rw [show layerSet U h = {x | Metric.infDist x Uᶜ ≤ 3 * h} from rfl] at this
          exact lt_of_not_ge this
        rw [norm_grad_layerChi_eq_zero hh hgt, Set.indicator_of_notMem hzL]
        simp
    have hX0 : 0 ≤ δ / h ^ 2 * (F z ^ 2 * (layerSet U h).indicator 1 z.1) := by
      have : 0 ≤ (layerSet U h).indicator (1 : Vec d → ℝ) z.1 :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      positivity
    have hY0 : 0 ≤ K * (energyDensity a u z * (layerSet U h).indicator 1 z.1) := by
      have : 0 ≤ (layerSet U h).indicator (1 : Vec d → ℝ) z.1 :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have := hq0 z
      positivity
    rw [← ENNReal.ofReal_add hX0 hY0, ← ENNReal.ofReal_add hA0 (add_nonneg hX0 hY0)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [cutoffRHS]
    linarith
  have hYm : AEMeasurable (fun z => ENNReal.ofReal (K * (energyDensity a u z *
      (layerSet U h).indicator 1 z.1))) (volume.restrict (U ×ˢ Ioo σ τ)) :=
    (aemeasurable_const.mul (hq.aemeasurable.mul (((measurable_const.indicator
      (measurableSet_layerSet U h)).comp measurable_fst).aemeasurable))).ennreal_ofReal
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' hAm, lintegral_add_right' _ hYm]
  rw [show ((ε : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
      ENNReal.ofReal_coe_nnreal]]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · -- the Poincaré part
    have hlay := layer_sq_lintegral_le hUm (CP := CP * (4 * h) ^ 2) (h' := 4 * h) (by positivity)
      (inter_layerSet_subset hU hne hh) (fun f g hfg => hP f g hfg (4 * h) (by positivity) hm4)
      hFH
    calc ∫⁻ z in U ×ˢ Ioo σ τ,
          ENNReal.ofReal (δ / h ^ 2 * (F z ^ 2 * (layerSet U h).indicator 1 z.1))
        = ENNReal.ofReal (δ / h ^ 2) * ∫⁻ z in U ×ˢ Ioo σ τ,
            ENNReal.ofReal (F z ^ 2 * (layerSet U h).indicator 1 z.1) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (δ / h ^ 2) * (ENNReal.ofReal (CP * (4 * h) ^ 2) *
            ∫⁻ r in Ioo σ τ, ∫⁻ x in U, ENNReal.ofReal (euclideanSq (G (x, r)))) :=
          by gcongr
      _ = ENNReal.ofReal (16 * CP * δ * KGr) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hG,
            ← ENNReal.ofReal_mul (by positivity), ← hKGr]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := ENNReal.ofReal_le_ofReal hδb
  · calc ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (K * (energyDensity a u z *
          (layerSet U h).indicator 1 z.1))
        = ENNReal.ofReal K * ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (energyDensity a u z *
            (layerSet U h).indicator 1 z.1) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_mul hK]
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := hmZ.le

end E3

end QSH
