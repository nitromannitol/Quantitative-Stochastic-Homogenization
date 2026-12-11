import QuantitativeStochasticHomogenization.AppE.PropositionE3Lattice
import QuantitativeStochasticHomogenization.AppE.LemmaE7Steps
import QuantitativeStochasticHomogenization.AppE.LayerPoincare
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff

/-!
# Proposition E.3: the energy inequality for `(u - k)₊` up to the lateral boundary

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: proved in
the book by "the parabolic De Giorgi–Nash–Moser theory, see Nash [110] and Moser [100, 101]". Near
the lateral boundary the De Giorgi argument works with `(u - k)₊` for levels `k` above the boundary
values `ψ`, extended by zero outside `U`. This file proves the energy (Caccioppoli) inequality for
these truncations, with a spatial cutoff `η` whose support may cross `∂U`.

The renormalized slab identity of the library (`MaximumPrinciple.moment_slab_identity`) needs a
cutoff with compact support in `U`; it is applied with `η χ_h`, where `χ_h = 1 - η_h` and `η_h`
is the boundary layer cutoff of (6.41) (`boundaryLayerCutoff`), and with smooth convex profiles
`P_n = profile (truncG n)` of `s ↦ s₊²`. The term carrying `∇χ_h` lives in the layer
`{dist(·, Uᶜ) ≤ 3h}`; there `(u - k)₊ ≤ |u - ψ|` with `u - ψ ∈ H¹₀(U)`, and the layer Poincaré
inequality (`exists_layerPoincare`) makes this term vanish as `h → 0` (next step, not in this file).

* `truncG`, `levelProfile`: `P_n'' = g_n ∈ [0, 2]`, `g_n = 0` on `(-∞, 0]`, `g_n → 2·1_{s>0}`,
  `P_n ≤ s₊²`, `P_n → s₊²`; `levelProfile n k = P_n(· - k) - P_n(-k)`.
* `moment_sub_eq`: the slab identity between two positive times.
* `trunc_moment_le`, `trunc_lintegral_le_cutoff`: the identity with `F = levelProfile n k`, split
  into the `F''` term and the cutoff term.
* `layerChi`: `χ_h = 1 - η_h`; `infDist_frontier_le_infDist_compl`, `fderiv_layerChi_eq_zero`.
* `abs_vecDot_flux_le`, `abs_flux_cutoff_sq_le`, `abs_cutoff_term_le`: Cauchy–Schwarz and Young.
* `trunc_lintegral_le`: the inequality at fixed `n` and `h`, with `ζ = η χ_h`:
  `∫ ζ² P_n(u(τ) - k) + ∫∫ g_n(u - k) ζ² ∇u·a∇u ≤ ∫ η² (u(σ) - k)₊² + ∫∫ cutoffRHS`.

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

/-! ## The profiles `P_n` of `s₊²` -/

/-- `g_n(s) = min (g^{sq}_n(s), 2 min(1, (n+1) s)₊)`: `0` for `s ≤ 0`, `2` on `[1/(n+1), n]`,
between `0` and `2`. -/
def truncG (n : ℕ) (s : ℝ) : ℝ := min (gSq n s) (2 * max 0 (min 1 (((n : ℝ) + 1) * s)))

theorem truncG_continuous (n : ℕ) : Continuous (truncG n) := by
  unfold truncG
  exact (gSq_continuous _).min (continuous_const.mul (continuous_const.max
    (continuous_const.min (continuous_const.mul continuous_id))))

theorem truncG_nonneg (n : ℕ) (s : ℝ) : 0 ≤ truncG n s :=
  le_min (gSq_nonneg _ _) (by positivity)

theorem truncG_le_two (n : ℕ) (s : ℝ) : truncG n s ≤ 2 :=
  (min_le_left _ _).trans (gSq_le_two _ _)

theorem truncG_le_gSq (n : ℕ) (s : ℝ) : truncG n s ≤ gSq n s := min_le_left _ _

theorem truncG_eq_zero {n : ℕ} {s : ℝ} (hs : s ≤ 0) : truncG n s = 0 := by
  have h1 : min 1 (((n : ℝ) + 1) * s) ≤ 0 :=
    (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
  unfold truncG
  rw [max_eq_left h1, mul_zero]
  exact min_eq_right (gSq_nonneg _ _)

theorem tendsto_truncG (s : ℝ) :
    Tendsto (fun n : ℕ => truncG n s) atTop (𝓝 (if 0 < s then 2 else 0)) := by
  split_ifs with hs
  · obtain ⟨N, hN⟩ := exists_nat_ge (max |s| (1 / s))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : max |s| (1 / s) ≤ n := hN.trans (by exact_mod_cast hn)
    have h1 : |s| ≤ (n : ℝ) := (le_max_left _ _).trans hn'
    have h2 : 1 ≤ ((n : ℝ) + 1) * s := by
      have : 1 / s ≤ (n : ℝ) := (le_max_right _ _).trans hn'
      rw [div_le_iff₀ hs] at this
      nlinarith
    unfold truncG
    rw [gSq_eq_two h1, min_eq_left h2, max_eq_right zero_le_one, mul_one, min_self]
  · exact tendsto_const_nhds.congr fun n => (truncG_eq_zero (not_lt.1 hs)).symm

theorem prof1_truncG_eq_zero {n : ℕ} {r : ℝ} (hr : r ≤ 0) : prof1 (truncG n) r = 0 := by
  unfold prof1
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => truncG_eq_zero ?_]
  · simp
  · rw [uIcc_of_ge hr] at hs; exact hs.2

theorem prof1_truncG_nonneg (n : ℕ) (r : ℝ) : 0 ≤ prof1 (truncG n) r := by
  rcases le_total 0 r with hr | hr
  · exact prof1_nonneg (truncG_nonneg n) hr
  · rw [prof1_truncG_eq_zero hr]

theorem prof1_truncG_le (n : ℕ) (r : ℝ) : prof1 (truncG n) r ≤ 2 * max r 0 := by
  rcases le_total 0 r with hr | hr
  · have := abs_prof1_le (truncG_nonneg n) (truncG_le_two n) r
    rw [abs_of_nonneg (prof1_truncG_nonneg n r), abs_of_nonneg hr] at this
    rwa [max_eq_left hr]
  · rw [prof1_truncG_eq_zero hr, max_eq_right hr]; norm_num

theorem abs_prof1_truncG_le_bound (n : ℕ) (r : ℝ) : |prof1 (truncG n) r| ≤ 2 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (prof1_truncG_nonneg n r)]
  rcases le_total 0 r with hr | hr
  · have hle : prof1 (truncG n) r ≤ prof1 (gSq n) r :=
      intervalIntegral.integral_mono_on hr ((truncG_continuous n).intervalIntegrable _ _)
        ((gSq_continuous _).intervalIntegrable _ _) fun s _ => truncG_le_gSq n s
    exact hle.trans ((le_abs_self _).trans (abs_prof1_gSq_le_bound n.cast_nonneg r))
  · rw [prof1_truncG_eq_zero hr]; positivity

theorem profile_truncG_eq_zero {n : ℕ} {x : ℝ} (hx : x ≤ 0) : profile (truncG n) x = 0 := by
  unfold profile
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr =>
    prof1_truncG_eq_zero ?_]
  · simp
  · rw [uIcc_of_ge hx] at hr; exact hr.2

theorem profile_truncG_le (n : ℕ) (x : ℝ) : profile (truncG n) x ≤ max x 0 ^ 2 := by
  rcases le_total 0 x with hx | hx
  · have := profile_le_sq (truncG_continuous n) (truncG_nonneg n) (truncG_le_two n) x
    rw [max_eq_left hx]; linarith
  · rw [profile_truncG_eq_zero hx]; positivity

theorem tendsto_prof1_truncG (r : ℝ) :
    Tendsto (fun n : ℕ => prof1 (truncG n) r) atTop (𝓝 (2 * max r 0)) := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right hr, mul_zero]
    exact tendsto_const_nhds.congr fun n => (prof1_truncG_eq_zero hr).symm
  · have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := r) (l := atTop) (F := fun n : ℕ => truncG n)
      (f := fun s => if 0 < s then (2 : ℝ) else 0) (fun _ => 2)
      (Eventually.of_forall fun n => (truncG_continuous n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncG_nonneg n s)]; exact truncG_le_two n s)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ => tendsto_truncG s)
    have e : ∫ s in (0 : ℝ)..r, (if 0 < s then (2 : ℝ) else 0) = 2 * max r 0 := by
      rw [max_eq_left hr, intervalIntegral.integral_of_le hr,
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (2 : ℝ)) fun s hs => by
          simp [hs.1]]
      simp [hr, mul_comm]
    rw [← e]
    exact h

theorem tendsto_profile_truncG (x : ℝ) :
    Tendsto (fun n : ℕ => profile (truncG n) x) atTop (𝓝 (max x 0 ^ 2)) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    simpa using tendsto_const_nhds.congr fun n => (profile_truncG_eq_zero (n := n) hx).symm
  · have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := x) (l := atTop) (F := fun n : ℕ => prof1 (truncG n))
      (f := fun r => 2 * max r 0) (fun _ => 2 * x)
      (Eventually.of_forall fun n => (prof1_continuous (truncG_continuous n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun r hr => by
        rw [uIoc_of_le hx] at hr
        rw [Real.norm_eq_abs, abs_of_nonneg (prof1_truncG_nonneg n r)]
        refine (prof1_truncG_le n r).trans ?_
        rw [max_eq_left (le_of_lt hr.1)]; linarith [hr.2])
      intervalIntegrable_const
      (Eventually.of_forall fun r _ => tendsto_prof1_truncG r)
    have e : ∫ r in (0 : ℝ)..x, 2 * max r 0 = max x 0 ^ 2 := by
      rw [max_eq_left hx, intervalIntegral.integral_of_le hx,
        setIntegral_congr_fun measurableSet_Ioc (g := fun r => 2 * r) fun r hr => by
          simp only [max_eq_left (le_of_lt hr.1)],
        ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [← e]
    exact h

/-- The profile at level `k`, shifted to vanish at `0`: `F(s) = P_n(s - k) - P_n(-k)`. -/
def levelProfile (n : ℕ) (k s : ℝ) : ℝ := profile (truncG n) (s - k) - profile (truncG n) (-k)

theorem levelProfile_hasDerivAt (n : ℕ) (k s : ℝ) :
    HasDerivAt (levelProfile n k) (prof1 (truncG n) (s - k)) s := by
  have h := (profile_hasDerivAt (truncG_continuous n) (s - k)).comp s
    ((hasDerivAt_id s).sub_const k)
  unfold levelProfile
  simpa using h.sub_const (profile (truncG n) (-k))

theorem deriv_levelProfile (n : ℕ) (k : ℝ) :
    deriv (levelProfile n k) = fun s => prof1 (truncG n) (s - k) :=
  funext fun s => (levelProfile_hasDerivAt n k s).deriv

theorem deriv_deriv_levelProfile (n : ℕ) (k : ℝ) :
    deriv (deriv (levelProfile n k)) = fun s => truncG n (s - k) := by
  rw [deriv_levelProfile]
  funext s
  have h := (prof1_hasDerivAt (truncG_continuous n) (s - k)).comp s ((hasDerivAt_id s).sub_const k)
  rw [show (fun s => prof1 (truncG n) (s - k)) = prof1 (truncG n) ∘ fun x => id x - k from rfl,
    h.deriv, mul_one]

theorem levelProfile_contDiff (n : ℕ) (k : ℝ) : ContDiff ℝ 2 (levelProfile n k) := by
  unfold levelProfile
  exact ((profile_contDiff (truncG_continuous n)).comp (contDiff_id.sub contDiff_const)).sub
    contDiff_const

theorem levelProfile_zero (n : ℕ) (k : ℝ) : levelProfile n k 0 = 0 := by
  simp [levelProfile]

theorem levelProfile_lipschitz (n : ℕ) (k : ℝ) :
    LipschitzWith ⟨2 * ((n : ℝ) + 1), by positivity⟩ (levelProfile n k) :=
  lipschitzWith_of_nnnorm_deriv_le (fun s => (levelProfile_hasDerivAt n k s).differentiableAt)
    fun s => by
      rw [deriv_levelProfile]
      refine NNReal.coe_le_coe.1 ?_
      rw [coe_nnnorm, Real.norm_eq_abs]
      exact abs_prof1_truncG_le_bound n (s - k)

/-! ## The slab identity between two times -/

/-- **The renormalized slab identity between `σ` and `τ`**, `0 < σ < τ ≤ T`: the difference of the
identities of `moment_slab_identity` from `0` to `τ` and from `0` to `σ`. -/
theorem moment_sub_eq (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C)
    (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ)
    (hτ : τ ≤ T) :
    moment u F (fun x => ζ x ^ 2) σ - moment u F (fun x => ζ x ^ 2) τ =
      ∫ r in Ioo σ τ, ∫ x in U, remainder a u F (fun x => ζ x ^ 2) (x, r) := by
  have hτI : τ ∈ Icc 0 T := ⟨(hσ.trans hστ).le, hτ⟩
  have hσI : σ ∈ Icc 0 T := ⟨hσ.le, hστ.le.trans hτ⟩
  have h1 := moment_slab_identity hΛ a hU hUfin u hu hF hFL hF0 hF' hF'' hζ hζc hζU hτI
    (hσ.trans hστ)
  have h2 := moment_slab_identity hΛ a hU hUfin u hu hF hFL hF0 hF' hF'' hζ hζc hζU hσI hσ
  have hξ : ContDiff ℝ 1 (fun x => ζ x ^ 2) := hζ.pow 2
  have hξc : HasCompactSupport (fun x => ζ x ^ 2) :=
    hζc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hrem := integrableOn_remainder hΛ a hUfin u hF hF' hF'' hξ hξc hτ
  have hg : IntegrableOn (fun r => ∫ x in U, remainder a u F (fun x => ζ x ^ 2) (x, r))
      (Ioc 0 τ) := (PDE.Parabolic.WeakSlice.integral_prod_slices hrem).1
  have hsplit : Ioo 0 τ = Ioo 0 σ ∪ Ico σ τ := (Ioo_union_Ico_eq_Ioo hσ hστ.le).symm
  have hunion := setIntegral_union
    (Set.disjoint_left.2 fun _ h1 h2 => absurd h2.1 (not_le.2 h1.2)) measurableSet_Ico
    (hg.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hστ.le)))
    (hg.mono_set (fun r hr => ⟨hσ.trans_le hr.1, hr.2.le⟩))
  rw [← hsplit] at hunion
  rw [integral_Ico_eq_integral_Ioo] at hunion
  linarith

/-! ## The inequality at a fixed profile and cutoff -/

/-- The energy density `∇u·a∇u`. -/
def energyDensity (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (z : Vec d × ℝ) : ℝ :=
  PDE.vecDot (flux a u z) (u.grad z)

/-- **The truncated energy inequality at a fixed profile `P_n` and cutoff `ζ` with compact support
in `U`**, `0 < σ < τ ≤ T`:
`∫_U ζ² F(u(τ)) + ∫∫ g_n(u - k) ζ² ∇u·a∇u ≤ ∫_U ζ² F(u(σ)) + ∫∫ |F'(u) a∇u·∇(ζ²)|`,
`F = levelProfile n k`: the slab identity, split into its two terms. -/
theorem trunc_moment_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) (n : ℕ) (k : ℝ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) (hτ : τ ≤ T) :
    (moment u (levelProfile n k) (fun x => ζ x ^ 2) τ +
        ∫ z in U ×ˢ Ioo σ τ, truncG n (u.toFun z - k) * ζ z.1 ^ 2 * energyDensity a u z ≤
      moment u (levelProfile n k) (fun x => ζ x ^ 2) σ +
        ∫ z in U ×ˢ Ioo σ τ, |prof1 (truncG n) (u.toFun z - k) *
          PDE.vecDot (flux a u z) (PDE.spaceGradC1 (fun x => ζ x ^ 2) z.1)|) ∧
    Integrable (fun z => truncG n (u.toFun z - k) * ζ z.1 ^ 2 * energyDensity a u z)
      (volume.restrict (U ×ˢ Ioo σ τ)) ∧
    Integrable (fun z => prof1 (truncG n) (u.toFun z - k) *
      PDE.vecDot (flux a u z) (PDE.spaceGradC1 (fun x => ζ x ^ 2) z.1))
      (volume.restrict (U ×ˢ Ioo σ τ)) := by
  set F := levelProfile n k with hFdef
  set ξ : Vec d → ℝ := fun x => ζ x ^ 2 with hξdef
  have hF := levelProfile_contDiff n k
  have hFL := levelProfile_lipschitz n k
  have hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C :=
    ⟨⟨2 * ((n : ℝ) + 1), by positivity⟩, fun s => by
      rw [hFdef, deriv_levelProfile]; exact abs_prof1_truncG_le_bound n _⟩
  have hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C :=
    ⟨2, fun s => by
      rw [hFdef, deriv_deriv_levelProfile, abs_of_nonneg (truncG_nonneg n _)]
      exact_mod_cast truncG_le_two n _⟩
  have hid := moment_sub_eq hΛ a hU hUfin u hu hF hFL (levelProfile_zero n k) hF' hF'' hζ hζc hζU
    hσ hστ hτ
  have hξ : ContDiff ℝ 1 ξ := hζ.pow 2
  have hξc : HasCompactSupport ξ := hζc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hrem := integrableOn_remainder hΛ a hUfin u hF hF' hF'' hξ hξc hτ
  have hsub : U ×ˢ Ioo σ τ ⊆ U ×ˢ Ioc 0 τ :=
    prod_mono subset_rfl fun r hr => ⟨hσ.trans hr.1, hr.2.le⟩
  have hremS : IntegrableOn (remainder a u F ξ) (U ×ˢ Ioo σ τ) := hrem.mono_set hsub
  -- the first term is integrable
  set μ := volume.restrict (U ×ˢ Ioo σ τ) with hμ
  have hμle : μ ≤ volume.restrict (U ×ˢ Icc 0 T) :=
    Measure.restrict_mono (hsub.trans (prod_mono subset_rfl
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ)))) le_rfl
  obtain ⟨Cξ, hCξ⟩ := hξ.continuous.bounded_above_of_compact_support hξc
  have hq : Integrable (energyDensity a u) μ :=
    integrable_vecDot (fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμle)
      (fun i => (u.gradMemL2 i).mono_measure hμle)
  have ht1 : Integrable
      (fun z => truncG n (u.toFun z - k) * ζ z.1 ^ 2 * energyDensity a u z) μ := by
    refine hq.bdd_mul (c := 2 * Cξ)
      ((((truncG_continuous n).comp_aestronglyMeasurable
        ((u.memL2.aestronglyMeasurable.mono_measure hμle).sub aestronglyMeasurable_const))).mul
        ((hξ.continuous.comp continuous_fst).aestronglyMeasurable))
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (truncG_nonneg n _)]
    exact mul_le_mul (truncG_le_two n _) (hCξ z.1) (norm_nonneg _) zero_le_two
  have hrem_eq : ∀ z, remainder a u F ξ z = truncG n (u.toFun z - k) * ζ z.1 ^ 2 *
      energyDensity a u z + prof1 (truncG n) (u.toFun z - k) *
        PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1) := by
    intro z
    simp only [remainder, hFdef, hξdef]
    rw [deriv_deriv_levelProfile, deriv_levelProfile]
    rfl
  have ht2 : Integrable (fun z => prof1 (truncG n) (u.toFun z - k) *
      PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1)) μ := by
    have h := (hremS : Integrable _ μ).sub ht1
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, hrem_eq z]
    ring
  have hprod : ∫ r in Ioo σ τ, ∫ x in U, remainder a u F ξ (x, r) =
      ∫ z in U ×ˢ Ioo σ τ, remainder a u F ξ z :=
    ((PDE.Parabolic.WeakSlice.integral_prod_slices hremS).2).symm
  have hsplit : ∫ z in U ×ˢ Ioo σ τ, remainder a u F ξ z =
      (∫ z in U ×ˢ Ioo σ τ, truncG n (u.toFun z - k) * ζ z.1 ^ 2 * energyDensity a u z) +
        ∫ z in U ×ˢ Ioo σ τ, prof1 (truncG n) (u.toFun z - k) *
          PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1) := by
    rw [← integral_add ht1 ht2]
    exact integral_congr_ae (Eventually.of_forall hrem_eq)
  have habs : -(∫ z in U ×ˢ Ioo σ τ, prof1 (truncG n) (u.toFun z - k) *
      PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1)) ≤
      ∫ z in U ×ˢ Ioo σ τ, |prof1 (truncG n) (u.toFun z - k) *
        PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1)| := by
    rw [← integral_neg]
    exact integral_mono ht2.neg ht2.abs fun z => neg_le_abs _
  rw [hprod, hsplit] at hid
  exact ⟨by linarith, ht1, ht2⟩

/-! ## The boundary layer -/

/-- For `x ∈ U` open, the distance to the frontier of `U` is at most the distance to `Uᶜ`: the
segment from `x` to a point of `Uᶜ` meets the frontier. -/
theorem infDist_frontier_le_infDist_compl {U : Set (Vec d)} (hU : IsOpen U) {x : Vec d}
    (hx : x ∈ U) (hne : (Uᶜ).Nonempty) :
    Metric.infDist x (frontier U) ≤ Metric.infDist x Uᶜ := by
  refine (Metric.le_infDist hne).2 fun y hy => ?_
  have hS : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have hfr : (segment ℝ x y ∩ frontier U).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hsub : segment ℝ x y ⊆ U ∪ (closure U)ᶜ := by
      intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · refine Or.inr fun hzc => ?_
        rw [closure_eq_self_union_frontier] at hzc
        rcases hzc with h | h
        · exact hzU h
        · exact (eq_empty_iff_forall_notMem.1 hcon) z ⟨hz, h⟩
    have hdisj : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
    have h := hS.subset_left_of_subset_union hU isClosed_closure.isOpen_compl hdisj hsub
      ⟨x, left_mem_segment ℝ x y, hx⟩
    exact hy (h (right_mem_segment ℝ x y))
  obtain ⟨z, hzS, hzF⟩ := hfr
  have h1 : Metric.infDist x (frontier U) ≤ dist x z := Metric.infDist_le_dist_of_mem hzF
  have h2 := dist_add_dist_of_mem_segment hzS
  linarith [dist_nonneg (x := z) (y := y)]

/-- The interior cutoff `χ_h = 1 - η_h` of `U`, with `η_h` the boundary layer cutoff of (6.41):
`χ_h = 1` where `dist(·, Uᶜ) ≥ 3h`, `0` where `dist(·, Uᶜ) < h`. -/
def layerChi (U : Set (Vec d)) (h : ℝ) (x : Vec d) : ℝ := 1 - boundaryLayerCutoff U h x

section LayerChi

variable {U : Set (Vec d)} {h : ℝ}

theorem layerChi_contDiff (hU : MeasurableSet U) (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (layerChi U h) :=
  contDiff_const.sub (contDiff_boundaryLayerCutoff hU hh)

theorem layerChi_hasCompactSupport (hb : Bornology.IsBounded U) (hh : 0 < h) :
    HasCompactSupport (layerChi U h) :=
  hasCompactSupport_one_sub_boundaryLayerCutoff hb hh

theorem tsupport_layerChi_subset (hh : 0 < h) : tsupport (layerChi U h) ⊆ U :=
  tsupport_one_sub_boundaryLayerCutoff_subset hh

theorem layerChi_nonneg (hU : MeasurableSet U) (hh : 0 < h) (x : Vec d) : 0 ≤ layerChi U h x :=
  sub_nonneg.2 (boundaryLayerCutoff_le_one hU hh x)

theorem layerChi_le_one (hh : 0 < h) (x : Vec d) : layerChi U h x ≤ 1 :=
  sub_le_self _ (boundaryLayerCutoff_nonneg hh x)

theorem layerChi_eq_one (hh : 0 < h) {x : Vec d} (hx : 3 * h ≤ Metric.infDist x Uᶜ) :
    layerChi U h x = 1 := by
  rw [layerChi, boundaryLayerCutoff_eq_zero_of_le_infDist hh hx, sub_zero]

/-- `χ_h → 1` on `U` as `h → 0`. -/
theorem tendsto_layerChi (hU : IsOpen U) (hne : (Uᶜ).Nonempty) {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun m : ℕ => layerChi U (1 / ((m : ℝ) + 1)) x) atTop (𝓝 1) := by
  have hpos : 0 < Metric.infDist x Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / Metric.infDist x Uᶜ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  refine (layerChi_eq_one (by positivity) ?_).symm
  have hm' : 3 / Metric.infDist x Uᶜ < (m : ℝ) + 1 := by
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [div_lt_iff₀ hpos] at hm'
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- The gradient of `χ_h` vanishes where `dist(·, Uᶜ) > 3h`. -/
theorem fderiv_layerChi_eq_zero (hh : 0 < h) {x : Vec d} (hx : 3 * h < Metric.infDist x Uᶜ) :
    fderiv ℝ (layerChi U h) x = 0 := by
  have hev : layerChi U h =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have hc : Continuous fun y : Vec d => Metric.infDist y Uᶜ := Metric.continuous_infDist_pt _
    filter_upwards [(hc.isOpen_preimage _ isOpen_Ioi).mem_nhds (show x ∈ (fun y =>
      Metric.infDist y Uᶜ) ⁻¹' Ioi (3 * h) from hx)] with y hy
    exact layerChi_eq_one hh (le_of_lt hy)
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

end LayerChi

/-- **The pointwise Young inequality of the cutoff term.** With `P = F'(u)`, `0 ≤ P ≤ 2 s₊`,
`P = 0` for `s = u - k ≤ 0`, and `|a∇u·∇(η χ)²| ≤ 2|ηχ| (χ √Λ |∇η| + |η| √Λ |∇χ|) √(∇u·a∇u)`:
`|P a∇u·∇(ηχ)²| ≤ ½ η² 1_{s>0} q + 8Λ s₊² |∇η|² + 4 √Λ η² s₊ √q |∇χ|`. -/
theorem abs_cutoff_term_le {Λ P s q nη nχ η χ X : ℝ} (hΛ : 0 ≤ Λ) (hq : 0 ≤ q) (hnη : 0 ≤ nη)
    (hnχ : 0 ≤ nχ) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hP0 : 0 ≤ P) (hP : P ≤ 2 * max s 0)
    (hPs : s ≤ 0 → P = 0)
    (hX : |X| ≤ 2 * |η * χ| * (χ * Real.sqrt Λ * nη * Real.sqrt q +
      |η| * Real.sqrt Λ * nχ * Real.sqrt q)) :
    |P * X| ≤ 1 / 2 * η ^ 2 * (if 0 < s then 1 else 0) * q + 8 * Λ * max s 0 ^ 2 * nη ^ 2 +
      4 * Real.sqrt Λ * η ^ 2 * max s 0 * Real.sqrt q * nχ := by
  have hsΛ := Real.sqrt_nonneg Λ
  have hsq := Real.sqrt_nonneg q
  rcases le_or_gt s 0 with hs | hs
  · rw [hPs hs]
    simp [not_lt.2 hs, max_eq_right hs]
  · have hif : (if 0 < s then (1 : ℝ) else 0) = 1 := by simp [hs]
    rw [hif, max_eq_left hs.le, abs_mul, abs_of_nonneg hP0]
    have hηχ : |η * χ| = |η| * χ := by rw [abs_mul, abs_of_nonneg hχ0]
    rw [hηχ] at hX
    have hη0 := abs_nonneg η
    have h1 : P * |X| ≤ 2 * s * (2 * (|η| * χ) * (χ * Real.sqrt Λ * nη * Real.sqrt q +
        |η| * Real.sqrt Λ * nχ * Real.sqrt q)) :=
      mul_le_mul (by rwa [max_eq_left hs.le] at hP) hX (abs_nonneg _) (by positivity)
    have hA : 2 * s * (2 * (|η| * χ) * (χ * Real.sqrt Λ * nη * Real.sqrt q)) ≤
        4 * s * |η| * Real.sqrt Λ * nη * Real.sqrt q := by
      have : χ * χ ≤ 1 := by nlinarith
      have hb : 0 ≤ 4 * s * |η| * Real.sqrt Λ * nη * Real.sqrt q := by positivity
      nlinarith
    have hB : 2 * s * (2 * (|η| * χ) * (|η| * Real.sqrt Λ * nχ * Real.sqrt q)) ≤
        4 * Real.sqrt Λ * η ^ 2 * s * Real.sqrt q * nχ := by
      have he : η ^ 2 = |η| * |η| := by rw [← sq_abs]; ring
      rw [he]
      have hb : 0 ≤ 4 * s * |η| * |η| * Real.sqrt Λ * nχ * Real.sqrt q := by positivity
      nlinarith
    have hY : 4 * s * |η| * Real.sqrt Λ * nη * Real.sqrt q ≤
        1 / 2 * η ^ 2 * 1 * q + 8 * Λ * s ^ 2 * nη ^ 2 := by
      have hx2 : (|η| * Real.sqrt q) ^ 2 = η ^ 2 * q := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hq]
      have hy2 : (s * Real.sqrt Λ * nη) ^ 2 = Λ * s ^ 2 * nη ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hΛ]; ring
      nlinarith [sq_nonneg (|η| * Real.sqrt q - 4 * (s * Real.sqrt Λ * nη))]
    nlinarith

theorem vecDot_matVecMul_eq (A : Mat d) (g v : Vec d) :
    PDE.vecDot (PDE.matVecMul A g) v = dot v (A.mulVec g) := by
  simp only [PDE.vecDot, PDE.matVecMul, dot, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Cauchy–Schwarz for the flux**: `|a∇u·v| ≤ √Λ |v| √(∇u·a∇u)`. -/
theorem abs_vecDot_flux_le (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) (x : Vec d) (g v : Vec d) :
    |PDE.vecDot (PDE.matVecMul (a x) g) v| ≤
      Real.sqrt Λ * euclideanNorm v * Real.sqrt (PDE.vecDot (PDE.matVecMul (a x) g) g) := by
  have hpos : ∀ w : Vec d, 0 ≤ dot w ((a x).mulVec w) := fun w =>
    (euclideanSq_nonneg_mp w).trans (a.elliptic x w).1
  have hcs := sq_dot_mulVec_le (a.symmetric x) hpos g v
  have hΛv := (a.elliptic x v).2
  have hq := hpos g
  rw [vecDot_matVecMul_eq, vecDot_matVecMul_eq]
  refine (Real.abs_le_sqrt (y := Λ * euclideanSq v * dot g ((a x).mulVec g))
    (hcs.trans ?_)).trans (le_of_eq ?_)
  · exact mul_le_mul_of_nonneg_right hΛv hq
  · rw [euclideanNorm, Real.sqrt_mul (mul_nonneg hΛ (euclideanSq_nonneg_mp v)),
      Real.sqrt_mul hΛ]

theorem spaceGradC1_mul {f g : Vec d → ℝ} {x : Vec d} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    PDE.spaceGradC1 (fun y => f y * g y) x =
      f x • PDE.spaceGradC1 g x + g x • PDE.spaceGradC1 f x := by
  funext i
  simp only [PDE.spaceGradC1]
  rw [show (fun y => f y * g y) = f * g from rfl,
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul, PDE.spaceGradC1]

theorem vecDot_smul_right' (F v : Vec d) (c : ℝ) :
    PDE.vecDot F (c • v) = c * PDE.vecDot F v := by
  simp only [PDE.vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vecDot_add_right' (F v w : Vec d) :
    PDE.vecDot F (v + w) = PDE.vecDot F v + PDE.vecDot F w := by
  simp only [PDE.vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The cutoff term: `|a∇u·∇(ηχ)²| ≤ 2|ηχ| (χ √Λ |∇η| + |η| √Λ |∇χ|) √(∇u·a∇u)`. -/
theorem abs_flux_cutoff_sq_le (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    {I : Set ℝ} (u : PDE.ParH1Function U I) (z : Vec d × ℝ) {η χ : Vec d → ℝ}
    (hη : Differentiable ℝ η) (hχ : Differentiable ℝ χ) (hχ0 : 0 ≤ χ z.1) :
    |PDE.vecDot (flux a u z) (PDE.spaceGradC1 (fun x => (η x * χ x) ^ 2) z.1)| ≤
      2 * |η z.1 * χ z.1| * (χ z.1 * Real.sqrt Λ * euclideanNorm (PDE.spaceGradC1 η z.1) *
        Real.sqrt (energyDensity a u z) + |η z.1| * Real.sqrt Λ *
          euclideanNorm (PDE.spaceGradC1 χ z.1) * Real.sqrt (energyDensity a u z)) := by
  have hζ : Differentiable ℝ (fun x => η x * χ x) := hη.mul hχ
  rw [spaceGradC1_sq hζ, spaceGradC1_mul (hη z.1) (hχ z.1), vecDot_smul_right',
    vecDot_add_right', vecDot_smul_right', vecDot_smul_right', abs_mul]
  have h1 := abs_vecDot_flux_le hΛ a z.1 (u.grad z) (PDE.spaceGradC1 χ z.1)
  have h2 := abs_vecDot_flux_le hΛ a z.1 (u.grad z) (PDE.spaceGradC1 η z.1)
  have e2 : |2 * (η z.1 * χ z.1)| = 2 * |η z.1 * χ z.1| := by
    rw [abs_mul, abs_two]
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hχ0]
  simp only [flux, energyDensity] at h1 h2 ⊢
  nlinarith [abs_nonneg (η z.1), abs_nonneg (PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z))
    (PDE.spaceGradC1 χ z.1)), mul_le_mul_of_nonneg_left h1 (abs_nonneg (η z.1)),
    mul_le_mul_of_nonneg_left h2 hχ0]

/-- The pointwise right side of the cutoff term after Young's inequality. -/
def cutoffRHS (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (k : ℝ) (η χ : Vec d → ℝ) (z : Vec d × ℝ) : ℝ :=
  1 / 2 * η z.1 ^ 2 * (if 0 < u.toFun z - k then 1 else 0) * energyDensity a u z +
    8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 +
    4 * Real.sqrt Λ * η z.1 ^ 2 * max (u.toFun z - k) 0 * Real.sqrt (energyDensity a u z) *
      euclideanNorm (PDE.spaceGradC1 χ z.1)

/-- A real inequality between sums of integrals of nonnegative functions, in `[0, ∞]`. -/
theorem lintegral_add_le_of_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f₁ f₃ : α → ℝ} {f₂ f₄ : β → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ ν) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ ν) (p₁ : ∀ x, 0 ≤ f₁ x)
    (p₂ : ∀ y, 0 ≤ f₂ y) (p₃ : ∀ x, 0 ≤ f₃ x) (p₄ : ∀ y, 0 ≤ f₄ y)
    (h : (∫ x, f₁ x ∂μ) + ∫ y, f₂ y ∂ν ≤ (∫ x, f₃ x ∂μ) + ∫ y, f₄ y ∂ν) :
    ∫⁻ x, ENNReal.ofReal (f₁ x) ∂μ + ∫⁻ y, ENNReal.ofReal (f₂ y) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (f₃ x) ∂μ + ∫⁻ y, ENNReal.ofReal (f₄ y) ∂ν := by
  have henn := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add (integral_nonneg p₁) (integral_nonneg p₂),
    ENNReal.ofReal_add (integral_nonneg p₃) (integral_nonneg p₄),
    ofReal_integral_eq_lintegral_ofReal h₁ (Eventually.of_forall p₁),
    ofReal_integral_eq_lintegral_ofReal h₂ (Eventually.of_forall p₂),
    ofReal_integral_eq_lintegral_ofReal h₃ (Eventually.of_forall p₃),
    ofReal_integral_eq_lintegral_ofReal h₄ (Eventually.of_forall p₄)] at henn

theorem integrableOn_sq_cutoff {U : Set (Vec d)} {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) : IntegrableOn (fun x => ζ x ^ 2) U := by
  have hξc : HasCompactSupport (fun x => ζ x ^ 2) :=
    hζc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hcont : Continuous (fun x => ζ x ^ 2) := hζ.continuous.pow 2
  have h3 : Integrable (fun x => ζ x ^ 2) (volume : Measure (Vec d)) :=
    hcont.integrable_of_hasCompactSupport hξc
  exact h3.integrableOn

theorem levelProfile_eq (n : ℕ) (k z s : ℝ) :
    z * levelProfile n k s = z * profile (truncG n) (s - k) - profile (truncG n) (-k) * z := by
  unfold levelProfile
  generalize profile (truncG n) (s - k) = A
  generalize profile (truncG n) (-k) = B
  ring

/-- `ζ² P_n(u(t) - k)` is integrable on `U`. -/
theorem integrableOn_cutoff_profile {U : Set (Vec d)} (hUm : MeasurableSet U) {T : ℝ}
    (u : PDE.ParH1Function U (Icc 0 T)) (n : ℕ) (k : ℝ) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun x => ζ x ^ 2 * profile (truncG n) (u.toFun (x, t) - k)) U := by
  have h1 := integrableOn_cutoff_F hUm u (levelProfile_lipschitz n k) (levelProfile_zero n k)
    hζ.continuous hζc hζU ht
  have h2 := (integrableOn_sq_cutoff (U := U) hζ hζc).const_mul (profile (truncG n) (-k))
  refine (h1.add h2).congr_fun (fun x _ => ?_) hUm
  simp only [Pi.add_apply]
  rw [levelProfile_eq]
  ring

/-- The moment of `levelProfile` against `ζ²`. -/
theorem moment_levelProfile {U : Set (Vec d)} (hUm : MeasurableSet U) {T : ℝ}
    (u : PDE.ParH1Function U (Icc 0 T)) (n : ℕ) (k : ℝ) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    moment u (levelProfile n k) (fun x => ζ x ^ 2) t =
      (∫ x in U, ζ x ^ 2 * profile (truncG n) (u.toFun (x, t) - k)) -
        profile (truncG n) (-k) * ∫ x in U, ζ x ^ 2 := by
  rw [← integral_const_mul, ← integral_sub (integrableOn_cutoff_profile hUm u n k hζ hζc hζU ht)
    ((integrableOn_sq_cutoff (U := U) hζ hζc).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun x => levelProfile_eq n k _ _)

/-- **The truncated energy inequality at a fixed profile `P_n`**, in `[0, ∞]`, for a cutoff `ζ`
with compact support in `U`:
`∫_U ζ² P_n(u(τ) - k) + ∫∫ g_n(u - k) ζ² q ≤ ∫_U ζ² P_n(u(σ) - k) + ∫∫ |P_n'(u - k) a∇u·∇ζ²|`. -/
theorem trunc_lintegral_le_cutoff (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) (n : ℕ) (k : ℝ)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) (hτ : τ ≤ T) :
    (∫⁻ x in U, ENNReal.ofReal (ζ x ^ 2 * profile (truncG n) (u.toFun (x, τ) - k))) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (truncG n (u.toFun z - k) * ζ z.1 ^ 2 *
        energyDensity a u z) ≤
    (∫⁻ x in U, ENNReal.ofReal (ζ x ^ 2 * profile (truncG n) (u.toFun (x, σ) - k))) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal |prof1 (truncG n) (u.toFun z - k) *
        PDE.vecDot (flux a u z) (PDE.spaceGradC1 (fun x => ζ x ^ 2) z.1)| := by
  have hUm := hU.measurableSet
  obtain ⟨hineq, ht1, ht2⟩ := trunc_moment_le hΛ a hU hUfin u hu n k hζ hζc hζU hσ hστ hτ
  have hτI : τ ∈ Icc 0 T := ⟨(hσ.trans hστ).le, hτ⟩
  have hσI : σ ∈ Icc 0 T := ⟨hσ.le, hστ.le.trans hτ⟩
  rw [moment_levelProfile hUm u n k hζ hζc hζU hτI,
    moment_levelProfile hUm u n k hζ hζc hζU hσI] at hineq
  have hprof0 : ∀ s, 0 ≤ profile (truncG n) s := profile_nonneg (truncG_nonneg n)
  refine lintegral_add_le_of_integral (integrableOn_cutoff_profile hUm u n k hζ hζc hζU hτI) ht1
    (integrableOn_cutoff_profile hUm u n k hζ hζc hζU hσI) ht2.abs
    (fun x => mul_nonneg (sq_nonneg _) (hprof0 _))
    (fun z => mul_nonneg (mul_nonneg (truncG_nonneg n _) (sq_nonneg _))
      (vecDot_flux_grad_nonneg a u z))
    (fun x => mul_nonneg (sq_nonneg _) (hprof0 _)) (fun z => abs_nonneg _) ?_
  linarith

/-- **The truncated energy inequality at a fixed profile `P_n` and layer width `h`**, in
`[0, ∞]`: with `ζ = η χ_h`,
`∫_U ζ² P_n(u(τ) - k) + ∫∫ g_n(u - k) ζ² q ≤ ∫_U η² (u(σ) - k)₊² + ∫∫ cutoffRHS`. -/
theorem trunc_lintegral_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) (n : ℕ) (k : ℝ) {η : Vec d → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) {h : ℝ} (hh : 0 < h) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ)
    (hτ : τ ≤ T) :
    (∫⁻ x in U, ENNReal.ofReal ((η x * layerChi U h x) ^ 2 *
        profile (truncG n) (u.toFun (x, τ) - k))) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (truncG n (u.toFun z - k) *
        (η z.1 * layerChi U h z.1) ^ 2 * energyDensity a u z) ≤
    (∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2)) +
      ∫⁻ z in U ×ˢ Ioo σ τ, ENNReal.ofReal (cutoffRHS a u k η (layerChi U h) z) := by
  have hUm := hU.measurableSet
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (layerChi U h) := layerChi_contDiff hUm hh
  have hζ : ContDiff ℝ 1 (fun x => η x * layerChi U h x) := (hη.mul hχs).of_le (by simp)
  have hζc : HasCompactSupport (fun x => η x * layerChi U h x) :=
    (layerChi_hasCompactSupport hb hh).mul_left
  have hζU : tsupport (fun x => η x * layerChi U h x) ⊆ U :=
    tsupport_mul_subset_right.trans (tsupport_layerChi_subset hh)
  have hq0 : ∀ z, 0 ≤ energyDensity a u z := fun z => vecDot_flux_grad_nonneg a u z
  have key := trunc_lintegral_le_cutoff hΛ a hU hb.measure_lt_top u hu n k hζ hζc hζU hσ hστ hτ
  refine key.trans (add_le_add ?_ ?_)
  · -- `ζ² P_n(s) ≤ η² s₊²`
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have hχ0 := layerChi_nonneg hUm hh x
    have hχ1 := layerChi_le_one (U := U) hh x
    have h1 : (η x * layerChi U h x) ^ 2 ≤ η x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hχ0 hχ1)
    exact mul_le_mul h1 (profile_truncG_le n _) (profile_nonneg (truncG_nonneg n) _)
      (sq_nonneg _)
  · refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    have hχ0 := layerChi_nonneg hUm hh z.1
    have hχ1 := layerChi_le_one (U := U) hh z.1
    exact abs_cutoff_term_le (by linarith) (hq0 z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hχ0 hχ1 (prof1_truncG_nonneg n _) (prof1_truncG_le n _) prof1_truncG_eq_zero
      (abs_flux_cutoff_sq_le (by linarith) a u z (hη.differentiable (by simp))
        (hχs.differentiable (by simp)) hχ0)

end E3

end QSH
