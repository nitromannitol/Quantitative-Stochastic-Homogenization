import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvex

/-!
# Proposition B.14 on convex domains: the `L²` bound of Stein's operator outside `Ū`

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28493-28505), the extension theorem.
Filled gap: AKM 28493-28505 gives no proof and cites Stein, Chapter VI.5. Plan row X4, the step
after `AppB/SteinExtensionConvex.lean`: the `L²` bound of Stein's operator in the region
`T = {x ∉ Ū, δ(x) ≤ r/8}` where it samples `U`,

  `∫_T |A_λ u|² ≤ C ∫_U |u|²`,  and the same for `2 A_1 u - A_2 u`.

Filled gap: the construction versus Stein's. Stein's operator (the one the citation names) is
`∫_1^2 u(x - λ c δ(x) x/|x|) ψ(λ) dλ` with a weight `ψ` of moments `∫ ψ = 1`, `∫ λ ψ = 0`. Here
the λ-measure is the two-point measure `2 δ_1 - δ_2`, which has the same two moments
`∑ c_λ = 1`, `∑ c_λ λ = 0`, and each sample is averaged against a bump `φ` at scale `ρ ∝ δ`, with
`∫ φ = 1`, `∫ φ(w) w dw = 0`; the average makes `A_λ u(x)` depend only on the class of `u` in
`L¹(U)` (`steinAvg_congr_ae`). These four moments are all that two derivatives use: the values
and gradients of the two sides match on `∂U`, the `∇²δ = O(1/δ)` term multiplied by `λ` cancels
through `∑ c_λ λ = 0` (a difference along a segment of length `O(δ)` in the convex `U`), and the
one multiplied by `w` through `∫ φ w = 0` (Poincaré on the sample balls). The displacement is
`λ (2/r) δ(x) (x - a)`, towards the center `a` of the inner ball, in place of the plan's
`λ c δ(x) x/|x|`: its length is `(2/r) |x - a| δ(x)` with `|x - a| ∈ [r, R₀ + r/8]`, and it is
smooth outside `Ū` like `δ`. Ruling of 10 Dec (plan row X4, audit ra155).

The proof of the bound:
* `sq_integral_steinBump_mul_le`, `ofReal_sq_steinAvg_le`: Jensen's inequality for the average,
  `(∫ φ g)² ≤ ∫ φ g²` (`φ ≥ 0`, `∫ φ = 1`).
* `lintegral_steinBump_mul_comp_le`: the change of variables `y = c + ρ w`,
  `∫ φ(w) F(c + ρ w) dw ≤ M ρ^{-d} ∫_{|y - c|_∞ < ρ} F`.
* `steinSample_geometry`: a sample `y` of `x` (`|y - c_λ(x)|_∞ < ρ(x)`) has `B_{δ(x)/2}(y) ⊆ U` and
  `|x - y| ≤ K δ(x)`, `K = (4/r)(r/8 + R₀) + 1/2` (`steinSpread`).
* `exists_lintegral_steinRegion_cube_le`: Tonelli. For a fixed `y`, all `x ∈ T` of which `y` is a
  sample have comparable `δ(x)` (within the factor `2K`) and lie in a ball around `y` of radius
  comparable to `δ(x)`, so `∫_T ρ(x)^{-d} 1[y sample of x] dx ≤ C`: the bound
  `∫_T ρ(x)^{-d} ∫_{|y - c_λ(x)|_∞ < ρ(x)} F ≤ C ∫_U F` for the cubes of the samples.
* `exists_lintegral_steinRegion_bump_le`: the same for the average against `φ`.
* `exists_lintegral_steinRegion_sq_steinAvg_le`, `exists_lintegral_steinRegion_sq_steinRaw_le`:
  the bounds.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The region and the samples -/

/-- The region `T = {x ∉ Ū, δ(x) ≤ r/8}` where Stein's operator samples `U`. -/
def steinRegion (U : Set (Vec d)) (r : ℝ) : Set (Vec d) :=
  {x | x ∉ closure U ∧ euclideanInfDist U x ≤ r / 8}

theorem measurableSet_steinRegion (U : Set (Vec d)) (r : ℝ) :
    MeasurableSet (steinRegion U r) :=
  (isOpen_compl_closure U).measurableSet.inter
    (measurableSet_le (continuous_euclideanInfDist U).measurable measurable_const)

theorem continuous_steinCenter (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) :
    Continuous (steinCenter U a r lam) :=
  continuous_id.sub ((continuous_const.mul (continuous_euclideanInfDist U)).smul
    (continuous_id.sub continuous_const))

theorem continuous_steinRadius (U : Set (Vec d)) : Continuous (steinRadius U) :=
  (continuous_euclideanInfDist U).div_const _

/-- The constant `K = (4/r)(r/8 + R₀) + 1/2`: `|x - y| ≤ K δ(x)` for the samples `y` of `x`. -/
def steinSpread (r R₀ : ℝ) : ℝ := 4 / r * (r / 8 + R₀) + 1 / 2

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

/-- **The geometry of the samples.** For `x ∈ T`, `λ ∈ [1, 2]` and `y` with
`|y - c_λ(x)|_∞ < ρ(x)`: the ball `B_{δ(x)/2}(y)` lies in `U` and `|x - y| ≤ K δ(x)`. -/
theorem steinSample_geometry (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {x : Vec d}
    (hx : x ∈ steinRegion U r) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2) {y : Vec d}
    (hy : dist y (steinCenter U a r lam x) < steinRadius U x) :
    ball y (euclideanInfDist U x / 2) ⊆ U ∧
      euclideanNorm (x - y) ≤ steinSpread r R₀ * euclideanInfDist U x := by
  obtain ⟨hxc, hδ⟩ := hx
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hxc
  have hρ : 0 < steinRadius U x := div_pos hδ0 (by positivity)
  obtain ⟨w, hwn, hyw⟩ : ∃ w : Vec d, ‖w‖ < 1 ∧
      y = steinCenter U a r lam x + steinRadius U x • w := by
    refine ⟨(steinRadius U x)⁻¹ • (y - steinCenter U a r lam x), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← dist_eq_norm, inv_mul_lt_iff₀ hρ,
        mul_one]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      abel
  subst hyw
  refine ⟨ball_steinSample_subset hU hUo hne hr ha hxc hδ h1 h2 hwn.le, ?_⟩
  have e1 : x - (steinCenter U a r lam x + steinRadius U x • w) =
      (x - steinCenter U a r lam x) + -(steinRadius U x • w) := by abel
  have hneg : euclideanNorm (-(steinRadius U x • w)) = euclideanNorm (steinRadius U x • w) := by
    simpa using euclideanNorm_smul_abs (-1) (steinRadius U x • w)
  have hs := euclideanNorm_steinRadius_smul_lt hδ0 hwn.le
  have hxa := euclideanNorm_sub_le_steinDist hU hne hR x
  have ht0 : 0 ≤ lam * (2 / r) * euclideanInfDist U x :=
    mul_nonneg (mul_nonneg (by linarith) (div_nonneg zero_le_two hr.le)) hδ0.le
  have ht : lam * (2 / r) * euclideanInfDist U x ≤ 2 * (2 / r) * euclideanInfDist U x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (div_nonneg zero_le_two hr.le))
      hδ0.le
  have hmain : euclideanNorm (x - steinCenter U a r lam x) ≤
      4 / r * (r / 8 + R₀) * euclideanInfDist U x := by
    rw [euclideanNorm_sub_steinCenter, abs_of_nonneg ht0]
    calc lam * (2 / r) * euclideanInfDist U x * euclideanNorm (x - a)
        ≤ 2 * (2 / r) * euclideanInfDist U x * (r / 8 + R₀) :=
          mul_le_mul ht (by linarith) (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two (div_nonneg zero_le_two hr.le)) hδ0.le)
      _ = 4 / r * (r / 8 + R₀) * euclideanInfDist U x := by ring
  rw [e1, steinSpread]
  refine (euclideanNorm_add_le _ _).trans ?_
  rw [hneg]
  nlinarith

/-! ## Jensen's inequality for the average -/

/-- **Jensen's inequality for the bump**: `(∫ φ g)² ≤ ∫ φ g²`, since `φ ≥ 0` and `∫ φ = 1`. -/
theorem sq_integral_steinBump_mul_le {g : Vec d → ℝ}
    (hi : Integrable fun w => steinBump d w * g w ^ 2) :
    (∫ w, steinBump d w * g w) ^ 2 ≤ ∫ w, steinBump d w * g w ^ 2 := by
  by_cases hi1 : Integrable fun w => steinBump d w * g w
  · have e : ∀ w, steinBump d w * (g w - ∫ w, steinBump d w * g w) ^ 2 =
        steinBump d w * g w ^ 2 - 2 * (∫ w, steinBump d w * g w) * (steinBump d w * g w) +
          (∫ w, steinBump d w * g w) ^ 2 * steinBump d w := fun w => by ring
    have h0 : 0 ≤ ∫ w, steinBump d w * (g w - ∫ w, steinBump d w * g w) ^ 2 :=
      integral_nonneg fun w => mul_nonneg (steinBump_nonneg w) (sq_nonneg _)
    have i3 : Integrable fun w =>
        2 * (∫ w, steinBump d w * g w) * (steinBump d w * g w) := hi1.const_mul _
    have i1 : Integrable fun w => steinBump d w * g w ^ 2 -
        2 * (∫ w, steinBump d w * g w) * (steinBump d w * g w) := hi.sub i3
    have i2 : Integrable fun w => (∫ w, steinBump d w * g w) ^ 2 * steinBump d w :=
      integrable_steinBump.const_mul _
    rw [integral_congr_ae (Eventually.of_forall e), integral_add i1 i2, integral_sub hi i3,
      integral_const_mul, integral_const_mul, integral_steinBump] at h0
    nlinarith
  · rw [integral_undef hi1]
    simpa using integral_nonneg fun w => mul_nonneg (steinBump_nonneg w) (sq_nonneg (g w))

/-- Jensen's inequality for `A_λ u(x)`, in `ℝ≥0∞`. -/
theorem ofReal_sq_steinAvg_le (lam : ℝ) {u : Vec d → ℝ} (hu : Measurable u) (x : Vec d) :
    ENNReal.ofReal (steinAvg U a r lam u x ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal (steinBump d w) *
        ENNReal.ofReal (u (steinCenter U a r lam x + steinRadius U x • w) ^ 2) := by
  have hgm : Measurable fun w : Vec d => u (steinCenter U a r lam x + steinRadius U x • w) :=
    hu.comp (by fun_prop : Continuous fun w : Vec d =>
      steinCenter U a r lam x + steinRadius U x • w).measurable
  have e : ∀ w : Vec d, ENNReal.ofReal (steinBump d w) *
      ENNReal.ofReal (u (steinCenter U a r lam x + steinRadius U x • w) ^ 2) =
      ENNReal.ofReal (steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w) ^ 2) :=
    fun w => (ENNReal.ofReal_mul (steinBump_nonneg w)).symm
  rw [lintegral_congr e]
  by_cases htop : ∫⁻ w, ENNReal.ofReal (steinBump d w *
      u (steinCenter U a r lam x + steinRadius U x • w) ^ 2) = ⊤
  · rw [htop]
    exact le_top
  · have hnn : 0 ≤ᵐ[volume] fun w : Vec d =>
        steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w) ^ 2 :=
      ae_of_all _ fun w => mul_nonneg (steinBump_nonneg w) (sq_nonneg _)
    have hi : Integrable fun w : Vec d =>
        steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w) ^ 2 :=
      ⟨(continuous_steinBump.measurable.mul (hgm.pow_const 2)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.2 htop)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    exact ENNReal.ofReal_le_ofReal (sq_integral_steinBump_mul_le hi)

/-- `A_λ u` is measurable for a measurable `u` (the integrand is jointly measurable). -/
theorem measurable_steinAvg (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) {u : Vec d → ℝ}
    (hu : Measurable u) : Measurable (steinAvg U a r lam u) := by
  have hcc := continuous_steinCenter U a r lam
  have hρc := continuous_steinRadius U
  have hm : StronglyMeasurable (Function.uncurry fun x w : Vec d =>
      steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w)) :=
    ((continuous_steinBump.measurable.comp measurable_snd).mul (hu.comp
      ((hcc.comp continuous_fst).add
        ((hρc.comp continuous_fst).smul continuous_snd)).measurable)).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right (ν := (volume : Measure (Vec d))) hm).measurable

/-- **`A_λ u(x)` depends only on the class of `u` in `U`**: the samples lie in `U` and
`w ↦ c + ρ w` maps null sets to null sets. -/
theorem steinAvg_congr_ae (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty) (hr : 0 < r)
    (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∈ steinRegion U r) {lam : ℝ} (h1 : 1 ≤ lam)
    (h2 : lam ≤ 2) {u v : Vec d → ℝ} (huv : u =ᵐ[volume.restrict U] v) :
    steinAvg U a r lam u x = steinAvg U a r lam v x := by
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hx.1
  have hρ : steinRadius U x ≠ 0 := (div_pos hδ0 (by positivity)).ne'
  have hq : Measure.QuasiMeasurePreserving
      (fun w : Vec d => steinCenter U a r lam x + steinRadius U x • w) volume volume :=
    (measurePreserving_add_left volume (steinCenter U a r lam x)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hρ)
  have hU' : ∀ᵐ y ∂volume, y ∈ U → u y = v y := (ae_restrict_iff' hUo.measurableSet).1 huv
  unfold steinAvg
  refine integral_congr_ae ((hq.ae hU').mono fun w hw => ?_)
  by_cases h0 : steinBump d w = 0
  · show steinBump d w * _ = steinBump d w * _
    rw [h0, zero_mul, zero_mul]
  · exact congrArg (fun t => steinBump d w * t) (hw (steinSample_mem hU hUo hne hr ha hx.1 hx.2
      h1 h2 (norm_lt_one_of_steinBump_ne_zero h0).le))

/-! ## The change of variables and Tonelli -/

/-- **The change of variables `y = c + ρ w`**: with `|φ| ≤ M`,
`∫ φ(w) F(c + ρ w) dw ≤ M ρ^{-d} ∫_{|y - c|_∞ < ρ} F(y) dy`. -/
theorem lintegral_steinBump_mul_comp_le (F : Vec d → ℝ≥0∞) (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ)
    {M : ℝ} (hM : ∀ w : Vec d, |steinBump d w| ≤ M) :
    ∫⁻ w, ENNReal.ofReal (steinBump d w) * F (c + ρ • w) ≤
      ENNReal.ofReal M * ENNReal.ofReal ((ρ ^ d)⁻¹) *
        ∫⁻ y, (Metric.ball c ρ).indicator F y := by
  have h1 : ∀ w : Vec d, ENNReal.ofReal (steinBump d w) * F (c + ρ • w) ≤
      ENNReal.ofReal M * (Metric.ball c ρ).indicator F (c + ρ • w) := by
    intro w
    by_cases hw : steinBump d w = 0
    · rw [hw, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    · have hmem : c + ρ • w ∈ Metric.ball c ρ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ.le]
        exact mul_lt_of_lt_one_right hρ (norm_lt_one_of_steinBump_ne_zero hw)
      rw [indicator_of_mem hmem]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM w))) _
  have hscale : ∫⁻ w, (Metric.ball c ρ).indicator F (c + ρ • w) =
      ENNReal.ofReal ((ρ ^ d)⁻¹) * ∫⁻ y, (Metric.ball c ρ).indicator F y := by
    have h := lintegral_map_equiv (fun v => (Metric.ball c ρ).indicator F (c + v))
      (MeasurableEquiv.smul₀ ρ hρ.ne' : Vec d ≃ᵐ Vec d) (μ := volume)
    rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul volume hρ.ne',
      lintegral_smul_measure, Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hρ d)),
      smul_eq_mul] at h
    rw [← lintegral_add_left_eq_self ((Metric.ball c ρ).indicator F) c]
    exact h.symm
  calc ∫⁻ w, ENNReal.ofReal (steinBump d w) * F (c + ρ • w)
      ≤ ∫⁻ w, ENNReal.ofReal M * (Metric.ball c ρ).indicator F (c + ρ • w) := lintegral_mono h1
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, mul_assoc]

/-- **The kernel bound for the cubes of the samples** (Tonelli): there is `C` with
`∫_T ρ(x)^{-d} ∫_{|y - c_λ(x)|_∞ < ρ(x)} F(y) dy dx ≤ C ∫_U F` for every measurable `F ≥ 0` and
`λ ∈ [1, 2]`. For a fixed `y`, the `x ∈ T` whose cube contains `y` have comparable `δ(x)` and lie
in a ball around `y` of radius comparable to `δ(x)` (`steinSample_geometry`). -/
theorem exists_lintegral_steinRegion_cube_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → lam ≤ 2 → ∀ F : Vec d → ℝ≥0∞, Measurable F →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
          ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y ≤
        ENNReal.ofReal C * ∫⁻ y in U, F y := by
  obtain ⟨M, hM1⟩ : ∃ M : ℝ, M = 1 := ⟨1, rfl⟩
  have hM0 : 0 ≤ M := hM1 ▸ zero_le_one
  have hR0 : 0 < R₀ := by
    have haU : a ∈ U := ha (show euclideanNorm (a - a) < r by
      simpa [euclideanNorm, euclideanSq, dot] using hr)
    have h : euclideanNorm (a - a) < R₀ := hR haU
    simpa [euclideanNorm, euclideanSq, dot] using h
  have hK0 : 0 < steinSpread r R₀ := by
    have : 0 ≤ 4 / r * (r / 8 + R₀) := mul_nonneg (div_nonneg (by norm_num) hr.le) (by linarith)
    rw [steinSpread]
    linarith
  have hgeo := fun {x : Vec d} (hx : x ∈ steinRegion U r) {lam : ℝ} (h1 : 1 ≤ lam)
      (h2 : lam ≤ 2) {y : Vec d} (hy : dist y (steinCenter U a r lam x) < steinRadius U x) =>
    steinSample_geometry hU hUo hne hr ha hR hx h1 h2 hy
  generalize steinSpread r R₀ = K at hK0 hgeo
  have hd2 : (0 : ℝ) < 2 * d + 2 := by positivity
  have hZ0 : 0 ≤ (2 * d + 2) * (2 * K) * (8 * K ^ 2) :=
    mul_nonneg (mul_nonneg hd2.le (by linarith)) (by positivity)
  refine ⟨M * ((2 * d + 2) * (2 * K) * (8 * K ^ 2)) ^ d,
    mul_nonneg hM0 (pow_nonneg hZ0 d), fun lam h1 h2 F hF => ?_⟩
  have hT := measurableSet_steinRegion U r
  have hcc := continuous_steinCenter U a r lam
  have hρc := continuous_steinRadius U
  have hAm : Measurable fun x : Vec d =>
      ENNReal.ofReal M * ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) :=
    measurable_const.mul (hρc.pow d).measurable.inv.ennreal_ofReal
  obtain ⟨H, hH⟩ : ∃ H : Vec d → Vec d → ℝ≥0∞, H = fun x y =>
      (steinRegion U r).indicator
        (fun x => ENNReal.ofReal M * ENNReal.ofReal ((steinRadius U x ^ d)⁻¹)) x *
      (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y := ⟨_, rfl⟩
  -- the weight `ρ^{-d}`
  have hstep1 : ∀ x, (steinRegion U r).indicator (fun x =>
      ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
        ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y) x ≤
      ∫⁻ y, H x y := by
    intro x
    simp only [hH]
    by_cases hx : x ∈ steinRegion U r
    · simp only [indicator_of_mem hx]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top), hM1, ENNReal.ofReal_one, one_mul]
    · simp only [indicator_of_notMem hx, zero_mul, lintegral_zero, le_refl]
  -- measurability for Tonelli
  have hHm : AEMeasurable (Function.uncurry H) (volume.prod volume) := by
    have h2m : Measurable fun p : Vec d × Vec d =>
        {q : Vec d × Vec d | dist q.2 (steinCenter U a r lam q.1) < steinRadius U q.1}.indicator
          (fun q => F q.2) p :=
      (hF.comp measurable_snd).indicator (measurableSet_lt
        (continuous_snd.dist (hcc.comp continuous_fst)).measurable
        (hρc.comp continuous_fst).measurable)
    rw [hH]
    exact (((hAm.indicator hT).comp measurable_fst).mul h2m).aemeasurable
  -- for a fixed `y`, the integral in `x`
  have hstep3 : ∀ y, ∫⁻ x, H x y ≤
      U.indicator (fun y => ENNReal.ofReal (M * ((2 * d + 2) * (2 * K) * (8 * K ^ 2)) ^ d) *
        F y) y := by
    intro y
    by_cases hS : ∃ x0 ∈ steinRegion U r, dist y (steinCenter U a r lam x0) < steinRadius U x0
    · obtain ⟨x0, hx0, hy0⟩ := hS
      obtain ⟨hB0, hd0⟩ := hgeo hx0 h1 h2 hy0
      have hs0 : 0 < euclideanInfDist U x0 := (euclideanInfDist_pos_iff hne).2 hx0.1
      have hyU : y ∈ U := hB0 (show euclideanNorm (y - y) < euclideanInfDist U x0 / 2 by
        simpa [euclideanNorm, euclideanSq, dot] using half_pos hs0)
      have hx0U : x0 ∉ U := fun h => hx0.1 (subset_closure h)
      rw [indicator_of_mem hyU]
      have hpt : ∀ x, H x y ≤ (Metric.ball y (4 * K ^ 2 * euclideanInfDist U x0)).indicator
          (fun _ => ENNReal.ofReal M *
            ENNReal.ofReal (((2 * d + 2) * (2 * K) / euclideanInfDist U x0) ^ d) * F y) x := by
        intro x
        simp only [hH]
        by_cases hx : x ∈ steinRegion U r
        · by_cases hy : dist y (steinCenter U a r lam x) < steinRadius U x
          · obtain ⟨hB, hdx⟩ := hgeo hx h1 h2 hy
            have hs : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hx.1
            have hxU : x ∉ U := fun h => hx.1 (subset_closure h)
            have hlow : euclideanInfDist U x0 / 2 ≤ euclideanNorm (x - y) := by
              by_contra hlt
              exact hxU (hB0 (show euclideanNorm (x - y) < euclideanInfDist U x0 / 2 from
                lt_of_not_ge hlt))
            have hlow' : euclideanInfDist U x / 2 ≤ euclideanNorm (x0 - y) := by
              by_contra hlt
              exact hx0U (hB (show euclideanNorm (x0 - y) < euclideanInfDist U x / 2 from
                lt_of_not_ge hlt))
            have hsx : euclideanInfDist U x0 ≤ 2 * K * euclideanInfDist U x := by linarith
            have hsx' : euclideanInfDist U x ≤ 2 * K * euclideanInfDist U x0 := by linarith
            have hxb : x ∈ Metric.ball y (4 * K ^ 2 * euclideanInfDist U x0) := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsup : ‖x - y‖ ≤ euclideanNorm (x - y) :=
                (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
                  norm_apply_le_euclideanNorm (x - y) j
              have hKs := mul_le_mul_of_nonneg_left hsx' hK0.le
              have hpos := mul_pos (pow_pos hK0 2) hs0
              nlinarith
            have hreal : (steinRadius U x ^ d)⁻¹ ≤
                ((2 * d + 2) * (2 * K) / euclideanInfDist U x0) ^ d := by
              rw [← inv_pow]
              refine pow_le_pow_left₀ (inv_nonneg.2 (div_pos hs hd2).le) ?_ d
              show (euclideanInfDist U x / (2 * d + 2))⁻¹ ≤ _
              rw [inv_div, div_le_div_iff₀ hs hs0]
              have := mul_le_mul_of_nonneg_left hsx hd2.le
              nlinarith
            rw [indicator_of_mem hxb, indicator_of_mem hx, indicator_of_mem
              (show y ∈ Metric.ball (steinCenter U a r lam x) (steinRadius U x) from hy)]
            exact mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal) _) _
          · rw [indicator_of_notMem
              (show y ∉ Metric.ball (steinCenter U a r lam x) (steinRadius U x) from hy),
              mul_zero]
            exact zero_le
        · rw [indicator_of_notMem hx, zero_mul]
          exact zero_le
      have hR1 : 0 < 4 * K ^ 2 * euclideanInfDist U x0 :=
        mul_pos (mul_pos (by norm_num) (pow_pos hK0 2)) hs0
      have hX : 0 ≤ ((2 * d + 2) * (2 * K) / euclideanInfDist U x0) ^ d :=
        pow_nonneg (div_nonneg (mul_nonneg hd2.le (by linarith)) hs0.le) d
      have hXY : (2 * d + 2) * (2 * K) / euclideanInfDist U x0 *
          (2 * (4 * K ^ 2 * euclideanInfDist U x0)) = (2 * d + 2) * (2 * K) * (8 * K ^ 2) := by
        rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
        ring
      have e2 : M * ((2 * d + 2) * (2 * K) / euclideanInfDist U x0) ^ d *
          (2 * (4 * K ^ 2 * euclideanInfDist U x0)) ^ d =
          M * ((2 * d + 2) * (2 * K) * (8 * K ^ 2)) ^ d := by
        have key : ∀ X Y : ℝ, M * X ^ d * Y ^ d = M * (X * Y) ^ d := fun X Y => by ring
        rw [key, hXY]
      have e : ENNReal.ofReal M *
          ENNReal.ofReal (((2 * d + 2) * (2 * K) / euclideanInfDist U x0) ^ d) *
          ENNReal.ofReal ((2 * (4 * K ^ 2 * euclideanInfDist U x0)) ^ d) =
          ENNReal.ofReal (M * ((2 * d + 2) * (2 * K) * (8 * K ^ 2)) ^ d) := by
        rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (mul_nonneg hM0 hX), e2]
      calc ∫⁻ x, H x y
          ≤ ∫⁻ x, (Metric.ball y (4 * K ^ 2 * euclideanInfDist U x0)).indicator
              (fun _ => ENNReal.ofReal M * ENNReal.ofReal (((2 * d + 2) * (2 * K) /
                euclideanInfDist U x0) ^ d) * F y) x := lintegral_mono hpt
        _ = ENNReal.ofReal M * ENNReal.ofReal (((2 * d + 2) * (2 * K) /
                euclideanInfDist U x0) ^ d) * F y *
              ENNReal.ofReal ((2 * (4 * K ^ 2 * euclideanInfDist U x0)) ^ d) := by
            rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet,
              Real.volume_pi_ball y hR1, Fintype.card_fin]
        _ = _ := by
            rw [mul_right_comm (ENNReal.ofReal M * _) (F y), e]
    · have h0 : ∀ x, H x y = 0 := by
        intro x
        simp only [hH]
        by_cases hx : x ∈ steinRegion U r
        · rw [indicator_of_notMem
            (show y ∉ Metric.ball (steinCenter U a r lam x) (steinRadius U x) from
              fun h => hS ⟨x, hx, h⟩), mul_zero]
        · rw [indicator_of_notMem hx, zero_mul]
      rw [lintegral_congr h0, lintegral_zero]
      exact zero_le
  calc ∫⁻ x in steinRegion U r, ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
        ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y
      = ∫⁻ x, (steinRegion U r).indicator (fun x => ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
          ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y) x :=
        (lintegral_indicator hT _).symm
    _ ≤ ∫⁻ x, ∫⁻ y, H x y := lintegral_mono hstep1
    _ = ∫⁻ y, ∫⁻ x, H x y := lintegral_lintegral_swap hHm
    _ ≤ ∫⁻ y, U.indicator (fun y => ENNReal.ofReal (M * ((2 * d + 2) * (2 * K) *
          (8 * K ^ 2)) ^ d) * F y) y := lintegral_mono hstep3
    _ = ∫⁻ y in U, ENNReal.ofReal (M * ((2 * d + 2) * (2 * K) * (8 * K ^ 2)) ^ d) * F y :=
        lintegral_indicator hUo.measurableSet _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The kernel bound** (Tonelli): there is `C` with
`∫_T ∫ φ(w) F(c_λ(x) + ρ(x) w) dw dx ≤ C ∫_U F` for every measurable `F ≥ 0` and `λ ∈ [1, 2]`. -/
theorem exists_lintegral_steinRegion_bump_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → lam ≤ 2 → ∀ F : Vec d → ℝ≥0∞, Measurable F →
      ∫⁻ x in steinRegion U r, ∫⁻ w, ENNReal.ofReal (steinBump d w) *
          F (steinCenter U a r lam x + steinRadius U x • w) ≤
        ENNReal.ofReal C * ∫⁻ y in U, F y := by
  obtain ⟨M, hM⟩ := exists_abs_steinBump_le (d := d)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨C, hC, hK⟩ := exists_lintegral_steinRegion_cube_le hU hUo hne hr ha hR
  refine ⟨M * C, mul_nonneg hM0 hC, fun lam h1 h2 F hF => ?_⟩
  have hd2 : (0 : ℝ) < 2 * d + 2 := by positivity
  calc ∫⁻ x in steinRegion U r, ∫⁻ w, ENNReal.ofReal (steinBump d w) *
        F (steinCenter U a r lam x + steinRadius U x • w)
      ≤ ∫⁻ x in steinRegion U r, ENNReal.ofReal M * (ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
          ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y) :=
        setLIntegral_mono' (measurableSet_steinRegion U r) fun x hx => by
          rw [← mul_assoc]
          exact lintegral_steinBump_mul_comp_le F _
            (div_pos ((euclideanInfDist_pos_iff hne).2 hx.1) hd2) hM
    _ = ENNReal.ofReal M * ∫⁻ x in steinRegion U r, ENNReal.ofReal ((steinRadius U x ^ d)⁻¹) *
          ∫⁻ y, (Metric.ball (steinCenter U a r lam x) (steinRadius U x)).indicator F y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal C * ∫⁻ y in U, F y) :=
        mul_le_mul_right (hK lam h1 h2 F hF) _
    _ = ENNReal.ofReal (M * C) * ∫⁻ y in U, F y := by
        rw [← mul_assoc, ENNReal.ofReal_mul hM0]

/-! ## The `L²` bounds -/

/-- **The `L²` bound of `A_λ`**: `∫_T |A_λ u|² ≤ C ∫_U |u|²` for measurable `u`, `λ ∈ [1, 2]`. -/
theorem exists_lintegral_steinRegion_sq_steinAvg_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → lam ≤ 2 → ∀ u : Vec d → ℝ, Measurable u →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal (steinAvg U a r lam u x ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (u y ^ 2) := by
  obtain ⟨C, hC, hK⟩ := exists_lintegral_steinRegion_bump_le hU hUo hne hr ha hR
  refine ⟨C, hC, fun lam h1 h2 u hu => ?_⟩
  exact (lintegral_mono fun x => ofReal_sq_steinAvg_le lam hu x).trans
    (hK lam h1 h2 _ (hu.pow_const 2).ennreal_ofReal)

/-- **The `L²` bound of Stein's combination**: `∫_T |2 A_1 u - A_2 u|² ≤ C ∫_U |u|²` for every
`u` almost everywhere strongly measurable on `U`. -/
theorem exists_lintegral_steinRegion_sq_steinRaw_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u (volume.restrict U) →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal (steinRaw U a r u x ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (u y ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_steinRegion_sq_steinAvg_le hU hUo hne hr ha hR
  refine ⟨10 * C, mul_nonneg (by norm_num) hC, fun u hu => ?_⟩
  have hvm : Measurable (hu.mk u) := hu.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[volume.restrict U] hu.mk u := hu.ae_eq_mk
  have hT := measurableSet_steinRegion U r
  have hpt : ∀ x ∈ steinRegion U r, ENNReal.ofReal (steinRaw U a r u x ^ 2) ≤
      8 * ENNReal.ofReal (steinAvg U a r 1 (hu.mk u) x ^ 2) +
        2 * ENNReal.ofReal (steinAvg U a r 2 (hu.mk u) x ^ 2) := by
    intro x hx
    rw [steinRaw, steinAvg_congr_ae hU hUo hne hr ha hx le_rfl one_le_two huv,
      steinAvg_congr_ae hU hUo hne hr ha hx one_le_two le_rfl huv]
    have hA := sq_nonneg (steinAvg U a r 1 (hu.mk u) x)
    have hB := sq_nonneg (steinAvg U a r 2 (hu.mk u) x)
    calc ENNReal.ofReal ((2 * steinAvg U a r 1 (hu.mk u) x - steinAvg U a r 2 (hu.mk u) x) ^ 2)
        ≤ ENNReal.ofReal (8 * steinAvg U a r 1 (hu.mk u) x ^ 2 +
            2 * steinAvg U a r 2 (hu.mk u) x ^ 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * steinAvg U a r 1 (hu.mk u) x +
            steinAvg U a r 2 (hu.mk u) x)])
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hA)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_ofNat]
  have hm1 : Measurable fun x => ENNReal.ofReal (steinAvg U a r 1 (hu.mk u) x ^ 2) :=
    ((measurable_steinAvg U a r 1 hvm).pow_const 2).ennreal_ofReal
  have hI : ∫⁻ y in U, ENNReal.ofReal (hu.mk u y ^ 2) = ∫⁻ y in U, ENNReal.ofReal (u y ^ 2) :=
    lintegral_congr_ae (huv.mono fun y hy => by simp only [hy])
  calc ∫⁻ x in steinRegion U r, ENNReal.ofReal (steinRaw U a r u x ^ 2)
      ≤ ∫⁻ x in steinRegion U r, (8 * ENNReal.ofReal (steinAvg U a r 1 (hu.mk u) x ^ 2) +
          2 * ENNReal.ofReal (steinAvg U a r 2 (hu.mk u) x ^ 2)) := setLIntegral_mono' hT hpt
    _ = 8 * (∫⁻ x in steinRegion U r, ENNReal.ofReal (steinAvg U a r 1 (hu.mk u) x ^ 2)) +
          2 * ∫⁻ x in steinRegion U r, ENNReal.ofReal (steinAvg U a r 2 (hu.mk u) x ^ 2) := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul' (8 : ℝ≥0∞) _ (by simp),
          lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)]
    _ ≤ 8 * (ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (hu.mk u y ^ 2)) +
          2 * (ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (hu.mk u y ^ 2)) :=
        add_le_add (mul_le_mul_right (h 1 le_rfl one_le_two _ hvm) 8)
          (mul_le_mul_right (h 2 one_le_two le_rfl _ hvm) 2)
    _ = _ := by
        rw [hI, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10), ENNReal.ofReal_ofNat]
        ring

end QSH
