import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationSemigroupGrad

/-!
# The representation (9.3) of the corrector: `∇P(T)φ_e` at scale `√T` (library, piece E5 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595), in its restated
form (b23r). By the route sketched in batches/b23r-chk2.md (c) (lc-team-c), item 3: the
gradient of `v_T = P(T)φ_e` (`gradSemigroup`, piece E3) is small at scale `√T`, by
sublinearity.

* `integral_gauss_scale`: `∫ e^{-(β/T)|y − x|²} dy = T^{d/2} (π/β)^{d/2}`.
* `exists_lintegral_gaussScale_gradY_le`: `∫ e^{-(β/T)|y − x|²} |∇_yP(T, z, y)| dy
  ≤ C T^{-1/2} e^{-(c₁/T)|z − x|²}`, with `C`, `c₁` independent of `T`: the ball bound (9.9)
  (`exists_greenGradient_ball_bound`, balls of radius `√T/4`) averaged over the centres
  (`lintegral_gauss_mul_le_of_ball`), then `2ab ≤ εa² + b²/ε` at the scale of `T`.
* `exists_lintegral_gaussScale_gradSemigroup_le`: for sublinear `φ`, the `√T`-scale average
  `T^{-d/2} ∫ e^{-(β/T)|y − x|²} |∇v_T(y)| dy` tends to `0` as `T → ∞` (Tonelli, the bound
  above, and `exists_integral_heatKernel_mul_abs_le_of_sublinear`: the Gaussian averages of a
  sublinear function at scale `√s` are `o(√s)`).

Change of detail against the sketch b23r-chk2 (c), item 3 ("by parabolic Caccioppoli at scale
√T, (E.7) and sublinearity"): the `√T`-scale bound on `∇v_T` is taken from the Green gradient
bound (9.9), which the book derives from (E.8) and the time-slice gradient estimate of Lemma 8.2
(AKM.txt 21665–21675), applied under the integral `∇v_T = ∫ ∇_yP(T, z, ·) φ(z) dz`; no caloric
extension of `v_T` and no Caccioppoli inequality for `v_T` itself are used.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- `∫ e^{-(β/T)|y − x|²} dy = T^{d/2} (π/β)^{d/2}`. -/
theorem integral_gauss_scale {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) (x : Vec d) :
    ∫ y, Real.exp (-(β / T) * euclideanSq (y - x)) =
      T ^ ((d : ℝ) / 2) * (Real.pi / β) ^ ((d : ℝ) / 2) := by
  rw [← (integral_gauss_rpow hβ hT x).2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← mul_assoc, ← Real.rpow_add hT, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_mul, euclideanSq_sub_comm y x]
  congr 1
  ring

/-- **The Green gradient against a Gaussian at scale `√T`** (from (9.9), AKM.txt 21667–21675):
`∫ e^{-(β/T)|y − x|²} |∇_yP(T, z, y)| dy ≤ C T^{-1/2} e^{-(c₁/T)|z − x|²}`, with `C` and `c₁`
independent of `T`, `x`, `z` and of the coefficient field. -/
theorem exists_lintegral_gaussScale_gradY_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG D : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG D →
      Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x)) →
      ∀ T : ℝ, 0 < T → ∀ x z : Vec d,
        ∫⁻ y, ENNReal.ofReal (Real.exp (-(β / T) * euclideanSq (y - x)) *
            euclideanNorm (D T z y)) ≤
          ENNReal.ofReal (C / Real.sqrt T * Real.exp (-(c₁ / T) * euclideanSq (z - x))) := by
  obtain ⟨K, hK, hball⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set A₀ : ℝ := (Real.pi / β) ^ ((d : ℝ) / 2) with hA₀
  set A₁ : ℝ := (Real.pi / (β / 4)) ^ ((d : ℝ) / 2) with hA₁
  have hA₀0 : 0 < A₀ := by positivity
  have hA₁0 : 0 < A₁ := by positivity
  set m₀ : ℝ := min (β / 4) ((2 * Λ)⁻¹ / 2) / 2 with hm₀
  have hm₀0 : 0 < m₀ := by
    have : 0 < min (β / 4) ((2 * Λ)⁻¹ / 2) := lt_min (by positivity) (by positivity)
    positivity
  refine ⟨(A₀ + Real.exp (β / 16) * K ^ 2 * A₁) / 2, m₀ / 2, by positivity, by positivity, ?_⟩
  intro a G DxG D hG hm hY T hT x z
  set c : ℝ := β / T with hcdef
  have hc : 0 < c := by positivity
  set ρ : ℝ := Real.sqrt T / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set V : ℝ := volume.real (ball (0 : Vec d) ρ) with hV
  have hV0 : 0 < V := volume_real_ball_pos 0 hρ0
  have hVe : volume (ball (0 : Vec d) ρ) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  set p : ℝ := T ^ ((d : ℝ) / 2) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hT _
  have hpinv : T ^ (-(d : ℝ) / 2) = p⁻¹ := by
    rw [hp, ← Real.rpow_neg hT.le]
    congr 1
    ring
  have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hsT0 : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  set K₁ : ℝ := K * T ^ (-(d : ℝ) / 2) / Real.sqrt T with hK₁
  set b : ℝ := (2 * Λ)⁻¹ / (2 * T) with hbdef
  have hb0 : 0 < b := by positivity
  set m : ℝ := min (c / 2 / 2) b / 2 with hmdef
  have hmm : m = m₀ / T := by
    rw [hmdef, hm₀, hcdef, hbdef, show β / T / 2 / 2 = (β / 4) / T by ring,
      show (2 * Λ)⁻¹ / (2 * T) = ((2 * Λ)⁻¹ / 2) / T by ring, min_div_div_right hT.le]
    ring
  set I₀ : ℝ := ∫ y, Real.exp (-c * euclideanSq (y - x)) with hI₀
  set I₁ : ℝ := ∫ y', Real.exp (-(c / 2 / 2) * euclideanSq (y' - x)) with hI₁
  have hI₀e : I₀ = p * A₀ := by
    rw [hI₀, hcdef]
    exact integral_gauss_scale hβ hT x
  have hI₁e : I₁ = p * A₁ := by
    rw [hI₁, show c / 2 / 2 = (β / 4) / T by rw [hcdef]; ring]
    exact integral_gauss_scale (by positivity) hT x
  set C₂ : ℝ := Real.exp (c * ρ ^ 2) * K₁ ^ 2 * I₁ with hC₂
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂, hI₁e]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mul_pos hp0 hA₁0).le
  have hDm : Measurable (fun y => D T z y) :=
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hq : Measurable (fun y => euclideanSq (D T z y)) :=
    continuous_euclideanSq.measurable.comp hDm
  -- the ball bound, at every centre
  have hb' : ∀ y', ∫⁻ y in ball y' ρ, ENNReal.ofReal (euclideanSq (D T z y)) ≤
      ENNReal.ofReal (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y'))) := fun y' => by
    refine (hball a G DxG D hG hm hY T hT z y').trans (le_of_eq ?_)
    congr 1
    have e : Real.exp (-b * euclideanSq (z - y')) =
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (z - y') / (4 * T)) ^ 2 := by
      rw [← Real.exp_nat_mul, hbdef]
      congr 1
      field_simp
      ring
    rw [e, hV, hρ, hK₁, div_pow, div_pow, hsT]
    ring
  -- the squared bound
  have hsq : ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
      euclideanSq (D T z y)) ≤ ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by
    have havg := lintegral_gauss_mul_le_of_ball hq hρ0 hc x hb'
    have hr : ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) *
        Real.exp (-(c / 2) * euclideanSq (y' - x))) *
          ENNReal.ofReal (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y'))) ≤
        ENNReal.ofReal V * ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by
      calc ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) *
            Real.exp (-(c / 2) * euclideanSq (y' - x))) *
              ENNReal.ofReal (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y')))
          ≤ ∫⁻ y', ENNReal.ofReal (Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) *
              Real.exp (-m * euclideanSq (z - x))) *
              ENNReal.ofReal (Real.exp (-(c / 2 / 2) * euclideanSq (y' - x))) := by
            refine lintegral_mono fun y' => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h := gauss_mul_gauss_le (by positivity : 0 < c / 2) hb0 x y' z
            have hpos : 0 ≤ Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) := by positivity
            calc Real.exp (c * ρ ^ 2) * Real.exp (-(c / 2) * euclideanSq (y' - x)) *
                  (V * K₁ ^ 2 * Real.exp (-b * euclideanSq (z - y')))
                = Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) * (Real.exp (-(c / 2) *
                    euclideanSq (y' - x)) * Real.exp (-b * euclideanSq (z - y'))) := by ring
              _ ≤ Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) *
                  (Real.exp (-m * euclideanSq (z - x)) *
                    Real.exp (-(c / 2 / 2) * euclideanSq (y' - x))) :=
                  mul_le_mul_of_nonneg_left h hpos
              _ = _ := by ring
        _ = ENNReal.ofReal (Real.exp (c * ρ ^ 2) * (V * K₁ ^ 2) *
              Real.exp (-m * euclideanSq (z - x))) * ENNReal.ofReal I₁ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_gauss_sub_eq (by positivity) x]
        _ = ENNReal.ofReal V * ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hV0.le, hC₂]
            congr 1
            ring
    rw [hVe] at havg
    have h := havg.trans hr
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hV0).ne' ENNReal.ofReal_ne_top).1 h
  -- `2ab ≤ εa² + b²/ε`, with `ε` at the scale of `T`
  set E : ℝ := Real.exp (-(m / 2) * euclideanSq (z - x)) with hE
  set ε : ℝ := (p * Real.sqrt T)⁻¹ * E with hε
  have hε0 : 0 < ε := by positivity
  have hpt : ∀ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanNorm (D T z y)) ≤
      ENNReal.ofReal (ε / 2 * Real.exp (-c * euclideanSq (y - x))) +
        ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
          euclideanSq (D T z y)) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by
        have := zero_le_euclideanSq (D T z y)
        positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set w := Real.exp (-c * euclideanSq (y - x)) with hw
    have hw0 : 0 < w := Real.exp_pos _
    rw [← sq_euclideanNorm]
    set n := euclideanNorm (D T z y)
    have key : ε / 2 * w + 1 / (2 * ε) * (w * n ^ 2) - w * n = w * (ε - n) ^ 2 / (2 * ε) := by
      field_simp
      ring
    have : 0 ≤ w * (ε - n) ^ 2 / (2 * ε) := by positivity
    linarith
  have hmeas1 : Measurable (fun y : Vec d =>
      ENNReal.ofReal (ε / 2 * Real.exp (-c * euclideanSq (y - x)))) :=
    (measurable_const.mul (continuous_gauss_sub c x).measurable).ennreal_ofReal
  have hcρ : c * ρ ^ 2 = β / 16 := by
    rw [hcdef, hρ, div_pow, hsT]
    field_simp
    ring
  have hEE : Real.exp (-m * euclideanSq (z - x)) = E * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  have hE' : E = Real.exp (-(m₀ / 2 / T) * euclideanSq (z - x)) := by
    rw [hE, hmm]
    congr 2
    ring
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-(β / T) * euclideanSq (y - x)) * euclideanNorm (D T z y))
      ≤ ∫⁻ y, (ENNReal.ofReal (ε / 2 * Real.exp (-c * euclideanSq (y - x))) +
          ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
            euclideanSq (D T z y))) := lintegral_mono hpt
    _ = ENNReal.ofReal (ε / 2) * ENNReal.ofReal I₀ + ENNReal.ofReal (1 / (2 * ε)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) * euclideanSq (D T z y)) := by
        rw [lintegral_add_left hmeas1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ε / 2)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gauss_sub_eq hc x]
    _ ≤ ENNReal.ofReal (ε / 2) * ENNReal.ofReal I₀ + ENNReal.ofReal (1 / (2 * ε)) *
          ENNReal.ofReal (C₂ * Real.exp (-m * euclideanSq (z - x))) := by gcongr
    _ = ENNReal.ofReal ((A₀ + Real.exp (β / 16) * K ^ 2 * A₁) / 2 / Real.sqrt T *
          Real.exp (-(m₀ / 2 / T) * euclideanSq (z - x))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [← hE', hEE, hC₂, hcρ, hI₀e, hI₁e, hK₁, hpinv, hε]
        field_simp

/-- `|∇v_T(y)| ≤ d ∫ |∇_yP(T, z, y)| |φ(z)| dz` (componentwise, `|v| ≤ ∑ |v_i|`). -/
theorem ofReal_norm_gradSemigroup_le (D : ℝ → Vec d → Vec d → Vec d) (φ : Vec d → ℝ) (T : ℝ)
    (y : Vec d) :
    ENNReal.ofReal (euclideanNorm (gradSemigroup D φ T y)) ≤
      (d : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (euclideanNorm (D T z y) * |φ z|) := by
  calc ENNReal.ofReal (euclideanNorm (gradSemigroup D φ T y))
      ≤ ENNReal.ofReal (∑ i, |gradSemigroup D φ T y i|) :=
        ENNReal.ofReal_le_ofReal (euclideanNorm_le_sum_abs _)
    _ = ∑ i, ENNReal.ofReal |gradSemigroup D φ T y i| :=
        ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _
    _ ≤ ∑ _i : Fin d, ∫⁻ z, ENNReal.ofReal (euclideanNorm (D T z y) * |φ z|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm (fun z => D T z y i * φ z)).trans
          (lintegral_mono fun z => ?_)
        rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (abs_apply_le_euclideanNorm'' _ _) (abs_nonneg _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`∇v_T` is small at scale `√T`** (b23r-chk2 (c), item 3): for a sublinear `φ`,
`T^{-d/2} ∫ e^{-(β/T)|y − x|²} |∇v_T(y)| dy ≤ ε` for all large `T`. -/
theorem exists_lintegral_gaussScale_gradSemigroup_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) {β : ℝ} (hβ : 0 < β) {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ}
    {DxG D : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hloc : ∀ R : ℝ, 0 < R → MemLp φ 2 (volume.restrict (ball 0 R)))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
      (φ x - ⨍ y in ball 0 R, φ y) ^ 2)) atTop (𝓝 0)) (x : Vec d) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 < S ∧ ∀ T : ℝ, S ≤ T →
      ∫⁻ y, ENNReal.ofReal (T ^ (-(d : ℝ) / 2) * (Real.exp (-(β / T) * euclideanSq (y - x)) *
        euclideanNorm (gradSemigroup D φ T y))) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, c₁, hC, hc₁, hb⟩ := exists_lintegral_gaussScale_gradY_le hE1 hΛ hβ
  set A : ℝ := (Real.pi / c₁) ^ ((d : ℝ) / 2) with hA
  have hA0 : 0 < A := by positivity
  set κ : ℝ := Real.sqrt (1 / (4 * c₁)) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  set M : ℝ := (d : ℝ) * C * A * κ with hM
  have hM0 : 0 ≤ M := by positivity
  set δ : ℝ := ε / (M + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨S₀, -, hS⟩ := exists_integral_heatKernel_mul_abs_le_of_sublinear hφm hloc hsub hδ0
  refine ⟨max 1 (4 * c₁ * max S₀ (euclideanNorm x ^ 2)),
    lt_of_lt_of_le one_pos (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hT)
  set s : ℝ := T / (4 * c₁) with hs
  have hsT : max S₀ (euclideanNorm x ^ 2) ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]
    have := (le_max_right _ _).trans hT
    linarith
  have hxs : euclideanNorm x ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hsT)
  obtain ⟨hint, hle⟩ := hS s ((le_max_left _ _).trans hsT) x hxs
  have hsq : Real.sqrt s = Real.sqrt T * κ := by
    rw [hs, hκ, show T / (4 * c₁) = T * (1 / (4 * c₁)) by ring, Real.sqrt_mul hT0.le]
  set w : ℝ := T ^ (-(d : ℝ) / 2) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hT0 _
  set F : Vec d → Vec d → ℝ≥0∞ := fun y z => ENNReal.ofReal
    (Real.exp (-(β / T) * euclideanSq (y - x)) * euclideanNorm (D T z y)) *
      ENNReal.ofReal |φ z| with hF
  have hd : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  -- pointwise in `y`
  have hA1 : ∀ y, ENNReal.ofReal (w * (Real.exp (-(β / T) * euclideanSq (y - x)) *
      euclideanNorm (gradSemigroup D φ T y))) ≤
        ENNReal.ofReal w * (d : ℝ≥0∞) * ∫⁻ z, F y z := fun y => by
    rw [ENNReal.ofReal_mul hw0.le, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    gcongr ENNReal.ofReal w * ?_
    calc ENNReal.ofReal (Real.exp (-(β / T) * euclideanSq (y - x))) *
          ENNReal.ofReal (euclideanNorm (gradSemigroup D φ T y))
        ≤ ENNReal.ofReal (Real.exp (-(β / T) * euclideanSq (y - x))) *
          ((d : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (euclideanNorm (D T z y) * |φ z|)) := by
          gcongr
          exact ofReal_norm_gradSemigroup_le D φ T y
      _ = (d : ℝ≥0∞) * ∫⁻ z, F y z := by
          rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun z => ?_
          rw [hF]
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (zero_le_euclideanNorm _))]
          congr 1
          ring
  -- Tonelli
  have hFm : AEMeasurable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Measurable (fun q : Vec d × Vec d => ENNReal.ofReal
        (Real.exp (-(β / T) * euclideanSq (q.1 - x)) * euclideanNorm (D T q.2 q.1))) := by
      refine (Measurable.mul ?_ ?_).ennreal_ofReal
      · exact (continuous_gauss_sub _ x).measurable.comp measurable_fst
      · exact continuous_euclideanNorm'.measurable.comp (hm.comp (measurable_const.prodMk
          (measurable_snd.prodMk measurable_fst)))
    have h2 : AEMeasurable (fun q : Vec d × Vec d => ENNReal.ofReal |φ q.2|)
        (volume.prod volume) :=
      ((hφm.aemeasurable.abs).ennreal_ofReal).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul h2
  have hinner : ∀ z, ∫⁻ y, F y z ≤ ENNReal.ofReal
      (C / Real.sqrt T * Real.exp (-(c₁ / T) * euclideanSq (z - x))) * ENNReal.ofReal |φ z| :=
    fun z => by
      rw [hF]
      dsimp only
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hb a G DxG D hG hm hY T hT0 x z
  have hheat : ∀ z, ENNReal.ofReal w * (ENNReal.ofReal
      (C / Real.sqrt T * Real.exp (-(c₁ / T) * euclideanSq (z - x))) * ENNReal.ofReal |φ z|) =
        ENNReal.ofReal (C / Real.sqrt T * A) *
          ENNReal.ofReal (euclideanHeatKernel s (x - z) * |φ z|) := fun z => by
    have hg := gauss_eq_heatKernel hc₁ hT0 z x
    have hk : 0 ≤ euclideanHeatKernel s (x - z) := euclideanHeatKernel_nonneg (by positivity) _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hs, ← hA, ← hw] at *
    calc w * (C / Real.sqrt T * Real.exp (-(c₁ / T) * euclideanSq (z - x)) * |φ z|)
        = C / Real.sqrt T * (w * Real.exp (-c₁ * euclideanSq (z - x) / T)) * |φ z| := by
          rw [show -(c₁ / T) * euclideanSq (z - x) = -c₁ * euclideanSq (z - x) / T by ring]
          ring
      _ = _ := by
          rw [hg]
          ring
  calc ∫⁻ y, ENNReal.ofReal (w * (Real.exp (-(β / T) * euclideanSq (y - x)) *
        euclideanNorm (gradSemigroup D φ T y)))
      ≤ ∫⁻ y, ENNReal.ofReal w * (d : ℝ≥0∞) * ∫⁻ z, F y z := lintegral_mono hA1
    _ = ENNReal.ofReal w * (d : ℝ≥0∞) * ∫⁻ z, ∫⁻ y, F y z := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd),
          lintegral_lintegral_swap hFm]
    _ ≤ ENNReal.ofReal w * (d : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal
          (C / Real.sqrt T * Real.exp (-(c₁ / T) * euclideanSq (z - x))) *
            ENNReal.ofReal |φ z| := by
        gcongr with z
        exact hinner z
    _ = (d : ℝ≥0∞) * (ENNReal.ofReal (C / Real.sqrt T * A) *
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel s (x - z) * |φ z|)) := by
        rw [mul_comm (ENNReal.ofReal w), mul_assoc,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hheat]
    _ = (d : ℝ≥0∞) * (ENNReal.ofReal (C / Real.sqrt T * A) *
          ENNReal.ofReal (∫ z, euclideanHeatKernel s (x - z) * |φ z|)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
          mul_nonneg (euclideanHeatKernel_nonneg (by positivity) _) (abs_nonneg _))]
    _ ≤ (d : ℝ≥0∞) * (ENNReal.ofReal (C / Real.sqrt T * A) * ENNReal.ofReal (δ * Real.sqrt s)) := by
        gcongr
    _ = ENNReal.ofReal (M * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [hsq, hM]
        have : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hT0).ne'
        field_simp
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end CorrectorRepresentation

end QSH
