import QuantitativeStochasticHomogenization.Ch07.Sec02.MaximalMollifiedDomain
import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv

/-!
# Section 7.3: from the scale `ρ ≥ ε` to the scale `ε` on a Lipschitz domain

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, the step of the proof of Theorem 7.16 after (7.57): "it is easy to see from
the properties of `X` that `‖ζ_{εX(·/ε)} ∗ 1_U |F^ε|²‖_{L^{p/2}(U)} ≤ C ‖ζ_ε ∗ 1_U |F^ε|²‖_{L^{p/2}(U)}`,
and similarly for `∇T_ε`". The only property of the scale used is `ρ = εX(·/ε) ≥ ε` (`X ≥ 1`); the
norms are on `U`, by the interior density of the Lipschitz domain `U`.

Let `U` be a bounded Lipschitz domain, `ε ∈ (0, 2]`, and `f ≥ 0` integrable and supported in `U`
(in the application `f = 1_U |F|²`, `indicatorSqNorm`).

* `exists_ofReal_le_setLIntegral_scaledMollifier_of_isLipschitzDomain`: interior density,
  `∫_U ζ_ε(z - y) dz ≥ c₀(U, d) > 0` for `y ∈ U`. The mollifier is at least `c ε^{-d}` on
  `B_{ε/2}`, and `|B_{ε/2}(y) ∩ U| ≥ c (ε/2)^d`
  (`exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain`).
* `exists_ofReal_mul_lintegral_le_setLIntegral_mollifierConv_of_isLipschitzDomain`: by Tonelli,
  `c₀ ∫ f ≤ ∫_U ζ_ε ∗ f`.
* `exists_coarsenedMaximalFunction_le_maximalFunction_indicator_mollifierConv`: for `r ≥ ε` and every
  `x`, Tonelli and the support of `ζ_ε(· - y) ⊆ B_ε(y) ⊆ B_{2r}(x)` (`y ∈ B_r(x)`) give
  `c₀ ∫_{B_r(x)} f ≤ ∫_{B_{2r}(x)} 1_U (ζ_ε ∗ f)`; hence `M_ρ f(x) ≤ C M(1_U · ζ_ε ∗ f)(x)` wherever
  `ρ(x) ≥ ε`, since `M_ρ f(x)` only uses radii `r > ρ(x)`.
* `exists_ofReal_variableMollifierConv_le_maximalFunction_indicator_mollifierConv`: the same bound
  for `ζ_ρ ∗ f(x)`, from `ζ_ρ ∗ f ≤ C M_ρ f` (Section 7.1).
* `exists_normalizedLqNorm_coarsenedMaximalFunction_le_eLpNorm_mollifierConv`: for `q ∈ (1, ∞)`,
  `‖M_ρ f‖_{L̲^q(U)} + ‖ζ_ρ ∗ f‖_{L̲^q(U)} ≤ C ‖ζ_ε ∗ f‖_{L^q(U)}`, by Lemma D.4 applied to
  `1_U · ζ_ε ∗ f`.
* `exists_lintegral_le_eLpNorm_mollifierConv_of_isLipschitzDomain`: for `q ∈ [1, ∞)`,
  `‖f‖_{L̲¹(U)} ≤ C ‖ζ_ε ∗ f‖_{L^q(U)}` (Hölder on `U`), which bounds the energy terms of
  (7.56)-(7.57).
* `exists_scaleComparison_of_isLipschitzDomain`: the three bounds for `f = 1_U h` and `q = p/2`,
  `p > 2`, in the form used in the proof of Theorem 7.16.

No regularity of `ρ` is used (neither measurability nor the Lipschitz bound), and `ρ ≥ ε` is only
needed on `U`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem measurableSet_ball_sc (x : Vec d) (r : ℝ) : MeasurableSet (ball x r) :=
  (isOpen_lt (mollifier_continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

private theorem volume_unit_ball_ne_top_sc : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

private theorem volume_unit_ball_toReal_pos_sc : 0 < (volume (ball (0 : Vec d) 1)).toReal := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_toReal_pos 0 one_pos

private theorem volume_ball_eq_ofReal_mul_sc (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d * (volume (ball (0 : Vec d) 1)).toReal) := by
  rw [volume_ball_eq_ofReal_pow_mul x hr, ENNReal.ofReal_mul (pow_nonneg hr.le d),
    ENNReal.ofReal_toReal volume_unit_ball_ne_top_sc]

private theorem volume_ne_zero_of_isLipschitzDomain_sc {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) : volume U ≠ 0 := by
  obtain ⟨c, hc, hlow⟩ :=
    exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain hU hUb one_pos
  obtain ⟨x₀, hx₀⟩ := hU.2.1.nonempty
  refine (lt_of_lt_of_le ?_ ((hlow x₀ (subset_closure hx₀) 1 one_pos).trans
    (measure_mono Set.inter_subset_right))).ne'
  rw [min_self, one_pow, mul_one]
  exact ENNReal.ofReal_pos.2 hc

/-- The standard mollifier from below: `ζ_ε(x) ≥ c ε^{-d}` for `|x| < ε/2`. -/
private theorem exists_scaledMollifier_ge_sc :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Vec d, euclideanNorm x < ε / 2 →
      c * (ε ^ d)⁻¹ ≤ scaledMollifier ε x := by
  set I : ℝ := ∫ y : Vec d, standardMollifierProfile y with hIdef
  have hI : 0 < I := integral_standardMollifierProfile_pos
  refine ⟨I⁻¹ * Real.exp (-(4 / 3)), mul_pos (inv_pos.2 hI) (Real.exp_pos _), fun ε hε x hx => ?_⟩
  have hu : euclideanNorm (ε⁻¹ • x) < 1 / 2 := by
    rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div, div_lt_iff₀ hε]
    linarith
  have hsq : euclideanSq (ε⁻¹ • x) < 1 / 4 := by
    have hu' : Real.sqrt (euclideanSq (ε⁻¹ • x)) < 1 / 2 := hu
    have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).1 hu'
    linarith
  have hprof : Real.exp (-(4 / 3)) ≤ standardMollifierProfile (ε⁻¹ • x) := by
    unfold standardMollifierProfile expNegInvGlue
    have hpos : ¬ (1 - euclideanSq (ε⁻¹ • x) ≤ 0) := by linarith
    simp only [hpos, ↓reduceIte]
    apply Real.exp_le_exp.2
    have : (1 - euclideanSq (ε⁻¹ • x))⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    linarith
  have hε' : 0 ≤ (ε ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hε.le d)
  calc I⁻¹ * Real.exp (-(4 / 3)) * (ε ^ d)⁻¹ = (ε ^ d)⁻¹ * (I⁻¹ * Real.exp (-(4 / 3))) := by ring
    _ ≤ (ε ^ d)⁻¹ * (I⁻¹ * standardMollifierProfile (ε⁻¹ • x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprof (inv_nonneg.2 hI.le)) hε'
    _ = scaledMollifier ε x := by unfold scaledMollifier standardMollifier; rfl

/-- **Volume comparison of averages over `B_r` and `B_{2r}`**. -/
private theorem average_ball_le_of_mul_le_sc (F G : Vec d → ℝ≥0∞) (x : Vec d) {r κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ)
    (h : ENNReal.ofReal κ * ∫⁻ y in ball x r, F y ≤ ∫⁻ z in ball x (2 * r), G z) :
    (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, F y ≤
      ENNReal.ofReal (2 ^ d / κ) * ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) := by
  have h2r : 0 < 2 * r := by positivity
  have h0 : volume (ball x r) ≠ 0 := by
    rw [volume_ball_eq_ofReal_mul_sc x hr]
    exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos hr d) volume_unit_ball_toReal_pos_sc)).ne'
  have htop : volume (ball x r) ≠ ⊤ := by
    rw [volume_ball_eq_ofReal_mul_sc x hr]; exact ENNReal.ofReal_ne_top
  have h0' : volume (ball x (2 * r)) ≠ 0 := by
    rw [volume_ball_eq_ofReal_mul_sc x h2r]
    exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos h2r d) volume_unit_ball_toReal_pos_sc)).ne'
  have htop' : volume (ball x (2 * r)) ≠ ⊤ := by
    rw [volume_ball_eq_ofReal_mul_sc x h2r]; exact ENNReal.ofReal_ne_top
  have hX : volume (ball x (2 * r)) = ENNReal.ofReal (2 ^ d) * volume (ball x r) := by
    rw [volume_ball_eq_ofReal_mul_sc x h2r, volume_ball_eq_ofReal_mul_sc x hr, ← ENNReal.ofReal_mul
      (pow_nonneg zero_le_two d), mul_pow, mul_assoc]
  have hratio : (volume (ball x r))⁻¹ * volume (ball x (2 * r)) = ENNReal.ofReal (2 ^ d) := by
    rw [hX, mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
  have hF : ∫⁻ y in ball x r, F y ≤ ENNReal.ofReal κ⁻¹ * ∫⁻ z in ball x (2 * r), G z := by
    calc ∫⁻ y in ball x r, F y
        = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * ∫⁻ y in ball x r, F y) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h
  calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, F y
      ≤ (volume (ball x r))⁻¹ * (ENNReal.ofReal κ⁻¹ * ∫⁻ z in ball x (2 * r), G z) :=
        mul_le_mul' le_rfl hF
    _ = ENNReal.ofReal κ⁻¹ * ((volume (ball x r))⁻¹ * volume (ball x (2 * r))) *
          ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) := by
        rw [show ENNReal.ofReal κ⁻¹ * ((volume (ball x r))⁻¹ * volume (ball x (2 * r))) *
            ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) =
          ENNReal.ofReal κ⁻¹ * (volume (ball x r))⁻¹ *
            ((volume (ball x (2 * r)) * (volume (ball x (2 * r)))⁻¹) *
              ∫⁻ z in ball x (2 * r), G z) by ring,
          ENNReal.mul_inv_cancel h0' htop', one_mul]
        ring
    _ = ENNReal.ofReal (2 ^ d / κ) *
          ((volume (ball x (2 * r)))⁻¹ * ∫⁻ z in ball x (2 * r), G z) := by
        rw [hratio, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_eq_div]

/-- The normalized norm is monotone, with a constant factor: if `F ≤ a G` on `U`, then
`‖F‖_{L̲^q(U)} ≤ a ‖G‖_{L̲^q(U)}`. -/
private theorem normalizedLqNorm_le_mul_of_le_sc {U : Set (Vec d)} (hUm : MeasurableSet U)
    {q : ℝ} (hq : 0 < q) {F G : Vec d → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : ∀ x ∈ U, F x ≤ a * G x) :
    normalizedLqNorm U q F ≤ a * normalizedLqNorm U q G := by
  unfold normalizedLqNorm
  have h1 : ∫⁻ x in U, F x ^ q ≤ ∫⁻ x in U, (a * G x) ^ q :=
    setLIntegral_mono' hUm fun x hx => ENNReal.rpow_le_rpow (h x hx) hq.le
  have h2 : ∫⁻ x in U, (a * G x) ^ q = a ^ q * ∫⁻ x in U, G x ^ q := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ha)
  calc ((volume U)⁻¹ * ∫⁻ x in U, F x ^ q) ^ (1 / q)
      ≤ ((volume U)⁻¹ * (a ^ q * ∫⁻ x in U, G x ^ q)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (h1.trans h2.le)) (by positivity)
    _ = a * ((volume U)⁻¹ * ∫⁻ x in U, G x ^ q) ^ (1 / q) := by
        rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-! ## The convolution `ζ_ε ∗ f` and Tonelli -/

private theorem integrable_kernel_mul_sc {ε : ℝ} (hε : 0 < ε) (z : Vec d) {f : Vec d → ℝ}
    (hf : Integrable f) : Integrable (fun y => scaledMollifier ε (z - y) * f y) := by
  have hC : ∀ y : Vec d, ‖scaledMollifier ε (z - y)‖ ≤
      (∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹ := fun y => by
    rw [Real.norm_of_nonneg (scaledMollifier_nonneg hε _)]
    exact scaledMollifier_le hε _
  exact hf.bdd_mul (contDiff_scaledMollifier.continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall hC)

private theorem mollifierConv_nonneg_sc {ε : ℝ} (hε : 0 < ε) {f : Vec d → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (z : Vec d) : 0 ≤ mollifierConv ε f z :=
  integral_nonneg fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hf0 y)

private theorem ofReal_mollifierConv_eq_sc {ε : ℝ} (hε : 0 < ε) {f : Vec d → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hf : Integrable f) (z : Vec d) :
    ENNReal.ofReal (mollifierConv ε f z) =
      ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (z - y)) * ENNReal.ofReal (f y) := by
  unfold mollifierConv
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_kernel_mul_sc hε z hf)
    (Eventually.of_forall fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hf0 y))]
  exact lintegral_congr fun y => ENNReal.ofReal_mul (scaledMollifier_nonneg hε _)

/-- **Tonelli**: `∫_A ζ_ε ∗ f = ∫ f(y) (∫_A ζ_ε(z - y) dz) dy`. -/
private theorem setLIntegral_ofReal_mollifierConv_eq_sc {ε : ℝ} (hε : 0 < ε) {f : Vec d → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hf : Integrable f) (A : Set (Vec d)) :
    ∫⁻ z in A, ENNReal.ofReal (mollifierConv ε f z) =
      ∫⁻ y, ENNReal.ofReal (f y) * ∫⁻ z in A, ENNReal.ofReal (scaledMollifier ε (z - y)) := by
  simp_rw [ofReal_mollifierConv_eq_sc hε hf0 hf]
  have h1 : Measurable fun p : Vec d × Vec d =>
      ENNReal.ofReal (scaledMollifier ε (p.1 - p.2)) :=
    (contDiff_scaledMollifier.continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have h2 : AEMeasurable (fun p : Vec d × Vec d => ENNReal.ofReal (f p.2))
      ((volume.restrict A).prod (volume : Measure (Vec d))) :=
    hf.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  rw [lintegral_lintegral_swap (μ := volume.restrict A) (ν := volume) (h1.aemeasurable.mul h2)]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-! ## Interior density and the covering inequality -/

/-- **Interior density of a bounded Lipschitz domain against the mollifier**: there is
`c₀(U, d) > 0` with `∫_U ζ_ε(z - y) dz ≥ c₀` for every `y ∈ U` and `ε ∈ (0, 2]`. -/
theorem exists_ofReal_le_setLIntegral_scaledMollifier_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ y ∈ U,
      ENNReal.ofReal c₀ ≤ ∫⁻ z in U, ENNReal.ofReal (scaledMollifier ε (z - y)) := by
  obtain ⟨c, hc, hlow⟩ :=
    exists_ofReal_mul_min_pow_le_volume_ball_inter_of_isLipschitzDomain hU hUb one_pos
  obtain ⟨c₁, hc₁, hcm⟩ := exists_scaledMollifier_ge_sc (d := d)
  refine ⟨c₁ * c * (2 ^ d)⁻¹, by positivity, fun ε hε hε2 y hy => ?_⟩
  have hs : 0 < ε / 2 := by positivity
  have hmin : min (ε / 2) 1 = ε / 2 := min_eq_left (by linarith)
  have hUm : MeasurableSet U := hU.1.measurableSet
  have hεd : ε ^ d ≠ 0 := (pow_pos hε d).ne'
  have h2d : (2 : ℝ) ^ d ≠ 0 := (pow_pos two_pos d).ne'
  calc ENNReal.ofReal (c₁ * c * (2 ^ d)⁻¹)
      = ENNReal.ofReal (c₁ * (ε ^ d)⁻¹) * ENNReal.ofReal (c * min (ε / 2) 1 ^ d) := by
        rw [← ENNReal.ofReal_mul (by positivity), hmin, div_pow]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (c₁ * (ε ^ d)⁻¹) * volume (ball y (ε / 2) ∩ U) :=
        mul_le_mul' le_rfl (hlow y (subset_closure hy) _ hs)
    _ = ∫⁻ _ in ball y (ε / 2) ∩ U, ENNReal.ofReal (c₁ * (ε ^ d)⁻¹) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in ball y (ε / 2) ∩ U, ENNReal.ofReal (scaledMollifier ε (z - y)) :=
        setLIntegral_mono' ((measurableSet_ball_sc y _).inter hUm) fun z hz =>
          ENNReal.ofReal_le_ofReal (hcm ε hε (z - y) hz.1)
    _ ≤ _ := lintegral_mono_set Set.inter_subset_right

/-- **The covering inequality**: if `∫_U ζ_ε(z - y) dz ≥ c₀` on `U` and `f ≥ 0` is integrable and
supported in `U`, then `c₀ ∫_{B_r(x)} f ≤ ∫_{B_{2r}(x)} 1_U (ζ_ε ∗ f)` for every `x` and `r ≥ ε`:
for `y ∈ B_r(x)` the kernel `ζ_ε(· - y)` vanishes outside `B_ε(y) ⊆ B_{2r}(x)`. -/
private theorem ofReal_mul_lintegral_ball_le_sc {U : Set (Vec d)} (hUm : MeasurableSet U)
    {c₀ ε : ℝ} (hε : 0 < ε)
    (hden : ∀ y ∈ U, ENNReal.ofReal c₀ ≤ ∫⁻ z in U, ENNReal.ofReal (scaledMollifier ε (z - y)))
    {f : Vec d → ℝ} (hf0 : ∀ y, 0 ≤ f y) (hfU : ∀ y, y ∉ U → f y = 0) (hf : Integrable f)
    (x : Vec d) {r : ℝ} (hεr : ε ≤ r) :
    ENNReal.ofReal c₀ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤
      ∫⁻ z in ball x (2 * r), ‖U.indicator (mollifierConv ε f) z‖ₑ := by
  have hind : ∀ z, ‖U.indicator (mollifierConv ε f) z‖ₑ =
      U.indicator (fun z => ENNReal.ofReal (mollifierConv ε f z)) z := fun z => by
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        Real.enorm_eq_ofReal (mollifierConv_nonneg_sc hε hf0 z)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, enorm_zero]
  simp_rw [hind]
  rw [lintegral_indicator hUm, Measure.restrict_restrict hUm,
    setLIntegral_ofReal_mollifierConv_eq_sc hε hf0 hf]
  have hker : ∀ y ∈ ball x r, ∫⁻ z in U, ENNReal.ofReal (scaledMollifier ε (z - y)) =
      ∫⁻ z in U ∩ ball x (2 * r), ENNReal.ofReal (scaledMollifier ε (z - y)) := by
    intro y hy
    rw [Set.inter_comm, ← Measure.restrict_restrict (measurableSet_ball_sc x (2 * r)),
      ← lintegral_indicator (measurableSet_ball_sc x (2 * r))]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ball x (2 * r)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hz' : 2 * r ≤ euclideanNorm (z - x) := not_lt.1 hz
      have hy' : euclideanNorm (y - x) < r := hy
      have htri : euclideanNorm (z - x) ≤ euclideanNorm (z - y) + euclideanNorm (y - x) := by
        simpa only [sub_add_sub_cancel] using euclideanNorm_add_le (z - y) (y - x)
      rw [scaledMollifier_eq_zero_of_le hε (by linarith), ENNReal.ofReal_zero]
  calc ENNReal.ofReal c₀ * ∫⁻ y in ball x r, ‖f y‖ₑ
      = ∫⁻ y in ball x r, ENNReal.ofReal (f y) * ENNReal.ofReal c₀ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal (hf0 y), mul_comm]
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (f y) *
          ∫⁻ z in U ∩ ball x (2 * r), ENNReal.ofReal (scaledMollifier ε (z - y)) := by
        refine setLIntegral_mono' (measurableSet_ball_sc x r) fun y hy => ?_
        by_cases hyU : y ∈ U
        · rw [← hker y hy]
          exact mul_le_mul' le_rfl (hden y hyU)
        · simp [hfU y hyU]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **`∫ f ≤ c₀⁻¹ ∫_U ζ_ε ∗ f`**: for a bounded Lipschitz domain `U` there is `c₀(U, d) > 0` with
`c₀ ∫ f ≤ ∫_U ζ_ε ∗ f` for every `ε ∈ (0, 2]` and every `f ≥ 0` integrable and supported in `U`. -/
theorem exists_ofReal_mul_lintegral_le_setLIntegral_mollifierConv_of_isLipschitzDomain
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ f : Vec d → ℝ, (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ U → f y = 0) → Integrable f →
      ENNReal.ofReal c₀ * ∫⁻ y, ENNReal.ofReal (f y) ≤
        ∫⁻ z in U, ENNReal.ofReal (mollifierConv ε f z) := by
  obtain ⟨c₀, hc₀, hden⟩ :=
    exists_ofReal_le_setLIntegral_scaledMollifier_of_isLipschitzDomain hU hUb
  refine ⟨c₀, hc₀, fun ε hε hε2 f hf0 hfU hf => ?_⟩
  rw [setLIntegral_ofReal_mollifierConv_eq_sc hε hf0 hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  by_cases hyU : y ∈ U
  · rw [mul_comm]
    exact mul_le_mul' le_rfl (hden ε hε hε2 y hyU)
  · simp [hfU y hyU]

/-! ## Pointwise bounds by the maximal function of `1_U · ζ_ε ∗ f` -/

/-- **`M_ρ f ≤ C M(1_U · ζ_ε ∗ f)` where `ρ ≥ ε`**: for a bounded Lipschitz domain `U` there is
`C(U, d)` with `M_ρ f(x) ≤ C M(1_U · ζ_ε ∗ f)(x)` for every `ε ∈ (0, 2]`, every `f ≥ 0` integrable and
supported in `U`, and every `x` with `ρ(x) ≥ ε`. -/
theorem exists_coarsenedMaximalFunction_le_maximalFunction_indicator_mollifierConv
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ (ρ f : Vec d → ℝ), (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ U → f y = 0) → Integrable f → ∀ x : Vec d, ε ≤ ρ x →
      coarsenedMaximalFunction ρ f x ≤
        ENNReal.ofReal C * maximalFunction (U.indicator (mollifierConv ε f)) x := by
  obtain ⟨c₀, hc₀, hden⟩ :=
    exists_ofReal_le_setLIntegral_scaledMollifier_of_isLipschitzDomain hU hUb
  refine ⟨2 ^ d / c₀, by positivity, fun ε hε hε2 ρ f hf0 hfU hf x hρx => ?_⟩
  refine iSup₂_le fun r hr => ?_
  have hkey := ofReal_mul_lintegral_ball_le_sc hU.1.measurableSet hε (hden ε hε hε2) hf0 hfU hf
    x (hρx.trans hr.2.le)
  calc (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ
      ≤ ENNReal.ofReal (2 ^ d / c₀) * ((volume (ball x (2 * r)))⁻¹ *
          ∫⁻ z in ball x (2 * r), ‖U.indicator (mollifierConv ε f) z‖ₑ) :=
        average_ball_le_of_mul_le_sc _ _ x hr.1 hc₀ hkey
    _ ≤ _ := mul_le_mul' le_rfl (le_iSup₂_of_le (2 * r) (mul_pos two_pos hr.1) le_rfl)

/-- **`ζ_ρ ∗ f ≤ C M(1_U · ζ_ε ∗ f)` where `ρ ≥ ε`**, with `C(U, d)`, under the hypotheses of
`exists_coarsenedMaximalFunction_le_maximalFunction_indicator_mollifierConv`. -/
theorem exists_ofReal_variableMollifierConv_le_maximalFunction_indicator_mollifierConv
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ (ρ f : Vec d → ℝ), (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ U → f y = 0) → Integrable f → ∀ x : Vec d, ε ≤ ρ x →
      ENNReal.ofReal (variableMollifierConv ρ f x) ≤
        ENNReal.ofReal C * maximalFunction (U.indicator (mollifierConv ε f)) x := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ofReal_variableMollifierConv_le_coarsenedMaximalFunction (d := d)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_coarsenedMaximalFunction_le_maximalFunction_indicator_mollifierConv hU hUb
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun ε hε hε2 ρ f hf0 hfU hf x hρx => ?_⟩
  calc ENNReal.ofReal (variableMollifierConv ρ f x)
      ≤ ENNReal.ofReal C₁ * coarsenedMaximalFunction ρ f x := h₁ ρ f hf0 x (hε.trans_le hρx)
    _ ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₂ * maximalFunction (U.indicator (mollifierConv ε f)) x) :=
        mul_le_mul' le_rfl (h₂ ε hε hε2 ρ f hf0 hfU hf x hρx)
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]

/-! ## The norms on `U` -/

/-- **The scale comparison in `L^q(U)`**: for a bounded Lipschitz domain `U` and `q ∈ (1, ∞)` there
is `C(q, U, d)` with `‖M_ρ f‖_{L̲^q(U)} ≤ C ‖ζ_ε ∗ f‖_{L^q(U)}` and
`‖ζ_ρ ∗ f‖_{L̲^q(U)} ≤ C ‖ζ_ε ∗ f‖_{L^q(U)}` for every `ε ∈ (0, 2]`, every `ρ` with `ρ ≥ ε` on `U`
and every `f ≥ 0` integrable and supported in `U`. -/
theorem exists_normalizedLqNorm_coarsenedMaximalFunction_le_eLpNorm_mollifierConv
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {q : ℝ}
    (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ (ρ f : Vec d → ℝ), (∀ x ∈ U, ε ≤ ρ x) →
      (∀ y, 0 ≤ f y) → (∀ y, y ∉ U → f y = 0) → Integrable f →
      normalizedLqNorm U q (coarsenedMaximalFunction ρ f) ≤
          ENNReal.ofReal C *
            eLpNorm (mollifierConv ε f) (ENNReal.ofReal q) (volume.restrict U) ∧
        normalizedLqNorm U q (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) ≤
          ENNReal.ofReal C *
            eLpNorm (mollifierConv ε f) (ENNReal.ofReal q) (volume.restrict U) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_coarsenedMaximalFunction_le_maximalFunction_indicator_mollifierConv hU hUb
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_ofReal_variableMollifierConv_le_maximalFunction_indicator_mollifierConv hU hUb
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hUm : MeasurableSet U := hU.1.measurableSet
  have hU0 : volume U ≠ 0 := volume_ne_zero_of_isLipschitzDomain_sc hU hUb
  have hUtop : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  set K : ℝ≥0∞ := ((volume U)⁻¹) ^ (1 / q) with hKdef
  have hKtop : K ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.2 hU0)
  have hK0 : K ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.2 hUtop) (ENNReal.inv_ne_top.2 hU0)).ne'
  set CD : ℝ := 2 * ((5 : ℝ) ^ d * q / (q - 1)) ^ (1 / q) with hCD
  have hCD0 : 0 < CD :=
    mul_pos two_pos (Real.rpow_pos_of_pos (div_pos (by positivity) (sub_pos.2 hq)) _)
  have hKCD0 : K * ENNReal.ofReal CD ≠ 0 := mul_ne_zero hK0 (ENNReal.ofReal_pos.2 hCD0).ne'
  have hKCDtop : K * ENNReal.ofReal CD ≠ ⊤ := ENNReal.mul_ne_top hKtop ENNReal.ofReal_ne_top
  refine ⟨(K * ENNReal.ofReal CD).toReal * (C₁ + C₂),
    mul_pos (ENNReal.toReal_pos hKCD0 hKCDtop) (add_pos hC₁ hC₂),
    fun ε hε hε2 ρ f hρ hf0 hfU hf => ?_⟩
  set g : Vec d → ℝ := U.indicator (mollifierConv ε f) with hg
  set N : ℝ≥0∞ := eLpNorm (mollifierConv ε f) (ENNReal.ofReal q) (volume.restrict U) with hN
  -- Lemma D.4 for `g = 1_U · ζ_ε ∗ f`
  have hMg : normalizedLqNorm U q (maximalFunction g) ≤ K * ENNReal.ofReal CD * N := by
    by_cases hNtop : N = ⊤
    · rw [hNtop, ENNReal.mul_top hKCD0]
      exact le_top
    have hgN : eLpNorm g (ENNReal.ofReal q) volume = N :=
      eLpNorm_indicator_eq_eLpNorm_restrict hUm
    have hgmem : MemLp g (ENNReal.ofReal q) volume := by
      rw [memLp_iff, hgN]
      exact lt_top_iff_ne_top.2 hNtop
    have hD4 := eLpNorm_maximalFunction_le hq hgmem
    rw [hgN] at hD4
    have heL : eLpNorm (maximalFunction g) (ENNReal.ofReal q) volume =
        (∫⁻ x, maximalFunction g x ^ q) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top (measurable_maximalFunction _).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
      simp_rw [enorm_eq_self]
    calc normalizedLqNorm U q (maximalFunction g)
        = K * (∫⁻ x in U, maximalFunction g x ^ q) ^ (1 / q) := by
          unfold normalizedLqNorm
          exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ K * eLpNorm (maximalFunction g) (ENNReal.ofReal q) volume := by
          rw [heL]
          exact mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity))
      _ ≤ K * (ENNReal.ofReal CD * N) := mul_le_mul' le_rfl hD4
      _ = K * ENNReal.ofReal CD * N := (mul_assoc _ _ _).symm
  have hC : ∀ C' : ℝ, C' ≤ C₁ + C₂ →
      ENNReal.ofReal C' * normalizedLqNorm U q (maximalFunction g) ≤
        ENNReal.ofReal ((K * ENNReal.ofReal CD).toReal * (C₁ + C₂)) * N := by
    intro C' hC'
    calc ENNReal.ofReal C' * normalizedLqNorm U q (maximalFunction g)
        ≤ ENNReal.ofReal (C₁ + C₂) * (K * ENNReal.ofReal CD * N) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hC') hMg
      _ = _ := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKCDtop]
          ring
  have hMρ : normalizedLqNorm U q (coarsenedMaximalFunction ρ f) ≤
      ENNReal.ofReal C₁ * normalizedLqNorm U q (maximalFunction g) :=
    normalizedLqNorm_le_mul_of_le_sc hUm hq0 ENNReal.ofReal_ne_top fun x hx =>
      h₁ ε hε hε2 ρ f hf0 hfU hf x (hρ x hx)
  have hv : normalizedLqNorm U q (fun x => ENNReal.ofReal (variableMollifierConv ρ f x)) ≤
      ENNReal.ofReal C₂ * normalizedLqNorm U q (maximalFunction g) :=
    normalizedLqNorm_le_mul_of_le_sc hUm hq0 ENNReal.ofReal_ne_top fun x hx =>
      h₂ ε hε hε2 ρ f hf0 hfU hf x (hρ x hx)
  exact ⟨hMρ.trans (hC C₁ (by linarith)), hv.trans (hC C₂ (by linarith))⟩

/-- **The `L̲¹(U)` norm by `ζ_ε ∗ f` in `L^q(U)`**: for a bounded Lipschitz domain `U` and
`q ∈ [1, ∞)` there is `C(q, U, d)` with `⨍_U f ≤ C ‖ζ_ε ∗ f‖_{L^q(U)}` for every `ε ∈ (0, 2]` and
every `f ≥ 0` integrable and supported in `U`. -/
theorem exists_lintegral_le_eLpNorm_mollifierConv_of_isLipschitzDomain {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ f : Vec d → ℝ, (∀ y, 0 ≤ f y) →
      (∀ y, y ∉ U → f y = 0) → Integrable f →
      (volume U)⁻¹ * ∫⁻ y, ENNReal.ofReal (f y) ≤
        ENNReal.ofReal C * eLpNorm (mollifierConv ε f) (ENNReal.ofReal q) (volume.restrict U) := by
  obtain ⟨c₀, hc₀, hL⟩ :=
    exists_ofReal_mul_lintegral_le_setLIntegral_mollifierConv_of_isLipschitzDomain hU hUb
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hU0 : volume U ≠ 0 := volume_ne_zero_of_isLipschitzDomain_sc hU hUb
  have hUtop : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have he : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq
  set K : ℝ≥0∞ := (volume U)⁻¹ * ENNReal.ofReal c₀⁻¹ * (volume U) ^ (1 - 1 / q) with hK
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hU0) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg he hUtop)
  refine ⟨K.toReal + 1, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos,
    fun ε hε hε2 f hf0 hfU hf => ?_⟩
  set N : ℝ≥0∞ := eLpNorm (mollifierConv ε f) (ENNReal.ofReal q) (volume.restrict U) with hN
  have hφm : AEStronglyMeasurable (mollifierConv ε f) (volume.restrict U) :=
    (contDiff_mollifierConv hε hf.locallyIntegrable).continuous.aestronglyMeasurable
  have hen : ∀ z, ‖mollifierConv ε f z‖ₑ = ENNReal.ofReal (mollifierConv ε f z) := fun z =>
    Real.enorm_eq_ofReal (mollifierConv_nonneg_sc hε hf0 z)
  have hHold : ∫⁻ z in U, ENNReal.ofReal (mollifierConv ε f z) ≤
      N * (volume U) ^ (1 - 1 / q) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.2 hq) hφm
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hq0.le, div_one] at this
    · simpa only [hen] using this
    · exact hφm
  have hinv : ∫⁻ y, ENNReal.ofReal (f y) ≤
      ENNReal.ofReal c₀⁻¹ * ∫⁻ z in U, ENNReal.ofReal (mollifierConv ε f z) := by
    calc ∫⁻ y, ENNReal.ofReal (f y)
        = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * ∫⁻ y, ENNReal.ofReal (f y)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le), inv_mul_cancel₀ hc₀.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (hL ε hε hε2 f hf0 hfU hf)
  calc (volume U)⁻¹ * ∫⁻ y, ENNReal.ofReal (f y)
      ≤ (volume U)⁻¹ * (ENNReal.ofReal c₀⁻¹ * (N * (volume U) ^ (1 - 1 / q))) :=
        mul_le_mul' le_rfl (hinv.trans (mul_le_mul' le_rfl hHold))
    _ = K * N := by rw [hK]; ring
    _ = ENNReal.ofReal K.toReal * N := by rw [ENNReal.ofReal_toReal hKtop]
    _ ≤ ENNReal.ofReal (K.toReal + 1) * N :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **The passage (7.58) on `U`** (the form used in the proof of Theorem 7.16): for a bounded
Lipschitz domain `U` and `p ∈ (2, ∞)` there is `C(p, U, d)` such that for every `ε ∈ (0, 2]`, every
`ρ` with `ρ ≥ ε` on `U` and every `h ≥ 0` on `U`, integrable on `U`,
`‖M_ρ(1_U h)‖_{L̲^{p/2}(U)}`, `‖ζ_ρ ∗ 1_U h‖_{L̲^{p/2}(U)}` and `⨍_U h` are at most
`C ‖ζ_ε ∗ 1_U h‖_{L^{p/2}(U)}`. With `h = |F|²` (`indicatorSqNorm U F = U.indicator |F|²`) and
`ρ = εX(·/ε)`, `X ≥ 1`, the first two are the passage from the scale `εX(·/ε)` to the scale `ε` in
(7.56)-(7.60), and the third bounds the energy terms `‖F‖²_{L̲²(U)}` there. -/
theorem exists_scaleComparison_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∀ ρ h : Vec d → ℝ, (∀ x ∈ U, ε ≤ ρ x) →
      (∀ y ∈ U, 0 ≤ h y) → IntegrableOn h U →
      normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (U.indicator h)) ≤
          ENNReal.ofReal C * eLpNorm (mollifierConv ε (U.indicator h))
            (ENNReal.ofReal (p / 2)) (volume.restrict U) ∧
        normalizedLqNorm U (p / 2)
            (fun x => ENNReal.ofReal (variableMollifierConv ρ (U.indicator h) x)) ≤
          ENNReal.ofReal C * eLpNorm (mollifierConv ε (U.indicator h))
            (ENNReal.ofReal (p / 2)) (volume.restrict U) ∧
        (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (h x) ≤
          ENNReal.ofReal C * eLpNorm (mollifierConv ε (U.indicator h))
            (ENNReal.ofReal (p / 2)) (volume.restrict U) := by
  have hq : 1 < p / 2 := by linarith
  have hUm : MeasurableSet U := hU.1.measurableSet
  obtain ⟨C, hC, hmain⟩ :=
    exists_normalizedLqNorm_coarsenedMaximalFunction_le_eLpNorm_mollifierConv hU hUb hq
  obtain ⟨C₃, hC₃, hL1⟩ :=
    exists_lintegral_le_eLpNorm_mollifierConv_of_isLipschitzDomain hU hUb hq.le
  refine ⟨C + C₃, add_pos hC hC₃, fun ε hε hε2 ρ h hρ h0 hint => ?_⟩
  have hf0 : ∀ y, 0 ≤ U.indicator h y := fun y => by
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact h0 y hy
    · rw [Set.indicator_of_notMem hy]
  have hfU : ∀ y, y ∉ U → U.indicator h y = 0 := fun y hy => Set.indicator_of_notMem hy _
  have hf : Integrable (U.indicator h) := (integrable_indicator_iff hUm).2 hint
  have hlin : ∫⁻ x in U, ENNReal.ofReal (h x) = ∫⁻ y, ENNReal.ofReal (U.indicator h y) := by
    rw [← lintegral_indicator hUm]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
  obtain ⟨h1, h2⟩ := hmain ε hε hε2 ρ _ hρ hf0 hfU hf
  have h3 := hL1 ε hε hε2 _ hf0 hfU hf
  rw [← hlin] at h3
  have hle1 : ENNReal.ofReal C ≤ ENNReal.ofReal (C + C₃) := ENNReal.ofReal_le_ofReal (by linarith)
  have hle3 : ENNReal.ofReal C₃ ≤ ENNReal.ofReal (C + C₃) := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨h1.trans (mul_le_mul' hle1 le_rfl), h2.trans (mul_le_mul' hle1 le_rfl),
    h3.trans (mul_le_mul' hle3 le_rfl)⟩

end QSH
