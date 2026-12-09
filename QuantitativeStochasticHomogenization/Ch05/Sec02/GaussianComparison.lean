import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Convolution
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Comparison of centred Gaussian vectors

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.21, the step giving (5.48) uniformly in `ā` (not Steps 1-3, which are
done as printed). This is the tool of 'ROUTE DEVIATION (erratum E-5.21-U)', approved for (5.48)
only; the marker goes on the theorem that uses it. The constant of (5.48) does not depend on
`ā`: by (5.47) and (5.46), the covariance of `(∇Ψ(f_k))_k` on finitely many tests is at most
that of a white noise of covariance `|Q| I` on the same tests, and a Gaussian vector is
dominated, in every convex moment, by a Gaussian vector of larger covariance.

* `multivariateGaussian_conv`: `N(0, S) ∗ N(0, T) = N(0, S + T)`.
* `lintegral_multivariateGaussian_le`: for `S ⪯ T` and a convex continuous `g ≥ 0`,
  `∫ g dN(0, S) ≤ ∫ g dN(0, T)` (write `N(0, T) = N(0, S) ∗ N(0, T - S)` and apply Jensen's
  inequality in the second variable).
* `map_eq_multivariateGaussian`: a random vector whose linear forms are centred Gaussians of
  variance `t·St` has the law `N(0, S)`.
* `lintegral_exp_sq_le_of_covariance_le`: the moment `E exp((θ⁻¹ maxᵢ |Xᵢ|)²)` of (A.1) is
  monotone in the covariance.
* `exists_osBound_majorant_of_forall_lintegral_le`: finite maxima with `O₂(θ)` moments give a
  majorant `X ≤ O₂(θ)` of the whole sequence (monotone convergence).
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped RealInnerProductSpace Matrix ENNReal

noncomputable section

namespace QSH.WhiteNoise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sum of independent centred Gaussian vectors**: `N(0, S) ∗ N(0, T) = N(0, S + T)`. -/
theorem multivariateGaussian_conv {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    multivariateGaussian 0 S ∗ multivariateGaussian 0 T = multivariateGaussian 0 (S + T) := by
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Matrix.add_mulVec, dotProduct_add]
  push_cast
  ring

omit [DecidableEq ι] in
/-- **Jensen's inequality in the second variable**: for a probability measure `ν` of mean zero
and a convex continuous `g ≥ 0`, `∫ g dμ ≤ ∫ g d(μ ∗ ν)`. -/
theorem lintegral_le_lintegral_conv_of_convexOn {μ ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] (hνi : Integrable (fun y => y) ν) (hν : ∫ y, y ∂ν = 0)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ConvexOn ℝ Set.univ g) (hgc : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂(μ ∗ ν) := by
  rw [Measure.lintegral_conv (f := fun x => ENNReal.ofReal (g x)) hgc.measurable.ennreal_ofReal]
  refine lintegral_mono fun x => ?_
  by_cases htop : ∫⁻ y, ENNReal.ofReal (g (x + y)) ∂ν = ⊤
  · rw [htop]
    exact le_top
  have hgx : Continuous fun y => g (x + y) := hgc.comp (continuous_const.add continuous_id)
  have hint : Integrable (fun y => g (x + y)) ν :=
    ⟨hgx.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hg0 _)).2
      (lt_top_iff_ne_top.2 htop)⟩
  have hJ := hg.map_integral_le hgc.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) ((integrable_const x).add hνi) hint
  have hx : ∫ y, (x + y) ∂ν = x := by
    rw [integral_add (integrable_const x) hνi, hν, add_zero, integral_const]
    simp
  simp only [Pi.add_apply] at hJ
  rw [hx] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => hg0 _)]
  exact ENNReal.ofReal_le_ofReal hJ

/-- **Comparison of centred Gaussian vectors**: if `S ⪯ T`, then `∫ g dN(0, S) ≤ ∫ g dN(0, T)`
for every convex continuous `g ≥ 0`. -/
theorem lintegral_multivariateGaussian_le {S T : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hTS : (T - S).PosSemidef) {g : EuclideanSpace ℝ ι → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂(multivariateGaussian 0 S) ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂(multivariateGaussian 0 T) := by
  have hT : S + (T - S) = T := by abel
  calc ∫⁻ x, ENNReal.ofReal (g x) ∂(multivariateGaussian 0 S)
      ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂(multivariateGaussian 0 S ∗ multivariateGaussian 0 (T - S)) :=
        lintegral_le_lintegral_conv_of_convexOn IsGaussian.integrable_fun_id
          integral_id_multivariateGaussian hg hgc hg0
    _ = _ := by rw [multivariateGaussian_conv hS hTS, hT]

/-- **The law of a Gaussian vector** (Cramér–Wold): a random vector whose linear forms
`⟪X, t⟫` are centred Gaussians of variance `t·St` has the law `N(0, S)`. -/
theorem map_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (h : ∀ t : EuclideanSpace ℝ ι,
      P.map (fun ω => ⟪X ω, t⟫) = gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal) :
    P.map X = multivariateGaussian 0 S := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hm : Measurable fun ω => ⟪X ω, t⟫ := hX.inner measurable_const
  have h1 : charFun (P.map X) t = charFun (P.map fun ω => ⟪X ω, t⟫) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
      integral_map hm.aemeasurable (by fun_prop)]
    simp
  have hnn : 0 ≤ t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by simpa using hS.dotProduct_mulVec_nonneg t.ofLp
  rw [h1, h, charFun_gaussianReal, charFun_multivariateGaussian hS, Real.coe_toNNReal _ hnn]
  congr 1
  simp

/-! ### The moment of (A.1) for finite maxima -/

omit [DecidableEq ι] in
/-- The sup norm `maxᵢ |xᵢ|` of a point of `ℝ^ι` is convex. -/
theorem convexOn_norm_ofLp :
    ConvexOn ℝ Set.univ fun x : EuclideanSpace ℝ ι => ‖WithLp.ofLp x‖ := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- `t ↦ exp((θ⁻¹ t)²)` is convex. -/
theorem convexOn_exp_mul_sq (c : ℝ) : ConvexOn ℝ Set.univ fun t : ℝ => Real.exp ((c * t) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hsq : (c * (a * u + b * v)) ^ 2 ≤ a * (c * u) ^ 2 + b * (c * v) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (c * u - c * v), mul_nonneg ha hb]
  calc Real.exp ((c * (a * u + b * v)) ^ 2)
      ≤ Real.exp (a * (c * u) ^ 2 + b * (c * v) ^ 2) := Real.exp_le_exp.2 hsq
    _ ≤ a * Real.exp ((c * u) ^ 2) + b * Real.exp ((c * v) ^ 2) := by
      have := convexOn_exp.2 (Set.mem_univ ((c * u) ^ 2)) (Set.mem_univ ((c * v) ^ 2)) ha hb hab
      simpa [smul_eq_mul] using this

omit [DecidableEq ι] in
/-- `x ↦ exp((θ⁻¹ maxᵢ |xᵢ|)²)` is convex for `θ > 0`. -/
theorem convexOn_exp_sq_norm_ofLp {θ : ℝ} (hθ : 0 < θ) :
    ConvexOn ℝ Set.univ fun x : EuclideanSpace ℝ ι => Real.exp ((θ⁻¹ * ‖WithLp.ofLp x‖) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hN := convexOn_norm_ofLp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hmono : Real.exp ((θ⁻¹ * ‖WithLp.ofLp (a • x + b • y)‖) ^ 2) ≤
      Real.exp ((θ⁻¹ * (a • ‖WithLp.ofLp x‖ + b • ‖WithLp.ofLp y‖)) ^ 2) := by
    refine Real.exp_le_exp.2 (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_left hN (inv_pos.2 hθ).le
  refine hmono.trans ?_
  have := (convexOn_exp_mul_sq θ⁻¹).2 (Set.mem_univ ‖WithLp.ofLp x‖)
    (Set.mem_univ ‖WithLp.ofLp y‖) ha hb hab
  simpa [smul_eq_mul] using this

/-- **The moment of (A.1) is monotone in the covariance**: for Gaussian vectors `X ∼ N(0, S)`
and `Y ∼ N(0, T)` with `S ⪯ T`, `E exp((θ⁻¹ maxᵢ |Xᵢ|)²) ≤ E exp((θ⁻¹ maxᵢ |Yᵢ|)²)`. -/
theorem lintegral_exp_sq_le_of_covariance_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {X : Ω → EuclideanSpace ℝ ι}
    {Y : Ω' → EuclideanSpace ℝ ι} (hX : Measurable X) (hY : Measurable Y) {S T : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hTS : (T - S).PosSemidef) (hPX : P.map X = multivariateGaussian 0 S)
    (hPY : P'.map Y = multivariateGaussian 0 T) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * ‖WithLp.ofLp (X ω)‖) ^ 2)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * ‖WithLp.ofLp (Y ω)‖) ^ 2)) ∂P' := by
  have hc : Continuous fun x : EuclideanSpace ℝ ι => Real.exp ((θ⁻¹ * ‖WithLp.ofLp x‖) ^ 2) := by
    have : Continuous fun x : EuclideanSpace ℝ ι => WithLp.ofLp x := PiLp.continuous_ofLp 2 _
    fun_prop
  have hm := ENNReal.measurable_ofReal.comp hc.measurable
  have h1 := lintegral_map hm hX (μ := P)
  have h2 := lintegral_map hm hY (μ := P')
  simp only [Function.comp_apply] at h1 h2
  rw [← h1, ← h2, hPX, hPY]
  exact lintegral_multivariateGaussian_le hS hTS (convexOn_exp_sq_norm_ofLp hθ) hc
    fun _ => (Real.exp_pos _).le

/-! ### From finite maxima to a majorant -/

/-- **A majorant from finite maxima** (monotone convergence): if the maxima of the first `n`
variables satisfy the moment bound of `O₂(θ)` for every `n`, then the supremum of the sequence is
almost surely finite, and it is a majorant `M ≤ O₂(θ)`. -/
theorem exists_osBound_majorant_of_forall_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * ⨆ k : Fin n, |X k ω|) ^ 2)) ∂P ≤ 2) :
    ∃ M : Ω → ℝ, OsBound P M 2 θ ∧ ∀ᵐ ω ∂P, ∀ k, |X k ω| ≤ M ω := by
  set m : ℕ → Ω → ℝ := fun n ω => ⨆ k : Fin n, |X k ω| with hm
  have hm0 : ∀ n ω, 0 ≤ m n ω := fun n ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hXm : ∀ k ω, |X k ω| ≤ m (k + 1) ω := fun k ω =>
    le_ciSup (f := fun i : Fin (k + 1) => |X i ω|) (Set.finite_range _).bddAbove
      ⟨k, Nat.lt_succ_self k⟩
  have hmono : ∀ ω, Monotone fun n => m n ω := fun ω n n' hnn' =>
    Real.iSup_le (fun i => le_ciSup (f := fun j : Fin n' => |X j ω|) (Set.finite_range _).bddAbove
      ⟨i, lt_of_lt_of_le i.2 hnn'⟩) (hm0 n' ω)
  have hmeas : ∀ n, Measurable (m n) := fun n => Measurable.iSup fun k => (hX k).abs
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp ((θ⁻¹ * m n ω) ^ 2)) with hF
  have hFm : ∀ n, Measurable (F n) := fun n => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((hmeas n).const_mul θ⁻¹).pow_const 2))
  have hFmono : Monotone F := fun n n' hnn' ω => by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (pow_le_pow_left₀ ?_ ?_ 2))
    · exact mul_nonneg (inv_pos.2 hθ).le (hm0 n ω)
    · exact mul_le_mul_of_nonneg_left (hmono ω hnn') (inv_pos.2 hθ).le
  set G : Ω → ℝ≥0∞ := fun ω => ⨆ n, F n ω with hG
  have hGint : ∫⁻ ω, G ω ∂P ≤ 2 := by
    rw [hG, lintegral_iSup hFm hFmono]
    exact iSup_le h
  have hGfin : ∀ᵐ ω ∂P, G ω ≠ ⊤ :=
    ae_lt_top' (Measurable.iSup hFm).aemeasurable (by
      refine ne_top_of_le_ne_top ?_ hGint
      exact ENNReal.ofNat_ne_top) |>.mono fun _ h => h.ne
  -- the bound `|X k| ≤ θ G` on `{G < ∞}`
  have hbound : ∀ ω, G ω ≠ ⊤ → ∀ k, |X k ω| ≤ θ * (G ω).toReal := by
    intro ω hω k
    have hF : F (k + 1) ω ≤ G ω := le_iSup (fun n => F n ω) (k + 1)
    have h1 : Real.exp ((θ⁻¹ * m (k + 1) ω) ^ 2) ≤ (G ω).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hω).1 hF
    have h2 : θ⁻¹ * m (k + 1) ω ≤ (θ⁻¹ * m (k + 1) ω) ^ 2 + 1 := by
      nlinarith [sq_nonneg (θ⁻¹ * m (k + 1) ω - 1)]
    have h3 := Real.add_one_le_exp ((θ⁻¹ * m (k + 1) ω) ^ 2)
    have h4 : m (k + 1) ω ≤ θ * (G ω).toReal := by
      have h5 : θ⁻¹ * m (k + 1) ω ≤ (G ω).toReal := by linarith
      calc m (k + 1) ω = θ * (θ⁻¹ * m (k + 1) ω) := by field_simp
        _ ≤ θ * (G ω).toReal := mul_le_mul_of_nonneg_left h5 hθ.le
    exact (hXm k ω).trans h4
  set M : Ω → ℝ := fun ω => ⨆ k, |X k ω| with hMdef
  have hMm : Measurable M := Measurable.iSup fun k => (hX k).abs
  refine ⟨M, ⟨hMm, two_pos, hθ, ?_⟩, ?_⟩
  · refine le_trans (lintegral_mono_ae ?_) hGint
    filter_upwards [hGfin] with ω hω
    have hbdd : BddAbove (Set.range fun k => |X k ω|) :=
      ⟨θ * (G ω).toReal, by rintro _ ⟨k, rfl⟩; exact hbound ω hω k⟩
    have hM0 : 0 ≤ M ω := Real.iSup_nonneg fun _ => abs_nonneg _
    rw [max_eq_left hM0, Real.rpow_two, ENNReal.ofReal_le_iff_le_toReal hω]
    -- `exp((θ⁻¹ M)²)` is the supremum of `exp((θ⁻¹ |X k|)²)`
    have hle : M ω ≤ θ * Real.sqrt (Real.log (G ω).toReal) := by
      refine ciSup_le fun k => ?_
      have hF : F (k + 1) ω ≤ G ω := le_iSup (fun n => F n ω) (k + 1)
      have h1 : Real.exp ((θ⁻¹ * m (k + 1) ω) ^ 2) ≤ (G ω).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hω).1 hF
      have hGpos : 0 < (G ω).toReal := (Real.exp_pos _).trans_le h1
      have h2 : (θ⁻¹ * m (k + 1) ω) ^ 2 ≤ Real.log (G ω).toReal := by
        rw [← Real.exp_le_exp, Real.exp_log hGpos]
        exact h1
      have h3 : θ⁻¹ * m (k + 1) ω ≤ Real.sqrt (Real.log (G ω).toReal) :=
        Real.le_sqrt_of_sq_le h2
      calc |X k ω| ≤ m (k + 1) ω := hXm k ω
        _ = θ * (θ⁻¹ * m (k + 1) ω) := by field_simp
        _ ≤ θ * Real.sqrt (Real.log (G ω).toReal) := mul_le_mul_of_nonneg_left h3 hθ.le
    by_cases hGpos : 0 < (G ω).toReal ∧ 0 ≤ Real.log (G ω).toReal
    · calc Real.exp ((θ⁻¹ * M ω) ^ 2)
          ≤ Real.exp ((θ⁻¹ * (θ * Real.sqrt (Real.log (G ω).toReal))) ^ 2) := by
            refine Real.exp_le_exp.2 (pow_le_pow_left₀ (mul_nonneg (inv_pos.2 hθ).le hM0) ?_ 2)
            exact mul_le_mul_of_nonneg_left hle (inv_pos.2 hθ).le
        _ = (G ω).toReal := by
            rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul, Real.sq_sqrt hGpos.2,
              Real.exp_log hGpos.1]
    · exfalso
      apply hGpos
      have hF : F 0 ω ≤ G ω := le_iSup (fun n => F n ω) 0
      have h1 : Real.exp ((θ⁻¹ * m 0 ω) ^ 2) ≤ (G ω).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hω).1 hF
      have h0 : Real.exp ((θ⁻¹ * m 0 ω) ^ 2) = 1 := by simp [hm]
      rw [h0] at h1
      exact ⟨one_pos.trans_le h1, Real.log_nonneg h1⟩
  · filter_upwards [hGfin] with ω hω k
    exact le_ciSup ⟨θ * (G ω).toReal, by rintro _ ⟨j, rfl⟩; exact hbound ω hω j⟩ k

end QSH.WhiteNoise
