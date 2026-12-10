import QuantitativeStochasticHomogenization.Ch08.Sec02.CaloricInteriorGrad
import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep

/-!
# Section 8.2, proof of Lemma 8.4: the multipliers `η ∂_k u`

Armstrong–Kuusi–Mourrat, Section 8.2, proof of Lemma 8.4 (AKM 19231-19318): the four bounds of
the proof use (8.15) and (8.16) for the functions `η ∂_{x_k} u`, through
`‖∂ₜ(η∂_{x_k}u)‖_{L^∞(I_r × U_r)}`, `‖∇(η∂_{x_k}u)‖_{L^∞(I; W^{1,∞}(U))}` and
`‖∇(η∂_{x_k}u)‖_{L^∞(I × U)}`, each bounded by `C r^{-m-(2+d)/2} ‖∇u‖_{L̲²(I × U)}`.

Here `u` is replaced by the representative `W` of (8.16) (`exists_caloric_interior_gradient_bounds`),
and `ψ_k = η ∂_k W` on `U × I`, extended by `0` (`lemma84Multiplier`). Since `η` vanishes on the
points of `U × I` within `r` of `∂U` or with `t ≤ t₀ + r²`, near every point `ψ_k` is either
`η ∂_k W` or `0`: it is `C¹` on `U × I`, its spatial slices `x ↦ ∂_i ψ_k(x, t)` are `C¹` on all of
`ℝ^d` (as the product bound in `H⁻¹` requires), and at a point where it is not locally `0` the
cylinder `Q_r(x, t) = B_r(x) × (t - r², t]` lies in `U × I`, so that (8.16) applies with the
radius `r`. The normalized norm on `Q_r` is at most `(|U × I| / |Q_r|)^{1/2}` times the one on
`U × I`, which gives the factor `r^{-(2+d)/2}` (`vectorRms_cylinder_le`).

Main statement: `exists_lemma84_multipliers`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The multiplier `ψ_k = η ∂_k W`** of the proof of Lemma 8.4, on `U × (t₀, t₁)`, extended by `0`. -/
def lemma84Multiplier (U : Set (Vec d)) (t₀ t₁ : ℝ) (η W : Vec d × ℝ → ℝ) (k : Fin d) :
    Vec d × ℝ → ℝ :=
  (U ×ˢ Ioo t₀ t₁).indicator (fun q => η q * fderiv ℝ W q (PDE.basisVec k, 0))

/-! ## Elementary facts -/

private theorem continuous_euclideanNorm_l84m : Continuous (fun x : Vec d => euclideanNorm x) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem measurableSet_ball_l84m (x : Vec d) (r : ℝ) : MeasurableSet (ball x r) :=
  (isOpen_lt (continuous_euclideanNorm_l84m.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

/-- The derivative of a product, applied to a vector. -/
private theorem fderiv_mul_apply_l84m {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : E) :
    fderiv ℝ (fun q => f q * g q) z v = f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
  show fderiv ℝ (f * g) z v = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem fderiv_mul_apply_pi_l84m {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : E) :
    fderiv ℝ (f * g) z v = f z * fderiv ℝ g z v + g z * fderiv ℝ f z v :=
  fderiv_mul_apply_l84m hf hg v

/-- The spatial derivative of a slice is the spatial part of the derivative. -/
private theorem coordinateDerivative_slice_l84m {Ψ : Vec d × ℝ → ℝ} {x : Vec d} {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (x, t)) (i : Fin d) :
    coordinateDerivative i (fun y => Ψ (y, t)) x = PDE.parSpaceGrad Ψ (x, t) i := by
  have hc : HasFDerivAt (fun y : Vec d => Ψ (y, t))
      ((fderiv ℝ Ψ (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) x :=
    hΨ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  simp only [coordinateDerivative, PDE.parSpaceGrad, hc.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  rfl

/-- Near a point of `U × I`, `ψ_k = η ∂_k W`. -/
private theorem multiplier_eventuallyEq_l84m {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {η W : Vec d × ℝ → ℝ} (k : Fin d) {z : Vec d × ℝ} (hz : z ∈ U ×ˢ Ioo t₀ t₁) :
    lemma84Multiplier U t₀ t₁ η W k =ᶠ[𝓝 z]
      fun q => η q * fderiv ℝ W q (PDE.basisVec k, 0) := by
  filter_upwards [(hU.prod isOpen_Ioo).mem_nhds hz] with q hq
  exact Set.indicator_of_mem hq _

/-- Within `r` of `∂U`, or before `t₀ + r²`, `ψ_k` vanishes near the point. -/
private theorem multiplier_eventuallyEq_zero_l84m {U : Set (Vec d)} {t₀ t₁ r K : ℝ}
    {η W : Vec d × ℝ → ℝ} (hη : IsCauchyDirichletCutoff U t₀ t₁ r K η) (k : Fin d)
    {z : Vec d × ℝ} (hz : Metric.infDist z.1 Uᶜ < r ∨ z.2 < t₀ + r ^ 2) :
    lemma84Multiplier U t₀ t₁ η W k =ᶠ[𝓝 z] fun _ => 0 := by
  have ho : IsOpen {q : Vec d × ℝ | Metric.infDist q.1 Uᶜ < r ∨ q.2 < t₀ + r ^ 2} :=
    (isOpen_lt ((Metric.continuous_infDist_pt _).comp continuous_fst) continuous_const).union
      (isOpen_lt continuous_snd continuous_const)
  filter_upwards [ho.mem_nhds hz] with q hq
  by_cases hqV : q ∈ U ×ˢ Ioo t₀ t₁
  · rw [lemma84Multiplier, Set.indicator_of_mem hqV]
    have h0 : η q = 0 := by
      refine hη.2.2.2.1 q hqV ?_
      rintro ⟨⟨_, h1⟩, h2, _⟩
      rcases hq with h | h
      · exact absurd h1 (not_lt.mpr h.le)
      · exact absurd h2 (not_lt.mpr h.le)
    simp [h0]
  · exact Set.indicator_of_notMem hqV _

/-- A function which vanishes near a point has vanishing derivatives there, of first and second
order. -/
private theorem fderiv_eq_zero_of_eventuallyEq_l84m {Ψ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (h : Ψ =ᶠ[𝓝 z] fun _ => 0) (v : Vec d × ℝ) : fderiv ℝ Ψ z v = 0 := by
  rw [h.fderiv_eq]
  simp

private theorem fderiv_apply_eventuallyEq_zero_l84m {Ψ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (h : Ψ =ᶠ[𝓝 z] fun _ => 0) (v : Vec d × ℝ) :
    (fun q => fderiv ℝ Ψ q v) =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  exact fderiv_eq_zero_of_eventuallyEq_l84m hq v

/-! ## The normalized norm on a cylinder -/

/-- **The normalized norm on a cylinder** `Q_r = B_r(x) × (t - r², t] ⊆ V`:
`‖G‖_{L̲²(Q_r)} ≤ (|V| / |B_1|)^{1/2} r^{-(2+d)/2} ‖G‖_{L̲²(V)}`. -/
theorem vectorRms_cylinder_le {V : Set (Vec d × ℝ)} (hVt : volume V ≠ ⊤)
    {G : Vec d × ℝ → Vec d} (hG : IntegrableOn (fun z => euclideanSq (G z)) V)
    {x : Vec d} {t r : ℝ} (hr : 0 < r) (hQ : ball x r ×ˢ Ioc (t - r ^ 2) t ⊆ V) :
    vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) G ≤
      Real.sqrt (volume.real V / (volume (ball (0 : Vec d) 1)).toReal) *
        r ^ (-((2 + (d : ℝ)) / 2)) * vectorRms volume V G := by
  set Q := ball x r ×ˢ Ioc (t - r ^ 2) t with hQdef
  set F : Vec d × ℝ → ℝ := fun z => euclideanSq (G z) with hFdef
  have hF0 : ∀ z, 0 ≤ F z := fun z => by
    simp only [hFdef, euclideanSq, dot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set β := (volume (ball (0 : Vec d) 1)).toReal with hβ
  have hβpos : 0 < β := ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos)
    (volume_ball_ne_top' 0 1)
  -- the volume of the cylinder
  have hball : volume (ball x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
    rw [volume_ball_eq_zero_center, ← volume_ball_zero_mul hr 1, mul_one]
  have hQvol : volume.real Q = β * r ^ d * r ^ 2 := by
    rw [hQdef, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, hball, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by nlinarith)]
    ring
  have hQpos : 0 < volume.real Q := by rw [hQvol]; positivity
  -- the integrals
  have hint : ∫ z in Q, F z ≤ ∫ z in V, F z :=
    setIntegral_mono_set hG (Eventually.of_forall hF0) (Eventually.of_forall hQ)
  have hVint : ∫ z in V, F z = volume.real V * ⨍ z in V, F z := by
    by_cases hV0 : volume.real V = 0
    · have : volume V = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp hV0 with h | h
        · exact h
        · exact absurd h hVt
      rw [hV0, zero_mul, Measure.restrict_eq_zero.mpr this, integral_zero_measure]
    · rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV0, one_mul]
  have havgQ : ⨍ z in Q, F z ≤ (β * r ^ d * r ^ 2)⁻¹ * (volume.real V * ⨍ z in V, F z) := by
    rw [setAverage_eq, smul_eq_mul, hQvol, ← hVint]
    exact mul_le_mul_of_nonneg_left hint (by positivity)
  have havgV : 0 ≤ ⨍ z in V, F z := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun z => hF0 z)
  -- the powers of `r`
  have hrp : (r ^ (-((2 + (d : ℝ)) / 2))) ^ 2 = (r ^ d * r ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← pow_add, ← Real.rpow_natCast _ (d + 2),
      ← Real.rpow_neg hr.le]
    congr 1
    push_cast
    ring
  have hc : (β * r ^ d * r ^ 2)⁻¹ * (volume.real V * ⨍ z in V, F z) =
      volume.real V / β * (r ^ (-((2 + (d : ℝ)) / 2))) ^ 2 * ⨍ z in V, F z := by
    rw [hrp]
    field_simp
  show Real.sqrt (⨍ z in Q, F z) ≤
    Real.sqrt (volume.real V / β) * r ^ (-((2 + (d : ℝ)) / 2)) * Real.sqrt (⨍ z in V, F z)
  calc Real.sqrt (⨍ z in Q, F z)
      ≤ Real.sqrt (volume.real V / β * (r ^ (-((2 + (d : ℝ)) / 2))) ^ 2 * ⨍ z in V, F z) :=
        Real.sqrt_le_sqrt (havgQ.trans hc.le)
    _ = Real.sqrt (volume.real V / β) * r ^ (-((2 + (d : ℝ)) / 2)) *
          Real.sqrt (⨍ z in V, F z) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]

/-! ## The multipliers at a point -/

private theorem abs_mul_le_l84m {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_cutoff_le_one_l84m {U : Set (Vec d)} {t₀ t₁ r K : ℝ} {η : Vec d × ℝ → ℝ}
    (hη : IsCauchyDirichletCutoff U t₀ t₁ r K η) (z : Vec d × ℝ) : |η z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hη.2.1 z).1], (hη.2.1 z).2⟩

private theorem contDiff_fderiv_apply_l84m {η : Vec d × ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    (v : Vec d × ℝ) : ContDiff ℝ 1 (fun q => fderiv ℝ η q v) :=
  (hη.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The ball of radius `r` around a point at distance at least `r` from `Uᶜ` lies in `U`. -/
private theorem ball_subset_of_le_infDist_l84m {U : Set (Vec d)} {x : Vec d} {r : ℝ}
    (h : r ≤ Metric.infDist x Uᶜ) : ball x r ⊆ U := by
  intro y hy
  by_contra hyU
  have h1 : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
  have h2 : dist x y ≤ euclideanNorm (y - x) := by
    rw [dist_eq_norm, norm_sub_rev]
    exact norm_le_euclideanNorm _
  have h3 : euclideanNorm (y - x) < r := hy
  linarith

/-- **The bounds of the multiplier at a point**, from those of `∂_k W` at the points where the
cylinder of radius `r` fits. -/
private theorem multiplier_bounds_l84m {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ r K L : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hL : 0 ≤ L) {η W : Vec d × ℝ → ℝ}
    (hη : IsCauchyDirichletCutoff U t₀ t₁ r K η) (k : Fin d)
    (hg : ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (U ×ˢ Ioo t₀ t₁))
    (hh : ∀ i, ContDiffOn ℝ 1 (fun q => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q
      (PDE.basisVec i, 0)) (U ×ˢ Ioo t₀ t₁))
    (hB : ∀ x t, (x, t) ∈ U ×ˢ Ioo t₀ t₁ → r ≤ Metric.infDist x Uᶜ → t₀ + r ^ 2 ≤ t →
      |fderiv ℝ W (x, t) (PDE.basisVec k, 0)| ≤ L ∧
      (∀ i, |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (x, t) (PDE.basisVec i, 0)| ≤
        L / r) ∧
      (∀ i j, |fderiv ℝ (fun q => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q
        (PDE.basisVec i, 0)) (x, t) (PDE.basisVec j, 0)| ≤ L / r ^ 2) ∧
      |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (x, t) (0, 1)| ≤ L / r ^ 2)
    (z : Vec d × ℝ) (hz : z ∈ U ×ˢ Ioo t₀ t₁) :
    |lemma84Multiplier U t₀ t₁ η W k z| ≤ (1 + 3 * K) * L ∧
    |PDE.parTimeDeriv (lemma84Multiplier U t₀ t₁ η W k) z| ≤ (1 + 3 * K) * (L / r ^ 2) ∧
    (∀ i, |PDE.parSpaceGrad (lemma84Multiplier U t₀ t₁ η W k) z i| ≤ (1 + 3 * K) * (L / r)) ∧
    (∀ i j, |PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (lemma84Multiplier U t₀ t₁ η W k) w i)
      z j| ≤ (1 + 3 * K) * (L / r ^ 2)) ∧
    (∀ i j, |coordinateDerivative j
      (fun y => PDE.parSpaceGrad (lemma84Multiplier U t₀ t₁ η W k) (y, z.2) i) z.1| ≤
        (1 + 3 * K) * (L / r ^ 2)) := by
  set V := U ×ˢ Ioo t₀ t₁ with hV
  set ψ := lemma84Multiplier U t₀ t₁ η W k with hψ
  set g : Vec d × ℝ → ℝ := fun q => fderiv ℝ W q (PDE.basisVec k, 0) with hgdef
  set h : Fin d → Vec d × ℝ → ℝ := fun i q => fderiv ℝ g q (PDE.basisVec i, 0) with hhdef
  set ηi : Fin d → Vec d × ℝ → ℝ := fun i q => fderiv ℝ η q (PDE.basisVec i, 0) with hηidef
  set E : Fin d → Vec d × ℝ → ℝ := fun i q => η q * h i q + g q * ηi i q with hEdef
  have hVo : IsOpen V := hU.prod isOpen_Ioo
  have hηd : ∀ q, DifferentiableAt ℝ η q := fun q => hη.1.differentiable (by norm_num) q
  have hηid : ∀ i q, DifferentiableAt ℝ (ηi i) q := fun i q =>
    (contDiff_fderiv_apply_l84m hη.1 _).differentiable (by norm_num) q
  have hgd : ∀ q ∈ V, DifferentiableAt ℝ g q := fun q hq =>
    (hg.contDiffAt (hVo.mem_nhds hq)).differentiableAt (by norm_num)
  have hhd : ∀ i, ∀ q ∈ V, DifferentiableAt ℝ (h i) q := fun i q hq =>
    ((hh i).contDiffAt (hVo.mem_nhds hq)).differentiableAt (by norm_num)
  -- the derivatives of `ψ` on `V`
  have hfd : ∀ q ∈ V, ∀ v, fderiv ℝ ψ q v = η q * fderiv ℝ g q v + g q * fderiv ℝ η q v := by
    intro q hq v
    rw [(multiplier_eventuallyEq_l84m hU k hq).fderiv_eq]
    exact fderiv_mul_apply_l84m (hηd q) (hgd q hq) v
  have hGE : ∀ i, ∀ q ∈ V, (fun w => PDE.parSpaceGrad ψ w i) =ᶠ[𝓝 q] E i := by
    intro i q hq
    filter_upwards [hVo.mem_nhds hq] with w hw
    exact hfd w hw _
  have hEd : ∀ i, ∀ q ∈ V, DifferentiableAt ℝ (E i) q := fun i q hq =>
    ((hηd q).mul (hhd i q hq)).add ((hgd q hq).mul (hηid i q))
  have hGd : ∀ i, ∀ q ∈ V, DifferentiableAt ℝ (fun w => PDE.parSpaceGrad ψ w i) q :=
    fun i q hq => (hEd i q hq).congr_of_eventuallyEq (hGE i q hq)
  -- the slice derivative is the spatial derivative
  have hslice : ∀ i j, coordinateDerivative j (fun y => PDE.parSpaceGrad ψ (y, z.2) i) z.1 =
      PDE.parSpaceGrad (fun w => PDE.parSpaceGrad ψ w i) z j := fun i j =>
    coordinateDerivative_slice_l84m (hGd i z hz) j
  have hK3 : 0 ≤ 1 + 3 * K := by linarith
  have hRHS : 0 ≤ (1 + 3 * K) * (L / r ^ 2) := mul_nonneg hK3 (by positivity)
  by_cases hA : Metric.infDist z.1 Uᶜ < r ∨ z.2 < t₀ + r ^ 2
  · -- `ψ` vanishes near `z`
    have h0 : ψ =ᶠ[𝓝 z] fun _ => 0 := multiplier_eventuallyEq_zero_l84m hη k hA
    have hG0 : ∀ i, (fun w => PDE.parSpaceGrad ψ w i) =ᶠ[𝓝 z] fun _ => 0 := fun i =>
      fderiv_apply_eventuallyEq_zero_l84m h0 _
    have hsec : ∀ i j, PDE.parSpaceGrad (fun w => PDE.parSpaceGrad ψ w i) z j = 0 := fun i j =>
      fderiv_eq_zero_of_eventuallyEq_l84m (hG0 i) _
    refine ⟨?_, ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [h0.self_of_nhds, abs_zero]; exact mul_nonneg hK3 hL
    · rw [show PDE.parTimeDeriv ψ z = 0 from fderiv_eq_zero_of_eventuallyEq_l84m h0 _, abs_zero]
      exact hRHS
    · rw [show PDE.parSpaceGrad ψ z i = 0 from fderiv_eq_zero_of_eventuallyEq_l84m h0 _,
        abs_zero]
      exact mul_nonneg hK3 (by positivity)
    · rw [hsec, abs_zero]; exact hRHS
    · rw [hslice, hsec, abs_zero]; exact hRHS
  · simp only [not_or, not_lt] at hA
    obtain ⟨hgB0, hhB0, hh2B0, htB0⟩ := hB z.1 z.2 hz hA.1 hA.2
    have hgB : |g z| ≤ L := hgB0
    have hhB : ∀ i, |h i z| ≤ L / r := hhB0
    have hh2B : ∀ i j, |fderiv ℝ (h i) z (PDE.basisVec j, 0)| ≤ L / r ^ 2 := hh2B0
    have htB : |fderiv ℝ g z (0, 1)| ≤ L / r ^ 2 := htB0
    have hη1 := abs_cutoff_le_one_l84m hη z
    have hηt : |fderiv ℝ η z (0, 1)| ≤ K / r ^ 2 := hη.2.2.2.2.1 z
    have hηs : ∀ i, |ηi i z| ≤ K / r := fun i => hη.2.2.2.2.2.1 z i
    have hηss : ∀ i j, |fderiv ℝ (ηi i) z (PDE.basisVec j, 0)| ≤ K / r ^ 2 := fun i j =>
      hη.2.2.2.2.2.2 z i j
    have hLr : 0 ≤ L / r := by positivity
    have hLr2 : 0 ≤ L / r ^ 2 := by positivity
    have e1 : L * (K / r ^ 2) = K * (L / r ^ 2) := by ring
    have e2 : L / r * (K / r) = K * (L / r ^ 2) := by
      rw [div_mul_div_comm, mul_comm L K, ← pow_two, mul_div_assoc]
    have e3 : K / r * (L / r) = K * (L / r ^ 2) := by
      rw [div_mul_div_comm, ← pow_two, mul_div_assoc]
    have e4 : L * (K / r) = K * (L / r) := by ring
    have hsec : ∀ i j, |PDE.parSpaceGrad (fun w => PDE.parSpaceGrad ψ w i) z j| ≤
        (1 + 3 * K) * (L / r ^ 2) := by
      intro i j
      have hfd2 : PDE.parSpaceGrad (fun w => PDE.parSpaceGrad ψ w i) z j =
          (η z * fderiv ℝ (h i) z (PDE.basisVec j, 0) + h i z * fderiv ℝ η z (PDE.basisVec j, 0)) +
            (g z * fderiv ℝ (ηi i) z (PDE.basisVec j, 0) +
              ηi i z * fderiv ℝ g z (PDE.basisVec j, 0)) := by
        show fderiv ℝ (fun w => PDE.parSpaceGrad ψ w i) z (PDE.basisVec j, 0) = _
        rw [(hGE i z hz).fderiv_eq]
        show fderiv ℝ (η * h i + g * ηi i) z (PDE.basisVec j, 0) = _
        rw [fderiv_add ((hηd z).mul (hhd i z hz)) ((hgd z hz).mul (hηid i z)),
          add_apply, fderiv_mul_apply_pi_l84m (hηd z) (hhd i z hz),
          fderiv_mul_apply_pi_l84m (hgd z hz) (hηid i z)]
      rw [hfd2]
      have t1 : |η z * fderiv ℝ (h i) z (PDE.basisVec j, 0)| ≤ 1 * (L / r ^ 2) :=
        abs_mul_le_l84m hη1 (hh2B i j)
      have t2 : |h i z * fderiv ℝ η z (PDE.basisVec j, 0)| ≤ L / r * (K / r) :=
        abs_mul_le_l84m (hhB i) (hη.2.2.2.2.2.1 z j)
      have t3 : |g z * fderiv ℝ (ηi i) z (PDE.basisVec j, 0)| ≤ L * (K / r ^ 2) :=
        abs_mul_le_l84m hgB (hηss i j)
      have t4 : |ηi i z * fderiv ℝ g z (PDE.basisVec j, 0)| ≤ K / r * (L / r) :=
        abs_mul_le_l84m (hηs i) (hhB j)
      have a1 := abs_add_le (η z * fderiv ℝ (h i) z (PDE.basisVec j, 0))
        (h i z * fderiv ℝ η z (PDE.basisVec j, 0))
      have a2 := abs_add_le (g z * fderiv ℝ (ηi i) z (PDE.basisVec j, 0))
        (ηi i z * fderiv ℝ g z (PDE.basisVec j, 0))
      have a3 := abs_add_le (η z * fderiv ℝ (h i) z (PDE.basisVec j, 0) +
        h i z * fderiv ℝ η z (PDE.basisVec j, 0))
        (g z * fderiv ℝ (ηi i) z (PDE.basisVec j, 0) + ηi i z * fderiv ℝ g z (PDE.basisVec j, 0))
      have hKL := mul_nonneg hK hLr2
      nlinarith
    refine ⟨?_, ?_, fun i => ?_, hsec, fun i j => ?_⟩
    · rw [hψ, lemma84Multiplier, Set.indicator_of_mem hz]
      show |η z * g z| ≤ _
      have := abs_mul_le_l84m hη1 hgB
      nlinarith [mul_nonneg hK hL]
    · show |fderiv ℝ ψ z (0, 1)| ≤ _
      rw [hfd z hz]
      have t1 : |η z * fderiv ℝ g z (0, 1)| ≤ 1 * (L / r ^ 2) := abs_mul_le_l84m hη1 htB
      have t2 : |g z * fderiv ℝ η z (0, 1)| ≤ L * (K / r ^ 2) := abs_mul_le_l84m hgB hηt
      have a := abs_add_le (η z * fderiv ℝ g z (0, 1)) (g z * fderiv ℝ η z (0, 1))
      nlinarith [mul_nonneg hK hLr2]
    · show |fderiv ℝ ψ z (PDE.basisVec i, 0)| ≤ _
      rw [hfd z hz]
      have t1 : |η z * fderiv ℝ g z (PDE.basisVec i, 0)| ≤ 1 * (L / r) :=
        abs_mul_le_l84m hη1 (hhB i)
      have t2 : |g z * fderiv ℝ η z (PDE.basisVec i, 0)| ≤ L * (K / r) :=
        abs_mul_le_l84m hgB (hηs i)
      have a := abs_add_le (η z * fderiv ℝ g z (PDE.basisVec i, 0))
        (g z * fderiv ℝ η z (PDE.basisVec i, 0))
      nlinarith [mul_nonneg hK hLr]
    · rw [hslice]; exact hsec i j

/-- **The spatial slices of `∂_i ψ_k` are `C¹` on `ℝ^d`** at every time of `I`. -/
private theorem contDiff_slice_multiplier_l84m {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ r K : ℝ}
    (hr : 0 < r) {η W : Vec d × ℝ → ℝ} (hη : IsCauchyDirichletCutoff U t₀ t₁ r K η) (k : Fin d)
    (hg : ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (U ×ˢ Ioo t₀ t₁))
    (hh : ∀ i, ContDiffOn ℝ 1 (fun q => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q
      (PDE.basisVec i, 0)) (U ×ˢ Ioo t₀ t₁)) (i : Fin d) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    ContDiff ℝ 1 (fun x => PDE.parSpaceGrad (lemma84Multiplier U t₀ t₁ η W k) (x, t) i) := by
  set V := U ×ˢ Ioo t₀ t₁ with hV
  set ψ := lemma84Multiplier U t₀ t₁ η W k with hψ
  set g : Vec d × ℝ → ℝ := fun q => fderiv ℝ W q (PDE.basisVec k, 0) with hgdef
  have hVo : IsOpen V := hU.prod isOpen_Ioo
  set E : Vec d × ℝ → ℝ := fun q => η q * fderiv ℝ g q (PDE.basisVec i, 0) +
    g q * fderiv ℝ η q (PDE.basisVec i, 0) with hEdef
  have hEc : ContDiffOn ℝ 1 E V :=
    ((hη.1.of_le (by norm_num)).contDiffOn.mul (hh i)).add
      (hg.mul (contDiff_fderiv_apply_l84m hη.1 _).contDiffOn)
  have hslice : ContDiff ℝ 1 (fun y : Vec d => (y, t)) := contDiff_id.prodMk contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have hz : (x, t) ∈ V := ⟨hx, ht⟩
    have hGE : (fun w => PDE.parSpaceGrad ψ w i) =ᶠ[𝓝 (x, t)] E := by
      filter_upwards [hVo.mem_nhds hz] with w hw
      show fderiv ℝ ψ w (PDE.basisVec i, 0) = _
      rw [(multiplier_eventuallyEq_l84m hU k hw).fderiv_eq]
      exact fderiv_mul_apply_l84m (hη.1.differentiable (by norm_num) w)
        ((hg.contDiffAt (hVo.mem_nhds hw)).differentiableAt (by norm_num)) _
    exact ((hEc.contDiffAt (hVo.mem_nhds hz)).congr_of_eventuallyEq hGE).comp x
      hslice.contDiffAt
  · have hA : Metric.infDist (x, t).1 Uᶜ < r ∨ (x, t).2 < t₀ + r ^ 2 :=
      Or.inl (by rw [Metric.infDist_zero_of_mem hx]; exact hr)
    have hG0 := fderiv_apply_eventuallyEq_zero_l84m
      (multiplier_eventuallyEq_zero_l84m (W := W) hη k hA) (PDE.basisVec i, 0)
    exact (contDiffAt_const.congr_of_eventuallyEq hG0).comp x hslice.contDiffAt

/-! ## The multipliers -/

private theorem rpow_neg_add_l84m {r : ℝ} (hr : 0 < r) (m : ℕ) (q : ℝ) :
    r ^ (-((m : ℝ) + q)) = r ^ (-q) / r ^ m := by
  rw [neg_add, Real.rpow_add hr, Real.rpow_neg hr.le (m : ℝ), Real.rpow_natCast, div_eq_mul_inv,
    mul_comm]

/-- **The multipliers of the proof of Lemma 8.4** ((8.15) and (8.16)). For `U` open and bounded,
`I = (t₀, t₁)` and a cutoff constant `K ≥ 0` there is `C(d, Λ, U, I, K)` such that, for `aBar`
symmetric with ellipticity `[1, Λ]`, `r > 0`, a cutoff `η` (8.15) and a solution `u` of
`∂ₜu - ∇·aBar∇u = 0` in `I × U`, there are functions `ψ_k` (`= η ∂_k W`, `lemma84Multiplier`),
`C¹` on `U × I` and equal to `η ∂_k u` almost everywhere there, whose spatial slices
`x ↦ ∂_i ψ_k(x, t)` are `C¹` on `ℝ^d` for `t ∈ I`, with, on `U × I` and `N = ‖∇u‖_{L̲²(U × I)}`,
`|ψ_k| ≤ C r^{-(2+d)/2} N`, `|∂ₜψ_k| ≤ C r^{-2-(2+d)/2} N`, `|∂_iψ_k| ≤ C r^{-1-(2+d)/2} N` and
`|∂_j∂_iψ_k| ≤ C r^{-2-(2+d)/2} N` (also for the derivative of the slice). These are the bounds of
`∂ₜ(η∂_{x_k}u)` in `L^∞`, of `∇(η∂_{x_k}u)` in `L^∞(I; W^{1,∞}(U))` and in `L^∞`, used in the four
bounds of the proof (AKM 19284-19306). -/
theorem exists_lemma84_multipliers (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ K : ℝ, 0 ≤ K →
    ∃ C : ℝ, 0 < C ∧ ∀ aBar : Mat d, aBar.transpose = aBar → HomogenizedMatrixBounds aBar Λ →
    ∀ r : ℝ, 0 < r → ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
      IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∃ ψ : Fin d → Vec d × ℝ → ℝ,
      (∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) ∧
      (∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k) ∧
      (∀ k i, ∀ t ∈ Ioo t₀ t₁, ContDiff ℝ 1 (fun x => PDE.parSpaceGrad (ψ k) (x, t) i)) ∧
      ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁,
        |ψ k z| ≤ C * r ^ (-((2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ∧
        |PDE.parTimeDeriv (ψ k) z| ≤
          C * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ∧
        (∀ i, |PDE.parSpaceGrad (ψ k) z i| ≤
          C * r ^ (-(1 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ∧
        (∀ i j, |PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (ψ k) w i) z j| ≤
          C * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ∧
        (∀ i j, |coordinateDerivative j (fun y => PDE.parSpaceGrad (ψ k) (y, z.2) i) z.1| ≤
          C * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) := by
  intro U hU hb t₀ t₁ K hK
  obtain ⟨C₀, hC₀, hCIG⟩ := exists_caloric_interior_gradient_bounds d hΛ
  set V := U ×ˢ Ioo t₀ t₁ with hV
  have hVt : volume V ≠ ⊤ := by
    rw [hV, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hb.measure_lt_top.ne (by simp)
  set A := Real.sqrt (volume.real V / (volume (ball (0 : Vec d) 1)).toReal) with hA
  refine ⟨C₀ * (1 + 3 * K) * A + 1, add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hC₀.le (by linarith)) (Real.sqrt_nonneg _)) one_pos, ?_⟩
  intro aBar hsym hbd r hr η hη u hu
  obtain ⟨W, -, hWg, -, hg1, hh1, hB⟩ := hCIG aBar hsym hbd U hU t₀ t₁ u hu
  set N := vectorRms volume V u.grad with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set p : ℝ := -((2 + (d : ℝ)) / 2) with hp
  set L := C₀ * (A * r ^ p * N) with hL
  have hrp : 0 ≤ r ^ p := by positivity
  have hL0 : 0 ≤ L := mul_nonneg hC₀.le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hrp) hN0)
  have hGint : IntegrableOn (fun z => euclideanSq (u.grad z)) V := by
    have he : (fun z => euclideanSq (u.grad z)) = fun z => ∑ i, (u.grad z i) ^ 2 := by
      funext z
      simp [euclideanSq, dot, sq]
    rw [he]
    exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_sq
  -- the bounds of `∂_k W` where the cylinder of radius `r` fits
  have hBk : ∀ k, ∀ x t, (x, t) ∈ V → r ≤ Metric.infDist x Uᶜ → t₀ + r ^ 2 ≤ t →
      |fderiv ℝ W (x, t) (PDE.basisVec k, 0)| ≤ L ∧
      (∀ i, |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (x, t) (PDE.basisVec i, 0)| ≤
        L / r) ∧
      (∀ i j, |fderiv ℝ (fun q => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q
        (PDE.basisVec i, 0)) (x, t) (PDE.basisVec j, 0)| ≤ L / r ^ 2) ∧
      |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (x, t) (0, 1)| ≤ L / r ^ 2 := by
    intro k x t hxt hx ht
    have hball := ball_subset_of_le_infDist_l84m hx
    have hIoc : Ioc (t - r ^ 2) t ⊆ Ioo t₀ t₁ := fun s hs =>
      ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hxt.2.2⟩
    have hM := vectorRms_cylinder_le hVt hGint hr (prod_mono hball hIoc)
    set M := vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad with hMdef
    have hCM : C₀ * M ≤ L := by
      rw [hL]
      exact mul_le_mul_of_nonneg_left hM hC₀.le
    have hb1 := fun i j k' => hB x t r hr hball hIoc i j k'
    refine ⟨?_, fun i => ?_, fun i j => ?_, ?_⟩
    · exact (hb1 k k k).1.trans hCM
    · calc _ ≤ C₀ / r * M := (hb1 k i k).2.1
        _ = C₀ * M / r := by ring
        _ ≤ L / r := div_le_div_of_nonneg_right hCM hr.le
    · calc _ ≤ C₀ / r ^ 2 * M := (hb1 k i j).2.2.1
        _ = C₀ * M / r ^ 2 := by ring
        _ ≤ L / r ^ 2 := div_le_div_of_nonneg_right hCM (by positivity)
    · calc _ ≤ C₀ / r ^ 2 * M := (hb1 k k k).2.2.2
        _ = C₀ * M / r ^ 2 := by ring
        _ ≤ L / r ^ 2 := div_le_div_of_nonneg_right hCM (by positivity)
  refine ⟨fun k => lemma84Multiplier U t₀ t₁ η W k, fun k => ?_, fun k => ?_,
    fun k i t ht => contDiff_slice_multiplier_l84m hU hr hη k (hg1 k) (fun i => hh1 k i) i ht,
    fun k z hz => ?_⟩
  · exact ((hη.1.of_le (by norm_num)).contDiffOn.mul (hg1 k)).congr
      fun q hq => Set.indicator_of_mem hq _
  · filter_upwards [hWg, ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet] with z hz hzV
    show (U ×ˢ Ioo t₀ t₁).indicator _ z = _
    rw [Set.indicator_of_mem hzV, ← hz]
    rfl
  · obtain ⟨h0, h1, h2, h3, h4⟩ :=
      multiplier_bounds_l84m hU hr hK hL0 hη k (hg1 k) (fun i => hh1 k i) (hBk k) z hz
    have hc : C₀ * (1 + 3 * K) * A ≤ C₀ * (1 + 3 * K) * A + 1 := by linarith
    have key : ∀ m : ℕ, (1 + 3 * K) * (L / r ^ m) ≤
        (C₀ * (1 + 3 * K) * A + 1) * r ^ (-((m : ℝ) + (2 + (d : ℝ)) / 2)) * N := by
      intro m
      rw [rpow_neg_add_l84m hr m, ← hp]
      calc (1 + 3 * K) * (L / r ^ m) = C₀ * (1 + 3 * K) * A * (r ^ p / r ^ m * N) := by
            rw [hL]; ring
        _ ≤ (C₀ * (1 + 3 * K) * A + 1) * (r ^ p / r ^ m * N) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg (div_nonneg hrp (by positivity)) hN0)
        _ = _ := by ring
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp only [pow_zero, div_one, Nat.cast_zero, zero_add, Nat.cast_one, pow_one,
      Nat.cast_ofNat] at k0 k1 k2
    refine ⟨h0.trans k0, h1.trans k2, fun i => (h2 i).trans k1, fun i j => (h3 i j).trans k2,
      fun i j => (h4 i j).trans k2⟩


/-- **The spatial slices of `ψ_k` are `C¹` on `ℝ^d`** at every time of `I`. -/
private theorem contDiff_slice_multiplier_self_l84m {U : Set (Vec d)} (hU : IsOpen U)
    {t₀ t₁ r K : ℝ} (hr : 0 < r) {η W : Vec d × ℝ → ℝ} (hη : IsCauchyDirichletCutoff U t₀ t₁ r K η)
    (k : Fin d) (hg : ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (U ×ˢ Ioo t₀ t₁))
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    ContDiff ℝ 1 (fun x => lemma84Multiplier U t₀ t₁ η W k (x, t)) := by
  have hVo : IsOpen (U ×ˢ Ioo t₀ t₁) := hU.prod isOpen_Ioo
  have hEc : ContDiffOn ℝ 1 (fun q => η q * fderiv ℝ W q (PDE.basisVec k, 0)) (U ×ˢ Ioo t₀ t₁) :=
    (hη.1.of_le (by norm_num)).contDiffOn.mul hg
  have hslice : ContDiff ℝ 1 (fun y : Vec d => (y, t)) := contDiff_id.prodMk contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have hz : (x, t) ∈ U ×ˢ Ioo t₀ t₁ := ⟨hx, ht⟩
    exact ((hEc.contDiffAt (hVo.mem_nhds hz)).congr_of_eventuallyEq
      (multiplier_eventuallyEq_l84m hU k hz)).comp x hslice.contDiffAt
  · have hA : Metric.infDist (x, t).1 Uᶜ < r ∨ (x, t).2 < t₀ + r ^ 2 :=
      Or.inl (by rw [Metric.infDist_zero_of_mem hx]; exact hr)
    exact (contDiffAt_const.congr_of_eventuallyEq
      (multiplier_eventuallyEq_zero_l84m (W := W) hη k hA)).comp x hslice.contDiffAt

/-- **The multipliers of the proof of Lemma 8.4, with the slices of `ψ_k`**: the conclusions of
`exists_lemma84_multipliers` and, in addition, for `t ∈ I` the spatial slice `x ↦ ψ_k(x, t)` is `C¹` on
`ℝ^d` (it vanishes near `∂U`), with `|∂_j ψ_k(·, t)| ≤ C r^{-1-(2+d)/2} N` on `U`: the factor
`‖η∇u‖_{L^∞(I; W^{1,∞}(U))}` of the product bound in the proof of Lemma 8.6 (AKM 19378-19385). -/
theorem exists_lemma84_multipliers_slices (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U → ∀ t₀ t₁ K : ℝ, 0 ≤ K →
    ∃ C : ℝ, 0 < C ∧ ∀ aBar : Mat d, aBar.transpose = aBar → HomogenizedMatrixBounds aBar Λ →
    ∀ r : ℝ, 0 < r → ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
      IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∃ ψ : Fin d → Vec d × ℝ → ℝ,
      (∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) ∧
      (∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k) ∧
      (∀ k i, ∀ t ∈ Ioo t₀ t₁, ContDiff ℝ 1 (fun x => PDE.parSpaceGrad (ψ k) (x, t) i)) ∧
      (∀ k, ∀ t ∈ Ioo t₀ t₁, ContDiff ℝ 1 (fun x => ψ k (x, t))) ∧
      ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁,
        (∀ j, |coordinateDerivative j (fun y => ψ k (y, z.2)) z.1| ≤
          C * r ^ (-(1 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ∧
        |ψ k z| ≤ C * r ^ (-((2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ∧
        |PDE.parTimeDeriv (ψ k) z| ≤
          C * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ∧
        (∀ i, |PDE.parSpaceGrad (ψ k) z i| ≤
          C * r ^ (-(1 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ∧
        (∀ i j, |PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (ψ k) w i) z j| ≤
          C * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ∧
        (∀ i j, |coordinateDerivative j (fun y => PDE.parSpaceGrad (ψ k) (y, z.2) i) z.1| ≤
          C * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) := by
  intro U hU hb t₀ t₁ K hK
  obtain ⟨C₀, hC₀, hCIG⟩ := exists_caloric_interior_gradient_bounds d hΛ
  set V := U ×ˢ Ioo t₀ t₁ with hV
  have hVt : volume V ≠ ⊤ := by
    rw [hV, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hb.measure_lt_top.ne (by simp)
  set A := Real.sqrt (volume.real V / (volume (ball (0 : Vec d) 1)).toReal) with hA
  refine ⟨C₀ * (1 + 3 * K) * A + 1, add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hC₀.le (by linarith)) (Real.sqrt_nonneg _)) one_pos, ?_⟩
  intro aBar hsym hbd r hr η hη u hu
  obtain ⟨W, -, hWg, -, hg1, hh1, hB⟩ := hCIG aBar hsym hbd U hU t₀ t₁ u hu
  set N := vectorRms volume V u.grad with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set p : ℝ := -((2 + (d : ℝ)) / 2) with hp
  set L := C₀ * (A * r ^ p * N) with hL
  have hrp : 0 ≤ r ^ p := by positivity
  have hL0 : 0 ≤ L := mul_nonneg hC₀.le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hrp) hN0)
  have hGint : IntegrableOn (fun z => euclideanSq (u.grad z)) V := by
    have he : (fun z => euclideanSq (u.grad z)) = fun z => ∑ i, (u.grad z i) ^ 2 := by
      funext z
      simp [euclideanSq, dot, sq]
    rw [he]
    exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_sq
  -- the bounds of `∂_k W` where the cylinder of radius `r` fits
  have hBk : ∀ k, ∀ x t, (x, t) ∈ V → r ≤ Metric.infDist x Uᶜ → t₀ + r ^ 2 ≤ t →
      |fderiv ℝ W (x, t) (PDE.basisVec k, 0)| ≤ L ∧
      (∀ i, |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (x, t) (PDE.basisVec i, 0)| ≤
        L / r) ∧
      (∀ i j, |fderiv ℝ (fun q => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q
        (PDE.basisVec i, 0)) (x, t) (PDE.basisVec j, 0)| ≤ L / r ^ 2) ∧
      |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (x, t) (0, 1)| ≤ L / r ^ 2 := by
    intro k x t hxt hx ht
    have hball := ball_subset_of_le_infDist_l84m hx
    have hIoc : Ioc (t - r ^ 2) t ⊆ Ioo t₀ t₁ := fun s hs =>
      ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hxt.2.2⟩
    have hM := vectorRms_cylinder_le hVt hGint hr (prod_mono hball hIoc)
    set M := vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad with hMdef
    have hCM : C₀ * M ≤ L := by
      rw [hL]
      exact mul_le_mul_of_nonneg_left hM hC₀.le
    have hb1 := fun i j k' => hB x t r hr hball hIoc i j k'
    refine ⟨?_, fun i => ?_, fun i j => ?_, ?_⟩
    · exact (hb1 k k k).1.trans hCM
    · calc _ ≤ C₀ / r * M := (hb1 k i k).2.1
        _ = C₀ * M / r := by ring
        _ ≤ L / r := div_le_div_of_nonneg_right hCM hr.le
    · calc _ ≤ C₀ / r ^ 2 * M := (hb1 k i j).2.2.1
        _ = C₀ * M / r ^ 2 := by ring
        _ ≤ L / r ^ 2 := div_le_div_of_nonneg_right hCM (by positivity)
    · calc _ ≤ C₀ / r ^ 2 * M := (hb1 k k k).2.2.2
        _ = C₀ * M / r ^ 2 := by ring
        _ ≤ L / r ^ 2 := div_le_div_of_nonneg_right hCM (by positivity)
  refine ⟨fun k => lemma84Multiplier U t₀ t₁ η W k, fun k => ?_, fun k => ?_,
    fun k i t ht => contDiff_slice_multiplier_l84m hU hr hη k (hg1 k) (fun i => hh1 k i) i ht,
    fun k t ht => contDiff_slice_multiplier_self_l84m hU hr hη k (hg1 k) ht,
    fun k z hz => ?_⟩
  · exact ((hη.1.of_le (by norm_num)).contDiffOn.mul (hg1 k)).congr
      fun q hq => Set.indicator_of_mem hq _
  · filter_upwards [hWg, ae_restrict_mem (hU.prod isOpen_Ioo).measurableSet] with z hz hzV
    show (U ×ˢ Ioo t₀ t₁).indicator _ z = _
    rw [Set.indicator_of_mem hzV, ← hz]
    rfl
  · obtain ⟨h0, h1, h2, h3, h4⟩ :=
      multiplier_bounds_l84m hU hr hK hL0 hη k (hg1 k) (fun i => hh1 k i) (hBk k) z hz
    have hc : C₀ * (1 + 3 * K) * A ≤ C₀ * (1 + 3 * K) * A + 1 := by linarith
    have key : ∀ m : ℕ, (1 + 3 * K) * (L / r ^ m) ≤
        (C₀ * (1 + 3 * K) * A + 1) * r ^ (-((m : ℝ) + (2 + (d : ℝ)) / 2)) * N := by
      intro m
      rw [rpow_neg_add_l84m hr m, ← hp]
      calc (1 + 3 * K) * (L / r ^ m) = C₀ * (1 + 3 * K) * A * (r ^ p / r ^ m * N) := by
            rw [hL]; ring
        _ ≤ (C₀ * (1 + 3 * K) * A + 1) * (r ^ p / r ^ m * N) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg (div_nonneg hrp (by positivity)) hN0)
        _ = _ := by ring
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp only [pow_zero, div_one, Nat.cast_zero, zero_add, Nat.cast_one, pow_one,
      Nat.cast_ofNat] at k0 k1 k2
    have hψd : DifferentiableAt ℝ (lemma84Multiplier U t₀ t₁ η W k) (z.1, z.2) :=
      ((((hη.1.of_le (by norm_num)).contDiffOn.mul (hg1 k)).congr
        fun q hq => Set.indicator_of_mem hq _).contDiffAt
          ((hU.prod isOpen_Ioo).mem_nhds hz)).differentiableAt (by norm_num)
    refine ⟨fun j => ?_, h0.trans k0, h1.trans k2, fun i => (h2 i).trans k1,
      fun i j => (h3 i j).trans k2, fun i j => (h4 i j).trans k2⟩
    rw [coordinateDerivative_slice_l84m hψd j]
    exact (h2 j).trans k1

end QSH
