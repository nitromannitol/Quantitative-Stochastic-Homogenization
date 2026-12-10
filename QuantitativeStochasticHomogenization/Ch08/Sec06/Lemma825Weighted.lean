import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825LocalEnergy
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import EllipticRegularity.Parabolic.Cauchy.Energy.Cutoff

/-!
# Lemma 8.25, Steps 2–3: (8.88) with the weight `ψ` and a spatial cutoff

Armstrong–Kuusi–Mourrat, Section 8.6, the proof of Lemma 8.25 (AKM.txt 20983–21080). Steps 2 and 3
apply (8.88) with `ψ = 1` and `ψ = exp(α|x - y|²/(4t))` (`remainderWeight β y`, `β = 0` and
`β = α`) integrated over `ℝ^d`. Here (8.88) is integrated against `ψ η_R`, with `η_R` the smooth
cutoff of the elliptic regularity library (`1` on `B_R`, supported in `B_{2R}`, `|∇η_R| ≤ 32/R`):
`|∇(η_R ψ)|² ≤ (1 + δ)η_R²|∇ψ|² + (1 + 1/δ)ψ²|∇η_R|²` gives
`∫_{B_{2R}} (w(t)η_Rψ(t))² ≤ ∫_s^t ∫_{B_{2R}} (η_R² [rate of (8.88) with ψ] + error)`
(`greenRemainder_weighted_cutoff_energy_le`), for `w = H - Q - v` of (8.85).

Filled gap: the print integrates (8.88) over `ℝ^d` directly; the cutoff `η_R` and the limit
`R → ∞` (next step) replace this. The weight `ψ` is singular at `t = 0`; in the cutoff it is
replaced by a smooth weight equal to `ψ` for `t ≥ s/2` (`remainderWeightReg`).

Filled gap: the heat averages `(φ_{e_k} ∗ Φ(t, ·))(y)` at every `t > 0`
(`hasHeatAverage_of_correctorOscillationAbove`): (3.94) gives them for `t ≥ X²`, and for `t ≤ X²`
they exist since `Φ(t, w) ≤ (t/X²)^{-d/2} Φ(X², w)`. The two lemmas `hasHeatAverage_of_le_l825g`
and `euclideanHeatKernel_le_rpow_mul_of_le_l825g` are copies of `hasHeatAverage_of_le` and
`euclideanHeatKernel_le_rpow_mul_of_le` (Theorem820Instantiation, Theorem 8.20 instantiation
branch), to be merged with those.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Heat averages at every time -/

/-- `Φ(t, w) ≤ (t/s)^{-d/2} Φ(s, w)` for `0 < t ≤ s` (copy of
`euclideanHeatKernel_le_rpow_mul_of_le`). -/
private theorem euclideanHeatKernel_le_rpow_mul_of_le_l825g {t s : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (w : Vec d) :
    euclideanHeatKernel t w ≤ (t / s) ^ (-(d : ℝ) / 2) * euclideanHeatKernel s w := by
  have hs : 0 < s := ht.trans_le hts
  rw [euclideanHeatKernel_eq_mul_gaussianDecay ht, euclideanHeatKernel_eq_mul_gaussianDecay hs]
  unfold gaussianDecay
  have hS : 0 ≤ euclideanSq w := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have he : Real.exp (-(1 * euclideanSq w) / (4 * t)) ≤
      Real.exp (-(1 * euclideanSq w) / (4 * s)) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff, one_mul]
    exact div_le_div_of_nonneg_left hS (by linarith) (by linarith)
  have ht' : t ^ (-(d : ℝ) / 2) = (t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow (div_pos ht hs).le hs.le, div_mul_cancel₀ t hs.ne']
  rw [ht']
  have h0 : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have h1 : 0 ≤ (t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (div_pos ht hs).le _) (Real.rpow_nonneg hs.le _)
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 * euclideanSq w) / (4 * t)))
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((t / s) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-(1 * euclideanSq w) / (4 * s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h1) h0
    _ = _ := by ring

/-- **The heat average at smaller times** (copy of `hasHeatAverage_of_le`): if
`(f ∗ Φ(s, ·))(y)` exists, so does `(f ∗ Φ(t, ·))(y)` for `0 < t ≤ s`. -/
private theorem hasHeatAverage_of_le_l825g {f : Vec d → ℝ} {y : Vec d} {t s : ℝ} (ht : 0 < t)
    (hts : t ≤ s) (hf : AEStronglyMeasurable f volume) (h : HasHeatAverage f s y) :
    HasHeatAverage f t y := by
  have hs : 0 < s := ht.trans_le hts
  unfold HasHeatAverage at h ⊢
  have hΦc : Continuous fun x : Vec d => euclideanHeatKernel t (x - y) := by
    unfold euclideanHeatKernel euclideanSq dot
    fun_prop
  refine Integrable.mono' (h.norm.const_mul ((t / s) ^ (-(d : ℝ) / 2)))
    (hf.mul hΦc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (euclideanHeatKernel_nonneg ht.le _),
    Real.norm_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
  calc ‖f x‖ * euclideanHeatKernel t (x - y)
      ≤ ‖f x‖ * ((t / s) ^ (-(d : ℝ) / 2) * euclideanHeatKernel s (x - y)) :=
        mul_le_mul_of_nonneg_left (euclideanHeatKernel_le_rpow_mul_of_le_l825g ht hts _)
          (norm_nonneg _)
    _ = (t / s) ^ (-(d : ℝ) / 2) * (‖f x‖ * euclideanHeatKernel s (x - y)) := by ring

/-- **The heat averages of the correctors at every time** (filled gap): under (3.94) above
`X > 0`, `(φ_{e_k} ∗ Φ(t, ·))(y)` exists for every `t > 0` (for `t ≥ X²` by
`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`, for `t ≤ X²` by
`hasHeatAverage_of_le_l825g`). -/
theorem hasHeatAverage_of_correctorOscillationAbove {φ : Vec d → Vec d → ℝ} {y : Vec d}
    {X θ K : ℝ} (hθ0 : 0 ≤ θ) (hX : 0 < X) (hosc : CorrectorOscillationAbove φ y X θ K) :
    ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (φ (unitVector k)) t y := by
  intro t ht k
  rcases le_total (X ^ 2) t with h | h
  · exact (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0 hosc ht
      ((le_abs_self _).trans (Real.abs_le_sqrt h)) k).1
  · have hs0 : 0 < X ^ 2 := by positivity
    have hXs : X ≤ Real.sqrt (X ^ 2) := by rw [Real.sqrt_sq hX.le]
    exact hasHeatAverage_of_le_l825g ht h (aestronglyMeasurable_of_correctorOscillationAbove hosc k)
      (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0 hosc hs0 hXs k).1

/-! ## The smooth weight -/

/-- A smooth time `g_s(t) ≥ s/4`, equal to `t` for `t ≥ s/2`:
`g_s(t) = s/4 + (t - s/4) σ(4(t - s/4)/s)` with `σ` the smooth transition. -/
def remainderTimeReg (s t : ℝ) : ℝ :=
  s / 4 + (t - s / 4) * Real.smoothTransition (4 * (t - s / 4) / s)

theorem contDiff_remainderTimeReg (s : ℝ) : ContDiff ℝ 1 (remainderTimeReg s) := by
  unfold remainderTimeReg
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const s)))

theorem le_remainderTimeReg {s : ℝ} (hs : 0 < s) (t : ℝ) : s / 4 ≤ remainderTimeReg s t := by
  unfold remainderTimeReg
  rcases le_total t (s / 4) with h | h
  · have h0 : 4 * (t - s / 4) / s ≤ 0 := by
      rw [div_le_iff₀ hs]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h0]
    linarith
  · have := mul_nonneg (sub_nonneg.2 h) (Real.smoothTransition.nonneg (4 * (t - s / 4) / s))
    linarith

theorem remainderTimeReg_eq {s t : ℝ} (hs : 0 < s) (ht : s / 2 ≤ t) :
    remainderTimeReg s t = t := by
  unfold remainderTimeReg
  have h1 : 1 ≤ 4 * (t - s / 4) / s := by
    rw [le_div_iff₀ hs]
    linarith
  rw [Real.smoothTransition.one_of_one_le h1]
  ring

/-- The weight `ψ(t, x) = exp(β|x - y|²/(4t))` made smooth for `t < s/2`:
`exp(β|x - y|²/(4 g_s(t)))`. -/
def remainderWeightReg (β : ℝ) (y : Vec d) (s : ℝ) (z : Vec d × ℝ) : ℝ :=
  Real.exp (β * euclideanSq (z.1 - y) / (4 * remainderTimeReg s z.2))

theorem contDiff_remainderWeightReg (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (remainderWeightReg β y s) := by
  have hq : ContDiff ℝ 1 (fun z : Vec d × ℝ => euclideanSq (z.1 - y)) := by
    simp only [euclideanSq, dot]
    exact ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.sub contDiff_const)).mul
        ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.sub contDiff_const))
  have hg : ContDiff ℝ 1 (fun z : Vec d × ℝ => 4 * remainderTimeReg s z.2) :=
    contDiff_const.mul ((contDiff_remainderTimeReg s).comp contDiff_snd)
  unfold remainderWeightReg
  exact ((contDiff_const.mul hq).div hg fun z =>
    (by have := le_remainderTimeReg hs z.2; linarith :
      (0 : ℝ) < 4 * remainderTimeReg s z.2).ne').exp

theorem remainderWeightReg_eq (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : s / 2 ≤ t)
    (x : Vec d) : remainderWeightReg β y s (x, t) = remainderWeight β y t x := by
  unfold remainderWeightReg remainderWeight
  rw [remainderTimeReg_eq hs ht]

/-! ## Partial derivatives of space-time functions -/

private theorem fderiv_apply_inl_eq_l825g {f : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hf : DifferentiableAt ℝ f z) (v : Vec d) :
    fderiv ℝ f z (v, 0) = fderiv ℝ (fun x => f (x, z.2)) z.1 v := by
  have h : HasFDerivAt (fun x => f (x, z.2))
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) z.1 :=
    hf.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)
  rw [h.fderiv]
  rfl

private theorem hasDerivAt_snd_l825g {f : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t => f (z.1, t)) (fderiv ℝ f z (0, 1)) z.2 := by
  have h : HasFDerivAt (fun t => f (z.1, t))
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (Vec d) ℝ)) z.2 :=
    hf.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  simpa using h.hasDerivAt

/-! ## The spatial cutoff and the weighted cutoff -/

/-- `η_R`: the smooth cutoff `cauchySpatialCutoff R` of the elliptic regularity library, `1` on
`B_R`, supported in `B_{2R}`, `|∇η_R| ≤ 32/R`. -/
def remainderSpaceCutoff (R : ℝ) (hR : 0 < R) : Vec d → ℝ :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff R hR).toFun

theorem contDiff_remainderSpaceCutoff (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ 1 (remainderSpaceCutoff (d := d) R hR) :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff R hR).smooth.of_le (by norm_num)

theorem tsupport_remainderSpaceCutoff_subset (R : ℝ) (hR : 0 < R) :
    tsupport (remainderSpaceCutoff (d := d) R hR) ⊆ ball (0 : Vec d) (2 * R) := fun x hx => by
  have h := (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).tsupport_subset hx
  exact (EnergyE4.mem_ball_zero_iff_sq (by linarith)).2 (EnergyE4.mem_euclideanBall_zero_iff.1 h)

theorem euclideanSq_spaceGrad_remainderSpaceCutoff_le (R : ℝ) (hR : 0 < R) (x : Vec d) :
    euclideanSq (PDE.spaceGradC1 (remainderSpaceCutoff R hR) x) ≤ (32 / R) ^ 2 := by
  have hb := (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).gradient_bound x
  change Real.sqrt (euclideanSq (PDE.spaceGradC1 (remainderSpaceCutoff R hR) x)) ≤ 32 / R at hb
  calc euclideanSq (PDE.spaceGradC1 (remainderSpaceCutoff R hR) x)
      = Real.sqrt (euclideanSq (PDE.spaceGradC1 (remainderSpaceCutoff R hR) x)) ^ 2 :=
        (Real.sq_sqrt (EnergyE4.euclideanSq_nonneg' _)).symm
    _ ≤ (32 / R) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2

/-- **The cutoff `η_R ψ`** of `B_{2R} × [s, T]`, with the smooth weight `remainderWeightReg`. -/
def remainderCutoff (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s) (T R : ℝ) (hR : 0 < R) :
    PDE.ParCutoff (ball (0 : Vec d) (2 * R)) (Icc s T) where
  toFun z := remainderSpaceCutoff R hR z.1 * remainderWeightReg β y s z
  contDiff := ((contDiff_remainderSpaceCutoff R hR).comp contDiff_fst).mul
    (contDiff_remainderWeightReg β y hs)
  compact_support := by
    refine ⟨tsupport (remainderSpaceCutoff R hR) ×ˢ Icc s T,
      ((PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R
        hR).hasCompactSupport.isCompact).prod
        isCompact_Icc,
      prod_mono (tsupport_remainderSpaceCutoff_subset R hR) subset_rfl, ?_⟩
    rintro ⟨x, t⟩ ⟨-, ht⟩ hnot
    have hx : x ∉ tsupport (remainderSpaceCutoff (d := d) R hR) := fun h => hnot ⟨h, ht⟩
    simp [image_eq_zero_of_notMem_tsupport hx]

theorem remainderCutoff_apply (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s) (T R : ℝ) (hR : 0 < R)
    {t : ℝ} (ht : s / 2 ≤ t) (x : Vec d) :
    (remainderCutoff β y hs T R hR).toFun (x, t) =
      remainderSpaceCutoff R hR x * remainderWeight β y t x := by
  show remainderSpaceCutoff R hR x * remainderWeightReg β y s (x, t) = _
  rw [remainderWeightReg_eq β y hs ht]

private theorem hasFDerivAt_remainderCutoff_l825g (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s)
    (T R : ℝ) (hR : 0 < R) (z : Vec d × ℝ) :
    HasFDerivAt (remainderCutoff β y hs T R hR).toFun
      (remainderSpaceCutoff R hR z.1 • fderiv ℝ (remainderWeightReg β y s) z +
        remainderWeightReg β y s z •
          (fderiv ℝ (remainderSpaceCutoff R hR) z.1).comp
            (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) z := by
  have hη := ((contDiff_remainderSpaceCutoff (d := d) R hR).differentiable (by norm_num)
    z.1).hasFDerivAt
  have hξ := ((contDiff_remainderWeightReg β y hs).differentiable (by norm_num) z).hasFDerivAt
  exact (hη.comp z hasFDerivAt_fst).mul hξ

/-- `∂ₜ(η_R ψ) = η_R ∂ₜψ` for `t > s/2`. -/
theorem parTimeDeriv_remainderCutoff (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s) (T R : ℝ)
    (hR : 0 < R) {t : ℝ} (ht : s / 2 < t) (x : Vec d) :
    PDE.parTimeDeriv (remainderCutoff β y hs T R hR).toFun (x, t) =
      remainderSpaceCutoff R hR x * deriv (fun τ => remainderWeight β y τ x) t := by
  unfold PDE.parTimeDeriv
  rw [(hasFDerivAt_remainderCutoff_l825g β y hs T R hR (x, t)).fderiv]
  have hξ := (contDiff_remainderWeightReg β y hs).differentiable (by norm_num) (x, t)
  have h1 := (hasDerivAt_snd_l825g hξ).deriv
  have h2 : (fun τ => remainderWeightReg β y s ((x, t).1, τ)) =ᶠ[𝓝 (x, t).2]
      fun τ => remainderWeight β y τ x := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact remainderWeightReg_eq β y hs (le_of_lt hτ) x
  rw [h2.deriv_eq] at h1
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_zero, smul_eq_mul,
    mul_zero, add_zero]
  rw [← h1]

/-- `∇(η_R ψ) = η_R ∇ψ + ψ ∇η_R` for `t ≥ s/2`. -/
theorem parSpaceGrad_remainderCutoff (β : ℝ) (y : Vec d) {s : ℝ} (hs : 0 < s) (T R : ℝ)
    (hR : 0 < R) {t : ℝ} (ht : s / 2 ≤ t) (x : Vec d) :
    PDE.parSpaceGrad (remainderCutoff β y hs T R hR).toFun (x, t) =
      remainderSpaceCutoff R hR x • gradient (remainderWeight β y t) x +
        remainderWeight β y t x • PDE.spaceGradC1 (remainderSpaceCutoff R hR) x := by
  have hξ := (contDiff_remainderWeightReg β y hs).differentiable (by norm_num) (x, t)
  have hsl : (fun x' => remainderWeightReg β y s (x', (x, t).2)) = remainderWeight β y t :=
    funext fun x' => remainderWeightReg_eq β y hs ht x'
  ext i
  unfold PDE.parSpaceGrad
  rw [(hasFDerivAt_remainderCutoff_l825g β y hs T R hR (x, t)).fderiv]
  have h1 := fderiv_apply_inl_eq_l825g hξ (PDE.basisVec i)
  rw [hsl] at h1
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, Pi.add_apply,
    Pi.smul_apply]
  rw [h1, remainderWeightReg_eq β y hs ht x]
  rfl

/-! ## The rate of the weighted cutoff -/

/-- The integrand of (8.88) for `η ψ` with `ψ = remainderWeight β y`, bounded by `η²` times the
rate `energyRate` of `ψ` plus the cutoff error (`δ > 0`):
`η² · energyRate + 2W²Λ/(1 - 2ε) (δη²|∇ψ|² + (1 + 1/δ)ψ²|∇η|²)`. -/
def weightedCutoffRate (Λ ε δ β : ℝ) (y : Vec d) (η : Vec d → ℝ) (W G : ℝ → Vec d → ℝ)
    (τ : ℝ) (x : Vec d) : ℝ :=
  η x ^ 2 * energyRate Λ ε W G (remainderWeight β y) τ x +
    2 * W τ x ^ 2 * (Λ / (1 - 2 * ε)) *
      (δ * η x ^ 2 * euclideanSq (gradient (remainderWeight β y τ) x) +
        (1 + 1 / δ) * remainderWeight β y τ x ^ 2 * euclideanSq (PDE.spaceGradC1 η x))

private theorem dot_young_nonneg_l825g (u v : Vec d) (p q : ℝ) {c c' : ℝ} (hc : 0 < c)
    (hcc : c * c' = 1) :
    0 ≤ c * p ^ 2 * euclideanSq u + c' * q ^ 2 * euclideanSq v + 2 * p * q * dot u v := by
  have h := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    (show 0 ≤ c * (p * u i) ^ 2 + c' * (q * v i) ^ 2 + 2 * (p * u i) * (q * v i) by
      have e : c * (p * u i) ^ 2 + c' * (q * v i) ^ 2 + 2 * (p * u i) * (q * v i) =
          c * (p * u i + c' * (q * v i)) ^ 2 := by
        linear_combination (-(2 * (p * u i) * (q * v i)) - c' * (q * v i) ^ 2) * hcc
      rw [e]
      exact mul_nonneg hc.le (sq_nonneg _))
  have e : ∑ i, (c * (p * u i) ^ 2 + c' * (q * v i) ^ 2 + 2 * (p * u i) * (q * v i)) =
      c * p ^ 2 * euclideanSq u + c' * q ^ 2 * euclideanSq v + 2 * p * q * dot u v := by
    simp only [euclideanSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h
  exact h

/-- `|ηg + ψh|² ≤ (1 + δ)η²|g|² + (1 + 1/δ)ψ²|h|²`. -/
theorem euclideanSq_smul_add_smul_le_young (η ψ : ℝ) (g h : Vec d) {δ : ℝ} (hδ : 0 < δ) :
    euclideanSq (η • g + ψ • h) ≤
      (1 + δ) * η ^ 2 * euclideanSq g + (1 + 1 / δ) * ψ ^ 2 * euclideanSq h := by
  have e : euclideanSq (η • g + ψ • h) =
      η ^ 2 * euclideanSq g + 2 * η * ψ * dot g h + ψ ^ 2 * euclideanSq h := by
    simp only [euclideanSq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hy := dot_young_nonneg_l825g g h η (-ψ) hδ (c' := 1 / δ) (by field_simp)
  rw [e]
  nlinarith [hy]

/-- **The rate of (8.88) for `η ψ`**, pointwise: with `G` the source term,
`2u²[Λ|∇(ηψ)|²/(1 - 2ε) + ηψ ∂ₜ(ηψ) + ε(ηψ)²/τ] + (4/ε)(ηψ)²G` is at most
`η²(2u²[ψ] + (4/ε)ψ²G) + 2u²Λ/(1 - 2ε)(δη²|∇ψ|² + (1 + 1/δ)ψ²|∇η|²)`. -/
theorem cutoffRate_le_weighted (hΛ : 0 ≤ Λ) {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : 0 < δ)
    (u η ψ ψt τ G : ℝ) (g h : Vec d) :
    2 * (u ^ 2 * (Λ * euclideanSq (η • g + ψ • h) / (1 - 2 * ε) + η * ψ * (η * ψt) +
        ε * (η * ψ) ^ 2 / τ)) + 4 / ε * ((η * ψ) ^ 2 * G) ≤
      η ^ 2 * (2 * (u ^ 2 * (Λ * euclideanSq g / (1 - 2 * ε) + ψ * ψt + ε * ψ ^ 2 / τ)) +
          4 / ε * (ψ ^ 2 * G)) +
        2 * u ^ 2 * (Λ / (1 - 2 * ε)) *
          (δ * η ^ 2 * euclideanSq g + (1 + 1 / δ) * ψ ^ 2 * euclideanSq h) := by
  have hsq := euclideanSq_smul_add_smul_le_young η ψ g h hδ
  have hk : 0 ≤ 2 * u ^ 2 * (Λ / (1 - 2 * ε)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg hΛ (by linarith))
  have key : (η ^ 2 * (2 * (u ^ 2 * (Λ * euclideanSq g / (1 - 2 * ε) + ψ * ψt +
          ε * ψ ^ 2 / τ)) + 4 / ε * (ψ ^ 2 * G)) +
        2 * u ^ 2 * (Λ / (1 - 2 * ε)) *
          (δ * η ^ 2 * euclideanSq g + (1 + 1 / δ) * ψ ^ 2 * euclideanSq h)) -
      (2 * (u ^ 2 * (Λ * euclideanSq (η • g + ψ • h) / (1 - 2 * ε) + η * ψ * (η * ψt) +
        ε * (η * ψ) ^ 2 / τ)) + 4 / ε * ((η * ψ) ^ 2 * G)) =
      2 * u ^ 2 * (Λ / (1 - 2 * ε)) * ((1 + δ) * η ^ 2 * euclideanSq g +
        (1 + 1 / δ) * ψ ^ 2 * euclideanSq h - euclideanSq (η • g + ψ • h)) := by
    ring
  have := mul_nonneg hk (sub_nonneg.2 hsq)
  linarith

/-! ## Continuity of the weight on `{t > 0}` -/

theorem continuousOn_remainderWeight_joint (β : ℝ) (y : Vec d) :
    ContinuousOn (fun z : Vec d × ℝ => remainderWeight β y z.2 z.1) (posTime d) := by
  have hq : Continuous fun z : Vec d × ℝ => euclideanSq (z.1 - y) :=
    EnergyE4.continuous_euclideanSq'.comp (continuous_fst.sub continuous_const)
  unfold remainderWeight
  exact ((continuous_const.mul hq).continuousOn.div
    (continuous_const.mul continuous_snd).continuousOn
    fun z hz => (mul_pos (by norm_num : (0 : ℝ) < 4) (show (0 : ℝ) < z.2 from hz)).ne').rexp

theorem euclideanSq_gradient_remainderWeight (β : ℝ) (y : Vec d) (t : ℝ) (x : Vec d) :
    euclideanSq (gradient (remainderWeight β y t) x) =
      remainderWeight β y t x ^ 2 * β ^ 2 / (4 * t ^ 2) * euclideanSq (x - y) := by
  simp only [euclideanSq, dot, gradient, coordinateDerivative_remainderWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## (8.88) with the weighted cutoff for `w = H - Q - v` -/

section Green

variable {a : CoefficientField d Λ} {aBar : Mat d} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

private theorem integrable_mul_slab_l825g {c g : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d))
    {R s T : ℝ} (hs : 0 < s)
    (hg : Integrable g (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T))) :
    Integrable (fun z => c z * g z) (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_on_slab hc hs (R := R) (T := T)
  refine hg.bdd_mul ((hc.mono (slab_subset_posTime hs)).aestronglyMeasurable
    (measurableSet_slab_l825h R s T)) (c := M) ?_
  filter_upwards [ae_restrict_mem (measurableSet_slab_l825h R s T)] with z hz
  rw [Real.norm_eq_abs]
  exact hM z (prod_mono (ball_zero_subset_closedBall_l825h R) subset_rfl hz)

/-- **(8.88) integrated against `η_R ψ` for `w = H - Q - v`** (Steps 2–3 of Lemma 8.25 before
`R → ∞`). Under (3.94) at `y` above `X ≥ 1`, for `s ≥ X²`, `t > s`, `β ∈ ℝ`, `R > 0`, `δ > 0` and
`ε ∈ (0, 1/2)`, with `W(τ, x) = w(τ, x, s, y)` of (8.85), `G = |F|² + τ|f|²` and
`ψ = remainderWeight β y`: `τ ↦ ∫_{B_{2R}} weightedCutoffRate` is integrable on `(s, t]`, the left
side is integrable, and
`∫_{B_{2R}} (W(t)η_Rψ(t))² ≤ ∫_s^t ∫_{B_{2R}} (η_R² energyRate + E)` with the cutoff error
`E = 2W²Λ/(1 - 2ε)(δη_R²|∇ψ|² + (1 + 1/δ)ψ²|∇η_R|²)`. -/
theorem greenRemainder_weighted_cutoff_energy_le (hd : 0 < d) (hΛ : 0 < Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    (hsymm : aBar.transpose = aBar) (haBar : HomogenizedMatrixBounds aBar Λ)
    (cd : CorrectorData a aBar) (y : Vec d) {X θ K : ℝ} (hθ0 : 0 ≤ θ) (hX : 1 ≤ X)
    (hosc : CorrectorOscillationAbove cd.φ y X θ K) {s : ℝ} (hXs : X ^ 2 ≤ s) (β : ℝ)
    {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) {t : ℝ}
    (hst : s < t) :
    IntegrableOn (fun x => (greenExpansionRemainder aBar cd.φ P t x s y *
        remainderSpaceCutoff R hR x * remainderWeight β y t x) ^ 2) (ball (0 : Vec d) (2 * R)) ∧
      IntegrableOn (fun τ => ∫ x in ball (0 : Vec d) (2 * R), weightedCutoffRate Λ ε δ β y
          (remainderSpaceCutoff R hR) (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
          (greenSourceEnergy a aBar cd.φ cd.S y) τ x) (Ioc s t) ∧
      ∫ x in ball (0 : Vec d) (2 * R), (greenExpansionRemainder aBar cd.φ P t x s y *
          remainderSpaceCutoff R hR x * remainderWeight β y t x) ^ 2 ≤
        ∫ τ in s..t, ∫ x in ball (0 : Vec d) (2 * R), weightedCutoffRate Λ ε δ β y
          (remainderSpaceCutoff R hR) (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
          (greenSourceEnergy a aBar cd.φ cd.S y) τ x := by
  have hX0 : 0 < X := by linarith
  have hs1 : 1 ≤ s := by nlinarith
  have hs : 0 < s := by linarith
  have hXs' : X ≤ Real.sqrt s := (le_abs_self _).trans (Real.abs_le_sqrt hXs)
  have hφ := hasHeatAverage_of_correctorOscillationAbove hθ0 hX0 hosc
  have h2R : 0 < 2 * R := by linarith
  obtain ⟨UQ, Uv, hsl, hen⟩ := greenRemainder_cutoff_energy_le hd hΛ hP hNA hsymm haBar cd y hφ
    hθ0 hosc h2R hs1 hXs' hst
  set w := greenRemainderParH1 hsymm cd y hφ h2R (zero_lt_one.trans_le hs1) UQ Uv with hw
  set η := remainderSpaceCutoff (d := d) R hR with hη
  set Φ := remainderCutoff β y hs t R hR with hΦ
  obtain ⟨hint, hle⟩ := hen ε hε0 hε Φ t hst le_rfl
  set F : Vec d × ℝ → Vec d := fun z => greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y with hF
  set f : Vec d × ℝ → ℝ := fun z => greenExpansionSource aBar cd.φ z.2 z.1 y with hf
  set Jw : Vec d × ℝ → ℝ := fun z => weightedCutoffRate Λ ε δ β y η (fun τ x => w.toFun (x, τ))
    (greenSourceEnergy a aBar cd.φ cd.S y) z.2 z.1 with hJw
  have hS : MeasurableSet (ball (0 : Vec d) (2 * R) ×ˢ Ioc s t) :=
    (measurableSet_ball_zero_l825h _).prod measurableSet_Ioc
  have hsub : ball (0 : Vec d) (2 * R) ×ˢ Ioc s t ⊆ ball 0 (2 * R) ×ˢ Icc s t :=
    prod_mono subset_rfl Ioc_subset_Icc_self
  -- the pointwise bound of the rate
  have hpt : ∀ z ∈ ball (0 : Vec d) (2 * R) ×ˢ Ioc s t,
      cutoffEnergyRate Λ ε w.toFun F f Φ.toFun z ≤ Jw z := by
    rintro ⟨x, τ⟩ ⟨-, hτ⟩
    have hτ2 : s / 2 < τ := by linarith [hτ.1]
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have hb := cutoffRate_le_weighted (Λ := Λ) hΛ.le hε hδ (w.toFun (x, τ)) (η x)
      (remainderWeight β y τ x) (deriv (fun τ' => remainderWeight β y τ' x) τ) τ
      (euclideanSq (F (x, τ)) + τ * f (x, τ) ^ 2) (gradient (remainderWeight β y τ) x)
      (PDE.spaceGradC1 η x)
    have e1 := remainderCutoff_apply β y hs t R hR hτ2.le x
    have e2 := parSpaceGrad_remainderCutoff β y hs t R hR hτ2.le x
    have e3 := parTimeDeriv_remainderCutoff β y hs t R hR hτ2 x
    rw [← hΦ, ← hη] at e1 e2 e3
    simp only [cutoffEnergyRate, hJw, weightedCutoffRate, energyRate, energyBracket,
      greenSourceEnergy]
    rw [e1, e2, e3]
    simp only [hF, hf] at hb ⊢
    linarith
  -- integrability of `Jw` on the slab
  have hq : Continuous fun z : Vec d × ℝ => euclideanSq (z.1 - y) :=
    EnergyE4.continuous_euclideanSq'.comp (continuous_fst.sub continuous_const)
  have hψc := continuousOn_remainderWeight_joint β y (d := d)
  have hηc : Continuous fun z : Vec d × ℝ => η z.1 :=
    (contDiff_remainderSpaceCutoff (d := d) R hR).continuous.comp continuous_fst
  have hfd : Continuous (fderiv ℝ η) :=
    (contDiff_remainderSpaceCutoff (d := d) R hR).continuous_fderiv one_ne_zero
  have hgη : Continuous fun z : Vec d × ℝ => euclideanSq (PDE.spaceGradC1 η z.1) := by
    simp only [euclideanSq, dot, PDE.spaceGradC1]
    exact continuous_finsetSum _ fun i _ =>
      ((hfd.comp continuous_fst).clm_apply continuous_const).mul
        ((hfd.comp continuous_fst).clm_apply continuous_const)
  have hinv : ContinuousOn (fun z : Vec d × ℝ => 1 / z.2) (posTime d) :=
    continuousOn_const.div continuous_snd.continuousOn fun z hz =>
      (show (0 : ℝ) < z.2 from hz).ne'
  -- the coefficients of `w²`, `|F|²` and `f²`
  set c1 : Vec d × ℝ → ℝ := fun z => η z.1 ^ 2 * (2 * (remainderWeight β y z.2 z.1 ^ 2 *
      (1 / z.2) * ((Λ * β ^ 2 / (1 - 2 * ε) - β) * (euclideanSq (z.1 - y) * (1 / 4) *
        (1 / z.2)) + ε))) + 2 * (Λ / (1 - 2 * ε)) * (δ * η z.1 ^ 2 *
      (remainderWeight β y z.2 z.1 ^ 2 * β ^ 2 * (1 / 4) * (1 / z.2) ^ 2 *
        euclideanSq (z.1 - y)) + (1 + 1 / δ) * remainderWeight β y z.2 z.1 ^ 2 *
          euclideanSq (PDE.spaceGradC1 η z.1)) with hc1
  set c2 : Vec d × ℝ → ℝ := fun z => η z.1 ^ 2 * (4 / ε * remainderWeight β y z.2 z.1 ^ 2)
    with hc2
  set c3 : Vec d × ℝ → ℝ := fun z => η z.1 ^ 2 * (4 / ε * remainderWeight β y z.2 z.1 ^ 2) * z.2
    with hc3
  have hc1c : ContinuousOn c1 (posTime d) := by
    have hp := hψc.pow 2
    have hi2 := hinv.pow 2
    refine ((hηc.pow 2).continuousOn.mul (continuousOn_const.mul ((hp.mul hinv).mul
      ((continuousOn_const.mul ((hq.continuousOn.mul continuousOn_const).mul hinv)).add
        continuousOn_const)))).add (continuousOn_const.mul ?_)
    exact ((continuousOn_const.mul (hηc.pow 2).continuousOn).mul
      ((((hp.mul continuousOn_const).mul continuousOn_const).mul hi2).mul hq.continuousOn)).add
      ((continuousOn_const.mul hp).mul hgη.continuousOn)
  have hc2c : ContinuousOn c2 (posTime d) :=
    (hηc.pow 2).continuousOn.mul (continuousOn_const.mul (hψc.pow 2))
  have hc3c : ContinuousOn c3 (posTime d) := hc2c.mul continuous_snd.continuousOn
  have hFl : ∀ i, MemLp (fun z => F z i) 2
      (volume.restrict (ball 0 (2 * R) ×ˢ Icc s t)) := fun i =>
    memLp_greenExpansionFlux_slab hsymm cd hφ h2R hs i
  have hfl : MemLp f 2 (volume.restrict (ball 0 (2 * R) ×ˢ Icc s t)) :=
    memLp_greenExpansionSource_slab hsymm cd hφ h2R hs
  have I1 := integrable_mul_slab_l825g hc1c hs w.memL2.integrable_sq
  have I2 := integrable_mul_slab_l825g hc2c hs
    (integrable_finsetSum Finset.univ fun i _ => (hFl i).integrable_mul (hFl i))
  have I3 := integrable_mul_slab_l825g hc3c hs hfl.integrable_sq
  have hJint : IntegrableOn Jw (ball 0 (2 * R) ×ˢ Ioc s t) := by
    refine (IntegrableOn.mono_set ((I1.add I2).add I3) hsub).congr_fun (fun z hz => ?_) hS
    have hτ0 : 0 < z.2 := by linarith [hz.2.1]
    simp only [hJw, hc1, hc2, hc3, weightedCutoffRate, energyRate, greenSourceEnergy,
      energyBracket_remainderWeight Λ ε β y hτ0, euclideanSq_gradient_remainderWeight, Pi.add_apply,
      hF, hf]
    simp only [euclideanSq, dot, Pi.mul_apply]
    field_simp
    ring
  have hmono : ∫ z in ball 0 (2 * R) ×ˢ Ioc s t, cutoffEnergyRate Λ ε w.toFun F f Φ.toFun z ≤
      ∫ z in ball 0 (2 * R) ×ˢ Ioc s t, Jw z := setIntegral_mono_on hint hJint hS hpt
  -- Fubini
  have hJprod : Integrable Jw
      ((volume.restrict (ball (0 : Vec d) (2 * R))).prod (volume.restrict (Ioc s t))) := by
    rw [← PDE.Parabolic.Energy.volume_restrict_prod]
    exact hJint
  have hfub : ∫ z in ball 0 (2 * R) ×ˢ Ioc s t, Jw z =
      ∫ τ in Ioc s t, ∫ x in ball 0 (2 * R), Jw (x, τ) := by
    rw [PDE.Parabolic.Energy.volume_restrict_prod]
    exact integral_prod_symm Jw hJprod
  -- `w` is `W` on the slices
  have hrepl : ∀ τ ∈ Ioc s t, ∫ x in ball 0 (2 * R), Jw (x, τ) =
      ∫ x in ball 0 (2 * R), weightedCutoffRate Λ ε δ β y η
      (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
      (greenSourceEnergy a aBar cd.φ cd.S y) τ x := by
    intro τ hτ
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsl τ hτ.1 hτ.2] with x hx
    simp only [hJw, weightedCutoffRate, energyRate]
    rw [show w.toFun (x, τ) = greenExpansionRemainder aBar cd.φ P τ x s y from hx]
  have hJW : IntegrableOn (fun τ => ∫ x in ball 0 (2 * R), weightedCutoffRate Λ ε δ β y η
      (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
      (greenSourceEnergy a aBar cd.φ cd.S y) τ x) (Ioc s t) :=
    IntegrableOn.congr_fun (f := fun τ => ∫ x in ball 0 (2 * R), Jw (x, τ))
      hJprod.integral_prod_right (fun τ hτ => hrepl τ hτ) measurableSet_Ioc
  have hL : ∫ x in ball 0 (2 * R), (w.toFun (x, t) * Φ.toFun (x, t)) ^ 2 =
      ∫ x in ball 0 (2 * R), (greenExpansionRemainder aBar cd.φ P t x s y * η x *
        remainderWeight β y t x) ^ 2 := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsl t hst le_rfl] with x hx
    rw [show w.toFun (x, t) = greenExpansionRemainder aBar cd.φ P t x s y from hx,
      remainderCutoff_apply β y hs t R hR (by linarith) x]
    ring
  -- the left side is integrable: `w(t)` is in `L²` of the support of `η`
  have hLint : IntegrableOn (fun x => (greenExpansionRemainder aBar cd.φ P t x s y * η x *
      remainderWeight β y t x) ^ 2) (ball 0 (2 * R)) := by
    have hK : IsCompact (tsupport η) :=
      (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR).hasCompactSupport.isCompact
    have hKU : tsupport η ⊆ ball 0 (2 * R) := tsupport_remainderSpaceCutoff_subset R hR
    have hw2 : MemLp (PDE.parSlice w.toFun t) 2 (volume.restrict (tsupport η)) :=
      w.sliceL2loc t ⟨hst.le, le_rfl⟩ _ hK hKU
    have hc : Continuous fun x => (η x * remainderWeight β y t x) ^ 2 := by
      refine ((contDiff_remainderSpaceCutoff (d := d) R hR).continuous.mul ?_).pow 2
      have := (continuousOn_remainderWeight_joint β y (d := d)).comp_continuous
        (continuous_id.prodMk continuous_const) (fun x => (show (0 : ℝ) < t by linarith : _))
      exact this
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    have h1 : IntegrableOn (fun x => (η x * remainderWeight β y t x) ^ 2 *
        PDE.parSlice w.toFun t x ^ 2) (tsupport η) :=
      hw2.integrable_sq.bdd_mul hc.aestronglyMeasurable (c := M)
        (ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet hM)
    have h2 : IntegrableOn (fun x => (η x * remainderWeight β y t x) ^ 2 *
        PDE.parSlice w.toFun t x ^ 2) (ball 0 (2 * R)) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_ball_zero_l825h _) fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport hx.2]
      ring
    refine h2.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae (hsl t hst le_rfl)] with x hx
    simp only [PDE.parSlice]
    rw [show w.toFun (x, t) = greenExpansionRemainder aBar cd.φ P t x s y from hx]
    ring
  refine ⟨hLint, hJW, ?_⟩
  rw [← hL, intervalIntegral.integral_of_le hst.le, ← setIntegral_congr_fun measurableSet_Ioc
    hrepl, ← hfub]
  exact hle.trans hmono

end Green

end QSH
