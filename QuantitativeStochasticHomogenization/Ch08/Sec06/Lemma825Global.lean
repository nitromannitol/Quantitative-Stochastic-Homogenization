import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Weighted

/-!
# Lemma 8.25, Steps 2–3: (8.88) on `ℝ^d`

Armstrong–Kuusi–Mourrat, Section 8.6, the proof of Lemma 8.25 (AKM.txt 20983–21080). The print
integrates (8.88) over `ℝ^d` without comment. Filled gap: `w = H - Q - v` of (8.85) is bounded by a
Gaussian (`exists_ae_abs_greenExpansionRemainder_le`: `P̄` and (8.82) for `H`, (8.47) and the
Gaussian semigroup for `Q` as in (8.78), Lemma 8.23 for `v`), so every term of (8.88) with the
weights `ψ = 1` and `ψ = exp(α|x - y|²/(4t))` is integrable on `ℝ^d`, and the inequality of
`greenRemainder_weighted_cutoff_energy_le` on `B_{2R}` passes to the limit `R → ∞`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_unitVector_l825i (k : Fin d) :
    euclideanNorm (unitVector k : Vec d) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-- A function continuous on `{t > 0}` has continuous slices at `t > 0`. -/
theorem continuous_slice_of_continuousOn {c : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d))
    {τ : ℝ} (hτ : 0 < τ) : Continuous fun x => c (x, τ) :=
  hc.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hτ

section Bounds

variable {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d} {P : ℝ → Vec d → Vec d → ℝ}
  {DP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **`|Q| ≤ C gaussianDecay`** ((8.78) as used here): `P̄(s, · - y) ≤ C₀ gaussianDecay α s`,
(8.47) for `P(t - s)` and the Gaussian semigroup (`integral_gaussianDecay_mul`). -/
theorem abs_greenInitialValueApprox_le {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) {α C₀ : ℝ}
    (hα0 : 0 < α) (hαΛ : α < Λ⁻¹)
    (h₀ : ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      0 ≤ homogenizedHeatKernel aBar t x ∧
        homogenizedHeatKernel aBar t x ≤ C₀ * gaussianDecay α t x)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : Vec d) :
    |greenInitialValueApprox aBar P t x s y| ≤
      C₀ * max (CA α) 0 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * gaussianDecay α t (x - y) := by
  have hts : 0 < t - s := sub_pos.2 hst
  set g : Vec d → ℝ := fun z => C₀ * max (CA α) 0 *
    (gaussianDecay α (t - s) (x - z) * gaussianDecay α s (z - y)) with hg
  have hgi : Integrable g := by
    refine Integrable.const_mul ?_ _
    refine ((integrable_gaussianDecay (d := d) hα0 hs).comp_sub_right y).bdd_mul
      (c := (t - s) ^ (-(d : ℝ) / 2)) ?_ (Eventually.of_forall fun z => ?_)
    · exact (Continuous.aestronglyMeasurable (by unfold gaussianDecay euclideanSq dot; fun_prop))
    · rw [Real.norm_of_nonneg (gaussianDecay_nonneg hts _)]
      exact gaussianDecay_le_rpow hα0.le hts _
  have hint : ∫ z, g z = C₀ * max (CA α) 0 * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
      gaussianDecay α t (x - y) := by
    simp only [hg]
    rw [integral_const_mul, integral_gaussianDecay_mul hα0 hts hs x y, sub_add_cancel]
    ring
  rw [← hint, greenInitialValueApprox, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hgi (Eventually.of_forall fun z => ?_)
  obtain ⟨h0, h1⟩ := h₀ s hs (z - y)
  have hP := (hNA α hα0 hαΛ (t - s) hts x z).trans
    (mul_le_mul_of_nonneg_right (le_max_left (CA α) 0) (gaussianDecay_nonneg hts _))
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  calc homogenizedHeatKernel aBar s (z - y) * |P (t - s) x z|
      ≤ (C₀ * gaussianDecay α s (z - y)) * (max (CA α) 0 * gaussianDecay α (t - s) (x - z)) :=
        mul_le_mul h1 hP (abs_nonneg _) (h0.trans h1)
    _ = g z := by simp only [hg]; ring

/-- **The Gaussian bound of `w = H - Q - v`** (filled gap: the print uses that `w(t, ·)` and the
terms of (8.88) are integrable over `ℝ^d`): for `d ≥ 2`, `θ ∈ (0, 1]`, `α ∈ (0, Λ⁻¹)`, under (3.94)
at `y` above `X ≥ 1` and for `s ≥ X²`, there is `M` with
`|w(t, x, s, y)| ≤ M gaussianDecay α t (x - y)` for every `t > s` and almost every `x`.
`H`: the bounds of `P̄`, `∇P̄` and (8.82); `Q`: `abs_greenInitialValueApprox_le`; `v`: Lemma 8.23,
all with the exponent `α₂ = (α + Λ⁻¹)/2`, the factor `1 + |x - y|/√t` of (8.82) absorbed by
`one_add_mul_gaussianDecay_le`. -/
theorem exists_ae_abs_greenExpansionRemainder_le (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) {α : ℝ} (hα0 : 0 < α) (hαΛ : α < Λ⁻¹) (hsymm : aBar.transpose = aBar)
    (haBar : HomogenizedMatrixBounds aBar Λ) (cd : CorrectorData a aBar)
    (hP : IsParabolicGreenFunction a P DP DyP) (hsg : HasGreenSemigroupProperty P)
    {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) (y : Vec d) {X K : ℝ} (hX : 1 ≤ X)
    (hosc : CorrectorOscillationAbove cd.φ y X θ K) {s : ℝ} (hXs : X ^ 2 ≤ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, s < t → ∀ᵐ x, |greenExpansionRemainder aBar cd.φ P t x s y| ≤
      M * gaussianDecay α t (x - y) := by
  set α₂ := (α + Λ⁻¹) / 2 with hα₂
  have hα₂0 : 0 < α₂ := by rw [hα₂]; linarith
  have hα₂Λ : α₂ < Λ⁻¹ := by rw [hα₂]; linarith
  have hαα₂ : α < α₂ := by rw [hα₂]; linarith
  set ε₀ := (α₂ - α) / 4 with hε₀
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; linarith
  have hε₀' : α₂ - 4 * ε₀ = α := by rw [hε₀]; ring
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ) ⟨hα₂0, hα₂Λ⟩
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) (Λ := Λ)
      ⟨hα₂0, hα₂Λ⟩
  obtain ⟨C₂, hC₂, h823⟩ := lemma_8_23 d Λ hd θ hθ0 hθ1 α₂ hα₂0.le hα₂Λ CA K
  have hfam : IsCoordinateCorrectorFamily a cd.φ cd.Dφ := fun k =>
    ⟨cd.corrector_h1 _ (euclideanNorm_unitVector_l825i k),
      cd.corrector_divergence _ (euclideanNorm_unitVector_l825i k)⟩
  set A := 2 * |K| * (1 + correctorHeatAverageConst d) with hA
  have hA0 : 0 ≤ A := by
    have := correctorHeatAverageConst_nonneg (d := d)
    positivity
  set CQ := C₀ * max (CA α₂) 0 * (4 * Real.pi / α₂) ^ ((d : ℝ) / 2) with hCQ
  have hCQ0 : 0 ≤ CQ := by
    have := le_max_right (CA α₂) 0
    positivity
  set CH := A * C₁ * (1 + 1 / (4 * ε₀)) with hCH
  have hCH0 : 0 ≤ CH := by positivity
  refine ⟨C₀ + d * CH + CQ + C₂, by positivity, fun t hst => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hs1 : 1 ≤ s := le_trans (by nlinarith) hXs
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hXt : X ≤ Real.sqrt t :=
    (le_abs_self _).trans (Real.abs_le_sqrt (hXs.trans hst.le))
  have hst1 : 1 ≤ Real.sqrt t := by rw [Real.one_le_sqrt]; exact ht1
  have hgr : ∀ᵐ z, ∀ k : Fin d, |cd.φ (unitVector k) z -
      heatKernelConvolution t (cd.φ (unitVector k)) y| ≤
        A * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (z - y) / Real.sqrt t) :=
    ae_all_iff.2 fun k => (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0.le hosc ht
      hXt k).2
  filter_upwards [hgr] with x hx
  have hg0 : 0 ≤ gaussianDecay α t (x - y) := gaussianDecay_nonneg ht _
  have hanti : gaussianDecay α₂ t (x - y) ≤ gaussianDecay α t (x - y) :=
    gaussianDecay_anti_exponent hαα₂.le ht _
  -- `P̄`
  have hH0 : |homogenizedHeatKernel aBar t (x - y)| ≤ C₀ * gaussianDecay α t (x - y) := by
    obtain ⟨h0, h1⟩ := h₀ aBar hsymm haBar t ht (x - y)
    rw [abs_of_nonneg h0]
    exact h1.trans (mul_le_mul_of_nonneg_left hanti hC₀)
  -- the corrector terms of `H`
  have hHk : ∀ k : Fin d, |(cd.φ (unitVector k) x -
      heatKernelConvolution t (cd.φ (unitVector k)) y) *
        coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)| ≤
      CH * gaussianDecay α t (x - y) := by
    intro k
    have hr : Real.sqrt t ^ (1 - θ) ≤ Real.sqrt t := by
      calc Real.sqrt t ^ (1 - θ) ≤ Real.sqrt t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hst1 (by linarith)
        _ = Real.sqrt t := Real.rpow_one _
    have hφk : |cd.φ (unitVector k) x - heatKernelConvolution t (cd.φ (unitVector k)) y| ≤
        A * (1 + euclideanNorm (x - y) / Real.sqrt t) * Real.sqrt t := by
      have h1 : 0 ≤ 1 + euclideanNorm (x - y) / Real.sqrt t := by
        have : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
        positivity
      calc _ ≤ A * Real.sqrt t ^ (1 - θ) * (1 + euclideanNorm (x - y) / Real.sqrt t) := hx k
        _ ≤ A * Real.sqrt t * (1 + euclideanNorm (x - y) / Real.sqrt t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hA0) h1
        _ = _ := by ring
    have hdk := h₁ aBar hsymm haBar t ht (x - y) k
    have hone := one_add_mul_gaussianDecay_le (β := α₂) hε₀0 ht (x - y)
    rw [hε₀'] at hone
    have h1 : 0 ≤ 1 + euclideanNorm (x - y) / Real.sqrt t := by
      have : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
      positivity
    rw [abs_mul]
    calc |cd.φ (unitVector k) x - heatKernelConvolution t (cd.φ (unitVector k)) y| *
          |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)|
        ≤ A * (1 + euclideanNorm (x - y) / Real.sqrt t) * Real.sqrt t *
          |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)| :=
          mul_le_mul_of_nonneg_right hφk (abs_nonneg _)
      _ = A * (1 + euclideanNorm (x - y) / Real.sqrt t) *
          (Real.sqrt t * |coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)|) := by
          ring
      _ ≤ A * (1 + euclideanNorm (x - y) / Real.sqrt t) * (C₁ * gaussianDecay α₂ t (x - y)) :=
          mul_le_mul_of_nonneg_left hdk (mul_nonneg hA0 h1)
      _ = A * C₁ * ((1 + euclideanNorm (x - y) / Real.sqrt t) * gaussianDecay α₂ t (x - y)) := by
          ring
      _ ≤ A * C₁ * ((1 + 1 / (4 * ε₀)) * gaussianDecay α t (x - y)) :=
          mul_le_mul_of_nonneg_left hone (mul_nonneg hA0 hC₁)
      _ = CH * gaussianDecay α t (x - y) := by rw [hCH]; ring
  have hH : |greenTwoScaleExpansion aBar cd.φ t x y| ≤
      (C₀ + d * CH) * gaussianDecay α t (x - y) := by
    unfold greenTwoScaleExpansion
    refine (abs_add_le _ _).trans ?_
    have hs := (Finset.abs_sum_le_sum_abs (fun k : Fin d => (cd.φ (unitVector k) x -
      heatKernelConvolution t (cd.φ (unitVector k)) y) *
        coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)) Finset.univ).trans
      (Finset.sum_le_sum fun k _ => hHk k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    nlinarith
  -- `Q`
  have hQ := abs_greenInitialValueApprox_le hNA hα₂0 hα₂Λ (h₀ aBar hsymm haBar) hs hst x y
  have hQ' : |greenInitialValueApprox aBar P t x s y| ≤ CQ * gaussianDecay α t (x - y) :=
    hQ.trans (mul_le_mul_of_nonneg_left hanti hCQ0)
  -- `v`
  have hv := (h823 a aBar hsymm haBar P DP DyP hP hsg hNA cd.φ cd.Dφ hfam y X hX hosc x s t hXs
    hst).2
  have hsθ : s ^ (-θ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hv' : |greenCorrectorInitialError aBar cd.φ P t x s y| ≤ C₂ * gaussianDecay α t (x - y) := by
    refine hv.trans ?_
    calc C₂ * s ^ (-θ / 2) * gaussianDecay α₂ t (x - y)
        ≤ C₂ * 1 * gaussianDecay α t (x - y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsθ hC₂.le) hanti (gaussianDecay_nonneg ht _)
            (by positivity)
      _ = C₂ * gaussianDecay α t (x - y) := by ring
  unfold greenExpansionRemainder
  calc |greenTwoScaleExpansion aBar cd.φ t x y - greenInitialValueApprox aBar P t x s y -
        greenCorrectorInitialError aBar cd.φ P t x s y|
      ≤ |greenTwoScaleExpansion aBar cd.φ t x y| + |greenInitialValueApprox aBar P t x s y| +
        |greenCorrectorInitialError aBar cd.φ P t x s y| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ (C₀ + d * CH) * gaussianDecay α t (x - y) + CQ * gaussianDecay α t (x - y) +
        C₂ * gaussianDecay α t (x - y) := by gcongr
    _ = (C₀ + d * CH + CQ + C₂) * gaussianDecay α t (x - y) := by ring

/-! ## Measurability of the slices -/

/-- **`w(t, ·, s, y)` is a.e. strongly measurable**: `H(t, ·)` is a continuous function plus
correctors times continuous functions, and `Q(t, ·)`, `v(t, ·)` are integrals of jointly
a.e. strongly measurable functions. -/
theorem aestronglyMeasurable_greenExpansionRemainder (hP : IsParabolicGreenFunction a P DP DyP)
    (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar) (y : Vec d)
    (hφm : ∀ k : Fin d, AEStronglyMeasurable (cd.φ (unitVector k)) volume)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    AEStronglyMeasurable (fun x => greenExpansionRemainder aBar cd.φ P t x s y) volume := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.2 hst
  have hK : ∀ r : ℝ, 0 < r → Continuous fun x => homogenizedHeatKernel aBar r (x - y) :=
    fun r hr =>
      continuous_slice_of_continuousOn (continuousOn_homogenizedHeatKernel_joint aBar y) hr
  have hD : ∀ r : ℝ, 0 < r → ∀ k : Fin d,
      Continuous fun x => coordinateDerivative k (homogenizedHeatKernel aBar r) (x - y) :=
    fun r hr k => continuous_slice_of_continuousOn (continuousOn_greenSlope_joint hsymm y k) hr
  have hPc := continuous_green_joint hP hts
  have hH : AEStronglyMeasurable (fun x => greenTwoScaleExpansion aBar cd.φ t x y) volume := by
    unfold greenTwoScaleExpansion
    refine (hK t ht).aestronglyMeasurable.add ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact ((hφm k).sub aestronglyMeasurable_const).mul (hD t ht k).aestronglyMeasurable
  have hQ : AEStronglyMeasurable (fun x => greenInitialValueApprox aBar P t x s y) volume := by
    unfold greenInitialValueApprox
    have hc : Continuous fun p : Vec d × Vec d =>
        homogenizedHeatKernel aBar s (p.2 - y) * P (t - s) p.1 p.2 :=
      ((hK s hs).comp continuous_snd).mul hPc
    have h := (hc.aestronglyMeasurable (μ := (volume : Measure (Vec d)).prod volume))
    exact h.integral_prod_right'
  have hv : AEStronglyMeasurable (fun x => greenCorrectorInitialError aBar cd.φ P t x s y)
      volume := by
    unfold greenCorrectorInitialError
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    have hc : Continuous fun p : Vec d × Vec d =>
        coordinateDerivative k (homogenizedHeatKernel aBar s) (p.2 - y) * P (t - s) p.1 p.2 :=
      ((hD s hs k).comp continuous_snd).mul hPc
    have h1 : AEStronglyMeasurable (fun p : Vec d × Vec d =>
        cd.φ (unitVector k) p.2 - heatKernelConvolution s (cd.φ (unitVector k)) y)
        ((volume : Measure (Vec d)).prod volume) :=
      ((hφm k).sub aestronglyMeasurable_const).comp_snd
    have h := h1.mul hc.aestronglyMeasurable
    refine h.integral_prod_right'.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, mul_assoc]
  unfold greenExpansionRemainder
  exact (hH.sub hQ).sub hv

end Bounds

/-! ## The weights of (8.88) against the Gaussian bound -/

/-- The weights of (8.88) for `ψ = remainderWeight β y`: `ψ² + |[ψ]| + |∇ψ|²`. -/
def weightEnvelope (Λ ε β : ℝ) (y : Vec d) (τ : ℝ) (x : Vec d) : ℝ :=
  remainderWeight β y τ x ^ 2 + |energyBracket Λ ε (remainderWeight β y) τ x| +
    euclideanSq (gradient (remainderWeight β y τ) x)

theorem weightEnvelope_nonneg (Λ ε β : ℝ) (y : Vec d) (τ : ℝ) (x : Vec d) :
    0 ≤ weightEnvelope Λ ε β y τ x :=
  add_nonneg (add_nonneg (sq_nonneg _) (abs_nonneg _)) (EnergyE4.euclideanSq_nonneg' _)

theorem continuous_remainderWeight (β : ℝ) (y : Vec d) (τ : ℝ) :
    Continuous (remainderWeight β y τ) := by
  have hq : Continuous fun x : Vec d => euclideanSq (x - y) :=
    EnergyE4.continuous_euclideanSq'.comp (continuous_id.sub continuous_const)
  unfold remainderWeight
  exact ((continuous_const.mul hq).div_const _).rexp

theorem continuous_energyBracket_remainderWeight (Λ ε β : ℝ) (y : Vec d) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (energyBracket Λ ε (remainderWeight β y) τ) := by
  have hq : Continuous fun x : Vec d => euclideanSq (x - y) :=
    EnergyE4.continuous_euclideanSq'.comp (continuous_id.sub continuous_const)
  have e : energyBracket Λ ε (remainderWeight β y) τ = fun x =>
      remainderWeight β y τ x ^ 2 / τ *
        ((Λ * β ^ 2 / (1 - 2 * ε) - β) * (euclideanSq (x - y) / (4 * τ)) + ε) :=
    funext fun x => energyBracket_remainderWeight Λ ε β y hτ x
  rw [e]
  exact (((continuous_remainderWeight β y τ).pow 2).div_const τ).mul
    ((continuous_const.mul (hq.div_const _)).add continuous_const)

theorem continuous_euclideanSq_gradient_remainderWeight (β : ℝ) (y : Vec d) (τ : ℝ) :
    Continuous fun x => euclideanSq (gradient (remainderWeight β y τ) x) := by
  have hq : Continuous fun x : Vec d => euclideanSq (x - y) :=
    EnergyE4.continuous_euclideanSq'.comp (continuous_id.sub continuous_const)
  have e : (fun x => euclideanSq (gradient (remainderWeight β y τ) x)) = fun x =>
      remainderWeight β y τ x ^ 2 * β ^ 2 / (4 * τ ^ 2) * euclideanSq (x - y) :=
    funext fun x => euclideanSq_gradient_remainderWeight β y τ x
  rw [e]
  exact ((((continuous_remainderWeight β y τ).pow 2).mul continuous_const).div_const _).mul hq

theorem continuous_weightEnvelope (Λ ε β : ℝ) (y : Vec d) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (weightEnvelope Λ ε β y τ) :=
  (((continuous_remainderWeight β y τ).pow 2).add
    (continuous_energyBracket_remainderWeight Λ ε β y hτ).abs).add
    (continuous_euclideanSq_gradient_remainderWeight β y τ)

/-- **The weights against the Gaussian bound**: if `|w| ≤ M gaussianDecay α₁ τ (x - y)` with
`0 ≤ β ≤ α < α₁`, `τ ≥ 1` and `ε ≥ 0`, then
`w² (ψ² + |[ψ]| + |∇ψ|²) ≤ M² (1 + ε + c/(α₁ - α)) gaussianDecay (α₁ - α) τ (x - y)` with
`c = |Λβ²/(1 - 2ε) - β| + β²`, by `u e^{-γu} ≤ 1/γ` for `u = |x - y|²/(4τ)`. -/
theorem sq_mul_weightEnvelope_le {Λ ε β α α₁ M τ w : ℝ} (hε : 0 ≤ ε) (hβα : β ≤ α)
    (hαα₁ : α < α₁) (hτ : 1 ≤ τ) (y x : Vec d) (hw : |w| ≤ M * gaussianDecay α₁ τ (x - y)) :
    w ^ 2 * weightEnvelope Λ ε β y τ x ≤
      M ^ 2 * (1 + ε + (|Λ * β ^ 2 / (1 - 2 * ε) - β| + β ^ 2) / (α₁ - α)) *
        gaussianDecay (α₁ - α) τ (x - y) := by
  have hτ0 : 0 < τ := by linarith
  have hγ0 : 0 < α₁ - α := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = |Λ * β ^ 2 / (1 - 2 * ε) - β| + β ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  rw [← hc]
  obtain ⟨q, hq⟩ : ∃ q, q = euclideanSq (x - y) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ EnergyE4.euclideanSq_nonneg' _
  obtain ⟨u, hu⟩ : ∃ u, u = q / (4 * τ) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = τ ^ (-(d : ℝ) / 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.rpow_nonneg hτ0.le _
  have ha1 : a ≤ 1 := ha ▸ Real.rpow_le_one_of_one_le_of_nonpos hτ
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hψ : remainderWeight β y τ x = Real.exp (β * u) := by
    unfold remainderWeight
    rw [hu, ← hq]
    congr 1
    ring
  have hg1 : gaussianDecay α₁ τ (x - y) = a * Real.exp (-α₁ * u) := by
    unfold gaussianDecay
    rw [← ha, hu, ← hq]
    congr 2
    ring
  have hgγ : gaussianDecay (α₁ - α) τ (x - y) = a * Real.exp (-(α₁ - α) * u) := by
    unfold gaussianDecay
    rw [← ha, hu, ← hq]
    congr 2
    ring
  -- the envelope
  set eb := Real.exp (β * u) with heb
  have heb0 : 0 ≤ eb := (Real.exp_pos _).le
  have hE : weightEnvelope Λ ε β y τ x ≤ eb ^ 2 * (1 + ε + c * u) := by
    unfold weightEnvelope
    rw [energyBracket_remainderWeight Λ ε β y hτ0, euclideanSq_gradient_remainderWeight, hψ,
      ← hq]
    have hgr : eb ^ 2 * β ^ 2 / (4 * τ ^ 2) * q = eb ^ 2 * β ^ 2 * u / τ := by
      rw [hu]
      field_simp
    rw [hgr, ← hu]
    have hb : |(Λ * β ^ 2 / (1 - 2 * ε) - β) * u + ε| ≤
        |Λ * β ^ 2 / (1 - 2 * ε) - β| * u + ε := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hu0, abs_of_nonneg hε]
    have h1 : |eb ^ 2 / τ * ((Λ * β ^ 2 / (1 - 2 * ε) - β) * u + ε)| ≤
        eb ^ 2 * (|Λ * β ^ 2 / (1 - 2 * ε) - β| * u + ε) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ eb ^ 2 / τ)]
      calc eb ^ 2 / τ * |(Λ * β ^ 2 / (1 - 2 * ε) - β) * u + ε|
          ≤ eb ^ 2 / τ * (|Λ * β ^ 2 / (1 - 2 * ε) - β| * u + ε) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ eb ^ 2 * (|Λ * β ^ 2 / (1 - 2 * ε) - β| * u + ε) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) hτ) (by positivity)
    have h2 : eb ^ 2 * β ^ 2 * u / τ ≤ eb ^ 2 * β ^ 2 * u := div_le_self (by positivity) hτ
    rw [hc]
    linarith
  -- the exponentials
  set e1 := Real.exp (-α₁ * u) with he1
  set eg := Real.exp (-(α₁ - α) * u) with heg
  have he10 : 0 ≤ e1 := (Real.exp_pos _).le
  have heg0 : 0 ≤ eg := (Real.exp_pos _).le
  have hexp : e1 * eb ≤ eg := by
    rw [he1, heb, heg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hueg : u * eg ≤ 1 / (α₁ - α) := by
    have h := Real.add_one_le_exp ((α₁ - α) * u)
    have hpos := Real.exp_pos ((α₁ - α) * u)
    have e : eg = (Real.exp ((α₁ - α) * u))⁻¹ := by
      rw [heg, ← Real.exp_neg]
      ring_nf
    rw [e, le_div_iff₀ hγ0]
    calc u * (Real.exp ((α₁ - α) * u))⁻¹ * (α₁ - α) =
          ((α₁ - α) * u) / Real.exp ((α₁ - α) * u) := by ring
      _ ≤ 1 := (div_le_one hpos).2 (by linarith)
  have heg1 : eg ≤ 1 := by
    rw [heg]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hw2 : w ^ 2 ≤ M ^ 2 * a ^ 2 * e1 ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rw [sq_abs, hg1] at h
    calc w ^ 2 ≤ (M * (a * e1)) ^ 2 := h
      _ = M ^ 2 * a ^ 2 * e1 ^ 2 := by ring
  have hprod : e1 ^ 2 * eb ^ 2 ≤ eg ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg he10 heb0) hexp 2
  have hK0 : 0 ≤ 1 + ε + c * u := by positivity
  have ha2 : a ^ 2 ≤ a := by nlinarith
  rw [hgγ]
  calc w ^ 2 * weightEnvelope Λ ε β y τ x
      ≤ (M ^ 2 * a ^ 2 * e1 ^ 2) * (eb ^ 2 * (1 + ε + c * u)) :=
        mul_le_mul hw2 hE (weightEnvelope_nonneg _ _ _ _ _ _) (by positivity)
    _ = M ^ 2 * a ^ 2 * (1 + ε + c * u) * (e1 ^ 2 * eb ^ 2) := by ring
    _ ≤ M ^ 2 * a ^ 2 * (1 + ε + c * u) * eg ^ 2 :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = M ^ 2 * a ^ 2 * eg * ((1 + ε) * eg + c * (u * eg)) := by ring
    _ ≤ M ^ 2 * a ^ 2 * eg * ((1 + ε) * 1 + c * (1 / (α₁ - α))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hueg hc0
        nlinarith
    _ = (M ^ 2 * eg * (1 + ε + c / (α₁ - α))) * a ^ 2 := by ring
    _ ≤ (M ^ 2 * eg * (1 + ε + c / (α₁ - α))) * a :=
        mul_le_mul_of_nonneg_left ha2 (by positivity)
    _ = M ^ 2 * (1 + ε + c / (α₁ - α)) * (a * eg) := by ring

/-! ## The source term `G = |F|² + t|f|²` -/

section Source

variable {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}

/-- **`G(t, ·)` is a.e. strongly measurable** for `t > 0`. -/
theorem aestronglyMeasurable_greenSourceEnergy (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {τ : ℝ} (hτ : 0 < τ) :
    AEStronglyMeasurable (fun x => greenSourceEnergy a aBar cd.φ cd.S y τ x) volume := by
  have hφm : ∀ k : Fin d, AEStronglyMeasurable (cd.φ (unitVector k)) volume := fun k =>
    aestronglyMeasurable_of_hasHeatAverage hτ (hφ τ hτ k)
  have hF : ∀ i : Fin d,
      AEStronglyMeasurable (fun x => greenExpansionFlux a aBar cd.φ cd.S τ x y i) volume := by
    intro i
    unfold greenExpansionFlux
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    have hD := (continuous_slice_of_continuousOn
      (continuousOn_greenSlope_deriv_joint hsymm y j k) hτ).aestronglyMeasurable (μ := volume)
    have hS : AEStronglyMeasurable (fun x => cd.S (unitVector k) x i j) volume := by
      have h :=
        ((cd.flux_divergence _ (euclideanNorm_unitVector_l825i k) i).1 j).aestronglyMeasurable
      rwa [Measure.restrict_univ] at h
    have ha : AEStronglyMeasurable (fun x => a x i j) volume :=
      (a.locally_integrable i j).aestronglyMeasurable
    exact hD.mul ((hS.sub aestronglyMeasurable_const).sub
      (ha.mul ((hφm k).sub aestronglyMeasurable_const)))
  have hf : AEStronglyMeasurable (fun x => greenExpansionSource aBar cd.φ τ x y) volume := by
    have e : (fun x => greenExpansionSource aBar cd.φ τ x y) =
        fun x => greenSourceExplicit aBar cd.φ τ x y :=
      funext fun x => greenExpansionSource_eq hsymm (fun k t ht => hφ t ht k) hτ x
    rw [e]
    unfold greenSourceExplicit
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    have h1 := (continuous_slice_of_continuousOn (continuousOn_greenSlope_joint hsymm y k)
      hτ).aestronglyMeasurable (μ := volume)
    have h2 := (continuous_slice_of_continuousOn
      (continuousOn_homogenizedSlopeTimeDeriv_joint aBar y k) hτ).aestronglyMeasurable
        (μ := volume)
    exact (aestronglyMeasurable_const.mul h1).add
      (((hφm k).sub aestronglyMeasurable_const).mul h2)
  unfold greenSourceEnergy euclideanSq dot
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF i).mul (hF i)).add
    (aestronglyMeasurable_const.mul (hf.pow 2))

private theorem sq_mul_add_le_l825i {w S t f : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) :
    w ^ 2 * (S + t * f ^ 2) ≤ ((Real.sqrt S + Real.sqrt t * |f|) * w) ^ 2 := by
  have h2 : t * f ^ 2 = (Real.sqrt t * |f|) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht, sq_abs]
  have h3 : 0 ≤ Real.sqrt S * (Real.sqrt t * |f|) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  have h4 : Real.sqrt S ^ 2 * w ^ 2 = S * w ^ 2 := by rw [Real.sq_sqrt hS]
  rw [h2]
  nlinarith [mul_nonneg h3 (sq_nonneg w)]

/-- **`ψ² G` is integrable** for `ψ = remainderWeight β y`, `0 ≤ β ≤ α`, at a time where (8.84)
gives `(|F| + t^{1/2}|f|) exp(α|· - y|²/(4t)) ∈ L²`, with `∫ ψ²G ≤ ‖·‖²`. -/
theorem integrable_remainderWeight_sq_mul_greenSourceEnergy (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {α β t c : ℝ} (hβα : β ≤ α) (ht : 0 < t) (hc : 0 ≤ c)
    (hm : MemLp (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
        Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume)
    (hb : eLpNorm (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
        Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ^ 2 ≤ ENNReal.ofReal c) :
    Integrable (fun x => remainderWeight β y t x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y t x) ∧
      ∫ x, remainderWeight β y t x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y t x ≤ c := by
  have hle : ∀ x, remainderWeight β y t x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y t x ≤
      remainderWeight α y t x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y t x := by
    intro x
    refine mul_le_mul_of_nonneg_right ?_ (greenSourceEnergy_nonneg a aBar cd.φ cd.S y ht.le x)
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
    unfold remainderWeight
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right hβα (EnergyE4.euclideanSq_nonneg' _)
  have hm2 := hm.integrable_sq
  have hαint : Integrable (fun x => remainderWeight α y t x ^ 2 *
      greenSourceEnergy a aBar cd.φ cd.S y t x) := by
    refine hm2.mono' (((continuous_remainderWeight α y t).pow 2).aestronglyMeasurable.mul
      (aestronglyMeasurable_greenSourceEnergy hsymm cd hφ ht)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (greenSourceEnergy_nonneg a aBar cd.φ cd.S y ht.le x))]
    simp only [remainderWeight, greenSourceEnergy]
    exact sq_mul_add_le_l825i (EnergyE4.euclideanSq_nonneg' _) ht.le
  have hβint : Integrable (fun x => remainderWeight β y t x ^ 2 *
      greenSourceEnergy a aBar cd.φ cd.S y t x) := by
    refine hαint.mono' (((continuous_remainderWeight β y t).pow 2).aestronglyMeasurable.mul
      (aestronglyMeasurable_greenSourceEnergy hsymm cd hφ ht)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (greenSourceEnergy_nonneg a aBar cd.φ cd.S y ht.le x))]
    exact hle x
  refine ⟨hβint, (integral_mono hβint hαint hle).trans ?_⟩
  exact integral_weight_sq_mul_greenSourceEnergy_le ht hc hαint hm hb

end Source

/-! ## The spatial cutoff for large `R` -/

theorem isOpen_ball_zero_l825i (R : ℝ) : IsOpen (ball (0 : Vec d) R) := by
  unfold ball
  exact isOpen_lt ((Real.continuous_sqrt.comp EnergyE4.continuous_euclideanSq').comp
    (continuous_id.sub continuous_const)) continuous_const

theorem remainderSpaceCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Vec d} (hx : x ∈ ball (0 : Vec d) R) :
    remainderSpaceCutoff R hR x = 1 :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff R hR).eq_one_on_inner x
    (EnergyE4.mem_euclideanBall_zero_iff.2 ((EnergyE4.mem_ball_zero_iff_sq hR).1 hx))

theorem spaceGradC1_remainderSpaceCutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) R) : PDE.spaceGradC1 (remainderSpaceCutoff R hR) x = 0 := by
  have hev : remainderSpaceCutoff R hR =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_ball_zero_l825i R).mem_nhds hx] with z hz
    exact remainderSpaceCutoff_eq_one hR hz
  ext i
  simp only [PDE.spaceGradC1, hev.fderiv_eq, fderiv_const_apply, Pi.zero_apply,
    _root_.zero_apply]

theorem remainderSpaceCutoff_nonneg {R : ℝ} (hR : 0 < R) (x : Vec d) :
    0 ≤ remainderSpaceCutoff R hR x :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff R hR).nonneg x

theorem remainderSpaceCutoff_le_one {R : ℝ} (hR : 0 < R) (x : Vec d) :
    remainderSpaceCutoff R hR x ≤ 1 :=
  (PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff R hR).le_one x

theorem continuous_euclideanSq_spaceGrad_remainderSpaceCutoff {R : ℝ} (hR : 0 < R) :
    Continuous fun x : Vec d => euclideanSq (PDE.spaceGradC1 (remainderSpaceCutoff R hR) x) := by
  have hfd : Continuous (fderiv ℝ (remainderSpaceCutoff (d := d) R hR)) :=
    (contDiff_remainderSpaceCutoff (d := d) R hR).continuous_fderiv one_ne_zero
  simp only [euclideanSq, dot, PDE.spaceGradC1]
  exact continuous_finsetSum _ fun i _ =>
    (hfd.clm_apply continuous_const).mul (hfd.clm_apply continuous_const)

/-- Every point is eventually in `B_{n+1}`. -/
theorem eventually_mem_ball_succ (x : Vec d) :
    ∀ᶠ n : ℕ in atTop, x ∈ ball (0 : Vec d) ((n : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm x)
  filter_upwards [eventually_ge_atTop N] with n hn
  show euclideanNorm (x - 0) < (n : ℝ) + 1
  rw [sub_zero]
  have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  linarith

theorem ball_zero_subset_ball_two_mul_l825i {R : ℝ} (hR : 0 < R) :
    ball (0 : Vec d) R ⊆ ball (0 : Vec d) (2 * R) := fun x hx => by
  show euclideanNorm (x - 0) < 2 * R
  have : euclideanNorm (x - 0) < R := hx
  linarith

/-- **The rate with the cutoff, bounded by the weights**: for `R ≥ 1`, `δ = 1/R` and `τ ≥ 0`,
`|weightedCutoffRate| ≤ (2 + 4098Λ/(1 - 2ε)) W² (ψ² + |[ψ]| + |∇ψ|²) + (4/ε)ψ²G`. -/
theorem abs_weightedCutoffRate_le {Λ ε β : ℝ} (hΛ : 0 ≤ Λ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (y : Vec d) {R : ℝ} (hR : 1 ≤ R) (W G : ℝ → Vec d → ℝ) {τ : ℝ}
    (hG : ∀ x, 0 ≤ G τ x) (x : Vec d) :
    |weightedCutoffRate Λ ε (1 / R) β y (remainderSpaceCutoff R (by linarith)) W G τ x| ≤
      (2 + 4098 * (Λ / (1 - 2 * ε))) * (W τ x ^ 2 * weightEnvelope Λ ε β y τ x) +
        4 / ε * (remainderWeight β y τ x ^ 2 * G τ x) := by
  have hR0 : 0 < R := by linarith
  set η := remainderSpaceCutoff (d := d) R hR0 with hη
  have he0 : 0 ≤ η x ^ 2 := sq_nonneg _
  have he1 : η x ^ 2 ≤ 1 := by
    have h0 := remainderSpaceCutoff_nonneg hR0 x
    have h1 := remainderSpaceCutoff_le_one hR0 x
    nlinarith
  have hgη0 : 0 ≤ euclideanSq (PDE.spaceGradC1 η x) := EnergyE4.euclideanSq_nonneg' _
  have hgη : euclideanSq (PDE.spaceGradC1 η x) ≤ (32 / R) ^ 2 :=
    euclideanSq_spaceGrad_remainderSpaceCutoff_le R hR0 x
  have hL : 0 ≤ Λ / (1 - 2 * ε) := div_nonneg hΛ (by linarith)
  set A := W τ x ^ 2 with hA
  have hA0 : 0 ≤ A := sq_nonneg _
  set p := remainderWeight β y τ x ^ 2 with hp
  have hp0 : 0 ≤ p := sq_nonneg _
  set gψ := euclideanSq (gradient (remainderWeight β y τ) x) with hgψ
  have hgψ0 : 0 ≤ gψ := EnergyE4.euclideanSq_nonneg' _
  set b := energyBracket Λ ε (remainderWeight β y) τ x with hb
  set E := weightEnvelope Λ ε β y τ x with hE
  have hEp : p ≤ E := by
    simp only [hE, weightEnvelope, ← hp, ← hb, ← hgψ]
    linarith [abs_nonneg b]
  have hEb : |b| ≤ E := by
    simp only [hE, weightEnvelope, ← hp, ← hb, ← hgψ]
    linarith
  have hEg : gψ ≤ E := by
    simp only [hE, weightEnvelope, ← hp, ← hb, ← hgψ]
    linarith [abs_nonneg b]
  have hGx := hG x
  -- the cutoff error
  have hR2 : (1 + 1 / (1 / R)) * (32 / R) ^ 2 ≤ 2048 := by
    rw [one_div_one_div, div_pow, show (32 : ℝ) ^ 2 = 1024 by norm_num]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have herr : 1 / R * η x ^ 2 * gψ + (1 + 1 / (1 / R)) * p * euclideanSq (PDE.spaceGradC1 η x) ≤
      2049 * E := by
    have h1 : 1 / R * η x ^ 2 * gψ ≤ E := by
      have hR1 : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
      calc 1 / R * η x ^ 2 * gψ ≤ 1 * 1 * gψ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hR1 he1 he0 zero_le_one) hgψ0
        _ ≤ E := by linarith
    have h2 : (1 + 1 / (1 / R)) * p * euclideanSq (PDE.spaceGradC1 η x) ≤ 2048 * E := by
      have hpos : 0 ≤ 1 + 1 / (1 / R) := by positivity
      calc (1 + 1 / (1 / R)) * p * euclideanSq (PDE.spaceGradC1 η x)
          ≤ (1 + 1 / (1 / R)) * p * (32 / R) ^ 2 :=
            mul_le_mul_of_nonneg_left hgη (mul_nonneg hpos hp0)
        _ = ((1 + 1 / (1 / R)) * (32 / R) ^ 2) * p := by ring
        _ ≤ 2048 * E := mul_le_mul hR2 hEp hp0 (by norm_num)
    linarith
  have hT1 : |η x ^ 2 * (2 * (A * b))| ≤ 2 * (A * E) := by
    rw [abs_mul, abs_of_nonneg he0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_nonneg hA0]
    calc η x ^ 2 * (2 * (A * |b|)) ≤ 1 * (2 * (A * E)) :=
          mul_le_mul he1 (by nlinarith) (by positivity) zero_le_one
      _ = 2 * (A * E) := one_mul _
  have hT2 : 0 ≤ η x ^ 2 * (4 / ε * (p * G τ x)) := by positivity
  have hT2' : η x ^ 2 * (4 / ε * (p * G τ x)) ≤ 4 / ε * (p * G τ x) := by
    have : 0 ≤ 4 / ε * (p * G τ x) := by positivity
    nlinarith
  have hT3 : 0 ≤ 2 * A * (Λ / (1 - 2 * ε)) *
      (1 / R * η x ^ 2 * gψ + (1 + 1 / (1 / R)) * p * euclideanSq (PDE.spaceGradC1 η x)) := by
    positivity
  have hT3' : 2 * A * (Λ / (1 - 2 * ε)) *
      (1 / R * η x ^ 2 * gψ + (1 + 1 / (1 / R)) * p * euclideanSq (PDE.spaceGradC1 η x)) ≤
      2 * A * (Λ / (1 - 2 * ε)) * (2049 * E) :=
    mul_le_mul_of_nonneg_left herr (by positivity)
  have hAE : 0 ≤ A * E := mul_nonneg hA0 (weightEnvelope_nonneg _ _ _ _ _ _)
  unfold weightedCutoffRate energyRate
  rw [← hA, ← hp, ← hgψ, ← hb]
  rw [abs_le]
  constructor
  · have := neg_abs_le (η x ^ 2 * (2 * (A * b)))
    nlinarith
  · have := le_abs_self (η x ^ 2 * (2 * (A * b)))
    nlinarith

/-! ## The integrated (8.88) on `ℝ^d` -/

section Global

variable {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d} {P : ℝ → Vec d → Vec d → ℝ}
  {DP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **The integrated (8.88) on `ℝ^d` for `w = H - Q - v`** (Steps 2–3 of Lemma 8.25; filled gap:
the print integrates (8.88) over `ℝ^d` without comment). For `d ≥ 2`, `θ ∈ (0, 1]`,
`α ∈ [0, Λ⁻¹)`, (3.94) at `y` above `X ≥ 1`, the bound (8.84) of `lemma_8_24_statement` above `X`
with the constant `C₈₄` (hypothesis `h824`), `s ≥ X²`, `β ≤ α` and `ε ∈ (0, 1/2)`,
`w(·, ·, s, y)` satisfies the integrated (8.88) on `(s, ∞) × ℝ^d` with the weight
`ψ = exp(β|x - y|²/(4t))` (`IsIntegratedRemainderEnergy`).

Proof: `greenRemainder_weighted_cutoff_energy_le` with `R = n + 1`, `δ = 1/(n + 1)`, and
`n → ∞` by dominated convergence, the dominating functions coming from the Gaussian bound of `w`
(`exists_ae_abs_greenExpansionRemainder_le`, `sq_mul_weightEnvelope_le`) and from (8.84). -/
theorem isIntegratedRemainderEnergy_greenExpansionRemainder (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hαΛ : α < Λ⁻¹) (hsymm : aBar.transpose = aBar)
    (haBar : HomogenizedMatrixBounds aBar Λ) (cd : CorrectorData a aBar)
    (hP : IsParabolicGreenFunction a P DP DyP) (hsg : HasGreenSemigroupProperty P)
    {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) (y : Vec d) {X K : ℝ} (hX : 1 ≤ X)
    (hosc : CorrectorOscillationAbove cd.φ y X θ K) {C₈₄ : ℝ} (hC₈₄ : 0 ≤ C₈₄)
    (h824 : ∀ t : ℝ, X ^ 2 ≤ t →
      MemLp (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
          Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
            Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
      eLpNorm (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
          Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
            Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ^ 2 ≤
        ENNReal.ofReal (C₈₄ * t ^ (-(d : ℝ) / 2 - 1 - θ)))
    {s : ℝ} (hXs : X ^ 2 ≤ s) {β : ℝ} (hβα : β ≤ α) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 2) :
    IsIntegratedRemainderEnergy Λ ε (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
      (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight β y) s := by
  have hΛ : 0 < Λ := inv_pos.1 (lt_of_le_of_lt hα0 hαΛ)
  have hd0 : 0 < d := by omega
  have hα₁0 : 0 < (α + Λ⁻¹) / 2 := by linarith
  have hα₁Λ : (α + Λ⁻¹) / 2 < Λ⁻¹ := by linarith
  have hαα₁ : α < (α + Λ⁻¹) / 2 := by linarith
  have hγ : 0 < (α + Λ⁻¹) / 2 - α := by linarith
  obtain ⟨M, hM0, hM⟩ := exists_ae_abs_greenExpansionRemainder_le hd hθ0 hθ1 hα₁0 hα₁Λ hsymm
    haBar cd hP hsg hNA y hX hosc hXs
  have hX0 : 0 < X := by linarith
  have hs1 : 1 ≤ s := le_trans (by nlinarith) hXs
  have hs : 0 < s := by linarith
  have hφ := hasHeatAverage_of_correctorOscillationAbove hθ0.le hX0 hosc
  have hφm : ∀ k : Fin d, AEStronglyMeasurable (cd.φ (unitVector k)) volume := fun k =>
    aestronglyMeasurable_of_correctorOscillationAbove hosc k
  have hWm : ∀ τ, s < τ → AEStronglyMeasurable
      (fun x => greenExpansionRemainder aBar cd.φ P τ x s y) volume := fun τ h =>
    aestronglyMeasurable_greenExpansionRemainder hP hsymm cd y hφm hs h
  have hGm : ∀ τ, s < τ → AEStronglyMeasurable
      (fun x => greenSourceEnergy a aBar cd.φ cd.S y τ x) volume := fun τ h =>
    aestronglyMeasurable_greenSourceEnergy hsymm cd hφ (hs.trans h)
  have hG0 : ∀ τ, s < τ → ∀ x, 0 ≤ greenSourceEnergy a aBar cd.φ cd.S y τ x := fun τ h x =>
    greenSourceEnergy_nonneg a aBar cd.φ cd.S y (hs.trans h).le x
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = 1 + ε + (|Λ * β ^ 2 / (1 - 2 * ε) - β| + β ^ 2) /
      ((α + Λ⁻¹) / 2 - α) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M ^ 2 * Kc * (4 * Real.pi / ((α + Λ⁻¹) / 2 - α)) ^ ((d : ℝ) / 2) :=
    ⟨_, rfl⟩
  -- the weights against the Gaussian bound
  have hEnv : ∀ τ, s < τ →
      Integrable (fun x => greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        weightEnvelope Λ ε β y τ x) ∧
      ∫ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 * weightEnvelope Λ ε β y τ x ≤ B := by
    intro τ hτ
    have hτ1 : 1 ≤ τ := by linarith
    have hτ0 : 0 < τ := by linarith
    have hg : Integrable (fun x => M ^ 2 * Kc * gaussianDecay ((α + Λ⁻¹) / 2 - α) τ (x - y)) :=
      ((integrable_gaussianDecay (d := d) hγ hτ0).comp_sub_right y).const_mul _
    have hb : ∀ᵐ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        weightEnvelope Λ ε β y τ x ≤ M ^ 2 * Kc * gaussianDecay ((α + Λ⁻¹) / 2 - α) τ (x - y) := by
      filter_upwards [hM τ hτ] with x hx
      rw [hKc]
      exact sq_mul_weightEnvelope_le hε0.le hβα hαα₁ hτ1 y x hx
    have hint : Integrable (fun x => greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        weightEnvelope Λ ε β y τ x) := by
      refine hg.mono' (((hWm τ hτ).pow 2).mul
        (continuous_weightEnvelope Λ ε β y hτ0).aestronglyMeasurable) ?_
      filter_upwards [hb] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (weightEnvelope_nonneg _ _ _ _ _ _))]
      exact hx
    refine ⟨hint, (integral_mono_ae hint hg hb).trans (le_of_eq ?_)⟩
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun x => gaussianDecay ((α + Λ⁻¹) / 2 - α) τ x) y, integral_gaussianDecay hγ hτ0, hB]
  -- the source term
  have hSrc : ∀ τ, s < τ →
      Integrable (fun x => remainderWeight β y τ x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y τ x) ∧
      ∫ x, remainderWeight β y τ x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y τ x ≤ C₈₄ := by
    intro τ hτ
    have hτ1 : 1 ≤ τ := by linarith
    have hτ0 : 0 < τ := by linarith
    obtain ⟨hm, hb⟩ := h824 τ (by linarith)
    have hpow : τ ^ (-(d : ℝ) / 2 - 1 - θ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hτ1
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    obtain ⟨h1, h2⟩ := integrable_remainderWeight_sq_mul_greenSourceEnergy hsymm cd hφ hβα
      hτ0 (mul_nonneg hC₈₄ (Real.rpow_nonneg hτ0.le _)) hm hb
    exact ⟨h1, h2.trans (mul_le_of_le_one_right hC₈₄ hpow)⟩
  -- the dominating function of the rates
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 2 + 4098 * (Λ / (1 - 2 * ε)) := ⟨_, rfl⟩
  have hc₁0 : 2 ≤ c₁ := by
    rw [hc₁]
    have : 0 ≤ Λ / (1 - 2 * ε) := div_nonneg hΛ.le (by linarith)
    linarith
  have hD : ∀ τ, s < τ → Integrable (fun x =>
      c₁ * (greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        weightEnvelope Λ ε β y τ x) +
      4 / ε * (remainderWeight β y τ x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y τ x)) ∧
      ∫ x, (c₁ * (greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 * weightEnvelope Λ ε β y τ x) +
        4 / ε * (remainderWeight β y τ x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y τ x)) ≤
        c₁ * B + 4 / ε * C₈₄ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hEnv τ hτ
    obtain ⟨h3, h4⟩ := hSrc τ hτ
    refine ⟨(h1.const_mul c₁).add (h3.const_mul (4 / ε)), ?_⟩
    rw [integral_add (h1.const_mul c₁) (h3.const_mul (4 / ε)), integral_const_mul,
      integral_const_mul]
    have h4ε : 0 ≤ 4 / ε := by positivity
    nlinarith
  have hrate_le : ∀ τ, s < τ → ∀ x, |energyRate Λ ε
      (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
      (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight β y) τ x| ≤
      c₁ * (greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 * weightEnvelope Λ ε β y τ x) +
        4 / ε * (remainderWeight β y τ x ^ 2 * greenSourceEnergy a aBar cd.φ cd.S y τ x) := by
    intro τ hτ x
    have hb : |energyBracket Λ ε (remainderWeight β y) τ x| ≤ weightEnvelope Λ ε β y τ x := by
      unfold weightEnvelope
      linarith [sq_nonneg (remainderWeight β y τ x),
        EnergyE4.euclideanSq_nonneg' (gradient (remainderWeight β y τ) x)]
    have hA0 := sq_nonneg (greenExpansionRemainder aBar cd.φ P τ x s y)
    have hAE := mul_nonneg hA0 (weightEnvelope_nonneg Λ ε β y τ x)
    have hpG : 0 ≤ 4 / ε * (remainderWeight β y τ x ^ 2 *
        greenSourceEnergy a aBar cd.φ cd.S y τ x) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hG0 τ hτ x))
    have h1 : |greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        energyBracket Λ ε (remainderWeight β y) τ x| ≤
        greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 * weightEnvelope Λ ε β y τ x := by
      rw [abs_mul, abs_of_nonneg hA0]
      exact mul_le_mul_of_nonneg_left hb hA0
    unfold energyRate
    rw [abs_le]
    constructor
    · have := neg_abs_le (greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        energyBracket Λ ε (remainderWeight β y) τ x)
      nlinarith
    · have := le_abs_self (greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
        energyBracket Λ ε (remainderWeight β y) τ x)
      nlinarith
  have hrate_m : ∀ τ, s < τ → AEStronglyMeasurable (fun x => energyRate Λ ε
      (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
      (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight β y) τ x) volume := by
    intro τ hτ
    have hτ0 : 0 < τ := hs.trans hτ
    unfold energyRate
    exact (aestronglyMeasurable_const.mul (((hWm τ hτ).pow 2).mul
      (continuous_energyBracket_remainderWeight Λ ε β y hτ0).aestronglyMeasurable)).add
      (aestronglyMeasurable_const.mul
        (((continuous_remainderWeight β y τ).pow 2).aestronglyMeasurable.mul (hGm τ hτ)))
  intro t hst
  have ht0 : 0 < t := hs.trans hst
  obtain ⟨hEi, -⟩ := hEnv t hst
  obtain ⟨hSi, -⟩ := hSrc t hst
  have hψc := continuous_remainderWeight β y t
  -- the first three conjuncts
  have c1 : MemLp (fun x => greenExpansionRemainder aBar cd.φ P t x s y * remainderWeight β y t x)
      2 volume := by
    have hm : AEStronglyMeasurable (fun x => greenExpansionRemainder aBar cd.φ P t x s y *
        remainderWeight β y t x) volume := (hWm t hst).mul hψc.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    refine hEi.mono' (((hWm t hst).mul hψc.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold weightEnvelope
    linarith [abs_nonneg (energyBracket Λ ε (remainderWeight β y) t x),
      EnergyE4.euclideanSq_nonneg' (gradient (remainderWeight β y t) x)]
  have c2 : Integrable (fun x => greenExpansionRemainder aBar cd.φ P t x s y ^ 2 *
      energyBracket Λ ε (remainderWeight β y) t x) := by
    refine hEi.mono' (((hWm t hst).pow 2).mul
      (continuous_energyBracket_remainderWeight Λ ε β y ht0).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold weightEnvelope
    linarith [sq_nonneg (remainderWeight β y t x),
      EnergyE4.euclideanSq_nonneg' (gradient (remainderWeight β y t) x)]
  -- the cutoffs `η_{n+1}` with `δ = 1/(n+1)`
  have hRn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hRn1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hcut := fun n : ℕ => greenRemainder_weighted_cutoff_energy_le hd0 hΛ hP hNA hsymm haBar
    cd y hθ0.le hX hosc hXs β (hRn n) (one_div_pos.2 (hRn n)) hε0 hε hst
  -- the left side
  have hL : Tendsto (fun n : ℕ => ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
      (greenExpansionRemainder aBar cd.φ P t x s y * remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x *
        remainderWeight β y t x) ^ 2) atTop
      (𝓝 (∫ x, (greenExpansionRemainder aBar cd.φ P t x s y * remainderWeight β y t x) ^ 2)) := by
    have e : ∀ n : ℕ, ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
        (greenExpansionRemainder aBar cd.φ P t x s y *
          remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x *
          remainderWeight β y t x) ^ 2 = ∫ x, (ball (0 : Vec d) (2 * ((n : ℝ) + 1))).indicator
        (fun x => (greenExpansionRemainder aBar cd.φ P t x s y *
          remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x * remainderWeight β y t x) ^ 2) x :=
      fun n => (integral_indicator (measurableSet_ball_zero_l825h _)).symm
    rw [show (fun n : ℕ => ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
        (greenExpansionRemainder aBar cd.φ P t x s y *
          remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x *
          remainderWeight β y t x) ^ 2) = _ from funext e]
    refine tendsto_integral_of_dominated_convergence
      (fun x => (greenExpansionRemainder aBar cd.φ P t x s y * remainderWeight β y t x) ^ 2)
      (fun n => ?_) c1.integrable_sq (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact ((((hWm t hst).mul (contDiff_remainderSpaceCutoff (d := d) _
          (hRn n)).continuous.aestronglyMeasurable).mul
        hψc.aestronglyMeasurable).pow 2).indicator (measurableSet_ball_zero_l825h _)
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) x)]
      refine (indicator_le_self' (fun _ _ => sq_nonneg _) x).trans ?_
      have h0 := remainderSpaceCutoff_nonneg (hRn n) x
      have h1 := remainderSpaceCutoff_le_one (hRn n) x
      have e2 : (greenExpansionRemainder aBar cd.φ P t x s y *
          remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x * remainderWeight β y t x) ^ 2 =
          remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x ^ 2 *
            (greenExpansionRemainder aBar cd.φ P t x s y * remainderWeight β y t x) ^ 2 := by ring
      rw [e2]
      have : remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (greenExpansionRemainder aBar cd.φ P t x s y * remainderWeight β y t x)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_ball_succ x] with n hn
      rw [indicator_of_mem (ball_zero_subset_ball_two_mul_l825i (hRn n) hn),
        remainderSpaceCutoff_eq_one (hRn n) hn, mul_one]
  -- the rates converge for every time
  have hlim : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), Tendsto (fun n : ℕ =>
      ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
        weightedCutoffRate Λ ε (1 / ((n : ℝ) + 1)) β y (remainderSpaceCutoff ((n : ℝ) + 1) (hRn n))
          (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
          (greenSourceEnergy a aBar cd.φ cd.S y) τ x) atTop
      (𝓝 (∫ x, energyRate Λ ε (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
        (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight β y) τ x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 : 0 < τ := hs.trans hτ.1
    obtain ⟨hDi, -⟩ := hD τ hτ.1
    have e : ∀ n : ℕ, ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
        weightedCutoffRate Λ ε (1 / ((n : ℝ) + 1)) β y (remainderSpaceCutoff ((n : ℝ) + 1) (hRn n))
          (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
          (greenSourceEnergy a aBar cd.φ cd.S y) τ x =
        ∫ x, (ball (0 : Vec d) (2 * ((n : ℝ) + 1))).indicator (fun x =>
          weightedCutoffRate Λ ε (1 / ((n : ℝ) + 1)) β y
            (remainderSpaceCutoff ((n : ℝ) + 1) (hRn n))
            (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
            (greenSourceEnergy a aBar cd.φ cd.S y) τ x) x :=
      fun n => (integral_indicator (measurableSet_ball_zero_l825h _)).symm
    rw [show (fun n : ℕ => ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
        weightedCutoffRate Λ ε (1 / ((n : ℝ) + 1)) β y (remainderSpaceCutoff ((n : ℝ) + 1) (hRn n))
          (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
          (greenSourceEnergy a aBar cd.φ cd.S y) τ x) = _ from funext e]
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hDi
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have hη := (contDiff_remainderSpaceCutoff (d := d) _ (hRn n)).continuous
      refine AEStronglyMeasurable.indicator ?_ (measurableSet_ball_zero_l825h _)
      unfold weightedCutoffRate
      exact ((hη.pow 2).aestronglyMeasurable.mul (hrate_m τ hτ.1)).add
        (((aestronglyMeasurable_const.mul ((hWm τ hτ.1).pow 2)).mul aestronglyMeasurable_const).mul
          (((aestronglyMeasurable_const.mul (hη.pow 2).aestronglyMeasurable).mul
            (continuous_euclideanSq_gradient_remainderWeight β y τ).aestronglyMeasurable).add
          ((aestronglyMeasurable_const.mul
            ((continuous_remainderWeight β y τ).pow 2).aestronglyMeasurable).mul
            (continuous_euclideanSq_spaceGrad_remainderSpaceCutoff (hRn n)).aestronglyMeasurable)))
    · refine (norm_indicator_le_norm_self _ x).trans ?_
      rw [Real.norm_eq_abs, hc₁]
      exact abs_weightedCutoffRate_le hΛ.le hε0 hε y (hRn1 n) _ _ (hG0 τ hτ.1) x
    · obtain ⟨C, hC⟩ : ∃ C, C = 2 * greenExpansionRemainder aBar cd.φ P τ x s y ^ 2 *
          (Λ / (1 - 2 * ε)) * euclideanSq (gradient (remainderWeight β y τ) x) := ⟨_, rfl⟩
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      rw [mul_zero] at h
      have h' := h.const_add (energyRate Λ ε
        (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
        (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight β y) τ x)
      rw [add_zero] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_mem_ball_succ x] with n hn
      rw [indicator_of_mem (ball_zero_subset_ball_two_mul_l825i (hRn n) hn)]
      unfold weightedCutoffRate
      rw [remainderSpaceCutoff_eq_one (hRn n) hn,
        spaceGradC1_remainderSpaceCutoff_eq_zero (hRn n) hn, hC]
      simp only [euclideanSq, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      ring
  -- the right side
  have hfin : IsFiniteMeasure (volume.restrict (Ioc s t)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_Ioc_lt_top.ne
  have hR : Tendsto (fun n : ℕ => ∫ τ in Ioc s t, ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
      weightedCutoffRate Λ ε (1 / ((n : ℝ) + 1)) β y (remainderSpaceCutoff ((n : ℝ) + 1) (hRn n))
        (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
        (greenSourceEnergy a aBar cd.φ cd.S y) τ x) atTop
      (𝓝 (∫ τ in Ioc s t, ∫ x, energyRate Λ ε
        (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
        (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight β y) τ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => c₁ * B + 4 / ε * C₈₄)
      (fun n => (hcut n).2.1.aestronglyMeasurable) (integrable_const _) (fun n => ?_) hlim
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    obtain ⟨hDi, hDb⟩ := hD τ hτ.1
    refine le_trans ?_ hDb
    refine (norm_integral_le_of_norm_le hDi.integrableOn (Eventually.of_forall fun x => ?_)).trans
      (setIntegral_le_integral hDi (Eventually.of_forall fun x => ?_))
    · rw [Real.norm_eq_abs, hc₁]
      exact abs_weightedCutoffRate_le hΛ.le hε0 hε y (hRn1 n) _ _ (hG0 τ hτ.1) x
    · have h1 := mul_nonneg (sq_nonneg (greenExpansionRemainder aBar cd.φ P τ x s y))
        (weightEnvelope_nonneg Λ ε β y τ x)
      have h2 := mul_nonneg (sq_nonneg (remainderWeight β y τ x)) (hG0 τ hτ.1 x)
      have : 0 ≤ 4 / ε := by positivity
      show 0 ≤ c₁ * _ + 4 / ε * _
      nlinarith
  -- the limit of the inequalities
  have hineq : ∀ n : ℕ, ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
      (greenExpansionRemainder aBar cd.φ P t x s y * remainderSpaceCutoff ((n : ℝ) + 1) (hRn n) x *
        remainderWeight β y t x) ^ 2 ≤ ∫ τ in Ioc s t, ∫ x in ball (0 : Vec d) (2 * ((n : ℝ) + 1)),
      weightedCutoffRate Λ ε (1 / ((n : ℝ) + 1)) β y (remainderSpaceCutoff ((n : ℝ) + 1) (hRn n))
        (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
        (greenSourceEnergy a aBar cd.φ cd.S y) τ x := fun n => by
    rw [← intervalIntegral.integral_of_le hst.le]
    exact (hcut n).2.2
  have hfinal := le_of_tendsto_of_tendsto' hL hR hineq
  refine ⟨c1, c2, hSi, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
    refine (integrable_const (c₁ * B + 4 / ε * C₈₄)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hcut n).2.1.aestronglyMeasurable) hlim)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    obtain ⟨hDi, hDb⟩ := hD τ hτ.1
    refine le_trans (norm_integral_le_of_norm_le hDi (Eventually.of_forall fun x => ?_)) hDb
    rw [Real.norm_eq_abs]
    exact hrate_le τ hτ.1 x
  · rw [intervalIntegral.integral_of_le hst.le]
    exact hfinal

end Global

end QSH
