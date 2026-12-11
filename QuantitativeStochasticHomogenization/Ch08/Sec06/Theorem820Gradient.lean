import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random
import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineImprovement

/-!
# Theorem 8.20, (8.71), Step 3: the corrected affine approximation of `P(·, ·, y)`

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM.txt 21266-21432), for one realization
of the coefficient field (plan row G10, part 1). The print:

* (8.92): the Nash–Aronson bound on `Q_{√t/2}(t, x)`;
* (8.93): the parabolic `C^{1,1}` estimate (Theorem 8.12, `(iii)_1`) for `P(·, ·, y)` at `(t, x)`
  gives `ξ ∈ ℝ^d`, `c ∈ ℝ` with `‖P(·, ·, y) - (c + ℓ_ξ + φ_ξ)‖_{L̲²(Q_r(t,x))} ≤ C r² t^{-1-d/2}
  exp(-α|x - y|²/(4t))` for `r ∈ [X(x), √t/2]`;
* (8.94): Lemmas 8.1 and 8.2 give `‖∇ₓP(t, ·, y) - (ξ + ∇φ_ξ)‖_{L̲²(B_r(x))} ≤ C r t^{-1-d/2} …`.

Here the `C^{1,1}` estimate is the named hypothesis `CaloricC11At` (Theorem 8.12 `(iii)_1` at the
centre `(t₀, x)`, with the element of `A_1(Q_∞)` in its time-independent form `c + ℓ_ξ + φ_ξ`,
`correctedAffine`; plan rows N13 and V6 discharge it). Lemmas 8.1 and 8.2 at the centre
(`CentredLemma81`, `CentredLemma82`) are applied at the centre `(t + δ, x)`, and the slice at the
exact time `t` is `slice_vectorRms_le_of_ae` (continuity of `P` and a weak gradient of `P(τ, ·, y)`
at every time; as `green_slice_le_of_ae`, without `IsParabolicGreenRegular`: the fill of
erratum 8.5-c (i)).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The `C^{1,1}` hypothesis at a centre -/

/-- **Theorem 8.12 `(iii)_1` at the centre `(t₀, x)`** (the hypothesis of Step 3, AKM 21290-21300,
(8.93)), above the scale `X`, with the constant `C`: for every `R ≥ X` and every solution `u` of
`∂ₜu - ∇·(a∇u) = 0` in `B_R(x) × (t₀ - R², t₀]` there are `ξ ∈ ℝ^d` and `c ∈ ℝ` such that the
element `ψ = c + ℓ_ξ + φ_ξ` of `A_1(Q_∞)` (time independent, `correctedAffine`) is a solution in the
same cylinder with gradient `ξ + ∇φ_ξ`, and
`‖u - ψ‖_{L̲²(Q_r(t₀,x))} ≤ C (r/R)² ‖u‖_{L̲²(Q_R(t₀,x))}`
for every `r ∈ [X, R]`. Mirrors `parabolicStatementIII` (`k = 1`) at the centre `(t₀, x)`. -/
def CaloricC11At {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr)
    (a : CoefficientField d Λ) (X C : ℝ) (x : Vec d) : Prop :=
  ∀ (t₀ R : ℝ), X ≤ R → ∀ u : PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀),
    IsParabolicSolution a (ball x R) (Ioc (t₀ - R ^ 2) t₀) u (fun _ => 0) →
    ∃ (ξ : Vec d) (c : ℝ) (ψ : PDE.ParH1Function (ball x R) (Ioc (t₀ - R ^ 2) t₀)),
      IsParabolicSolution a (ball x R) (Ioc (t₀ - R ^ 2) t₀) ψ (fun _ => 0) ∧
      (∀ z ∈ ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀,
        ψ.toFun z = c + correctedAffine S a ξ z.1 ∧ ψ.grad z = correctedAffineGrad S a ξ z.1) ∧
      ∀ r : ℝ, X ≤ r → r ≤ R →
        scalarRms volume (backwardCylinder x t₀ r) (fun z => u.toFun z - ψ.toFun z) ≤
          C * (r / R) ^ 2 * scalarRms volume (backwardCylinder x t₀ R) u.toFun

/-! ## Elementary facts -/

private theorem isParabolicSolution_subParH1_g10 {Λ : ℝ} {a : CoefficientField d Λ}
    {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ} {u f : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0))
    (hf : IsParabolicSolution a U I f (fun _ => 0)) :
    IsParabolicSolution a U I (subParH1 hU u f) (fun _ => 0) := by
  have h := isParabolicFluxSolution_subParH1 hU hu hf
  have e : (fun z : Vec d × ℝ => (a z.1).mulVec ((subParH1 hU u f).grad z) +
      (fun _ => (0 : Vec d)) z) =
      fun z => (fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) z -
        (fun z => (a z.1).mulVec (f.grad z) + (fun _ => (0 : Vec d)) z) z := by
    funext z
    show (a z.1).mulVec (u.grad z - f.grad z) + 0 = _
    simp [Matrix.mulVec_sub]
  unfold IsParabolicSolution
  rw [e]
  exact h

private theorem hasWeakGradient_sub_g10 {U : Set (Vec d)} {f₁ f₂ : Vec d → ℝ}
    {g₁ g₂ : Vec d → Vec d} (h₁ : HasWeakGradient U f₁ g₁) (h₂ : HasWeakGradient U f₂ g₂) :
    HasWeakGradient U (fun x => f₁ x - f₂ x) (fun x => g₁ x - g₂ x) := by
  have h := hasWeakGradient_add h₁ (HasWeakGradient.const_mul h₂ (-1))
  have e1 : (fun x => f₁ x + -1 * f₂ x) = fun x => f₁ x - f₂ x := by funext x; ring
  have e2 : (fun x => g₁ x + (-1 : ℝ) • g₂ x) = fun x => g₁ x - g₂ x := by
    funext x; rw [neg_one_smul, ← sub_eq_add_neg]
  rw [e1, e2] at h
  exact h

/-- The weak gradient of `c + ℓ_ξ + φ_ξ`. -/
theorem hasWeakGradient_const_add_correctedAffine {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a)) (ξ : Vec d) (c : ℝ) :
    HasWeakGradient univ (fun w => c + correctedAffine S a ξ w) (correctedAffineGrad S a ξ) := by
  have h1 := hasWeakGradient_add (hasWeakGradient_dot ξ)
    (hasWeakGradient_finset_sum_const_mul Finset.univ (fun k => ξ k) fun k _ => hφg k)
  have h2 := hasWeakGradient_add (hasWeakGradient_const c) h1
  have e : (fun w => (0 : Vec d) + (ξ + ∑ k, ξ k • (S.corrector (unitVector k)).grad a w)) =
      correctedAffineGrad S a ξ := by
    funext w; simp [correctedAffineGrad]
  rw [e] at h2
  exact h2

theorem continuous_correctedAffine {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a)) (ξ : Vec d) :
    Continuous (correctedAffine S a ξ) := by
  unfold correctedAffine dot
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).add
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hφc i))

/-! ## (8.92): the Nash–Aronson envelope on `Q_{√t/2}(t + δ, x)` -/

/-- **The Nash–Aronson bound used in (8.93)** (the `P` part of (8.92), AKM 21270-21281): on
`B_{√t/2}(x) × (t + δ - t/4, t + δ]` with
`0 ≤ δ ≤ εt`, `|P(τ, x', y)| ≤ CA(α₁) c(d, α, ε) t^{-d/2} exp(-α|x - y|²/(4t))`, for
`α(1 + ε)² ≤ α₁ < Λ⁻¹`. -/
theorem green_abs_le_on_cylinder {Λ : ℝ} {P : ℝ → Vec d → Vec d → ℝ} {CA : ℝ → ℝ}
    (hNA : IsNashAronsonBounded Λ P CA) {α α₁ ε t δ : ℝ} (hα : 0 ≤ α) (hα₁ : 0 < α₁)
    (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hCA : 0 ≤ CA α₁) (ht : 0 < t)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε * t) (x y : Vec d) :
    ∀ z ∈ ball x (Real.sqrt t / 2) ×ˢ Ioc (t + δ - (Real.sqrt t / 2) ^ 2) (t + δ),
      |P z.2 z.1 y| ≤ CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y) := by
  intro z hz
  have hNA' : NashAronsonUpperBound P α₁ (CA α₁) := fun τ x' y' hτ => by
    have h := hNA α₁ hα₁ hα₁Λ τ hτ x' y'
    unfold gaussianDecay at h
    rw [← mul_assoc] at h
    exact h
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hR2 : (Real.sqrt t / 2) ^ 2 = t / 4 := by rw [div_pow, hsq]; norm_num
  rw [hR2] at hz
  have hz1 : euclideanNorm (z.1 - x) < Real.sqrt t / 2 := hz.1
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hzt1 : t / 2 ≤ z.2 := by linarith [hz.2.1]
  have hzt2 : z.2 ≤ (1 + ε) * t := by linarith [hz.2.2]
  have h := green_abs_le_envelope (τ := z.2) hNA' hCA hα hε hεα ht hzt1 hzt2
    (x := x) (x' := z.1) (y := y) (by
      have : 0 ≤ (d : ℝ) * Real.sqrt t := mul_nonneg (Nat.cast_nonneg d) hst
      have e : ((d : ℝ) + 1) * Real.sqrt t = d * Real.sqrt t + Real.sqrt t := by ring
      linarith)
  unfold gaussianDecay
  calc |P z.2 z.1 y| ≤ _ := h
    _ = _ := by ring

/-! ## (8.93) and (8.94) -/

/-- **(8.93) and (8.94)** (AKM 21283-21309) for one realization, at the centre `(t + δ, x)` with
`0 < δ ≤ min(εt, X²)`: the `C^{1,1}` hypothesis on `Q_{√t/2}(t + δ, x)` with the envelope (8.92)
gives `ξ, c` such that, for every `r ∈ [X, √t/8]`,
`‖P(·, ·, y) - (c + ℓ_ξ + φ_ξ)‖_{L̲²(Q_r(t+δ,x))} ≤ C₁ (2r/√t)² M` and, by Lemma 8.1 on
`Q_{4r}(t+δ,x)`, Lemma 8.2 on `Q_{2r}(t+δ,x)` and the exact time `t`
(`slice_vectorRms_le_of_ae`; fill of erratum 8.5-c (i), as `green_slice_le_of_ae`),
`‖∇ₓP(t, ·, y) - (ξ + ∇φ_ξ)‖_{L̲²(B_r(x))} ≤ C₈₂ C₈₁ (2r)⁻¹ C₁ (8r/√t)² M`, with the envelope
`M = CA(α₁) c(d, α, ε) t^{-d/2} exp(-α|x - y|²/(4t))`. -/
theorem green_corrected_slice {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA : ℝ → ℝ} {C₁ C81 C82 X α α₁ ε t δ : ℝ}
    {x y : Vec d} (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hDx : ∀ τ : ℝ, 0 < τ → HasWeakGradient univ (fun w => P τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ P CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hC11 : CaloricC11At S a X C₁ x) (hα : 0 ≤ α) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (ht : 0 < t) (hX : 0 < X) (hXt : X ≤ Real.sqrt t / 8)
    (hδ : 0 < δ) (hδt : δ ≤ ε * t) (hδX : δ ≤ X ^ 2) :
    ∃ (ξ : Vec d) (c : ℝ), ∀ r : ℝ, X ≤ r → r ≤ Real.sqrt t / 8 →
      MemLp (fun z : Vec d × ℝ => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) 2
        (volume.restrict (backwardCylinder x (t + δ) r)) ∧
      scalarRms volume (backwardCylinder x (t + δ) r)
          (fun z => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) ≤
        C₁ * (r / (Real.sqrt t / 2)) ^ 2 *
          (CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y)) ∧
      (∀ i, MemLp (fun w => (DxP t w y - correctedAffineGrad S a ξ w) i) 2
        (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun w => DxP t w y - correctedAffineGrad S a ξ w) ≤
        C82 * (C81 * (2 * r)⁻¹ * (C₁ * (2 * (2 * r) / (Real.sqrt t / 2)) ^ 2 *
          (CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y)))) := by
  set R := Real.sqrt t / 2 with hRdef
  set t₀ := t + δ with ht₀
  set M := CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y) with hMdef
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hR : 0 < R := by positivity
  have hR2 : R ^ 2 = t / 4 := by rw [hRdef, div_pow, hsq]; norm_num
  have hM : 0 ≤ M := by
    rw [hMdef]
    have := gaussianDecay_nonneg (α := α) ht (x - y)
    unfold envelopeConst
    positivity
  have hXR : X ≤ R := by rw [hRdef]; linarith
  have hT0 : 0 < t₀ - R ^ 2 := by rw [hR2]; linarith
  obtain ⟨uR, huR1, huR2⟩ := exists_green_cylinder hP y x R (T₀ := t₀ - R ^ 2) (T₁ := t₀) hT0
    (by rw [hR2]; linarith) Ioc_subset_Icc_self
  have hsup := green_abs_le_on_cylinder hNA hα hα₁ hα₁Λ hε hεα hCA ht hδ.le hδt x y
  obtain ⟨ξ, c, ψ, hψ, hψeq, hbd⟩ := hC11 t₀ R hXR uR huR2
  have huRM : scalarRms volume (backwardCylinder x t₀ R) uR.toFun ≤ M :=
    scalarRms_le_of_abs_le hM fun z hz => by
      have hz' : z ∈ ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀ := ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩
      rw [(huR1 z hz').1]
      exact hsup z hz'
  -- the cylinders `Q_ρ(t₀, x)`, `ρ ≤ R`
  have hQsub : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      ball x ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀ ⊆ ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀ := fun ρ hρ hρR z hz =>
    ⟨ball_subset_ball_t815 hρR hz.1,
      ⟨by have := pow_le_pow_left₀ hρ.le hρR 2; linarith [hz.2.1], hz.2.2⟩⟩
  -- (8.93)
  have h93 : ∀ ρ : ℝ, X ≤ ρ → ρ ≤ R → scalarRms volume (backwardCylinder x t₀ ρ)
      (fun z => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) ≤ C₁ * (ρ / R) ^ 2 * M := by
    intro ρ hρ1 hρ2
    have hρ : 0 < ρ := hX.trans_le hρ1
    have e := scalarRms_congr_on (μ := volume) (measurableSet_backwardCylinder x t₀ ρ)
      (f := fun z => uR.toFun z - ψ.toFun z)
      (g := fun z => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) fun z hz => by
        have hz' := hQsub ρ hρ hρ2 ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩
        rw [(huR1 z hz').1, (hψeq z hz').1]
    rw [← e]
    exact (hbd ρ hρ1 hρ2).trans (mul_le_mul_of_nonneg_left huRM (by positivity))
  refine ⟨ξ, c, fun r hr1 hr2 => ?_⟩
  have hr : 0 < r := hX.trans_le hr1
  have h4r : 2 * (2 * r) ≤ R := by rw [hRdef]; linarith
  have h2r : 2 * r ≤ R := by linarith
  refine ⟨?_, h93 r hr1 (by linarith), ?_⟩
  · have hQr : backwardCylinder x t₀ r ⊆ ball x R ×ˢ Ioc (t₀ - R ^ 2) t₀ := fun z hz =>
      hQsub r hr (by linarith) ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩
    refine ((uR.memL2.sub ψ.memL2).mono_measure (Measure.restrict_mono hQr le_rfl)).ae_eq ?_
    refine (ae_restrict_iff' (measurableSet_backwardCylinder x t₀ r)).2
      (ae_of_all _ fun z hz => ?_)
    show uR.toFun z - ψ.toFun z = _
    rw [(huR1 z (hQr hz)).1, (hψeq z (hQr hz)).1]
  -- Lemma 8.1 for `P - ψ` on `Q_{4r}(t₀, x)`
  have hB4 : ball x (2 * (2 * r)) ⊆ ball x R := ball_subset_ball_t815 h4r
  have hJ4 : Ioc (t₀ - (2 * (2 * r)) ^ 2) t₀ ⊆ Ioc (t₀ - R ^ 2) t₀ :=
    Ioc_subset_Ioc_left (by have := pow_le_pow_left₀ (by positivity) h4r 2; linarith)
  set w := subParH1 (measurableSet_ball' x _)
    (PDE.Parabolic.NashLower.restrictParH1 hB4 hJ4 uR)
    (PDE.Parabolic.NashLower.restrictParH1 hB4 hJ4 ψ) with hwdef
  have hw := isParabolicSolution_subParH1_g10 (measurableSet_ball' x _)
    (E7.isParabolicSolution_restrict hB4 hJ4 huR2) (E7.isParabolicSolution_restrict hB4 hJ4 hψ)
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC81 a x t₀ (2 * r) (by positivity) w hw
  have hwA : scalarRms volume (backwardCylinder x t₀ (2 * (2 * r))) w.toFun ≤
      C₁ * (2 * (2 * r) / R) ^ 2 * M := by
    have e := scalarRms_congr_on (μ := volume) (measurableSet_backwardCylinder x t₀ (2 * (2 * r)))
      (f := w.toFun) (g := fun z => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) fun z hz => by
        have hz' := hQsub _ (by positivity) h4r ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩
        show uR.toFun z - ψ.toFun z = _
        rw [(huR1 z hz').1, (hψeq z hz').1]
    rw [e]
    exact h93 _ (by linarith) h4r
  -- Lemma 8.2 for `P - ψ` on `Q_{2r}(t₀, x)`
  have hB2 : ball x (2 * r) ⊆ ball x R := ball_subset_ball_t815 h2r
  have hJ2 : Ioc (t₀ - (2 * r) ^ 2) t₀ ⊆ Ioc (t₀ - R ^ 2) t₀ :=
    Ioc_subset_Ioc_left (by have := pow_le_pow_left₀ (by positivity) h2r 2; linarith)
  set w₂ := subParH1 (measurableSet_ball' x _)
    (PDE.Parabolic.NashLower.restrictParH1 hB2 hJ2 uR)
    (PDE.Parabolic.NashLower.restrictParH1 hB2 hJ2 ψ) with hw₂def
  have hw₂ := isParabolicSolution_subParH1_g10 (measurableSet_ball' x _)
    (E7.isParabolicSolution_restrict hB2 hJ2 huR2) (E7.isParabolicSolution_restrict hB2 hJ2 hψ)
  have h2 := h82 a x t₀ r hr w₂ hw₂
  -- the gradients of `w`, `w₂` are `∇ₓP - (ξ + ∇φ_ξ)`
  have hgw : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R → ∀ z ∈ ball x ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀,
      uR.grad z - ψ.grad z = DxP z.2 z.1 y - correctedAffineGrad S a ξ z.1 := by
    intro ρ hρ hρR z hz
    have hz' := hQsub ρ hρ hρR hz
    rw [(huR1 z hz').2, (hψeq z hz').2]
  have hgrad : vectorRms volume (backwardCylinder x t₀ (2 * r)) w₂.grad =
      vectorRms volume (backwardCylinder x t₀ (2 * r)) w.grad := by
    exact vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z _ => rfl
  set m := C82 * (C81 * (2 * r)⁻¹ * (C₁ * (2 * (2 * r) / R) ^ 2 * M)) with hmdef
  have hm : 0 ≤ m := by
    rw [hmdef]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity)
    positivity
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - r ^ 2) t₀ := fun τ hτ =>
    ⟨by have := pow_le_pow_left₀ hX.le hr1 2; linarith [hτ.1], hτ.2.le⟩
  have hsub2 : Ioo t (t + δ) ⊆ Ioc (t₀ - (2 * r) ^ 2) t₀ := fun τ hτ =>
    ⟨by have := pow_le_pow_left₀ hX.le hr1 2; nlinarith [hτ.1], hτ.2.le⟩
  have hBr : ball x r ⊆ ball x (2 * r) := ball_subset_ball_t815 (by linarith)
  have hψg := hasWeakGradient_const_add_correctedAffine S a hφg ξ c
  have hslg : ∀ τ : ℝ, 0 < τ → HasWeakGradient (ball x r)
      (fun x' => P τ x' y - (c + correctedAffine S a ξ x'))
      (fun x' => DxP τ x' y - correctedAffineGrad S a ξ x') := fun τ hτ =>
    (hasWeakGradient_sub_g10 (hDx τ hτ) hψg).mono (subset_univ _)
  have hmem := ae_all_iff.2 fun i =>
    ae_slice_memLp_restrict (measurableSet_ball' x (2 * r)) (w₂.gradMemL2 i)
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      HasWeakGradient (ball x r) (fun x' => P τ x' y - (c + correctedAffine S a ξ x'))
        (fun x' => DxP τ x' y - correctedAffineGrad S a ξ x') ∧
      (∀ i, MemLp (fun x' => (DxP τ x' y - correctedAffineGrad S a ξ x') i) 2
        (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP τ x' y - correctedAffineGrad S a ξ x') ≤ m := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
      ae_restrict_of_ae_restrict_of_subset hsub2 hmem, ae_restrict_mem measurableSet_Ioo]
      with τ hτ hτm hτI
    have hτJ : τ ∈ Ioc (t₀ - (2 * r) ^ 2) t₀ := ⟨by nlinarith [(hsub hτI).1], (hsub hτI).2⟩
    have hball : ∀ x' ∈ ball x (2 * r),
        w₂.grad (x', τ) = DxP τ x' y - correctedAffineGrad S a ξ x' := fun x' hx' =>
      hgw (2 * r) (by positivity) h2r (x', τ) ⟨hx', hτJ⟩
    refine ⟨hslg τ (ht.trans hτI.1), fun i => ?_, ?_⟩
    · refine ((hτm i).mono_measure (Measure.restrict_mono hBr le_rfl)).ae_eq ?_
      refine (ae_restrict_iff' (measurableSet_ball' x r)).2 (ae_of_all _ fun x' hx' => ?_)
      show w₂.grad (x', τ) i = _
      rw [hball x' (hBr hx')]
    · rw [← vectorRms_congr_on (measurableSet_ball' x r) fun x' hx' => hball x' (hBr hx')]
      refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC82)
      rw [hgrad]
      refine h1.trans (mul_le_mul_of_nonneg_left hwA ?_)
      have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * r by positivity)
      positivity
  have hcont : ContinuousOn (fun z : Vec d × ℝ => P z.2 z.1 y - (c + correctedAffine S a ξ z.1))
      (ball x r ×ˢ Icc t (t + δ)) := by
    refine ContinuousOn.sub ?_ (continuous_const.add
      ((continuous_correctedAffine S a hφc ξ).comp continuous_fst)).continuousOn
    refine hP.continuousOn.comp (Continuous.continuousOn
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))) fun z hz => ?_
    exact ⟨show 0 < z.2 from ht.trans_le hz.2.1, mem_univ _⟩
  have key := slice_vectorRms_le_of_ae
    (v := fun z : Vec d × ℝ => P z.2 z.1 y - (c + correctedAffine S a ξ z.1))
    (Dv := fun z : Vec d × ℝ => DxP z.2 z.1 y - correctedAffineGrad S a ξ z.1)
    (isOpen_ball x r) (volume_ball_pos x hr).ne' (volume_ball_lt_top x r).ne hδ hm hcont
    (hslg t ht) hae
  exact ⟨key.1, key.2⟩

/-! ## The slope `∇P̄(t, x - y) - ξ`: the affine lower bound and the triangle inequality -/

/-- The restriction of the volume to `Q_r(t₀, x)` is the product of its restrictions. -/
theorem volume_restrict_backwardCylinder (x : Vec d) (t₀ r : ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (backwardCylinder x t₀ r) =
      (volume.restrict (ball x r)).prod (volume.restrict (Ioo (t₀ - r ^ 2) t₀)) := by
  unfold backwardCylinder
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- **A time-independent function on `Q_r(t₀, x)`**: its normalized `L²(Q_r(t₀,x))` norm is its
normalized `L²(B_r(x))` norm. -/
theorem scalarRms_backwardCylinder_fst (x : Vec d) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (h : Vec d → ℝ) :
    scalarRms volume (backwardCylinder x t₀ r) (fun z => h z.1) =
      scalarRms volume (ball x r) h := by
  unfold scalarRms
  congr 1
  have hI : volume.real (Ioo (t₀ - r ^ 2) t₀) = r ^ 2 := by
    rw [Real.volume_real_Ioo_of_le (by nlinarith)]
    ring
  have hQ : volume.real (backwardCylinder x t₀ r) = volume.real (ball x r) * r ^ 2 := by
    unfold backwardCylinder
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hI]
  have hint : ∫ z in backwardCylinder x t₀ r, h z.1 ^ 2 = r ^ 2 * ∫ w in ball x r, h w ^ 2 := by
    rw [volume_restrict_backwardCylinder, integral_fun_fst (fun w => h w ^ 2),
      measureReal_restrict_apply_univ, hI, smul_eq_mul]
  have hB := volume_real_ball_pos x hr
  rw [setAverage_eq, setAverage_eq, hQ, hint, smul_eq_mul, smul_eq_mul]
  field_simp

/-- A function in `L²(B_r(x))`, as a time-independent function, is in `L²(Q_r(t₀, x))`. -/
theorem memLp_backwardCylinder_fst {x : Vec d} {t₀ r : ℝ} {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (ball x r))) :
    MemLp (fun z : Vec d × ℝ => h z.1) 2 (volume.restrict (backwardCylinder x t₀ r)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (t₀ - r ^ 2) t₀)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [volume_restrict_backwardCylinder]
  exact hh.comp_fst _

/-- **The slope of an affine function from its normalized norm on `Q_r(t₀, x)`**:
`r |η| ≤ 2^{d+1} ‖b + η · (z - x)‖_{L̲²(Q_r(t₀,x))}`. -/
theorem mul_euclideanNorm_le_scalarRms_affine_backwardCylinder {r : ℝ} (hr : 0 < r)
    (x : Vec d) (t₀ b : ℝ) (η : Vec d) :
    r * euclideanNorm η ≤
      2 * 2 ^ d * scalarRms volume (backwardCylinder x t₀ r) (fun z => b + dot η (z.1 - x)) := by
  have h := euclideanNorm_le_scalarRms_affine_cylinder hr b η
  rw [← scalarRms_cylinder_translate x t₀ r]
  have e : (fun z : Vec d × ℝ => b + dot η ((spaceTimeShift x t₀ z).1 - x)) =
      fun p => b + dot η p.1 := by
    funext p
    simp only [spaceTimeShift, add_sub_cancel_left]
  rw [e]
  calc r * euclideanNorm η ≤ r * (2 * 2 ^ d / r *
        scalarRms volume (parabolicCylinder d r) (fun p => b + dot η p.1)) :=
        mul_le_mul_of_nonneg_left h hr.le
    _ = _ := by field_simp

/-- **The triangle inequality for an affine function** on `Q_r(t₀, x)`: if
`b + η · (z - x) = f(z) + g(z)` there, with `f ∈ L²` and `|g| ≤ M`, then
`r |η| ≤ 2^{d+1} (‖f‖_{L̲²(Q_r(t₀,x))} + M)`. -/
theorem mul_euclideanNorm_le_of_affine_eq_add {r : ℝ} (hr : 0 < r) {x : Vec d} {t₀ b M : ℝ}
    {η : Vec d} {f g : Vec d × ℝ → ℝ} (hM : 0 ≤ M)
    (hf : MemLp f 2 (volume.restrict (backwardCylinder x t₀ r)))
    (hg : ∀ z ∈ backwardCylinder x t₀ r, |g z| ≤ M)
    (hfg : ∀ z ∈ backwardCylinder x t₀ r, b + dot η (z.1 - x) = f z + g z) :
    r * euclideanNorm η ≤ 2 * 2 ^ d * (scalarRms volume (backwardCylinder x t₀ r) f + M) := by
  have hQ := measurableSet_backwardCylinder x t₀ r
  have hfin : volume (backwardCylinder x t₀ r) ≠ ⊤ :=
    volume_ball_prod_ne_top x r (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (backwardCylinder x t₀ r)) :=
    isFiniteMeasure_restrict.2 hfin
  have hcont : Continuous (fun z : Vec d × ℝ => b + dot η (z.1 - x)) :=
    (continuous_affine_dot b η).comp (continuous_fst.sub continuous_const)
  have haff : MemLp (fun z : Vec d × ℝ => b + dot η (z.1 - x)) 2
      (volume.restrict (backwardCylinder x t₀ r)) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable (|b| + euclideanNorm η * r)
      ((ae_restrict_iff' hQ).2 (ae_of_all _ fun z hz => ?_))
    have hz : euclideanNorm (z.1 - x) < r := hz.1
    rw [Real.norm_eq_abs]
    have h2 := (abs_dot_le_euclideanNorm_mul η (z.1 - x)).trans
      (mul_le_mul_of_nonneg_left hz.le (Real.sqrt_nonneg _))
    linarith [abs_add_le b (dot η (z.1 - x))]
  have hgm : MemLp g 2 (volume.restrict (backwardCylinder x t₀ r)) := by
    refine (haff.sub hf).ae_eq ((ae_restrict_iff' hQ).2 (ae_of_all _ fun z hz => ?_))
    show b + dot η (z.1 - x) - f z = g z
    rw [hfg z hz]
    ring
  have h1 := mul_euclideanNorm_le_scalarRms_affine_backwardCylinder hr x t₀ b η
  rw [scalarRms_congr_on hQ hfg] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [scalarRms_add_le_of_memLp hf hgm, scalarRms_le_of_abs_le (μ := volume) hM hg]

/-- **The comparison of `∇P̄` with `ξ`** (AKM 21310-21340): on `Q_r(t₀, x)`, the function
`P̄(t, x - y) + q · (z - x) - (c + ℓ_ξ + φ_ξ - ∑ₖ ξₖ (φ_{e_k})_{B_r(x)})` is the sum of the
`L²` part `P - (c + ℓ_ξ + φ_ξ) + (φ_ξ - ∑ₖ ξₖ (φ_{e_k})_{B_r(x)})` (bounded in `L̲²` by (8.93) and
the `L²` oscillation (3.85) of the correctors, `‖φ_{e_k} - (φ_{e_k})_{B_r(x)}‖_{L̲²(B_r(x))} ≤ O`)
and of the bounded part: the Taylor remainder of `P̄` at `(t, x - y)` (`|·| ≤ T`) and `P̄ - P`
(`|·| ≤ B`, by (8.70)); so `r |q - ξ| ≤ 2^{d+1} (A + T + B + ∑ₖ |ξₖ| O)`. -/
theorem mul_euclideanNorm_slope_sub_le {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {Pbar : ℝ → Vec d → ℝ} {x y q ξ : Vec d} {t t₀ r c A T B O : ℝ} (hr : 0 < r)
    (hT0 : 0 ≤ T) (hB0 : 0 ≤ B)
    (hmem : MemLp (fun z : Vec d × ℝ => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) 2
      (volume.restrict (backwardCylinder x t₀ r)))
    (h93 : scalarRms volume (backwardCylinder x t₀ r)
      (fun z => P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) ≤ A)
    (hT : ∀ z ∈ backwardCylinder x t₀ r,
      |Pbar t (x - y) + dot q (z.1 - x) - Pbar z.2 (z.1 - y)| ≤ T)
    (hB : ∀ z ∈ backwardCylinder x t₀ r, |Pbar z.2 (z.1 - y) - P z.2 z.1 y| ≤ B)
    (hφm : ∀ k : Fin d, MemLp ((S.corrector (unitVector k)).potential a) 2
      (volume.restrict (ball x r)))
    (hosc : ∀ k : Fin d, scalarRms volume (ball x r)
      (fun w => (S.corrector (unitVector k)).potential a w -
        ⨍ v in ball x r, (S.corrector (unitVector k)).potential a v) ≤ O) :
    r * euclideanNorm (q - ξ) ≤ 2 * 2 ^ d * (A + (T + B + (∑ k, |ξ k|) * O)) := by
  set m : Fin d → ℝ := fun k => ⨍ v in ball x r, (S.corrector (unitVector k)).potential a v
    with hm
  have hfin : volume (ball x r) ≠ ⊤ := (volume_ball_lt_top x r).ne
  have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.2 hfin
  have hφk : ∀ k : Fin d, MemLp (fun w => (S.corrector (unitVector k)).potential a w - m k) 2
      (volume.restrict (ball x r)) := fun k => (hφm k).sub (memLp_const _)
  set F : Vec d → ℝ := fun w => ∑ k, ξ k * ((S.corrector (unitVector k)).potential a w - m k)
    with hF
  have hFm : MemLp F 2 (volume.restrict (ball x r)) :=
    memLp_finsetSum _ fun k _ => (hφk k).const_mul (ξ k)
  have hFr : scalarRms volume (ball x r) F ≤ (∑ k, |ξ k|) * O := by
    refine (scalarRms_finset_sum_le Finset.univ hφk ξ).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hosc k) (abs_nonneg _)
  have hf : MemLp (fun z : Vec d × ℝ =>
      (P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) + F z.1) 2
      (volume.restrict (backwardCylinder x t₀ r)) := hmem.add (memLp_backwardCylinder_fst hFm)
  have hfr : scalarRms volume (backwardCylinder x t₀ r)
      (fun z => (P z.2 z.1 y - (c + correctedAffine S a ξ z.1)) + F z.1) ≤
        A + (∑ k, |ξ k|) * O := by
    refine (scalarRms_add_le_of_memLp hmem (memLp_backwardCylinder_fst hFm)).trans ?_
    rw [scalarRms_backwardCylinder_fst x t₀ hr F]
    linarith
  have h := mul_euclideanNorm_le_of_affine_eq_add
    (b := Pbar t (x - y) - c - dot ξ x - ∑ k, ξ k * m k)
    (η := q - ξ) (g := fun z => (Pbar t (x - y) + dot q (z.1 - x) - Pbar z.2 (z.1 - y)) +
      (Pbar z.2 (z.1 - y) - P z.2 z.1 y)) hr (add_nonneg hT0 hB0) hf
    (fun z hz => (abs_add_le _ _).trans (add_le_add (hT z hz) (hB z hz)))
    (fun z _ => by
      have hd : dot (q - ξ) (z.1 - x) = dot q (z.1 - x) - dot ξ z.1 + dot ξ x := by
        unfold dot
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      have hs : F z.1 =
          ∑ k, ξ k * (S.corrector (unitVector k)).potential a z.1 - ∑ k, ξ k * m k := by
        rw [hF, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hd, hs]
      simp only [correctedAffine]
      ring)
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **(8.93), (8.94) and the comparison of `∇P̄` with `ξ`** (AKM 21283-21340), for one
realization: under the hypotheses of `green_corrected_slice`, the `L²` oscillation (3.85) of the
correctors at `x` above `X` (`CorrectorL2Above`, Lemma 3.17), a Taylor bound
`|P̄(t, x - y) + q · (z - x) - P̄(s, z - y)| ≤ T r²` on `Q_r(t + δ, x)` and a bound
`|P̄(s, z - y) - P(s, z, y)| ≤ B` on `Q_{√t/8}(t + δ, x)` (from (8.70)), there are `ξ, c` with,
for every `r ∈ [X, √t/8]`, (8.94) and
`r |q - ξ| ≤ 2^{d+1} (C₁ (2r/√t)² M + T r² + B + ∑ₖ |ξₖ| K r^{1-θ})`. -/
theorem green_corrected_slope {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
    {DxP DyP : ℝ → Vec d → Vec d → Vec d} {CA : ℝ → ℝ} {Pbar : ℝ → Vec d → ℝ}
    {C₁ C81 C82 X α α₁ ε t δ T B θ K : ℝ} {x y q : Vec d}
    (h81 : CentredLemma81 d Λ C81) (h82 : CentredLemma82 d Λ C82)
    (hC81 : 0 ≤ C81) (hC82 : 0 ≤ C82) (hC₁ : 0 ≤ C₁) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hDx : ∀ τ : ℝ, 0 < τ → HasWeakGradient univ (fun w => P τ w y) (fun w => DxP τ w y))
    (hNA : IsNashAronsonBounded Λ P CA) (hCA : 0 ≤ CA α₁)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hφg : ∀ k : Fin d, HasWeakGradient univ ((S.corrector (unitVector k)).potential a)
      ((S.corrector (unitVector k)).grad a))
    (hC11 : CaloricC11At S a X C₁ x) (hα : 0 ≤ α) (hα₁ : 0 < α₁) (hα₁Λ : α₁ < Λ⁻¹) (hε : 0 < ε)
    (hεα : α * (1 + ε) ^ 2 ≤ α₁) (ht : 0 < t) (hX : 0 < X) (hXt : X ≤ Real.sqrt t / 8)
    (hδ : 0 < δ) (hδt : δ ≤ ε * t) (hδX : δ ≤ X ^ 2) (hT0 : 0 ≤ T) (hB0 : 0 ≤ B)
    (hosc : CorrectorL2Above (fun e => (S.corrector e).potential a) x X θ K)
    (hT : ∀ r : ℝ, X ≤ r → r ≤ Real.sqrt t / 8 → ∀ z ∈ backwardCylinder x (t + δ) r,
      |Pbar t (x - y) + dot q (z.1 - x) - Pbar z.2 (z.1 - y)| ≤ T * r ^ 2)
    (hB : ∀ z ∈ backwardCylinder x (t + δ) (Real.sqrt t / 8),
      |Pbar z.2 (z.1 - y) - P z.2 z.1 y| ≤ B) :
    ∃ ξ : Vec d, ∀ r : ℝ, X ≤ r → r ≤ Real.sqrt t / 8 →
      ((∀ i, MemLp (fun w => (DxP t w y - correctedAffineGrad S a ξ w) i) 2
        (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun w => DxP t w y - correctedAffineGrad S a ξ w) ≤
        C82 * (C81 * (2 * r)⁻¹ * (C₁ * (2 * (2 * r) / (Real.sqrt t / 2)) ^ 2 *
          (CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y))))) ∧
      r * euclideanNorm (q - ξ) ≤ 2 * 2 ^ d *
        (C₁ * (r / (Real.sqrt t / 2)) ^ 2 *
            (CA α₁ * envelopeConst d α ε * gaussianDecay α t (x - y)) +
          (T * r ^ 2 + B + (∑ k, |ξ k|) * (K * r ^ (1 - θ)))) := by
  obtain ⟨ξ, c, h⟩ := green_corrected_slice S h81 h82 hC81 hC82 hC₁ hP hDx hNA hCA hφc hφg hC11
    hα hα₁ hα₁Λ hε hεα ht hX hXt hδ hδt hδX
  refine ⟨ξ, fun r hr1 hr2 => ?_⟩
  obtain ⟨hmem, h93, h94m, h94⟩ := h r hr1 hr2
  have hr : 0 < r := hX.trans_le hr1
  have hQ : backwardCylinder x (t + δ) r ⊆ backwardCylinder x (t + δ) (Real.sqrt t / 8) :=
    fun z hz => ⟨ball_subset_ball_t815 hr2 hz.1,
      ⟨by have := pow_le_pow_left₀ hr.le hr2 2; linarith [hz.2.1], hz.2.2⟩⟩
  refine ⟨⟨h94m, h94⟩, mul_euclideanNorm_slope_sub_le S hr (by positivity) hB0 hmem h93
    (hT r hr1 hr2) (fun z hz => hB z (hQ hz)) (fun k => (hosc r hr1 k).1)
    fun k => (hosc r hr1 k).2⟩

end QSH
