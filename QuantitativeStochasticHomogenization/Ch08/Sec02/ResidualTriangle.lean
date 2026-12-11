import QuantitativeStochasticHomogenization.Ch08.Sec02.ResidualRepresentative

/-!
# Section 8.2: the triangle inequality of the residual norm

Armstrong–Kuusi–Mourrat, Section 8.2, proof of Lemma 8.5, the time derivative (AKM 19346-19351):
`‖∂ₜz‖ ≤ ‖(∂ₜ - ∇·a^ε∇)z‖ + ‖∇·a^ε∇z‖` in `L²(I; H⁻¹(U))`, and
`‖(∂ₜ - ∇·a^ε∇)z‖ = ‖(∂ₜ - ∇·a^ε∇)w^ε‖` for `z = u^ε - w^ε` by the equation of `u^ε`.

Filled gap: the print uses the triangle inequality of the norm of `L²(I; H⁻¹(U))` and the identity
of the residuals without comment; for the library's `parabolicResidualNorm` (an infimum over the
fields `F` with `∂ₜv - ∇·Φ = ∇·F`) they are proved here.

* **The triangle inequality at a fixed time** (`negativeSobolevOneNorm_add_le_of_integrableOn`):
  `‖∇·(F + G)‖_{H̲⁻¹(U)} ≤ ‖∇·F‖_{H̲⁻¹(U)} + ‖∇·G‖_{H̲⁻¹(U)}` for `G ∈ L¹(U)` and any `F`.
* **Minkowski's inequality in time** (`timeMeanL2_add_le_of_aemeasurable_left`), for the lower
  integral in time, when one of the two functions is measurable (no measurability in time of the
  `H̲⁻¹(U)` norm of `F` is needed).
* **The triangle inequality of the residual norm** (`parabolicResidualNorm_le_add_timeMeanL2`,
  `parabolicResidualNorm_add_le`): `‖∂ₜv - ∇·Φ‖ ≤ ‖∇·X‖ + ‖∂ₜv - ∇·(Φ + X)‖`, adding admissible
  fields; with `X ∈ L²`, `‖∇·X‖_{L̲²(I; H̲⁻¹(U))} ≤ ‖X‖_{L̲²(U × I)}`.
* **The residual of a difference** (`parabolicResidualNorm_sub_eq`): if `∂ₜu = ∇·G` then
  `‖∂ₜ(u - w) - ∇·(G - Ψ)‖ = ‖∂ₜw - ∇·Ψ‖`, negating admissible fields.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The triangle inequality at a fixed time -/

/-- The pairing of `∇·(-F)` is minus the pairing of `∇·F`. -/
theorem distributionPairing_zero_neg (U : Set (Vec d)) (F : Vec d → Vec d) (ψ : Vec d → ℝ) :
    distributionPairing U (fun _ => 0) (fun x => -F x) ψ =
      -distributionPairing U (fun _ => 0) F ψ := by
  simp only [distributionPairing, setAverage_eq, smul_eq_mul]
  rw [← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- `‖∇·(-F)‖_{W̲^{-1,s}(U)} = ‖∇·F‖_{W̲^{-1,s}(U)}`. -/
theorem negativeSobolevOneNorm_zero_neg (s : ℝ) (U : Set (Vec d)) (F : Vec d → Vec d) :
    negativeSobolevOneNorm s U (fun _ => 0) (fun x => -F x) =
      negativeSobolevOneNorm s U (fun _ => 0) F := by
  unfold negativeSobolevOneNorm
  refine iSup_congr fun ψ => ?_
  rw [distributionPairing_zero_neg, abs_neg]

/-- **The triangle inequality of the `W̲^{-1,s}(U)` norm**,
`‖∇·(F + G)‖ ≤ ‖∇·F‖ + ‖∇·G‖`, for `G` integrable on `U` and any `F`: for a test `ψ`, either
`F · ∇ψ` is integrable on `U` and the pairing splits, or it is not, and neither is
`(F + G) · ∇ψ`, whose pairing is then `0`. -/
theorem negativeSobolevOneNorm_add_le_of_integrableOn {U : Set (Vec d)} {s : ℝ}
    {F G : Vec d → Vec d} (hG : ∀ i, IntegrableOn (fun x => G x i) U) :
    negativeSobolevOneNorm s U (fun _ => 0) (fun x => F x + G x) ≤
      negativeSobolevOneNorm s U (fun _ => 0) F + negativeSobolevOneNorm s U (fun _ => 0) G := by
  refine iSup_le fun ψ => ?_
  obtain ⟨ψ, htest, hT⟩ := ψ
  let φ : PDE.WeakTestFunction U := ⟨ψ, htest.1, htest.2.1, htest.2.2⟩
  have hGi := integrableOn_distributionPairing_integrand (f := fun _ => 0) integrableOn_zero hG φ
  have hpt : ∀ x, (fun _ => (0 : ℝ)) x * ψ x - dot (F x + G x) (gradient ψ x) =
      ((fun _ => (0 : ℝ)) x * ψ x - dot (F x) (gradient ψ x)) +
        ((fun _ => (0 : ℝ)) x * ψ x - dot (G x) (gradient ψ x)) := by
    intro x
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have hF1 : ENNReal.ofReal |distributionPairing U (fun _ => 0) F ψ| ≤
      negativeSobolevOneNorm s U (fun _ => 0) F :=
    le_iSup (fun ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧
      sobolevOneTestNorm (ENNReal.ofReal (s / (s - 1))) U ψ ≤ 1} =>
        ENNReal.ofReal |distributionPairing U (fun _ => 0) F ψ.1|) ⟨ψ, htest, hT⟩
  have hG1 : ENNReal.ofReal |distributionPairing U (fun _ => 0) G ψ| ≤
      negativeSobolevOneNorm s U (fun _ => 0) G :=
    le_iSup (fun ψ : {ψ : Vec d → ℝ // IsSpatialTest U ψ ∧
      sobolevOneTestNorm (ENNReal.ofReal (s / (s - 1))) U ψ ≤ 1} =>
        ENNReal.ofReal |distributionPairing U (fun _ => 0) G ψ.1|) ⟨ψ, htest, hT⟩
  show ENNReal.ofReal |distributionPairing U (fun _ => 0) (fun x => F x + G x) ψ| ≤ _
  by_cases hFi : IntegrableOn (fun x => (fun _ => (0 : ℝ)) x * ψ x - dot (F x) (gradient ψ x)) U
  · have hsplit : distributionPairing U (fun _ => 0) (fun x => F x + G x) ψ =
        distributionPairing U (fun _ => 0) F ψ + distributionPairing U (fun _ => 0) G ψ := by
      simp only [distributionPairing, setAverage_eq, smul_eq_mul]
      rw [← mul_add, ← integral_add hFi hGi]
      exact congrArg _ (integral_congr_ae (Eventually.of_forall hpt))
    rw [hsplit]
    calc ENNReal.ofReal |distributionPairing U (fun _ => 0) F ψ +
          distributionPairing U (fun _ => 0) G ψ|
        ≤ ENNReal.ofReal (|distributionPairing U (fun _ => 0) F ψ| +
            |distributionPairing U (fun _ => 0) G ψ|) :=
          ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |distributionPairing U (fun _ => 0) F ψ| +
            ENNReal.ofReal |distributionPairing U (fun _ => 0) G ψ| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add hF1 hG1
  · have hFGi : ¬ IntegrableOn (fun x => (fun _ => (0 : ℝ)) x * ψ x -
        dot (F x + G x) (gradient ψ x)) U := by
      intro h
      refine hFi ((h.sub hGi).congr (Eventually.of_forall fun x => ?_))
      have := hpt x
      simp only [Pi.sub_apply] at this ⊢
      linarith
    have h0 : distributionPairing U (fun _ => 0) (fun x => F x + G x) ψ = 0 := by
      simp only [distributionPairing, setAverage_eq, smul_eq_mul]
      rw [integral_undef hFGi, mul_zero]
    rw [h0, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

/-! ## Minkowski's inequality in time, one function measurable -/

/-- **Minkowski's inequality for `timeMeanL2`** when only the first function is measurable:
`(⨍_I (h₁ + h₂)²)^{1/2} ≤ (⨍_I h₁²)^{1/2} + (⨍_I h₂²)^{1/2}`, with the lower integral in time.
A measurable `ψ ≤ (h₁ + h₂)²` with the same integral gives the measurable
`k = ψ^{1/2} - h₁ ≤ h₂`, and Minkowski's inequality applies to `h₁` and `k`. -/
theorem timeMeanL2_add_le_of_aemeasurable_left {I : Set ℝ} {h₁ h₂ : ℝ → ℝ≥0∞}
    (h₁m : AEMeasurable h₁ (volume.restrict I)) :
    timeMeanL2 I (fun t => h₁ t + h₂ t) ≤ timeMeanL2 I h₁ + timeMeanL2 I h₂ := by
  obtain ⟨ψ, hψm, hψle, hψeq⟩ :=
    exists_measurable_le_lintegral_eq (volume.restrict I) (fun t => (h₁ t + h₂ t) ^ 2)
  set s : ℝ → ℝ≥0∞ := fun t => ψ t ^ (1 / 2 : ℝ) with hs
  have hs2 : ∀ t, s t ^ 2 = ψ t := by
    intro t
    rw [hs, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsle : ∀ t, s t ≤ h₁ t + h₂ t := by
    intro t
    have h1 : s t ≤ ((h₁ t + h₂ t) ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (hψle t) (by norm_num)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
      norm_num, ENNReal.rpow_one] at h1
  set g := h₁m.mk h₁ with hg
  have hgm : Measurable g := h₁m.measurable_mk
  have hge : h₁ =ᵐ[volume.restrict I] g := h₁m.ae_eq_mk
  set k : ℝ → ℝ≥0∞ := fun t => s t - g t with hk
  have hsm : Measurable s := hψm.pow_const _
  have hkm : Measurable k := hsm.sub hgm
  have e1 : timeMeanL2 I (fun t => h₁ t + h₂ t) = timeMeanL2 I s := by
    unfold timeMeanL2
    congr 2
    rw [hψeq]
    exact lintegral_congr fun t => (hs2 t).symm
  have e2 : timeMeanL2 I g ≤ timeMeanL2 I h₁ :=
    timeMeanL2_mono_ae (hge.mono fun t ht => ht.symm.le)
  have e3 : timeMeanL2 I k ≤ timeMeanL2 I h₂ := by
    refine timeMeanL2_mono_ae (hge.mono fun t ht => ?_)
    rw [hk]
    refine tsub_le_iff_left.mpr ?_
    rw [← ht]
    exact hsle t
  calc timeMeanL2 I (fun t => h₁ t + h₂ t)
      = timeMeanL2 I s := e1
    _ ≤ timeMeanL2 I (fun t => g t + k t) :=
        timeMeanL2_mono_ae (Eventually.of_forall fun t => le_add_tsub)
    _ ≤ timeMeanL2 I g + timeMeanL2 I k :=
        timeMeanL2_add_le hgm.aemeasurable hkm.aemeasurable
    _ ≤ timeMeanL2 I h₁ + timeMeanL2 I h₂ := add_le_add e2 e3

/-! ## The triangle inequality of the residual norm -/

/-- **The triangle inequality of `L̲²(I; H̲⁻¹(U))`** with a measurable bound for one term: if
`X(·, t)` is integrable on `U` and `‖∇·X(·, t)‖_{H̲⁻¹(U)} ≤ h(t)` at almost every time, with `h`
measurable, then `‖∇·(X + F)‖_{L̲²(I; H̲⁻¹(U))} ≤ (⨍_I h²)^{1/2} + ‖∇·F‖_{L̲²(I; H̲⁻¹(U))}`. -/
theorem timeNegativeSobolevNorm_add_le {I : Set ℝ} {U : Set (Vec d)} {X F : Vec d × ℝ → Vec d}
    {h : ℝ → ℝ≥0∞} (hm : AEMeasurable h (volume.restrict I))
    (hXi : ∀ᵐ t ∂(volume.restrict I), ∀ i, IntegrableOn (fun x => X (x, t) i) U)
    (hXh : ∀ᵐ t ∂(volume.restrict I),
      negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => X (x, t)) ≤ h t) :
    timeNegativeSobolevNorm I U (fun q => X q + F q) ≤
      timeMeanL2 I h + timeNegativeSobolevNorm I U F := by
  rw [timeNegativeSobolevNorm_eq_timeMeanL2, timeNegativeSobolevNorm_eq_timeMeanL2]
  refine (timeMeanL2_mono_ae ?_).trans (timeMeanL2_add_le_of_aemeasurable_left hm)
  filter_upwards [hXi, hXh] with t hti hth
  calc negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => X (x, t) + F (x, t))
      = negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => F (x, t) + X (x, t)) := by
        simp only [add_comm]
    _ ≤ negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => F (x, t)) +
          negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => X (x, t)) :=
        negativeSobolevOneNorm_add_le_of_integrableOn hti
    _ ≤ h t + negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => F (x, t)) := by
        rw [add_comm]
        exact add_le_add hth le_rfl

/-- Filled gap (the triangle inequality of the norm of `L²(I; H⁻¹(U))`, used without comment at
AKM 19349). **The triangle inequality of the residual norm**:
`‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))} ≤ ‖∇·X‖_{L̲²(I; H̲⁻¹(U))} + ‖∂ₜv - ∇·(Φ + X)‖_{L̲²(I; H̲⁻¹(U))}`,
with a measurable bound `h(t)` of `‖∇·X(·, t)‖_{H̲⁻¹(U)}`: a field `F` admissible for `(v, Φ + X)`
gives the field `X + F` admissible for `(v, Φ)` (admissible fields add), and
`timeNegativeSobolevNorm_add_le` bounds its norm. -/
theorem parabolicResidualNorm_le_add_timeMeanL2 {U : Set (Vec d)} {I : Set ℝ}
    {v : Vec d × ℝ → ℝ} {Φ X : Vec d × ℝ → Vec d} {h : ℝ → ℝ≥0∞}
    (hm : AEMeasurable h (volume.restrict I))
    (hXi : ∀ᵐ t ∂(volume.restrict I), ∀ i, IntegrableOn (fun x => X (x, t) i) U)
    (hXh : ∀ᵐ t ∂(volume.restrict I),
      negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => X (x, t)) ≤ h t) :
    parabolicResidualNorm U I v Φ ≤
      timeMeanL2 I h + parabolicResidualNorm U I v (fun q => Φ q + X q) := by
  have key : ∀ F : Vec d × ℝ → Vec d,
      HasTimeDerivativeDivergence U I v (fun z => (Φ z + X z) + F z) →
      parabolicResidualNorm U I v Φ ≤ timeMeanL2 I h + timeNegativeSobolevNorm I U F := by
    intro F hF
    have hF' : HasTimeDerivativeDivergence U I v (fun z => Φ z + (X z + F z)) := by
      simpa only [add_assoc] using hF
    exact (parabolicResidualNorm_le hF').trans (timeNegativeSobolevNorm_add_le hm hXi hXh)
  show _ ≤ _ + ⨅ (F : Vec d × ℝ → Vec d)
    (_ : HasTimeDerivativeDivergence U I v (fun z => (Φ z + X z) + F z)),
      timeNegativeSobolevNorm I U F
  rw [ENNReal.add_iInf]
  refine le_iInf fun F => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf (key F)

/-- Filled gap (AKM 19349). **The triangle inequality of the residual norm with `X ∈ L²`**:
`‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))} ≤ ‖X‖_{L̲²(U × I)} + ‖∂ₜv - ∇·(Φ + X)‖_{L̲²(I; H̲⁻¹(U))}`, from
`parabolicResidualNorm_le_add_timeMeanL2` with the bound
`‖∇·X(·, t)‖_{H̲⁻¹(U)} ≤ ‖X(·, t)‖_{L̲²(U)}` at almost every time (`negativeSobolevOneNorm_two_zero_le`) and Fubini
(`timeMeanL2_eLpMeanNormOn_eq`). -/
theorem parabolicResidualNorm_add_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {I : Set ℝ} {v : Vec d × ℝ → ℝ} {Φ X : Vec d × ℝ → Vec d}
    (hX : ∀ i, MemLp (fun q => X q i) 2 (volume.restrict (U ×ˢ I))) :
    parabolicResidualNorm U I v Φ ≤
      spaceTimeMeanLpNorm (U ×ˢ I) 2 (fun q => euclideanNorm (X q)) +
        parabolicResidualNorm U I v (fun q => Φ q + X q) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hslice : ∀ᵐ t ∂(volume.restrict I),
      ∀ i, MemLp (fun x => X (x, t) i) 2 (volume.restrict U) := by
    rw [ae_all_iff]
    intro i
    exact ae_memLp_parSlice_of_memLp (hX i)
  have hint : Integrable (fun q => euclideanSq (X q)) (volume.restrict (U ×ˢ I)) := by
    unfold euclideanSq dot
    exact integrable_finsetSum _ fun i _ => (hX i).integrable_mul (hX i)
  have hmeas : AEStronglyMeasurable (fun q => euclideanNorm (X q))
      (volume.restrict (U ×ˢ I)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable
  obtain ⟨hm, heq⟩ := timeMeanL2_eLpMeanNormOn_eq hU0 hUt hmeas
  rw [← heq]
  refine parabolicResidualNorm_le_add_timeMeanL2 hm ?_ ?_
  · filter_upwards [hslice] with t ht i
    exact (ht i).integrable one_le_two
  · filter_upwards [hslice] with t ht
    exact negativeSobolevOneNorm_two_zero_le hU0 ht

/-! ## The residual of a difference -/

/-- **The difference of two weak equations**: if `∂ₜv₁ = ∇·G₁` and `∂ₜv₂ = ∇·G₂` weakly in
`I × U`, then `∂ₜ(v₁ - v₂) = ∇·(G₁ - G₂)`. -/
theorem hasTimeDerivativeDivergence_sub {U : Set (Vec d)} {I : Set ℝ} {v₁ v₂ : Vec d × ℝ → ℝ}
    {G₁ G₂ : Vec d × ℝ → Vec d} (h₁ : HasTimeDerivativeDivergence U I v₁ G₁)
    (h₂ : HasTimeDerivativeDivergence U I v₂ G₂) :
    HasTimeDerivativeDivergence U I (fun q => v₁ q - v₂ q) (fun q => G₁ q - G₂ q) := by
  intro φ
  obtain ⟨i1, e1⟩ := h₁ φ
  obtain ⟨i2, e2⟩ := h₂ φ
  have hpt : ∀ q, -((v₁ q - v₂ q) * PDE.parTimeDeriv φ.toFun q) +
        dot (G₁ q - G₂ q) (PDE.parSpaceGrad φ.toFun q) =
      (-(v₁ q * PDE.parTimeDeriv φ.toFun q) + dot (G₁ q) (PDE.parSpaceGrad φ.toFun q)) -
        (-(v₂ q * PDE.parTimeDeriv φ.toFun q) + dot (G₂ q) (PDE.parSpaceGrad φ.toFun q)) := by
    intro q
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have h5 := integral_sub i1 i2
  rw [e1, e2, sub_zero] at h5
  exact ⟨Integrable.congr (i1.sub i2) (Eventually.of_forall fun q => (hpt q).symm),
    (integral_congr_ae (Eventually.of_forall hpt)).trans h5⟩

/-- `‖∇·(-F)‖_{L̲²(I; H̲⁻¹(U))} = ‖∇·F‖_{L̲²(I; H̲⁻¹(U))}`. -/
theorem timeNegativeSobolevNorm_neg (I : Set ℝ) (U : Set (Vec d)) (F : Vec d × ℝ → Vec d) :
    timeNegativeSobolevNorm I U (fun q => -F q) = timeNegativeSobolevNorm I U F := by
  unfold timeNegativeSobolevNorm
  simp only [negativeSobolevOneNorm_zero_neg 2 U (fun x => F (x, _))]

/-- One inequality of `parabolicResidualNorm_sub_eq`: a field `F` admissible for `(w, Ψ)` gives
the admissible field `-F` for `(u - w, G - Ψ)`. -/
private theorem parabolicResidualNorm_sub_le {U : Set (Vec d)} {I : Set ℝ}
    {u w : Vec d × ℝ → ℝ} {G Ψ : Vec d × ℝ → Vec d} (hu : HasTimeDerivativeDivergence U I u G) :
    parabolicResidualNorm U I (fun q => u q - w q) (fun q => G q - Ψ q) ≤
      parabolicResidualNorm U I w Ψ := by
  refine le_iInf₂ fun F hF => ?_
  have h := hasTimeDerivativeDivergence_sub hu hF
  have e : (fun q => G q - (Ψ q + F q)) = fun q => (G q - Ψ q) + -F q := by
    funext q
    abel
  rw [e] at h
  exact (parabolicResidualNorm_le h).trans (timeNegativeSobolevNorm_neg I U F).le

/-- Filled gap (AKM 19349-19350, "the residual of `z` is minus that of `w^ε`"). **The residual
of a difference**: if `∂ₜu = ∇·G` weakly in `I × U`, then
`‖∂ₜ(u - w) - ∇·(G - Ψ)‖_{L̲²(I; H̲⁻¹(U))} = ‖∂ₜw - ∇·Ψ‖_{L̲²(I; H̲⁻¹(U))}`: an admissible field of
either side, negated, is admissible for the other (`hasTimeDerivativeDivergence_sub`), with the
same norm (`timeNegativeSobolevNorm_neg`). With `u = u^ε`, `G = a^ε∇u^ε`, `Ψ = a^ε∇w^ε`:
`‖(∂ₜ - ∇·a^ε∇)(u^ε - w^ε)‖ = ‖(∂ₜ - ∇·a^ε∇)w^ε‖`. -/
theorem parabolicResidualNorm_sub_eq {U : Set (Vec d)} {I : Set ℝ} {u w : Vec d × ℝ → ℝ}
    {G Ψ : Vec d × ℝ → Vec d} (hu : HasTimeDerivativeDivergence U I u G) :
    parabolicResidualNorm U I (fun q => u q - w q) (fun q => G q - Ψ q) =
      parabolicResidualNorm U I w Ψ := by
  refine le_antisymm (parabolicResidualNorm_sub_le hu) ?_
  have h := parabolicResidualNorm_sub_le (w := fun q => u q - w q)
    (Ψ := fun q => G q - Ψ q) hu
  have e1 : (fun q => u q - (u q - w q)) = w := by
    funext q
    ring
  have e2 : (fun q => G q - (G q - Ψ q)) = Ψ := by
    funext q
    abel
  rwa [e1, e2] at h

end QSH
