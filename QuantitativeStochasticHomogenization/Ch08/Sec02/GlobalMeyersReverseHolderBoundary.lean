import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersReverseHolder

/-!
# Section 8.2, (8.17): the reverse Hölder inequality at the boundary

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19157).

Filled gap: the book cites [7, Proposition B.2] for (8.17) and gives no proof (AKM 19159-19162).
No printed step is replaced. The interior case is `parabolicInteriorReverseHolder`
(`GlobalMeyersReverseHolder.lean`). This file treats the cylinders `Q_r(x, t)` that meet the
lateral boundary or the initial time, for the zero extensions (`zeroExt`) of `v`, `∇v` and `F`
outside `U × (t₀, t₁)`:

* `zeroExtReverseHolder_of_slice`: the reverse Hölder inequality
  `⨍_{Q_r} |∇v|² ≤ θ ⨍_{Q_{4r}} |∇v|² +`
  `C_θ ((⨍_{Q_{4r}} |∇v|^{2_*})^{2/2_*} + g² + ⨍_{Q_{4r}} |F|²)`
  from a slice Sobolev–Poincaré inequality with no mean subtracted,
  `‖v(τ)‖_{L̲²(B_{4r})} ≤ A 4r (‖∇v(τ)‖_{L̲^{2_*}(B_{4r})} + g)` for almost every `τ`.
  The proof is the one of the interior case with `c = 0`: the global Caccioppoli inequality
  (`globalMeyersCaccioppoli_of_cutoffEnergy`) at `r`, the energy term of the energy inequality
  (`globalMeyersEnergy_of_cutoffEnergy`, almost every time slice) at `2r`, and the interpolation
  of Giaquinta and Struwe on `Q_{2r}`;
* `parabolicLateralReverseHolder`: the lateral case, `d ≥ 2`, `|B_{4r}(x) \ U| ≥ a |B_{4r}(x)|`,
  with the slice inequality of `exists_parabolicSobolevPoincare_slice_lateral` (`g = 0`);
* `parabolicInitialReverseHolder`: the initial case, `B_{4r}(x) ⊆ U`, `t < t₁`, with the slice
  inequality of `exists_parabolicSobolevPoincare_slice_initial`.
-/

open MeasureTheory Filter Topology Set
open PDE.Parabolic.WeakSlice
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Zero extensions -/

/-- The zero extension of `f` outside `U × (t₀, t₁)`. -/
def zeroExt (U : Set (Vec d)) (t₀ t₁ : ℝ) (f : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  (U ×ˢ Ioo t₀ t₁).indicator f

theorem zeroExt_sq (U : Set (Vec d)) (t₀ t₁ : ℝ) (f : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    zeroExt U t₀ t₁ f z ^ 2 = zeroExt U t₀ t₁ (fun z => f z ^ 2) z := by
  unfold zeroExt
  by_cases hz : z ∈ U ×ˢ Ioo t₀ t₁
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]
    ring

theorem zeroExt_rpow (U : Set (Vec d)) (t₀ t₁ : ℝ) (f : Vec d × ℝ → ℝ) {p : ℝ} (hp : p ≠ 0)
    (z : Vec d × ℝ) :
    zeroExt U t₀ t₁ f z ^ p = zeroExt U t₀ t₁ (fun z => f z ^ p) z := by
  unfold zeroExt
  by_cases hz : z ∈ U ×ˢ Ioo t₀ t₁
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, Real.zero_rpow hp]

theorem zeroExt_nonneg (U : Set (Vec d)) (t₀ t₁ : ℝ) {f : Vec d × ℝ → ℝ} (hf : ∀ z, 0 ≤ f z)
    (z : Vec d × ℝ) : 0 ≤ zeroExt U t₀ t₁ f z :=
  indicator_nonneg (fun z _ => hf z) z

/-- `∫_Q f₀ = ∫_{(U × I) ∩ Q} f` for the zero extension `f₀` of `f`. -/
theorem setIntegral_zeroExt {U : Set (Vec d)} (hU : IsOpen U) (t₀ t₁ : ℝ)
    (f : Vec d × ℝ → ℝ) (Q : Set (Vec d × ℝ)) :
    ∫ z in Q, zeroExt U t₀ t₁ f z = ∫ z in U ×ˢ Ioo t₀ t₁ ∩ Q, f z := by
  unfold zeroExt
  rw [setIntegral_indicator (hU.measurableSet.prod measurableSet_Ioo), inter_comm]

theorem integrableOn_zeroExt {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {f : Vec d × ℝ → ℝ} {Q : Set (Vec d × ℝ)} (h : IntegrableOn f (U ×ˢ Ioo t₀ t₁ ∩ Q)) :
    IntegrableOn (zeroExt U t₀ t₁ f) Q := by
  have hΩ : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  unfold zeroExt IntegrableOn
  rw [integrable_indicator_iff hΩ, IntegrableOn, Measure.restrict_restrict hΩ]
  exact h

theorem memLp_zeroExt {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ} {f : Vec d × ℝ → ℝ}
    (h : MemLp f 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) : MemLp (zeroExt U t₀ t₁ f) 2 volume := by
  unfold zeroExt
  exact (memLp_indicator_iff_restrict (hU.measurableSet.prod measurableSet_Ioo)).2 h

/-- **The slice energy of the zero extension**, from the energy term on `U` at almost every
`s ∈ (t₀, t₁) ∩ (t - ρ², t)`: `∫_{B_ρ(x)} v₀(·, τ)² ≤ E` for almost every `τ ∈ (t - ρ², t]`. -/
theorem ae_setIntegral_zeroExt_sq_le {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {v : Vec d × ℝ → ℝ} {x : Vec d} {t ρ E : ℝ} (hE : 0 ≤ E)
    (h : ∀ᵐ s ∂(volume.restrict (Ioo t₀ t₁ ∩ Ioo (t - ρ ^ 2) t)),
      ∫ y in U ∩ ball x ρ, v (y, s) ^ 2 ≤ E) :
    ∀ᵐ τ ∂(volume.restrict (Ioc (t - ρ ^ 2) t)),
      ∫ y in ball x ρ, zeroExt U t₀ t₁ v (y, τ) ^ 2 ≤ E := by
  have h' := (ae_restrict_iff' (measurableSet_Ioo.inter measurableSet_Ioo)).1 h
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h', compl_mem_ae_iff.mpr (measure_singleton t)] with τ hτ hne hτJ
  by_cases hτI : τ ∈ Ioo t₀ t₁
  · have hτ2 : τ ∈ Ioo (t - ρ ^ 2) t :=
      ⟨hτJ.1, lt_of_le_of_ne hτJ.2 (mem_compl_singleton_iff.1 hne)⟩
    have e : (fun y => zeroExt U t₀ t₁ v (y, τ) ^ 2) = U.indicator (fun y => v (y, τ) ^ 2) := by
      funext y
      rw [zeroExt_sq]
      unfold zeroExt
      by_cases hy : y ∈ U
      · rw [indicator_of_mem (mk_mem_prod hy hτI), indicator_of_mem hy]
      · rw [indicator_of_notMem (fun h => hy h.1), indicator_of_notMem hy]
    rw [e, setIntegral_indicator hU.measurableSet, inter_comm]
    exact hτ ⟨hτI, hτ2⟩
  · have e : (fun y => zeroExt U t₀ t₁ v (y, τ) ^ 2) = fun _ => 0 := by
      funext y
      unfold zeroExt
      rw [indicator_of_notMem (fun h => hτI h.2)]
      ring
    rw [e, integral_zero]
    exact hE

/-- `|G|₀² = (|G|²)₀`. -/
theorem zeroExt_norm_sq (U : Set (Vec d)) (t₀ t₁ : ℝ) (G : Vec d × ℝ → Vec d)
    (z : Vec d × ℝ) :
    zeroExt U t₀ t₁ (fun z => euclideanNorm (G z)) z ^ 2 =
      zeroExt U t₀ t₁ (fun z => euclideanSq (G z)) z := by
  have hnsq : ∀ z, euclideanNorm (G z) ^ 2 = euclideanSq (G z) := fun z =>
    Real.sq_sqrt (euclideanSq_nonneg_coords _)
  rw [zeroExt_sq]
  simp only [hnsq]

/-- The zero extension of `|∇v|` is in `L²(ℝ^d × ℝ)`. -/
theorem memLp_zeroExt_norm_grad {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    (v : PDE.ParH1Function U (Ioo t₀ t₁)) :
    MemLp (zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z))) 2 volume := by
  have hsqU : IntegrableOn (fun z => euclideanSq (v.grad z)) (U ×ˢ Ioo t₀ t₁) := by
    have hsqsum : ∀ g : Vec d, euclideanSq g = ∑ i, g i ^ 2 := fun g => by
      simp only [euclideanSq, dot, sq]
    simp only [hsqsum]
    exact integrable_finsetSum _ fun i _ => (v.gradMemL2 i).integrable_sq
  have hnsq : ∀ z, euclideanNorm (v.grad z) ^ 2 = euclideanSq (v.grad z) := fun z =>
    Real.sq_sqrt (euclideanSq_nonneg_coords _)
  have hn2Ω : IntegrableOn (fun z => euclideanNorm (v.grad z) ^ 2) (U ×ˢ Ioo t₀ t₁) := by
    simp only [hnsq]; exact hsqU
  exact memLp_zeroExt hU ((memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hsqU.aestronglyMeasurable)).2 hn2Ω)

/-- **A Caccioppoli-type bound in zero extensions**: from
`∫_{(U × I) ∩ Q₁} a ≤ K₁ q⁻¹ ∫_{(U × I) ∩ Q₂} b² + K₁ ∫_{(U × I) ∩ Q₂} c` with `c ≥ 0`, `K₁ ≤ K₂`,
`q > 0`: `∫_{Q₁} a₀ ≤ K₂ q⁻¹ ∫_{Q₂} b₀² + K₂ ∫_{Q₂} c₀`. -/
theorem setIntegral_zeroExt_caccioppoli_le {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {a b c : Vec d × ℝ → ℝ} {Q₁ Q₂ : Set (Vec d × ℝ)} (hQ₂ : MeasurableSet Q₂) {K₁ K₂ q : ℝ}
    (hK : K₁ ≤ K₂) (hq : 0 < q) (hc0 : ∀ z, 0 ≤ c z)
    (h : ∫ z in U ×ˢ Ioo t₀ t₁ ∩ Q₁, a z ≤
      K₁ / q * (∫ z in U ×ˢ Ioo t₀ t₁ ∩ Q₂, b z ^ 2) + K₁ * ∫ z in U ×ˢ Ioo t₀ t₁ ∩ Q₂, c z) :
    ∫ z in Q₁, zeroExt U t₀ t₁ a z ≤
      K₂ / q * (∫ z in Q₂, zeroExt U t₀ t₁ b z ^ 2) + K₂ * ∫ z in Q₂, zeroExt U t₀ t₁ c z := by
  have hΩ : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  have hX : 0 ≤ ∫ z in U ×ˢ Ioo t₀ t₁ ∩ Q₂, b z ^ 2 :=
    setIntegral_nonneg (hΩ.inter hQ₂) fun z _ => sq_nonneg _
  have hY : 0 ≤ ∫ z in U ×ˢ Ioo t₀ t₁ ∩ Q₂, c z :=
    setIntegral_nonneg (hΩ.inter hQ₂) fun z _ => hc0 z
  simp only [zeroExt_sq]
  rw [setIntegral_zeroExt hU, setIntegral_zeroExt hU, setIntegral_zeroExt hU]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK hq.le) hX)
    (mul_le_mul_of_nonneg_right hK hY))

/-- **The slice energy of the zero extension from the energy inequality**
(`globalMeyersEnergy_of_cutoffEnergy` at the radius `ρ`): for almost every `τ ∈ (t - ρ², t]`,
`∫_{B_ρ} v₀(τ)² ≤ K₂ ρ⁻² ∫_{Q_{2ρ}} v₀² + K₂ ∫_{Q_{2ρ}} c₀`, `K₁ ≤ K₂`, `c ≥ 0`. -/
theorem ae_setIntegral_zeroExt_sq_le_of_energy {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {v c : Vec d × ℝ → ℝ} {x : Vec d} {t ρ K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    (hK₂ : 0 ≤ K₂) (hc0 : ∀ z, 0 ≤ c z)
    (h : ∀ᵐ s ∂(volume.restrict (Ioo t₀ t₁ ∩ Ioo (t - ρ ^ 2) t)),
      IntegrableOn (fun y => v (y, s) ^ 2) (U ∩ ball x ρ) ∧
      ∫ y in U ∩ ball x ρ, v (y, s) ^ 2 ≤
        K₁ / ρ ^ 2 * (∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * ρ), v z ^ 2) +
          K₁ * ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * ρ), c z) :
    ∀ᵐ τ ∂(volume.restrict (Ioc (t - ρ ^ 2) t)),
      ∫ y in ball x ρ, zeroExt U t₀ t₁ v (y, τ) ^ 2 ≤
        K₂ / ρ ^ 2 * (∫ z in parabolicCylinderAt x t (2 * ρ), zeroExt U t₀ t₁ v z ^ 2) +
          K₂ * ∫ z in parabolicCylinderAt x t (2 * ρ), zeroExt U t₀ t₁ c z := by
  have hΩ : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.measurableSet.prod measurableSet_Ioo
  have hQ := measurableSet_parabolicCylinderAt x t (2 * ρ)
  have hX : 0 ≤ ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * ρ), v z ^ 2 :=
    setIntegral_nonneg (hΩ.inter hQ) fun z _ => sq_nonneg _
  have hY : 0 ≤ ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * ρ), c z :=
    setIntegral_nonneg (hΩ.inter hQ) fun z _ => hc0 z
  have eX : ∫ z in parabolicCylinderAt x t (2 * ρ), zeroExt U t₀ t₁ v z ^ 2 =
      ∫ z in U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (2 * ρ), v z ^ 2 := by
    simp only [zeroExt_sq]
    rw [setIntegral_zeroExt hU]
  rw [eX, setIntegral_zeroExt hU]
  refine ae_setIntegral_zeroExt_sq_le hU
    (add_nonneg (mul_nonneg (div_nonneg hK₂ (sq_nonneg _)) hX) (mul_nonneg hK₂ hY)) ?_
  filter_upwards [h] with s hs
  exact hs.2.trans (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK (sq_nonneg _)) hX)
    (mul_le_mul_of_nonneg_right hK hY))

/-! ## The reverse Hölder inequality from a slice inequality with no mean -/

/-- **The reverse Hölder inequality for the zero extension** of `∇v`, `v ∈ H¹_par,⊔(I × U)`,
`∂ₜv = ∇·(ā∇v + F)`, from a slice Sobolev–Poincaré inequality with no mean subtracted. For
`θ > 0` and `A ≥ 0` there is `C_θ` (depending on `θ, A, Λ, d`) such that, if for almost every
`τ ∈ (t - 16r², t]`
`‖v₀(τ)‖_{L̲²(B_{4r}(x))} ≤ A 4r ‖|∇v|₀(τ)‖_{L̲^{2_*}(B_{4r}(x))} + A 4r g`, then
`⨍_{Q_r} |∇v|₀² ≤ θ ⨍_{Q_{4r}} |∇v|₀² +`
`C_θ ((⨍_{Q_{4r}} |∇v|₀^{2_*})^{2/2_*} + g² + ⨍_{Q_{4r}} |F|₀²)`.

Filled gap (AKM 19150-19162): the proof of `parabolicInteriorReverseHolder` with `c = 0`, the
global Caccioppoli inequality at `r`, and the energy term at `2r` from the energy inequality
(`ae_setIntegral_zeroExt_sq_le`). -/
theorem zeroExtReverseHolder_of_slice (h : parabolicDirichletZeroCutoffEnergy_statement)
    (Λ : ℝ) {θ A : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r g : ℝ), 0 < r → 0 ≤ g →
    (∀ᵐ τ ∂(volume.restrict (Ioc (t - (4 * r) ^ 2) t)),
      PDE.eLpMeanNormOn (ball x (4 * r)) 2 (fun y => zeroExt U t₀ t₁ v.toFun (y, τ)) ≤
        ENNReal.ofReal (A * (4 * r)) * PDE.eLpMeanNormOn (ball x (4 * r))
          (ENNReal.ofReal (lowerSobolevExponent d))
          (fun y => zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z)) (y, τ)) +
        ENNReal.ofReal (A * (4 * r) * g)) →
      ⨍ z in parabolicCylinderAt x t r, zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z ≤
        θ * (⨍ z in parabolicCylinderAt x t (4 * r),
          zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z) +
        Cθ * ((⨍ z in parabolicCylinderAt x t (4 * r),
              zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d) z) ^
              (2 / lowerSobolevExponent d) + g ^ 2 +
          ⨍ z in parabolicCylinderAt x t (4 * r),
            zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z) := by
  obtain ⟨Cc, hCc, hCacc⟩ := globalMeyersCaccioppoli_of_cutoffEnergy (d := d) h Λ
  obtain ⟨CE, hCE, hEn⟩ := globalMeyersEnergy_of_cutoffEnergy (d := d) h Λ
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = max Cc CE := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ := by rw [hC₁def]; exact lt_max_of_lt_left hCc
  have hCcC : Cc ≤ C₁ := by rw [hC₁def]; exact le_max_left _ _
  have hCEC : CE ≤ C₁ := by rw [hC₁def]; exact le_max_right _ _
  obtain ⟨CS, hCSdef⟩ : ∃ CS : ℝ, CS = A + 1 := ⟨_, rfl⟩
  have hCS : 0 < CS := by rw [hCSdef]; linarith
  have hACS : A ≤ CS := by rw [hCSdef]; linarith
  obtain ⟨p, hpdef⟩ : ∃ p, p = lowerSobolevExponent d := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hpdef]; exact one_le_lowerSobolevExponent d
  have hp2 : p < 2 := by rw [hpdef]; exact lowerSobolevExponent_lt_two d
  rw [← hpdef]
  have hp0 : 0 < p := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 ^ d := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ, θ' = θ / (512 * κ ^ 2 * C₁ ^ 2 * CS ^ 2) := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := by rw [hθ']; positivity
  have hθθ' : θ' * (512 * κ ^ 2 * C₁ ^ 2 * CS ^ 2) = θ := by
    rw [hθ']; exact div_mul_cancel₀ θ (by positivity)
  obtain ⟨Kθ, hKθ⟩ : ∃ Kθ : ℝ, Kθ = 64 * θ' ^ (-((2 - p) / p)) := ⟨_, rfl⟩
  have hKθ0 : 0 ≤ Kθ := by rw [hKθ]; positivity
  refine ⟨interiorReverseHolderConst κ C₁ CS θ' Kθ,
    by unfold interiorReverseHolderConst; positivity, ?_⟩
  intro U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r g hr hg0 hSP0
  have h4r : 4 * r = 2 * (2 * r) := by ring
  rw [h4r] at hSP0 ⊢
  have hr2 : 0 < 2 * r := by linarith
  have hR : 0 < 2 * (2 * r) := by linarith
  have e16 : (2 * (2 * r)) ^ 2 = 16 * r ^ 2 := by ring
  have e4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hrsq : 0 < r ^ 2 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : Vec d × ℝ → ℝ, w = zeroExt U t₀ t₁ v.toFun := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Vec d × ℝ → ℝ,
      n = zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z)) := ⟨_, rfl⟩
  rw [← hw, ← hn] at hSP0
  have hK0 : 0 ≤ CS * (2 * (2 * r)) := by positivity
  have hc' : ∀ᵐ τ ∂(volume.restrict (Ioc (t - (2 * (2 * r)) ^ 2) t)),
      PDE.eLpMeanNormOn (ball x (2 * (2 * r))) 2 (fun y => w (y, τ)) ≤
        ENNReal.ofReal (CS * (2 * (2 * r))) * PDE.eLpMeanNormOn (ball x (2 * (2 * r)))
          (ENNReal.ofReal p) (fun y => n (y, τ)) +
        ENNReal.ofReal (CS * (2 * (2 * r)) * g) := by
    filter_upwards [hSP0] with τ hτ
    refine hτ.trans ?_
    gcongr
  -- the Caccioppoli inequality at `r`, the integrability at `2r`, the energy term at `2r`
  obtain ⟨-, -, -, hgrad⟩ := hCacc U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r hr
  obtain ⟨-, -, hY4i, -⟩ := hCacc U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t (2 * r) hr2
  have hEn2 := hEn U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t (2 * r) hr2
  -- integrability
  have hQ4m := measurableSet_parabolicCylinderAt x t (2 * (2 * r))
  have : IsFiniteMeasure (volume.restrict (parabolicCylinderAt x t (2 * (2 * r)))) :=
    isFiniteMeasure_restrict.mpr (volume_parabolicCylinderAt_ne_top_rh x t _)
  have : IsFiniteMeasure (volume.restrict (parabolicCylinderAt x t (2 * r))) :=
    isFiniteMeasure_restrict.mpr (volume_parabolicCylinderAt_ne_top_rh x t _)
  have hwL2 : MemLp w 2 volume := by rw [hw]; exact memLp_zeroExt hU v.memL2
  have hw1 : IntegrableOn w (parabolicCylinderAt x t (2 * (2 * r))) :=
    (hwL2.mono_measure Measure.restrict_le_self).integrable one_le_two
  have hw2 : IntegrableOn (fun z => w z ^ 2) (parabolicCylinderAt x t (2 * (2 * r))) :=
    (hwL2.mono_measure Measure.restrict_le_self).integrable_sq
  have hw2' : IntegrableOn (fun z => w z ^ 2) (parabolicCylinderAt x t (2 * r)) :=
    (hwL2.mono_measure Measure.restrict_le_self).integrable_sq
  have hnL2 : MemLp n 2 volume := by rw [hn]; exact memLp_zeroExt_norm_grad hU v
  have hnL2' : MemLp n 2 (volume.restrict (parabolicCylinderAt x t (2 * (2 * r)))) :=
    hnL2.mono_measure Measure.restrict_le_self
  have hn1 : IntegrableOn n (parabolicCylinderAt x t (2 * (2 * r))) :=
    hnL2'.integrable one_le_two
  have hn2 : IntegrableOn (fun z => n z ^ 2) (parabolicCylinderAt x t (2 * (2 * r))) :=
    hnL2'.integrable_sq
  have hpo : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2.le
  have hnp : IntegrableOn (fun z => |n z| ^ p) (parabolicCylinderAt x t (2 * (2 * r))) := by
    have h := (hnL2'.mono_exponent hpo).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] at h
    exact h
  have hn0 : ∀ z, 0 ≤ n z := fun z => by
    rw [hn]; exact zeroExt_nonneg U t₀ t₁ (fun z => euclideanNorm_nonneg' _) z
  have hn2eq : ∀ z, n z ^ 2 = zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z := by
    intro z; rw [hn]; exact zeroExt_norm_sq U t₀ t₁ v.grad z
  have hF0 : ∀ z, 0 ≤ zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z :=
    zeroExt_nonneg U t₀ t₁ fun z => euclideanSq_nonneg_coords _
  have hY4i' : IntegrableOn (zeroExt U t₀ t₁ (fun z => euclideanSq (F z)))
      (parabolicCylinderAt x t (2 * (2 * r))) := integrableOn_zeroExt hU hY4i
  -- volumes
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = volume.real (ball x r) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]; exact ENNReal.toReal_pos (volume_ball_ne_zero' x hr) (volume_ball_ne_top' x r)
  have hb₂ : volume.real (ball x (2 * r)) = κ * β := by
    rw [measureReal_ball_two_mul_rh x hr, hκ, hβ]
  have hb₄ : volume.real (ball x (2 * (2 * r))) = κ ^ 2 * β := by
    rw [measureReal_ball_two_mul_rh x hr2, hb₂, hκ]; ring
  have hV₄ : volume.real (parabolicCylinderAt x t (2 * (2 * r))) = κ ^ 2 * β * (16 * r ^ 2) := by
    rw [measureReal_parabolicCylinderAt_eq_rh, hb₄, e16]
  have hV₄ne : volume.real (parabolicCylinderAt x t (2 * (2 * r))) ≠ 0 := by
    rw [hV₄]; positivity
  have hB40 : volume (ball x (2 * (2 * r))) ≠ 0 := volume_ball_ne_zero' x hR
  have hB4t : volume (ball x (2 * (2 * r))) ≠ ⊤ := volume_ball_ne_top' x _
  have hJ4t : volume (Ioc (t - (2 * (2 * r)) ^ 2) t) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  -- the energy term `E` at `2r`, and its bound
  have hX4nn : 0 ≤ ∫ z in parabolicCylinderAt x t (2 * (2 * r)), w z ^ 2 :=
    setIntegral_nonneg hQ4m fun z _ => sq_nonneg _
  have hY4nn : 0 ≤ ∫ z in parabolicCylinderAt x t (2 * (2 * r)),
      zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z :=
    setIntegral_nonneg hQ4m fun z _ => hF0 z
  have hE0 : 0 ≤ C₁ / (2 * r) ^ 2 * (∫ z in parabolicCylinderAt x t (2 * (2 * r)), w z ^ 2) +
      C₁ * ∫ z in parabolicCylinderAt x t (2 * (2 * r)),
        zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z :=
    add_nonneg (mul_nonneg (by positivity) hX4nn) (mul_nonneg hC₁.le hY4nn)
  have hEτ := ae_setIntegral_zeroExt_sq_le_of_energy hU (c := fun z => euclideanSq (F z))
    hCEC hC₁.le (fun z => euclideanSq_nonneg_coords _) hEn2
  rw [← hw] at hEτ
  have hX4' : ∫ z in parabolicCylinderAt x t (2 * (2 * r)), w z ^ 2 ≤
      2 * (CS * (2 * (2 * r))) ^ 2 *
        ((∫ z in parabolicCylinderAt x t (2 * (2 * r)),
            zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z) +
          κ ^ 2 * β * (16 * r ^ 2) * g ^ 2) := by
    have h := setIntegral_sq_le_of_slice_rh (B := ball x (2 * (2 * r)))
      (J := Ioc (t - (2 * (2 * r)) ^ 2) t) hB40 hB4t hJ4t hp1 hp2.le hK0 hg0 hw1 hw2 hn1 hn2 hc'
    rw [hb₄, measureReal_Ioc_sq_rh] at h
    have h' : ∫ z in parabolicCylinderAt x t (2 * (2 * r)), w z ^ 2 ≤
        2 * (CS * (2 * (2 * r))) ^ 2 *
          ((∫ z in parabolicCylinderAt x t (2 * (2 * r)), n z ^ 2) +
            κ ^ 2 * β * (2 * (2 * r)) ^ 2 * g ^ 2) := h
    rw [e16] at h'
    simpa only [hn2eq] using h'
  have hI4eq : ∫ z in parabolicCylinderAt x t (2 * (2 * r)),
        zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z =
      κ ^ 2 * β * (16 * r ^ 2) * ⨍ z in parabolicCylinderAt x t (2 * (2 * r)),
        zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z := by
    rw [← hV₄]; exact setIntegral_eq_measureReal_mul_setAverage_rh hV₄ne _
  have hY4eq : ∫ z in parabolicCylinderAt x t (2 * (2 * r)),
        zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z =
      κ ^ 2 * β * (16 * r ^ 2) * ⨍ z in parabolicCylinderAt x t (2 * (2 * r)),
        zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z := by
    rw [← hV₄]; exact setIntegral_eq_measureReal_mul_setAverage_rh hV₄ne _
  have hN4 := interiorReverseHolder_energy_le hC₁ hκ0 hβ0 hr hX4' hI4eq hY4eq
  -- the interpolation on `Q_{2r}`
  have hG4 := setAverage_sq_le_of_slice_interp_rh hr hp1 hp2 hK0 hg0 hE0 hθ'0 hw1 hw2 hw2'
    hn1 hn2 hnp hc' hEτ
  have habs : (fun z => |n z| ^ p) = zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ p) :=
    funext fun z => by rw [abs_of_nonneg (hn0 z), hn, zeroExt_rpow U t₀ t₁ _ hp0.ne']
  have eA : (2 ^ d * (CS * (2 * (2 * r)))) ^ 2 = 16 * κ ^ 2 * CS ^ 2 * r ^ 2 := by
    rw [hκ]; ring
  rw [habs, hb₂, ← hKθ, eA] at hG4
  -- the assembly
  have hX2eq : ∫ z in parabolicCylinderAt x t (2 * r), w z ^ 2 =
      κ * β * (4 * r ^ 2) * ⨍ z in parabolicCylinderAt x t (2 * r), w z ^ 2 := by
    have hV2 : volume.real (parabolicCylinderAt x t (2 * r)) = κ * β * (4 * r ^ 2) := by
      rw [measureReal_parabolicCylinderAt_eq_rh, hb₂, e4]
    rw [← hV2]; exact setIntegral_eq_measureReal_mul_setAverage_rh (by rw [hV2]; positivity) _
  have hY2' : ∫ z in parabolicCylinderAt x t (2 * r),
        zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z ≤
      κ ^ 2 * β * (16 * r ^ 2) * ⨍ z in parabolicCylinderAt x t (2 * (2 * r)),
        zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z := by
    rw [← hY4eq]
    refine setIntegral_mono_set hY4i' (Eventually.of_forall hF0) ?_
    refine Eventually.of_forall fun z hz => ?_
    obtain ⟨hy, hσ1, hσ2⟩ := hz
    refine ⟨show euclideanNorm (z.1 - x) < _ from lt_of_lt_of_le hy (by linarith), ?_, hσ2⟩
    rw [e16]; rw [e4] at hσ1; linarith
  have hgrad' := setIntegral_zeroExt_caccioppoli_le hU
    (a := fun z => euclideanSq (v.grad z)) (b := v.toFun) (c := fun z => euclideanSq (F z))
    (measurableSet_parabolicCylinderAt x t _) hCcC hrsq (fun z => euclideanSq_nonneg_coords _)
    hgrad
  rw [← hw] at hgrad'
  have hP'0 : 0 ≤ (⨍ z in parabolicCylinderAt x t (2 * (2 * r)),
      zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ p) z) ^ (2 / p) :=
    Real.rpow_nonneg (setAverage_nonneg_rh hQ4m fun z _ =>
      zeroExt_nonneg U t₀ t₁ (fun z => Real.rpow_nonneg (euclideanNorm_nonneg' _) _) z) _
  have hΦ0 : 0 ≤ ⨍ z in parabolicCylinderAt x t (2 * (2 * r)),
      zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z :=
    setAverage_nonneg_rh hQ4m fun z _ => hF0 z
  have hD1 : ⨍ z in parabolicCylinderAt x t r,
        zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z =
      (β * r ^ 2)⁻¹ * ∫ z in parabolicCylinderAt x t r,
        zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z := by
    rw [setAverage_eq, smul_eq_mul, measureReal_parabolicCylinderAt_eq_rh, hβ]
  rw [hD1]
  exact interiorReverseHolder_arith hC₁ hκ0 hβ0 hr hθ'0.le hKθ0 hθθ' hgrad' hX2eq hG4 hN4 hY2'
    hP'0 hΦ0

/-! ## The lateral and the initial cases -/

/-- The normalized norm on `B` depends only on the values on `B`. -/
theorem eLpMeanNormOn_congr {B : Set (Vec d)} (hB : MeasurableSet B) {p : ℝ≥0∞}
    {f g : Vec d → ℝ} (h : ∀ y ∈ B, f y = g y) :
    PDE.eLpMeanNormOn B p f = PDE.eLpMeanNormOn B p g := by
  have hμ : PDE.normalizedVolumeOn B = (volume B)⁻¹ • volume.restrict B := rfl
  unfold PDE.eLpMeanNormOn
  rw [hμ]
  exact eLpNorm_congr_ae (Measure.ae_smul_measure ((ae_restrict_iff' hB).2 (ae_of_all _ h)) _)

/-- The slices of a zero extension vanish outside `(t₀, t₁)`. -/
theorem eLpMeanNormOn_zeroExt_eq_zero (B : Set (Vec d)) (p : ℝ≥0∞) (U : Set (Vec d))
    {t₀ t₁ τ : ℝ} (hτ : τ ∉ Ioo t₀ t₁) (f : Vec d × ℝ → ℝ) :
    PDE.eLpMeanNormOn B p (fun y => zeroExt U t₀ t₁ f (y, τ)) = 0 := by
  have e : (fun y => zeroExt U t₀ t₁ f (y, τ)) = fun _ => 0 := funext fun y => by
    unfold zeroExt
    exact indicator_of_notMem (fun h => hτ h.2) _
  rw [e]
  unfold PDE.eLpMeanNormOn
  exact eLpNorm_fun_zero

/-- `2d/(d+2) ≤ 2_*` (the two agree for `d ≥ 3`; `2_* = 3/2` for `d = 2`). -/
theorem two_mul_div_add_two_le_lowerSobolevExponent (d : ℕ) :
    2 * (d : ℝ) / (d + 2) ≤ lowerSobolevExponent d := by
  unfold lowerSobolevExponent
  split_ifs with h2
  · rw [h2]; norm_num
  · exact le_max_right _ _

/-- **The reverse Hölder inequality at the lateral boundary** (`d ≥ 2`). For `θ > 0` and `a > 0`
there is `C_θ` such that for every cylinder with `|B_{4r}(x) \ U| ≥ a |B_{4r}(x)|`, for the zero
extensions,
`⨍_{Q_r} |∇v|₀² ≤ θ ⨍_{Q_{4r}} |∇v|₀² +`
`C_θ ((⨍_{Q_{4r}} |∇v|₀^{2_*})^{2/2_*} + ⨍_{Q_{4r}} |F|₀²)`.
Filled gap (AKM 19150-19162): `zeroExtReverseHolder_of_slice` with `g = 0` and the lateral slice
inequality `exists_parabolicSobolevPoincare_slice_lateral`, whose exponent `2d/(d+2)` is at most
`2_*` (the normalized norms increase with the exponent). -/
theorem parabolicLateralReverseHolder (h : parabolicDirichletZeroCutoffEnergy_statement)
    (hd : 2 ≤ d) (Λ : ℝ) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r : ℝ), 0 < r →
    a * volume.real (ball x (4 * r)) ≤ volume.real (ball x (4 * r) \ U) →
      ⨍ z in parabolicCylinderAt x t r, zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z ≤
        θ * (⨍ z in parabolicCylinderAt x t (4 * r),
          zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z) +
        Cθ * ((⨍ z in parabolicCylinderAt x t (4 * r),
              zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d) z) ^
              (2 / lowerSobolevExponent d) +
          ⨍ z in parabolicCylinderAt x t (4 * r),
            zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z) := by
  obtain ⟨CL, hCL, hSPL⟩ := exists_parabolicSobolevPoincare_slice_lateral (d := d) hd
  obtain ⟨Cθ, hCθ, hcore⟩ := zeroExtReverseHolder_of_slice (d := d) h Λ hθ
    (A := (1 + a ^ (-(1 : ℝ) / 2)) * CL) (by positivity)
  refine ⟨Cθ, hCθ, fun U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r hr hden => ?_⟩
  have hρ : 0 < 4 * r := by linarith
  have hB0 : volume (ball x (4 * r)) ≠ 0 := volume_ball_ne_zero' x hρ
  have hBt : volume (ball x (4 * r)) ≠ ⊤ := volume_ball_ne_top' x _
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball x (4 * r))) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hB0)
      (lt_top_iff_ne_top.2 hBt)
  have hqp : ENNReal.ofReal (2 * d / (d + 2)) ≤ ENNReal.ofReal (lowerSobolevExponent d) :=
    ENNReal.ofReal_le_ofReal (two_mul_div_add_two_le_lowerSobolevExponent d)
  have hL := (ae_restrict_iff' measurableSet_Ioo).1 (hSPL hU hv.1 hρ ha hden)
  have hres := hcore U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r 0 hr le_rfl (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hL] with τ hτ _
    rw [mul_zero, ENNReal.ofReal_zero, add_zero]
    by_cases hτI : τ ∈ Ioo t₀ t₁
    · have hτ' : PDE.eLpMeanNormOn (ball x (4 * r)) 2 (U.indicator fun y => v.toFun (y, τ)) ≤
          ENNReal.ofReal ((1 + a ^ (-(1 : ℝ) / 2)) * CL * (4 * r)) *
            PDE.eLpMeanNormOn (ball x (4 * r)) (ENNReal.ofReal (2 * d / (d + 2)))
              (fun y => euclideanNorm (U.indicator (fun y => v.grad (y, τ)) y)) := hτ hτI
      have e1 : (fun y => zeroExt U t₀ t₁ v.toFun (y, τ)) =
          U.indicator fun y => v.toFun (y, τ) := by
        funext y
        unfold zeroExt
        by_cases hy : y ∈ U
        · rw [indicator_of_mem (mk_mem_prod hy hτI), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun h => hy h.1), indicator_of_notMem hy]
      have e2 : (fun y => zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z)) (y, τ)) =
          fun y => euclideanNorm (U.indicator (fun y => v.grad (y, τ)) y) := by
        funext y
        unfold zeroExt
        by_cases hy : y ∈ U
        · rw [indicator_of_mem (mk_mem_prod hy hτI), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun h => hy h.1), indicator_of_notMem hy]
          simp [euclideanNorm, euclideanSq, dot]
      rw [e1, e2]
      refine hτ'.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      exact eLpNorm_le_eLpNorm_of_exponent_le hqp
    · rw [eLpMeanNormOn_zeroExt_eq_zero _ _ U hτI]
      exact zero_le)
  rwa [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero] at hres

/-- **The reverse Hölder inequality at the initial time** (`d ≥ 1`). For `θ > 0` there is `C_θ`
such that for every cylinder with `B_{4r}(x) ⊆ U`, `t - 16r² ≤ t₀` and `t < t₁`, for the zero
extensions, with `G = ā∇v + F`,
`⨍_{Q_r} |∇v|₀² ≤ θ ⨍_{Q_{4r}} |∇v|₀² +`
`C_θ ((⨍_{Q_{4r}} |∇v|₀^{2_*})^{2/2_*} + (⨍_{Q_{4r}} |G|₀)² + ⨍_{Q_{4r}} |F|₀²)`.
Filled gap (AKM 19150-19162): `zeroExtReverseHolder_of_slice` with the initial slice inequality
`exists_parabolicSobolevPoincare_slice_initial` at `s = t`; since `t - 16r² ≤ t₀ < t < t₁`,
`(U × I) ∩ Q_{4r} = B_{4r} × (t₀, t]`, so its `G` term is `C 4r ⨍_{Q_{4r}} |G|₀`. -/
theorem parabolicInitialReverseHolder (h : parabolicDirichletZeroCutoffEnergy_statement)
    (hd : 1 ≤ d) (Λ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ (U : Set (Vec d)), IsOpen U → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ aBar : Mat d, aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (v : PDE.ParH1Function U (Ioo t₀ t₁)) (F : Vec d × ℝ → Vec d),
    (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    IsParabolicDirichletZero U t₀ t₁ v.toFun v.grad →
    IsParabolicFluxSolution U (Ioo t₀ t₁) v (fun z => aBar.mulVec (v.grad z) + F z) →
    ∀ (x : Vec d) (t r : ℝ), 0 < r → ball x (4 * r) ⊆ U → t - (4 * r) ^ 2 ≤ t₀ → t < t₁ →
      ⨍ z in parabolicCylinderAt x t r, zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z ≤
        θ * (⨍ z in parabolicCylinderAt x t (4 * r),
          zeroExt U t₀ t₁ (fun z => euclideanSq (v.grad z)) z) +
        Cθ * ((⨍ z in parabolicCylinderAt x t (4 * r),
              zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z) ^ lowerSobolevExponent d) z) ^
              (2 / lowerSobolevExponent d) +
          (⨍ z in parabolicCylinderAt x t (4 * r),
            zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z) ^ 2 +
          ⨍ z in parabolicCylinderAt x t (4 * r),
            zeroExt U t₀ t₁ (fun z => euclideanSq (F z)) z) := by
  obtain ⟨CI, hCI, hSPI⟩ := exists_parabolicSobolevPoincare_slice_initial (d := d) hd
  obtain ⟨Cθ, hCθ, hcore⟩ := zeroExtReverseHolder_of_slice (d := d) h Λ hθ (A := CI) hCI.le
  refine ⟨Cθ, hCθ, fun U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r hr hBU ht0 ht1 => ?_⟩
  have hρ : 0 < 4 * r := by linarith
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = ⨍ z in parabolicCylinderAt x t (4 * r),
      zeroExt U t₀ t₁ (fun z => ‖aBar.mulVec (v.grad z) + F z‖) z := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by
    rw [hgdef]
    exact setAverage_nonneg_rh (measurableSet_parabolicCylinderAt x t _) fun z _ =>
      zeroExt_nonneg U t₀ t₁ (fun z => norm_nonneg _) z
  have hG : ∀ i, MemLp (fun z => (aBar.mulVec (v.grad z) + F z) i) 2
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    intro i
    refine MemLp.add ?_ (hF i)
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (v.gradMemL2 j).const_mul (aBar i j)
  have hres := hcore U hU t₀ t₁ ht aBar hsym hā v F hF hv hsol x t r g hr hg0 (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    by_cases htt : t₀ < t
    · have hs : t ∈ Ioo t₀ t₁ := ⟨htt, ht1⟩
      have hI := (ae_restrict_iff' measurableSet_Ioc).1 (hSPI hU v hG hsol hv.2 hρ hBU hs)
      filter_upwards [hI] with τ hτ hτJ
      by_cases hτ0 : t₀ < τ
      · have hτI : τ ∈ Ioo t₀ t₁ := ⟨hτ0, lt_of_le_of_lt hτJ.2 ht1⟩
        have hτ' : PDE.eLpMeanNormOn (ball x (4 * r)) 2 (fun y => v.toFun (y, τ)) ≤
            ENNReal.ofReal (CI * (4 * r)) * PDE.eLpMeanNormOn (ball x (4 * r))
              (ENNReal.ofReal (lowerSobolevExponent d))
              (fun y => euclideanNorm (v.grad (y, τ))) +
            ENNReal.ofReal (CI * (4 * r) *
              ((volume.real (parabolicCylinderAt x t (4 * r)))⁻¹ *
                ∫ z in ball x (4 * r) ×ˢ Ioc t₀ t, ‖aBar.mulVec (v.grad z) + F z‖)) :=
          hτ ⟨hτ0, hτJ.2⟩
        have hset : U ×ˢ Ioo t₀ t₁ ∩ parabolicCylinderAt x t (4 * r) =
            ball x (4 * r) ×ˢ Ioc t₀ t := by
          ext ⟨y, σ⟩
          simp only [parabolicCylinderAt, mem_inter_iff, mem_prod, mem_Ioo, mem_Ioc]
          constructor
          · rintro ⟨⟨-, hσ0, -⟩, hy, -, hσt⟩
            exact ⟨hy, hσ0, hσt⟩
          · rintro ⟨hy, hσ0, hσt⟩
            exact ⟨⟨hBU hy, hσ0, lt_of_le_of_lt hσt ht1⟩, hy, by linarith, hσt⟩
        have e3 : (volume.real (parabolicCylinderAt x t (4 * r)))⁻¹ *
            ∫ z in ball x (4 * r) ×ˢ Ioc t₀ t, ‖aBar.mulVec (v.grad z) + F z‖ = g := by
          rw [hgdef, setAverage_eq, smul_eq_mul, setIntegral_zeroExt hU, hset]
        rw [e3] at hτ'
        have e1 : PDE.eLpMeanNormOn (ball x (4 * r)) 2 (fun y => zeroExt U t₀ t₁ v.toFun (y, τ)) =
            PDE.eLpMeanNormOn (ball x (4 * r)) 2 (fun y => v.toFun (y, τ)) :=
          eLpMeanNormOn_congr (measurableSet_ball' x _) fun y hy => by
            unfold zeroExt
            rw [indicator_of_mem (mk_mem_prod (hBU hy) hτI)]
        have e2 : PDE.eLpMeanNormOn (ball x (4 * r)) (ENNReal.ofReal (lowerSobolevExponent d))
              (fun y => zeroExt U t₀ t₁ (fun z => euclideanNorm (v.grad z)) (y, τ)) =
            PDE.eLpMeanNormOn (ball x (4 * r)) (ENNReal.ofReal (lowerSobolevExponent d))
              (fun y => euclideanNorm (v.grad (y, τ))) :=
          eLpMeanNormOn_congr (measurableSet_ball' x _) fun y hy => by
            unfold zeroExt
            rw [indicator_of_mem (mk_mem_prod (hBU hy) hτI)]
        rw [e1, e2]
        exact hτ'
      · rw [eLpMeanNormOn_zeroExt_eq_zero _ _ U (fun h => hτ0 h.1)]
        exact zero_le
    · filter_upwards with τ hτJ
      rw [eLpMeanNormOn_zeroExt_eq_zero _ _ U
        (fun h => htt (lt_of_lt_of_le h.1 hτJ.2))]
      exact zero_le)
  rw [hgdef] at hres
  exact hres

end QSH
