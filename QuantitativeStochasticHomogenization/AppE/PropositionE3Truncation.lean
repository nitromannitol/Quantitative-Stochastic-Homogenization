import QuantitativeStochasticHomogenization.AppE.PropositionE3Initial
import QuantitativeStochasticHomogenization.AppE.PropositionE3Bridges

/-!
# Proposition E.3: the extension by zero of `(u - k)₊` near the lateral boundary, in time

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 in one sentence by the parabolic De Giorgi–Nash–Moser theory. Near the lateral
boundary that theory applies the weak Harnack inequality to `M - k - w`, where
`w = 1_U (u - k)₊` is the extension by zero of `(u - k)₊` for a level `k` above the boundary
values `ψ` on the cylinder. The weak Harnack inequality of the library is stated for elements of
`H¹_par` (`PDE.ParH1Function`), whose definition asks the weak continuity in time of
`t ↦ ∫ w(·, t) g` at every time, for `g ∈ L²_c` of the ball. This file proves it:

* `aestronglyMeasurable_slice`: every slice of `u` is a.e. strongly measurable on `U`;
* `exists_slice_bound`: on `B_r(c) × (S, T]`, `t₀ ≤ S`, with `ψ ≤ k` there, the slices
  `∫_U η² (u(τ) - k)₊²` are bounded for `τ` after a time `σ` before any given time (the
  Caccioppoli inequality between two times, `caccioppoli_absorbed_Ioo`, from a time `σ` where
  the slice of `u - ψ` is in `L²(U)`);
* `continuousOn_pairing_posPart`: `t ↦ ∫_U (u(t) - k)₊ g` is continuous on `(S, T]` for
  `g ∈ L²_c(B_r(c))`: the interior part `∫_U (u(t) - k)₊ g χ_h` is continuous by the local strong
  continuity of `u` (`MaximumPrinciple.tendsto_slice_sq`), and the part `∫_U (u(t) - k)₊ g (1 - χ_h)`
  near `∂U` is small uniformly in `t` by the bound above, as `χ_h → 1` on `U`.

CORRESPONDENCE: no line of AKM states these lemmas; they are inputs of the weak Harnack
inequality behind AKM.txt 30288–30289.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace E3

open MaximumPrinciple E7

variable {d : ℕ} {Λ : ℝ}

/-! ## Slices and balls -/

/-- A bounded open set with nonempty complement is the union of the supports of `χ_h`,
`h = 1/(m+1)`. -/
theorem eq_iUnion_tsupport_layerChi {U : Set (Vec d)} (hU : IsOpen U) (hne : (Uᶜ).Nonempty) :
    U = ⋃ m : ℕ, tsupport (layerChi U (1 / ((m : ℝ) + 1))) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun m => tsupport_layerChi_subset
    (by positivity))
  obtain ⟨m, hm⟩ := ((tendsto_layerChi hU hne hx).eventually_ne one_ne_zero).exists
  exact mem_iUnion.2 ⟨m, subset_tsupport _ hm⟩

/-- **Every slice of `u` is a.e. strongly measurable on `U`**: `U` is a countable union of
compact subsets of `U`, on which the slice is in `L²`. -/
theorem aestronglyMeasurable_slice {U : Set (Vec d)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : (Uᶜ).Nonempty) {I : Set ℝ} (u : PDE.ParH1Function U I) {t : ℝ} (ht : t ∈ I) :
    AEStronglyMeasurable (fun x => u.toFun (x, t)) (volume.restrict U) := by
  have key : AEStronglyMeasurable (fun x => u.toFun (x, t))
      (volume.restrict (⋃ m : ℕ, tsupport (layerChi U (1 / ((m : ℝ) + 1))))) :=
    aestronglyMeasurable_iUnion_iff.2 fun m =>
      (u.sliceL2loc t ht _ (layerChi_hasCompactSupport hb (by positivity))
        (tsupport_layerChi_subset (by positivity))).aestronglyMeasurable
  rwa [← eq_iUnion_tsupport_layerChi hU hne] at key

/-- A compact subset of `B_r(c)` lies in a smaller ball `B_s(c)`, `0 ≤ s < r`. -/
theorem exists_ball_of_isCompact {K : Set (Vec d)} (hK : IsCompact K) {c : Vec d} {r : ℝ}
    (hr : 0 < r) (hKr : K ⊆ ball c r) : ∃ s, 0 ≤ s ∧ s < r ∧ K ⊆ ball c s := by
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · exact ⟨0, le_rfl, hr, by rw [hK0]; exact empty_subset _⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne
    ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).continuousOn)
  have h₀ : euclideanNorm (x₀ - c) < r := hKr hx₀
  have hpos : 0 ≤ euclideanNorm (x₀ - c) := Real.sqrt_nonneg _
  refine ⟨(euclideanNorm (x₀ - c) + r) / 2, by linarith, by linarith, fun y hy => ?_⟩
  have : euclideanNorm (y - c) ≤ euclideanNorm (x₀ - c) := hmax hy
  show euclideanNorm (y - c) < _
  linarith
/-! ## Cauchy–Schwarz with Lebesgue integrals -/

/-- `|∫ A B| ≤ √a √b` for `∫ A² ≤ a < ∞` and `∫ B² ≤ b < ∞` (Hölder's inequality for the
Lebesgue integrals of `|A|` and `|B|`). -/
theorem abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : α → ℝ}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) {a b : ℝ≥0∞}
    (ha : ∫⁻ x, ENNReal.ofReal (A x ^ 2) ∂μ ≤ a) (hb : ∫⁻ x, ENNReal.ofReal (B x ^ 2) ∂μ ≤ b)
    (hat : a ≠ ⊤) (hbt : b ≠ ⊤) :
    |∫ x, A x * B x ∂μ| ≤ Real.sqrt a.toReal * Real.sqrt b.toReal := by
  have hsq : ∀ y : ℝ, ENNReal.ofReal |y| ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y => by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) (by norm_num), Real.rpow_two, sq_abs]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => ENNReal.ofReal |A x|) (g := fun x => ENNReal.ofReal |B x|)
    hA.abs.ennreal_ofReal hB.abs.ennreal_ofReal
  simp only [Pi.mul_apply, hsq] at hH
  have hle : (∫⁻ x, ENNReal.ofReal ‖A x * B x‖ ∂μ) ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hH.trans ?_)
    · rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    · gcongr
  have hfin : a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hat)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hbt)
  calc |∫ x, A x * B x ∂μ| = ‖∫ x, A x * B x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ (∫⁻ x, ENNReal.ofReal ‖A x * B x‖ ∂μ).toReal := norm_integral_le_lintegral_norm _
    _ ≤ (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_mono hfin hle
    _ = Real.sqrt a.toReal * Real.sqrt b.toReal := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- A function with `∫ A² < ∞` is in `L²`. -/
theorem memLp_two_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : α → ℝ}
    (hA : AEStronglyMeasurable A μ) (h : ∫⁻ x, ENNReal.ofReal (A x ^ 2) ∂μ ≠ ⊤) :
    MemLp A 2 μ := by
  refine (memLp_two_iff_integrable_sq hA).2 ⟨hA.pow 2, ?_⟩
  show ∫⁻ x, ‖A x ^ 2‖ₑ ∂μ < ⊤
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h.lt_top
  exact Real.enorm_of_nonneg (sq_nonneg _)

/-! ## The slices of `(u - k)₊` near the lateral boundary -/

theorem posPart_le_of_le {u ψ k : ℝ} (hψ : ψ ≤ k) : max (u - k) 0 ≤ |u - ψ| :=
  max_le ((by linarith : u - k ≤ u - ψ).trans (le_abs_self _)) (abs_nonneg _)

theorem posPart_sq_le_of_le {u ψ k : ℝ} (hψ : ψ ≤ k) : max (u - k) 0 ^ 2 ≤ (u - ψ) ^ 2 := by
  rw [← sq_abs (u - ψ)]
  exact pow_le_pow_left₀ (le_max_right _ _) (posPart_le_of_le hψ) 2

/-- **The slices of `(u - k)₊` are bounded near `∂U`**: on `B_r(c) × (S, T]`, `t₀ ≤ S`, with
`ψ ≤ k`, for a cutoff `η` of `B_r(c)` and a time `t > S`, there are `σ ∈ (S, t)` and
`B < ∞` with `∫_U η² (u(τ) - k)₊² ≤ B` for all `τ ∈ (σ, T]`: the Caccioppoli inequality
between `σ` and `τ`, from a time `σ` where the slice of `u - ψ` is in `L²(U)`. -/
theorem exists_slice_bound (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) {c : Vec d} {r S T : ℝ} (hT0 : t₀ ≤ S) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc S T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηB : tsupport η ⊆ ball c r)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) {Cη : ℝ}
    (hηg : ∀ y, euclideanNorm (PDE.spaceGradC1 η y) ≤ Cη) {t : ℝ} (ht : S < t)
    (htT : t ≤ T) :
    ∃ σ ∈ Ioo S t, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ τ ∈ Ioc σ T,
      ∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2) ≤ B := by
  have hUm : MeasurableSet U := hUL.1.measurableSet
  -- a time `σ` where the slice of `u - ψ` is in `L²(U)`
  have hsub : Ioo S t ⊆ Ioo t₀ t₁ := fun τ hτ =>
    ⟨hT0.trans_lt hτ.1, (hτ.2.trans_le htT).trans hT1⟩
  have hne : (ae (volume.restrict (Ioo S t))).NeBot := by
    refine ae_restrict_neBot.2 ?_
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨σ, hσH, hσ⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hD.1).and
    (ae_restrict_mem measurableSet_Ioo)).exists
  have hσ0 : t₀ < σ := hT0.trans_lt hσ.1
  -- the domination by `|u - ψ|`
  have hdom : ∀ z ∈ U ×ˢ Ioc S T, max (u.toFun z - k) 0 ^ 2 *
      euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 ≤ Cη ^ 2 * (u.toFun z - ψ.toFun z) ^ 2 := by
    intro z hz
    by_cases hzη : z.1 ∈ tsupport η
    · have hg0 : 0 ≤ euclideanNorm (PDE.spaceGradC1 η z.1) := Real.sqrt_nonneg _
      rw [mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ hg0 (hηg z.1) 2)
        (posPart_sq_le_of_le (hψk z hz (hηB hzη))) (sq_nonneg _)
        ((sq_nonneg _).trans (pow_le_pow_left₀ hg0 (hηg z.1) 2))
    · rw [spaceGradC1_eq_zero_of_notMem hzη]
      have : euclideanNorm (0 : Vec d) = 0 := by
        rw [euclideanNorm, euclideanSq_zero', Real.sqrt_zero]
      rw [this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hdomσ : ∀ x ∈ U, η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2 ≤
      (u.toFun (x, σ) - ψ.toFun (x, σ)) ^ 2 := by
    intro x hx
    by_cases hxη : x ∈ tsupport η
    · calc η x ^ 2 * max (u.toFun (x, σ) - k) 0 ^ 2 ≤ 1 * max (u.toFun (x, σ) - k) 0 ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (hη01 x).1 (hη01 x).2) (sq_nonneg _)
        _ ≤ _ := by
            rw [one_mul]
            exact posPart_sq_le_of_le (hψk (x, σ) ⟨hx, hσ.1, hσ.2.le.trans htT⟩ (hηB hxη))
    · rw [image_eq_zero_of_notMem_tsupport hxη]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
  set B₁ : ℝ≥0∞ := ∫⁻ x in U, ENNReal.ofReal ((u.toFun (x, σ) - ψ.toFun (x, σ)) ^ 2)
  set B₂ : ℝ≥0∞ := ∫⁻ z in U ×ˢ Ioo t₀ t₁,
    ENNReal.ofReal (8 * Λ * (Cη ^ 2 * (u.toFun z - ψ.toFun z) ^ 2))
  have hB₁ : B₁ ≠ ⊤ := (hσH.1.integrable_sq.lintegral_lt_top).ne
  have hB₂ : B₂ ≠ ⊤ :=
    ((((u.memL2.sub ψ.memL2).integrable_sq).const_mul (Cη ^ 2)).const_mul
      (8 * Λ)).lintegral_lt_top.ne
  refine ⟨σ, hσ, B₁ + B₂, ENNReal.add_ne_top.2 ⟨hB₁, hB₂⟩, fun τ hτ => ?_⟩
  have hdomστ : ∀ z ∈ U ×ˢ Ioo σ τ, η z.1 ^ 2 * max (u.toFun z - k) 0 ≤
      |u.toFun z - ψ.toFun z| := by
    intro z hz
    by_cases hzη : z.1 ∈ tsupport η
    · calc η z.1 ^ 2 * max (u.toFun z - k) 0 ≤ 1 * max (u.toFun z - k) 0 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (hη01 _).1 (hη01 _).2) (le_max_right _ _)
        _ ≤ _ := by
            rw [one_mul]
            exact posPart_le_of_le (hψk z ⟨hz.1, hσ.1.trans hz.2.1, hz.2.2.le.trans hτ.2⟩
              (hηB hzη))
    · rw [image_eq_zero_of_notMem_tsupport hzη]
      simp
  have hη1 : ∀ x, |η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hη01 x).1], (hη01 x).2⟩
  have h := caccioppoli_absorbed_Ioo hd hΛ a hUL hb ψ u hu hD k hη hη1 hσ0 hτ.1
    (hτ.2.trans_lt hT1) hdomστ
  refine le_self_add.trans (h.trans (add_le_add ?_ ?_))
  · exact setLIntegral_mono' hUm fun x hx => ENNReal.ofReal_le_ofReal (hdomσ x hx)
  · refine (setLIntegral_mono' (hUm.prod measurableSet_Ioo) fun z hz =>
      ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono_set
        (prod_mono subset_rfl (Ioo_subset_Ioo hσ0.le (hτ.2.trans_lt hT1).le)))
    · have h8 : 0 ≤ 8 * Λ := by linarith
      have := hdom z ⟨hz.1, hσ.1.trans hz.2.1, hz.2.2.le.trans hτ.2⟩
      calc 8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2
          = 8 * Λ * (max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this h8

/-! ## Weak continuity in time of `(u - k)₊` -/

/-- **Local strong continuity in time on `(t₀, t₁)`**: `MaximumPrinciple.tendsto_slice_sq` after a
time shift: for `ζ ∈ C¹_c(U)`, `∫ ζ² |u(τ) - u(t)|² → 0` as `τ → t` in `[α, T] ⊆ (t₀, t₁)`. -/
theorem tendsto_slice_sq_Ioo (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) {t₀ t₁ : ℝ} (u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0)) {ζ : Vec d → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {α T t : ℝ}
    (hα : t₀ < α) (hT : T < t₁) (ht : t ∈ Icc α T) :
    Tendsto (fun τ => ∫ x in tsupport ζ, ζ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, t)) ^ 2)
      (𝓝[Icc α T] t) (𝓝 0) := by
  have hJI : Icc 0 (T - α) ⊆ (fun r => r + α) ⁻¹' Ioo t₀ t₁ := fun r hr =>
    show t₀ < r + α ∧ r + α < t₁ from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let uS := PDE.Parabolic.NashLower.restrictParH1 subset_rfl hJI (shiftParH1 α u)
  have huS : IsParabolicSolution a U (Icc 0 (T - α)) uS (fun _ => 0) :=
    isParabolicSolution_restrict subset_rfl hJI (isParabolicSolution_shift a α hu)
  have h := tendsto_slice_sq hΛ a hU uS huS hζ hζc hζU (τ₀ := t - α)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : Tendsto (fun τ => τ - α) (𝓝[Icc α T] t) (𝓝[Icc 0 (T - α)] (t - α)) :=
    (continuous_sub_right α).continuousWithinAt.tendsto_nhdsWithin fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine (h.comp hmap).congr fun τ => ?_
  show ∫ x in tsupport ζ, ζ x ^ 2 * (u.toFun (x, τ - α + α) - u.toFun (x, t - α + α)) ^ 2 = _
  simp only [sub_add_cancel]

/-- **The part near `∂U` vanishes**: `∫_U g² (1 - χ_h)² → 0` as `h = 1/(m+1) → 0`, for
`g ∈ L²(U)` (dominated convergence, `χ_h → 1` on `U`). -/
theorem tendsto_lintegral_tail {U : Set (Vec d)} (hU : IsOpen U) (hne : (Uᶜ).Nonempty)
    {g : Vec d → ℝ} (hg : AEMeasurable g (volume.restrict U))
    (hgt : ∫⁻ x in U, ENNReal.ofReal (g x ^ 2) ≠ ⊤) :
    Tendsto (fun m : ℕ => ∫⁻ x in U,
      ENNReal.ofReal ((g x * (1 - layerChi U (1 / ((m : ℝ) + 1)) x)) ^ 2)) atTop (𝓝 0) := by
  have hUm := hU.measurableSet
  have key := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict U)
    (F := fun (m : ℕ) x => ENNReal.ofReal ((g x * (1 - layerChi U (1 / ((m : ℝ) + 1)) x)) ^ 2))
    (f := fun _ => 0) (fun x => ENNReal.ofReal (g x ^ 2))
    (fun m => ((hg.mul (continuous_const.sub (layerChi_contDiff hUm
      (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).continuous).aemeasurable).pow_const
        2).ennreal_ofReal)
    (fun m => Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (by
      have hh : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h0 := layerChi_nonneg (U := U) hUm hh x
      have h1 := layerChi_le_one (U := U) hh x
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (by linarith) (by linarith))))
    hgt
    ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun x hx => by
      have h1 : Tendsto (fun m : ℕ => (g x * (1 - layerChi U (1 / ((m : ℝ) + 1)) x)) ^ 2) atTop
          (𝓝 ((g x * (1 - 1)) ^ 2)) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_layerChi hU hne hx)).const_mul
          (g x)).pow 2
      have h := ENNReal.tendsto_ofReal h1
      simpa using h))
  simpa using key

/-- **Weak continuity in time of `(u - k)₊` up to `∂U`**: for `g ∈ L²_c(B_r(c))` and `ψ ≤ k` on
`(B_r(c) ∩ U) × (S, T]`, `t₀ ≤ S`, `t ↦ ∫_U (u(t) - k)₊ g` is continuous on `(S, T]`. -/
theorem continuousOn_pairing_posPart (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ}
    (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) {c : Vec d} {r S T : ℝ} (hr : 0 < r) (hT0 : t₀ ≤ S) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc S T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {g : Vec d → ℝ} (hg : PDE.IsL2c (ball c r) g) :
    ContinuousOn (fun t => ∫ x in U, max (u.toFun (x, t) - k) 0 * g x) (Ioc S T) := by
  intro t ht
  have hU := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hne : (Uᶜ).Nonempty := by
    have : Nontrivial (Vec d) := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      infer_instance
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
    rw [hc] at hb
    exact NormedSpace.unbounded_univ ℝ (Vec d) hb
  obtain ⟨hgL, K, hK, hKB, hK0⟩ := hg
  obtain ⟨s, hs0, hsr, hKs⟩ := exists_ball_of_isCompact hK hr hKB
  obtain ⟨η, hη, -, hηB, hη01, hη1, hηg⟩ := exists_ball_cutoff' c hs0 hsr
  obtain ⟨σ, hσ, B, hBt, hBd⟩ := exists_slice_bound hd hΛ a hUL hb ψ u hu hD k hT0 hT1 hψk hη
    hηB hη01 hηg ht.1 ht.2
  have hσ0 : t₀ < σ := hT0.trans_lt hσ.1
  have hIoc : ∀ τ ∈ Ioc σ T, τ ∈ Ioo t₀ t₁ := fun τ hτ => ⟨hσ0.trans hτ.1, hτ.2.trans_lt hT1⟩
  have htσ : t ∈ Ioc σ T := ⟨hσ.2, ht.2⟩
  -- `g ∈ L²(U)`
  have hBm : MeasurableSet (ball c r) := (isOpen_eball c r).measurableSet
  have hgind : (ball c r).indicator g = g := by
    funext x
    by_cases hx : x ∈ ball c r
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hK0 x fun h => hx (hKB h)]
  have hgU : MemLp g 2 (volume.restrict U) := by
    have := (memLp_indicator_iff_restrict hBm).2 hgL
    rw [hgind] at this
    exact this.restrict U
  set G : ℝ≥0∞ := ∫⁻ x in U, ENNReal.ofReal (g x ^ 2) with hGdef
  have hGt : G ≠ ⊤ := hgU.integrable_sq.lintegral_lt_top.ne
  have hgm : AEStronglyMeasurable g (volume.restrict U) := hgU.aestronglyMeasurable
  -- `(u - k)₊ g = η (u - k)₊ g`
  set F : ℝ → Vec d → ℝ := fun τ x => η x * max (u.toFun (x, τ) - k) 0 with hFdef
  have hf : ∀ τ, ∫ x in U, max (u.toFun (x, τ) - k) 0 * g x = ∫ x in U, F τ x * g x := by
    intro τ
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [hFdef, hη1 x (hKs hx), one_mul]
    · simp only [hK0 x hx, mul_zero]
  have hFm : ∀ τ ∈ Ioo t₀ t₁, AEStronglyMeasurable (F τ) (volume.restrict U) := fun τ hτ =>
    hη.continuous.aestronglyMeasurable.mul
      ((((aestronglyMeasurable_slice hU hb hne u hτ).aemeasurable.sub_const k).max
        aemeasurable_const).aestronglyMeasurable)
  have hFB : ∀ τ ∈ Ioc σ T, ∫⁻ x in U, ENNReal.ofReal (F τ x ^ 2) ≤ B := fun τ hτ =>
    (le_of_eq (lintegral_congr fun x => by simp only [hFdef, mul_pow])).trans (hBd τ hτ)
  have hFL : ∀ τ ∈ Ioc σ T, MemLp (F τ) 2 (volume.restrict U) := fun τ hτ =>
    memLp_two_of_lintegral (hFm τ (hIoc τ hτ)) ((hFB τ hτ).trans_lt hBt.lt_top).ne
  -- the cutoff `χ_h`, with `h` such that the part near `∂U` is `< ε / 3`
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have htail := tendsto_lintegral_tail hU hne hgm.aemeasurable hGt
  have htail' : Tendsto (fun m : ℕ => Real.sqrt B.toReal * Real.sqrt (∫⁻ x in U,
      ENNReal.ofReal ((g x * (1 - layerChi U (1 / ((m : ℝ) + 1)) x)) ^ 2)).toReal)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    simpa using (tendsto_const_nhds (x := Real.sqrt B.toReal)).mul h2
  obtain ⟨m, hm⟩ := (htail'.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  have hh : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  set χ := layerChi U (1 / ((m : ℝ) + 1)) with hχdef
  have hχc : ContDiff ℝ 1 χ := (layerChi_contDiff hUm hh).of_le (by exact_mod_cast le_top)
  have hχK : HasCompactSupport χ := layerChi_hasCompactSupport hb hh
  have hχU : tsupport χ ⊆ U := tsupport_layerChi_subset hh
  have hχ0 : ∀ x, 0 ≤ χ x := layerChi_nonneg hUm hh
  have hχ1 : ∀ x, χ x ≤ 1 := layerChi_le_one hh
  set Kχ := tsupport χ with hKχdef
  have hKχm : MeasurableSet Kχ := (isClosed_tsupport χ).measurableSet
  -- the interior part
  set D : ℝ → ℝ := fun τ => ∫ x in Kχ, χ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, t)) ^ 2
    with hDdef
  have hDlim : Tendsto D (𝓝[Ioc S T] t) (𝓝 0) :=
    (tendsto_slice_sq_Ioo hΛ a hU u hu hχc hχK hχU (α := σ) hσ0 hT1 ⟨hσ.2.le, ht.2⟩).mono_left
      (nhdsWithin_le_of_mem (mem_nhdsWithin.2 ⟨Ioi σ, isOpen_Ioi, hσ.2,
        fun τ hτ => ⟨le_of_lt hτ.1, hτ.2.2⟩⟩))
  have hDlim' : Tendsto (fun τ => Real.sqrt (ENNReal.ofReal (D τ)).toReal *
      Real.sqrt G.toReal) (𝓝[Ioc S T] t) (𝓝 0) := by
    have h1 := ((ENNReal.continuous_ofReal.tendsto 0).comp hDlim)
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    have h3 := ((Real.continuous_sqrt.tendsto _).comp h2).mul
      (tendsto_const_nhds (x := Real.sqrt G.toReal))
    simpa using h3
  have hσnhds : Ioi σ ∈ 𝓝[Ioc S T] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hσ.2)
  filter_upwards [hDlim'.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    self_mem_nhdsWithin, hσnhds] with τ hτD hτI hτσ
  have hτ : τ ∈ Ioc σ T := ⟨hτσ, hτI.2⟩
  -- the parts near `∂U`
  have hgχm : AEStronglyMeasurable (fun x => g x * (1 - χ x)) (volume.restrict U) :=
    hgm.mul (continuous_const.sub hχc.continuous).aestronglyMeasurable
  have hTm : ∫⁻ x in U, ENNReal.ofReal ((g x * (1 - χ x)) ^ 2) ≤ G :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (by linarith [hχ1 x]) (by linarith [hχ0 x])))
  have hTmt : ∫⁻ x in U, ENNReal.ofReal ((g x * (1 - χ x)) ^ 2) ≠ ⊤ := ne_top_of_le_ne_top hGt hTm
  have hgχL : MemLp (fun x => g x * (1 - χ x)) 2 (volume.restrict U) :=
    memLp_two_of_lintegral hgχm hTmt
  have hP : ∀ θ ∈ Ioc σ T, |∫ x in U, F θ x * (g x * (1 - χ x))| < ε / 3 := fun θ hθ =>
    (abs_integral_mul_le_sqrt (hFm θ (hIoc θ hθ)).aemeasurable hgχm.aemeasurable (hFB θ hθ)
      le_rfl hBt hTmt).trans_lt hm
  -- the interior part
  have hχF : ∀ θ ∈ Ioc σ T, MemLp (fun x => χ x * F θ x) 2 (volume.restrict U) := fun θ hθ =>
    memLp_two_of_lintegral (hχc.continuous.aestronglyMeasurable.mul (hFm θ (hIoc θ hθ)))
      (ne_top_of_le_ne_top hBt ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 x) (hχ1 x)))).trans
          (hFB θ hθ)))
  have hdec : ∀ θ ∈ Ioc σ T, ∫ x in U, F θ x * g x =
      (∫ x in U, F θ x * (g x * (1 - χ x))) + ∫ x in U, χ x * F θ x * g x := by
    intro θ hθ
    have h1 : Integrable (fun x => F θ x * (g x * (1 - χ x))) (volume.restrict U) :=
      (hFL θ hθ).integrable_mul hgχL
    have h2 : Integrable (fun x => χ x * F θ x * g x) (volume.restrict U) :=
      (hχF θ hθ).integrable_mul hgU
    rw [← integral_add h1 h2]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hΔ : MemLp (fun x => u.toFun (x, τ) - u.toFun (x, t)) 2 (volume.restrict Kχ) :=
    (u.sliceL2loc τ (hIoc τ hτ) Kχ hχK hχU).sub (u.sliceL2loc t (hIoc t htσ) Kχ hχK hχU)
  have hDint : Integrable (fun x => χ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, t)) ^ 2)
      (volume.restrict Kχ) :=
    hΔ.integrable_sq.mono' ((hχc.continuous.pow 2).aestronglyMeasurable.mul
      hΔ.integrable_sq.aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ0 x) (hχ1 x)))
  have hAbd : ∫⁻ x in U, ENNReal.ofReal ((χ x * F τ x - χ x * F t x) ^ 2) ≤
      ENNReal.ofReal (D τ) := by
    set f : Vec d → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (χ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, t)) ^ 2) with hfdef
    have hfi : ∀ x, f x = Kχ.indicator f x := fun x => by
      by_cases hx : x ∈ Kχ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hfdef]
        simp [image_eq_zero_of_notMem_tsupport hx]
    calc ∫⁻ x in U, ENNReal.ofReal ((χ x * F τ x - χ x * F t x) ^ 2) ≤ ∫⁻ x in U, f x := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          have hl := abs_max_sub_max_le_abs (u.toFun (x, τ) - k) (u.toFun (x, t) - k) 0
          rw [sub_sub_sub_cancel_right] at hl
          have e : χ x * F τ x - χ x * F t x =
              χ x * η x * (max (u.toFun (x, τ) - k) 0 - max (u.toFun (x, t) - k) 0) := by
            simp only [hFdef]; ring
          rw [e, mul_pow, mul_pow]
          have hη2 : η x ^ 2 ≤ 1 := pow_le_one₀ (hη01 x).1 (hη01 x).2
          have hm2 : (max (u.toFun (x, τ) - k) 0 - max (u.toFun (x, t) - k) 0) ^ 2 ≤
              (u.toFun (x, τ) - u.toFun (x, t)) ^ 2 := by
            rw [← sq_abs (max _ _ - _), ← sq_abs (u.toFun (x, τ) - _)]
            exact pow_le_pow_left₀ (abs_nonneg _) hl 2
          calc χ x ^ 2 * η x ^ 2 * (max (u.toFun (x, τ) - k) 0 -
                max (u.toFun (x, t) - k) 0) ^ 2
              ≤ χ x ^ 2 * 1 * (u.toFun (x, τ) - u.toFun (x, t)) ^ 2 := by gcongr
            _ = _ := by ring
      _ = ∫⁻ x in U, Kχ.indicator f x := lintegral_congr hfi
      _ ≤ ∫⁻ x, Kχ.indicator f x := setLIntegral_le_lintegral U _
      _ = ∫⁻ x in Kχ, f x := lintegral_indicator hKχm f
      _ = ENNReal.ofReal (D τ) :=
          (ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ fun x => by positivity)).symm
  have hQ : |(∫ x in U, χ x * F τ x * g x) - ∫ x in U, χ x * F t x * g x| < ε / 3 := by
    have h1 : Integrable (fun x => χ x * F τ x * g x) (volume.restrict U) :=
      (hχF τ hτ).integrable_mul hgU
    have h2 : Integrable (fun x => χ x * F t x * g x) (volume.restrict U) :=
      (hχF t htσ).integrable_mul hgU
    rw [← integral_sub h1 h2]
    have e : (∫ x in U, χ x * F τ x * g x - χ x * F t x * g x) =
        ∫ x in U, (χ x * F τ x - χ x * F t x) * g x :=
      integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e]
    exact (abs_integral_mul_le_sqrt ((hχF τ hτ).sub (hχF t htσ)).aestronglyMeasurable.aemeasurable
      hgm.aemeasurable hAbd le_rfl ENNReal.ofReal_ne_top hGt).trans_lt hτD
  rw [Real.dist_eq, hf τ, hf t, hdec τ hτ, hdec t htσ]
  have e : ((∫ x in U, F τ x * (g x * (1 - χ x))) + ∫ x in U, χ x * F τ x * g x) -
      ((∫ x in U, F t x * (g x * (1 - χ x))) + ∫ x in U, χ x * F t x * g x) =
      (∫ x in U, F τ x * (g x * (1 - χ x))) +
        ((∫ x in U, χ x * F τ x * g x) - ∫ x in U, χ x * F t x * g x) +
          -(∫ x in U, F t x * (g x * (1 - χ x))) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans_lt ?_
  rw [abs_neg]
  linarith [hP τ hτ, hP t htσ, hQ]

/-! ## The slices of the extension by zero are in `H¹` of the ball -/

/-- **The slices of `1_U η (u - k)₊` are in `H¹(ℝ^d)`** at a.e. time of `J ⊆ (t₀, t₁)` where
`η (u - k)₊ ≤ |u - ψ|` on `U`: they are dominated by the `H¹₀(U)` slices of `|u - ψ|`, and extend
by zero (the argument of `hasDeGiorgiEnergy_frame`). -/
theorem ae_exists_cutExt_H1 {U : Set (Vec d)} (hUL : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) {J : Set ℝ} (hJ : J ⊆ Ioo t₀ t₁)
    (hdom : ∀ y ∈ U, ∀ τ ∈ J, η y * max (u.toFun (y, τ) - k) 0 ≤
      |u.toFun (y, τ) - ψ.toFun (y, τ)|) :
    ∀ᵐ τ ∂(volume.restrict J), τ ∈ J → ∃ f : PDE.H1Function (univ : Set (Vec d)),
      f.toFun = (fun y => cutExt U η u.toFun k (y, τ)) ∧
        f.grad = (fun y => cutExtGrad U η u.toFun u.grad k (y, τ)) := by
  have hU : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hUt : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hmono : volume.restrict J ≤ volume.restrict (Ioo t₀ t₁) := Measure.restrict_mono hJ le_rfl
  have hsl := PDE.Parabolic.Energy.ae_slice_memLp hUm u.memL2
  have hslg (i : Fin d) := PDE.Parabolic.Energy.ae_slice_memLp hUm (u.gradMemL2 i)
  obtain ⟨L, hL0, hLip⟩ := exists_eucLip_of_contDiff hη hηc
  have hη1' : ∀ y, |η y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  filter_upwards [ae_mono hmono hsl, ae_mono hmono (ae_all_iff.2 hslg),
    ae_mono hmono u.sliceWeakGradient, ae_mono hmono hD.1] with τ hψt hgt hw hFτ hτ
  let ut : PDE.H1Function U :=
    ⟨PDE.parSlice u.toFun τ, PDE.parSlice u.grad τ,
      (memLp_indicator_iff_restrict hUm).1 hψt,
      fun i => (memLp_indicator_iff_restrict hUm).1 (hgt i), hw⟩
  let up := PDE.Ch4Infra.positivePartOpen hU ut k
    (PDE.Ch4Infra.memL2On_positivePart_of_finite ut hUt k)
  let um := PDE.Ch4Infra.mulLip hU up hLip hL0 hη1'
  have hH : H01 U um.toFun um.grad := H01_of_nonneg_of_le hU hUt um (H01_abs hU hUt hFτ)
    (ae_of_all _ fun y => mul_nonneg (hη01 y).1 (le_max_right _ _))
    (ae_restrict_of_forall_mem hUm fun y hy => hdom y hy τ hτ)
  exact ⟨PDE.H10Function.zeroExtendToH1 isOpen_univ hU (subset_univ U) hH.toH10Function,
    rfl, rfl⟩

/-- The extension by zero of `(u - k)₊` outside `U × (t₀, t₁)`. -/
def truncExt (U : Set (Vec d)) (t₀ t₁ : ℝ) (u : Vec d × ℝ → ℝ) (k : ℝ) : Vec d × ℝ → ℝ :=
  (U ×ˢ Ioo t₀ t₁).indicator fun z => max (u z - k) 0

/-- Its spatial gradient `1_{U × (t₀, t₁)} 1_{u > k} ∇u`. -/
def truncExtGrad (U : Set (Vec d)) (t₀ t₁ : ℝ) (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d)
    (k : ℝ) : Vec d × ℝ → Vec d :=
  (U ×ˢ Ioo t₀ t₁).indicator fun z => (if 0 < u z - k then (1 : ℝ) else 0) • Du z

theorem classicalGradient_eq_zero_of_eq_one {η : Vec d → ℝ} {V : Set (Vec d)} (hV : IsOpen V)
    (h1 : ∀ y ∈ V, η y = 1) {y : Vec d} (hy : y ∈ V) : PDE.classicalGradient η y = 0 := by
  have h : η =ᶠ[𝓝 y] fun _ => (1 : ℝ) := Filter.eventually_of_mem (hV.mem_nhds hy) h1
  funext i
  simp [PDE.classicalGradient, h.fderiv_eq]

/-- **The slices of the extension by zero have a weak gradient on the ball**: at a.e. time of
`J ⊆ (t₀, t₁)`, if `ψ ≤ k` on `(B_r(c) ∩ U) × J`, the slice of `1_U (u - k)₊` has the weak
gradient `1_U 1_{u > k} ∇u` on `B_r(c)`; near each test function it agrees with
`1_U η (u - k)₊` for a cutoff `η = 1` there (`ae_exists_cutExt_H1`). -/
theorem ae_hasWeakGradientOn_truncExt {U : Set (Vec d)} (hUL : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    (k : ℝ) {c : Vec d} {r : ℝ} (hr : 0 < r) {J : Set ℝ} (hJ : J ⊆ Ioo t₀ t₁)
    (hψk : ∀ y ∈ U, y ∈ ball c r → ∀ τ ∈ J, ψ.toFun (y, τ) ≤ k) :
    ∀ᵐ τ ∂(volume.restrict J), τ ∈ J → PDE.HasWeakGradientOn (ball c r)
      (fun y => truncExt U t₀ t₁ u.toFun k (y, τ))
      (fun y => truncExtGrad U t₀ t₁ u.toFun u.grad k (y, τ)) := by
  set sq : ℕ → ℝ := fun n => r * ((n : ℝ) + 1) / ((n : ℝ) + 2) with hsqdef
  have hs0 : ∀ n, 0 ≤ sq n := fun n => by positivity
  have hsr : ∀ n, sq n < r := fun n => by
    simp only [hsqdef]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  choose η hη hηc hηB hη01 hη1 _ using fun n => exists_ball_cutoff' c (hs0 n) (hsr n)
  have hall : ∀ n, ∀ᵐ τ ∂(volume.restrict J), τ ∈ J →
      ∃ f : PDE.H1Function (univ : Set (Vec d)),
        f.toFun = (fun y => cutExt U (η n) u.toFun k (y, τ)) ∧
          f.grad = (fun y => cutExtGrad U (η n) u.toFun u.grad k (y, τ)) := fun n =>
    ae_exists_cutExt_H1 hUL hb ψ u hD k (hη n) (hηc n) (hη01 n) hJ fun y hy τ hτ => by
      by_cases hyη : y ∈ tsupport (η n)
      · calc η n y * max (u.toFun (y, τ) - k) 0 ≤ 1 * max (u.toFun (y, τ) - k) 0 :=
              mul_le_mul_of_nonneg_right (hη01 n y).2 (le_max_right _ _)
          _ ≤ _ := by rw [one_mul]; exact posPart_le_of_le (hψk y hy (hηB n hyη) τ hτ)
      · rw [image_eq_zero_of_notMem_tsupport hyη, zero_mul]
        exact abs_nonneg _
  filter_upwards [ae_all_iff.2 hall] with τ hτall hτ
  intro i φ hφ hφc hφB
  obtain ⟨s, -, hsr', hKs⟩ := exists_ball_of_isCompact hφc.isCompact hr hφB
  obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - s))
  have hsn : s ≤ sq n := by
    have hrs : 0 < r - s := by linarith
    rw [div_lt_iff₀ hrs] at hn
    simp only [hsqdef]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨f, hf1, hf2⟩ := hτall n hτ
  have hW : PDE.HasWeakGradientOn univ (fun y => cutExt U (η n) u.toFun k (y, τ))
      (fun y => cutExtGrad U (η n) u.toFun u.grad k (y, τ)) := by
    rw [← hf1, ← hf2]
    exact f.hasWeakGradient
  have h := PDE.Parabolic.Rescale.hasWeakGradientOn_mono_set (subset_univ (ball c r)) hW i φ hφ
    hφc hφB
  have hin : ∀ x ∈ tsupport φ, cutExt U (η n) u.toFun k (x, τ) =
      truncExt U t₀ t₁ u.toFun k (x, τ) ∧ cutExtGrad U (η n) u.toFun u.grad k (x, τ) =
        truncExtGrad U t₀ t₁ u.toFun u.grad k (x, τ) := by
    intro x hx
    have hxs : x ∈ ball c (sq n) := lt_of_lt_of_le (hKs hx) hsn
    have h1 := hη1 n x hxs
    have h0 := classicalGradient_eq_zero_of_eq_one (isOpen_eball c (sq n)) (hη1 n) hxs
    by_cases hxU : x ∈ U
    · have hxτ : (x, τ) ∈ U ×ˢ Ioo t₀ t₁ := ⟨hxU, hJ hτ⟩
      simp only [cutExt, cutExtGrad, truncExt, truncExtGrad, indicator_of_mem hxU,
        indicator_of_mem hxτ, h1, h0, one_mul, one_smul, smul_zero, add_zero]
      refine ⟨trivial, ?_⟩
      by_cases hk : k < u.toFun (x, τ)
      · rw [indicator_of_mem (show x ∈ {y' | k < u.toFun (y', τ)} from hk)]
        simp [sub_pos.2 hk]
      · rw [indicator_of_notMem (show x ∉ {y' | k < u.toFun (y', τ)} from hk)]
        simp [show ¬(0 < u.toFun (x, τ) - k) from fun h' => hk (sub_pos.1 h')]
    · have hxτ : (x, τ) ∉ U ×ˢ Ioo t₀ t₁ := fun h' => hxU h'.1
      simp only [cutExt, cutExtGrad, truncExt, truncExtGrad, indicator_of_notMem hxU,
        indicator_of_notMem hxτ]
      exact ⟨trivial, trivial⟩
  have hBm : MeasurableSet (ball c r) := (isOpen_eball c r).measurableSet
  convert h using 1
  · refine setIntegral_congr_fun hBm fun x _ => ?_
    by_cases hx : x ∈ tsupport φ
    · simp only [(hin x hx).1]
    · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  · congr 1
    refine setIntegral_congr_fun hBm fun x _ => ?_
    by_cases hx : x ∈ tsupport φ
    · simp only [(hin x hx).2]
    · simp [image_eq_zero_of_notMem_tsupport hx]

end E3

end QSH
