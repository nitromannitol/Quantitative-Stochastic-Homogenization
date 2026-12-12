import QuantitativeStochasticHomogenization.AppE.PropositionE3TruncHarnack
import QuantitativeStochasticHomogenization.AppE.PropositionE3Initial
import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicCutoff

/-!
# Proposition E.3: the weak Harnack inequality for the truncations on cylinders crossing `t₀`

Armstrong–Kuusi–Mourrat, Appendix E, Proposition E.3 (AKM.txt 30267–30289). Filled gap: the book
proves E.3 in one sentence by the parabolic De Giorgi–Nash–Moser theory (AKM.txt 30288–30289).
Its weak Harnack step (`TruncationWeakHarnack`, AppE/PropositionE3Oscillation.lean) was proved in
AppE/PropositionE3TruncHarnack.lean on the cylinders `B_r(c) × (T - r², T]` with `t₀ ≤ T - r²`.
Here the cylinders crossing the initial time, `T - r² < t₀ < T`, with `ψ ≤ k` on
`(B_r(c) ∩ U) × (t₀, T]`: the extension by zero `w = 1_{U × (t₀, t₁)} (u - k)₊` is a weak
subsolution across `t₀`, since `u = ψ ≤ k` at `t₀` (the initial condition of (E.12),
AKM.txt 30278):

* `tendsto_slice_initial`: `∫_U η² (u(τ) - k)₊² → 0` as `τ ↓ t₀`, for a cutoff `η` of `B_r(c)`
  (the Caccioppoli inequality from a time `σ ↓ t₀` with a small slice,
  `exists_small_slice_near_initial`);
* `truncInitPar`: `w` in `H¹_par(B_r(c) × (T - r², T])`;
* `truncInitPar_isParabolicWeakSubsolution`: the test function `φ θ_δ`, `θ_δ` a time cutoff
  vanishing up to `t₀ + δ`, in `trunc_integral_nonpos`, and `δ → 0`;
* `truncWeakHarnack_initial`, `truncationWeakHarnack_cylinders`, `truncationWeakHarnack_holds`:
  `TruncationWeakHarnack` on every cylinder with top time `≤ t₁`.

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

/-! ## The slices of `(u - k)₊` vanish at the initial time -/

/-- `∫_{U × (t₀, τ)} f → 0` as `τ ↓ t₀`, for `∫_{U × (t₀, t₁)} f < ∞`. -/
theorem tendsto_setLIntegral_Ioo_initial {U : Set (Vec d)} (hUm : MeasurableSet U) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {f : Vec d × ℝ → ℝ≥0∞} (hf : ∫⁻ z in U ×ˢ Ioo t₀ t₁, f z ≠ ⊤) :
    Tendsto (fun τ => ∫⁻ z in U ×ˢ Ioo t₀ τ, f z) (𝓝[>] t₀) (𝓝 0) := by
  set ν := (volume.restrict (U ×ˢ Ioo t₀ t₁)).withDensity f
  have hν : ∀ τ, τ ≤ t₁ → ∫⁻ z in U ×ˢ Ioo t₀ τ, f z = ν (U ×ˢ Ioo t₀ τ) := by
    intro τ hτ
    rw [withDensity_apply _ (hUm.prod measurableSet_Ioo),
      Measure.restrict_restrict (hUm.prod measurableSet_Ioo),
      inter_eq_left.2 (prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hτ))]
  set δ : ℕ → ℝ := fun n => (t₁ - t₀) * (1 / ((n : ℝ) + 1))
  have hδ : ∀ n, 0 < δ n := fun n => mul_pos (by linarith) (by positivity)
  have hδ1 : ∀ n, δ n ≤ t₁ - t₀ := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact mul_le_of_le_one_right (by linarith) h1
  have hδanti : Antitone δ := fun m n hmn => by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith))
      (by linarith)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul (t₁ - t₀)
    rwa [mul_zero] at h
  have hfin : ν (U ×ˢ Ioo t₀ (t₀ + δ 0)) ≠ ⊤ := by
    rw [← hν _ (by linarith [hδ1 0])]
    exact ne_top_of_le_ne_top hf
      (lintegral_mono_set (prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (by linarith [hδ1 0]))))
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => U ×ˢ Ioo t₀ (t₀ + δ n))
    (fun n => (hUm.prod measurableSet_Ioo).nullMeasurableSet)
    (fun m n hmn => prod_mono subset_rfl (Ioo_subset_Ioo le_rfl (by linarith [hδanti hmn])))
    ⟨0, hfin⟩
  have hempty : (⋂ n, U ×ˢ Ioo t₀ (t₀ + δ n)) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h0 := (mem_iInter.1 hz 0).2.1
    obtain ⟨n, hn⟩ := (hδlim.eventually (gt_mem_nhds (show 0 < z.2 - t₀ by linarith))).exists
    have := (mem_iInter.1 hz n).2.2
    linarith
  rw [hempty, measure_empty] at hlim
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hlim ε hε)
  filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + δ N by linarith [hδ N])] with τ hτ
  rw [hν τ (by linarith [hτ.2, hδ1 N])]
  exact (measure_mono (prod_mono subset_rfl (Ioo_subset_Ioo le_rfl hτ.2.le))).trans (hN N le_rfl)

section Decay

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r T : ℝ}

/-- **The slice at `τ` after `t₀`**: `∫_U η² (u(τ) - k)₊² ≤ ε + 8Λ ∫_{U × (t₀, τ)} (u - k)₊² |∇η|²`
for every `ε > 0`, when `ψ ≤ k` on `(B_r(c) ∩ U) × (t₀, T]` and `η` is a cutoff of `B_r(c)`: the
Caccioppoli inequality `caccioppoli_absorbed_Ioo` from a time `σ ∈ (t₀, τ)` with a slice
`≤ ε` (`exists_small_slice_near_initial`, the initial condition). -/
theorem slice_le_initial (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηB : tsupport η ⊆ ball c r) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    {τ : ℝ} (hτ : τ ∈ Ioc t₀ T) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2) ≤
      ENNReal.ofReal ε + ∫⁻ z in U ×ˢ Ioo t₀ τ, ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun y => η y ^ 2) := hη.pow 2
  have hwc : HasCompactSupport (fun y => η y ^ 2) :=
    hηc.comp_left (g := fun s : ℝ => s ^ 2) (by norm_num)
  have hw01 : ∀ y, 0 ≤ η y ^ 2 ∧ η y ^ 2 ≤ 1 := fun y =>
    ⟨sq_nonneg _, pow_le_one₀ (hη01 y).1 (hη01 y).2⟩
  have hψ' : ∀ y ∈ U, η y ^ 2 ≠ 0 → ∀ σ ∈ Ioo t₀ τ, ψ.toFun (y, σ) ≤ k := fun y hy hy0 σ hσ =>
    hψk (y, σ) ⟨hy, hσ.1, hσ.2.le.trans hτ.2⟩
      (hηB (subset_tsupport η (Function.mem_support.2 fun h => hy0 (by rw [h]; norm_num))))
  obtain ⟨σ, hσ, hsmall⟩ := exists_small_slice_near_initial hΛ a hUL.1 hb.measure_lt_top ψ u hu
    hD hM hw hwc hw01 (τ₀ := τ) (hτ.2.trans hT1.le) hψ' hε ⟨hτ.1, le_rfl⟩
  have hη1 : ∀ x, |η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hη01 x).1], (hη01 x).2⟩
  have hdom : ∀ z ∈ U ×ˢ Ioo σ τ, η z.1 ^ 2 * max (u.toFun z - k) 0 ≤
      |u.toFun z - ψ.toFun z| := by
    intro z hz
    by_cases hzη : z.1 ∈ tsupport η
    · calc η z.1 ^ 2 * max (u.toFun z - k) 0 ≤ 1 * max (u.toFun z - k) 0 :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (hη01 _).1 (hη01 _).2) (le_max_right _ _)
        _ ≤ _ := by
            rw [one_mul]
            exact posPart_le_of_le
              (hψk z ⟨hz.1, hσ.1.trans hz.2.1, hz.2.2.le.trans hτ.2⟩ (hηB hzη))
    · rw [image_eq_zero_of_notMem_tsupport hzη]
      simp
  have h := caccioppoli_absorbed_Ioo hd hΛ a hUL hb ψ u hu hD k hη hη1 hσ.1 hσ.2
    (hτ.2.trans_lt hT1) hdom
  exact le_self_add.trans (h.trans (add_le_add hsmall
    (lintegral_mono_set (prod_mono subset_rfl (Ioo_subset_Ioo hσ.1.le le_rfl)))))

/-- **The slices of `(u - k)₊` vanish at `t₀`**: `∫_U η² (u(τ) - k)₊² → 0` as `τ ↓ t₀`, when
`ψ ≤ k` on `(B_r(c) ∩ U) × (t₀, T]` and `η` is a cutoff of `B_r(c)`. -/
theorem tendsto_slice_initial (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηB : tsupport η ⊆ ball c r) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) {Cη : ℝ}
    (hηg : ∀ y, euclideanNorm (PDE.spaceGradC1 η y) ≤ Cη) :
    Tendsto (fun τ => ∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2))
      (𝓝[>] t₀) (𝓝 0) := by
  have hUm : MeasurableSet U := hUL.1.measurableSet
  set f : Vec d × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (8 * Λ * (Cη ^ 2 * (u.toFun z - ψ.toFun z) ^ 2)) with hfdef
  have hf : ∫⁻ z in U ×ˢ Ioo t₀ t₁, f z ≠ ⊤ :=
    ((((u.memL2.sub ψ.memL2).integrable_sq).const_mul (Cη ^ 2)).const_mul
      (8 * Λ)).lintegral_lt_top.ne
  have hR := tendsto_setLIntegral_Ioo_initial hUm (ht0T.trans hT1) hf
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have he : 0 < ε.toReal / 2 := by have := ENNReal.toReal_pos hε.ne' hεt; linarith
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hR (ENNReal.ofReal (ε.toReal / 2))
    (ENNReal.ofReal_pos.2 he), Ioc_mem_nhdsGT ht0T] with τ hτR hτ
  refine (slice_le_initial ψ u k hd hΛ a hUL hb hu hD hM hT1 hψk hη hηc hηB hη01 hτ he).trans ?_
  have h8 : 0 ≤ 8 * Λ := by linarith
  calc ENNReal.ofReal (ε.toReal / 2) + ∫⁻ z in U ×ˢ Ioo t₀ τ, ENNReal.ofReal
        (8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2)
      ≤ ENNReal.ofReal (ε.toReal / 2) + ∫⁻ z in U ×ˢ Ioo t₀ τ, f z := by
        refine add_le_add le_rfl (setLIntegral_mono' (hUm.prod measurableSet_Ioo) fun z hz =>
          ENNReal.ofReal_le_ofReal ?_)
        have hdom : max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2 ≤
            Cη ^ 2 * (u.toFun z - ψ.toFun z) ^ 2 := by
          by_cases hzη : z.1 ∈ tsupport η
          · have hg0 : 0 ≤ euclideanNorm (PDE.spaceGradC1 η z.1) := Real.sqrt_nonneg _
            rw [mul_comm]
            exact mul_le_mul (pow_le_pow_left₀ hg0 (hηg z.1) 2)
              (posPart_sq_le_of_le (hψk z ⟨hz.1, hz.2.1, hz.2.2.le.trans hτ.2⟩ (hηB hzη)))
              (sq_nonneg _) ((sq_nonneg _).trans (pow_le_pow_left₀ hg0 (hηg z.1) 2))
          · rw [spaceGradC1_eq_zero_of_notMem hzη]
            have : euclideanNorm (0 : Vec d) = 0 := by
              rw [euclideanNorm, euclideanSq_zero', Real.sqrt_zero]
            rw [this]
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            positivity
        calc 8 * Λ * max (u.toFun z - k) 0 ^ 2 * euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2
            = 8 * Λ * (max (u.toFun z - k) 0 ^ 2 *
                euclideanNorm (PDE.spaceGradC1 η z.1) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdom h8
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add le_rfl hτR
    _ = ε := by rw [← ENNReal.ofReal_add he.le he.le, add_halves, ENNReal.ofReal_toReal hεt]

end Decay

/-! ## The extension by zero across `t₀` is in `H¹_par` of the cylinder -/

theorem truncExt_eq_zero_of_le {U : Set (Vec d)} {t₀ t₁ : ℝ} (u : Vec d × ℝ → ℝ) (k : ℝ)
    {z : Vec d × ℝ} (hz : z.2 ≤ t₀) : truncExt U t₀ t₁ u k z = 0 :=
  indicator_of_notMem (fun h => absurd h.2.1 (not_lt.2 hz)) _

theorem truncExtGrad_eq_zero_of_le {U : Set (Vec d)} {t₀ t₁ : ℝ} (u : Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) (k : ℝ) {z : Vec d × ℝ} (hz : z.2 ≤ t₀) :
    truncExtGrad U t₀ t₁ u Du k z = 0 :=
  indicator_of_notMem (fun h => absurd h.2.1 (not_lt.2 hz)) _

section Fields

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r T : ℝ}

theorem memLp_truncExt_init (hUm : MeasurableSet U)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k) :
    MemLp (truncExt U t₀ t₁ u.toFun k) 2 (volume.restrict (ball c r ×ˢ Ioc (T - r ^ 2) T)) := by
  have hS : MeasurableSet (ball c r ×ˢ Ioc t₀ T) :=
    (isOpen_eball c r).measurableSet.prod measurableSet_Ioc
  have h2 := ((memLp_indicator_iff_restrict hS).2 (memLp_truncExt ψ u k hUm hψk)).restrict
    (ball c r ×ˢ Ioc (T - r ^ 2) T)
  refine h2.ae_eq ((ae_restrict_iff' ((isOpen_eball c r).measurableSet.prod
    measurableSet_Ioc)).2 (ae_of_all _ fun z hz => ?_))
  by_cases hzt : t₀ < z.2
  · rw [indicator_of_mem (show z ∈ ball c r ×ˢ Ioc t₀ T from ⟨hz.1, hzt, hz.2.2⟩)]
  · rw [indicator_of_notMem (fun h => hzt h.2.1), truncExt_eq_zero_of_le _ _ (not_lt.1 hzt)]

/-- **Weak continuity in time of `w` across `t₀`**: for `g ∈ L²_c(B_r(c))`,
`t ↦ ∫ w(t) g` is continuous on `(T - r², T]`: it is `0` up to `t₀`, continuous after `t₀`
(`continuousOn_pairing_truncExt`), and tends to `0` as `t ↓ t₀` (`tendsto_slice_initial`). -/
theorem continuousOn_pairing_truncExt_init (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ)
    (hr : 0 < r) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {g : Vec d → ℝ} (hg : PDE.IsL2c (ball c r) g) :
    ContinuousOn (fun t => ∫ x in ball c r, truncExt U t₀ t₁ u.toFun k (x, t) * g x)
      (Ioc (T - r ^ 2) T) := by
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
  set P : ℝ → ℝ := fun t => ∫ x in ball c r, truncExt U t₀ t₁ u.toFun k (x, t) * g x with hPdef
  have hP0 : ∀ t, t ≤ t₀ → P t = 0 := fun t ht => by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    show truncExt U t₀ t₁ u.toFun k (x, t) * g x = 0
    rw [truncExt_eq_zero_of_le _ _ (show (x, t).2 ≤ t₀ from ht), zero_mul]
  have hcont : ContinuousOn P (Ioc t₀ T) :=
    continuousOn_pairing_truncExt ψ u k hd hΛ a hUL hb hu hD hr le_rfl hT1 hψk hg
  -- the limit at `t₀` from above
  obtain ⟨hgL, K, hK, hKB, hK0⟩ := hg
  obtain ⟨s, hs0, hsr, hKs⟩ := exists_ball_of_isCompact hK hr hKB
  obtain ⟨η, hη, hηc, hηB, hη01, hη1, hηg⟩ := exists_ball_cutoff' c hs0 hsr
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
  have hg0 : ∀ x ∉ ball c r, g x = 0 := fun x hx => hK0 x fun h => hx (hKB h)
  have hPU : ∀ t ∈ Ioo t₀ t₁, P t = ∫ x in U, (η x * max (u.toFun (x, t) - k) 0) * g x := by
    intro t ht
    calc P t = ∫ x, truncExt U t₀ t₁ u.toFun k (x, t) * g x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hg0 x hx, mul_zero]
      _ = ∫ x, U.indicator (fun y => (η y * max (u.toFun (y, t) - k) 0) * g y) x := by
          congr 1
          funext x
          rw [truncExt_slice u.toFun k ht x]
          by_cases hx : x ∈ U
          · rw [indicator_of_mem hx, indicator_of_mem hx]
            by_cases hxK : x ∈ K
            · rw [hη1 x (hKs hxK), one_mul]
            · rw [hK0 x hxK, mul_zero, mul_zero]
          · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
      _ = _ := integral_indicator hUm
  have hdec := tendsto_slice_initial ψ u k hd hΛ a hUL hb hu hD hM ht0T hT1 hψk hη hηc hηB hη01
    hηg
  have hlim : Tendsto P (𝓝[>] t₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    set q : ℝ := e / (Real.sqrt G.toReal + 1) with hqdef
    have hq : 0 < q := div_pos he (by positivity)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hdec (ENNReal.ofReal (q ^ 2))
      (ENNReal.ofReal_pos.2 (by positivity)), Ioo_mem_nhdsGT (ht0T.trans hT1)] with t hts ht
    rw [Real.dist_eq, sub_zero, hPU t ht]
    have hm : AEMeasurable (fun x => η x * max (u.toFun (x, t) - k) 0) (volume.restrict U) :=
      hη.continuous.aemeasurable.mul
        (((aestronglyMeasurable_slice hU hb hne u ht).aemeasurable.sub_const k).max
          aemeasurable_const)
    have ha : ∫⁻ x in U, ENNReal.ofReal ((η x * max (u.toFun (x, t) - k) 0) ^ 2) ≤
        ENNReal.ofReal (q ^ 2) :=
      (le_of_eq (lintegral_congr fun x => by rw [mul_pow])).trans hts
    refine (abs_integral_mul_le_sqrt hm hgU.aestronglyMeasurable.aemeasurable ha le_rfl
      ENNReal.ofReal_ne_top hGt).trans_lt ?_
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq hq.le, hqdef, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg G.toReal]
  -- the three cases
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · have hev : P =ᶠ[𝓝[Ioc (T - r ^ 2) T] t] fun _ => 0 :=
      nhdsWithin_le_nhds (by filter_upwards [Iio_mem_nhds hlt] with s hs using hP0 s hs.le)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (hP0 t hlt.le)
  · subst heq
    have h1 : ContinuousWithinAt P (Iic t) t :=
      continuousWithinAt_const.congr (fun s hs => hP0 s hs) (hP0 t le_rfl)
    have h2 : ContinuousWithinAt P (Ioi t) t := by
      rw [ContinuousWithinAt, hP0 t le_rfl]; exact hlim
    exact (h1.union h2).mono fun s _ => (le_or_gt s t).imp id id
  · exact (hcont t ⟨hgt, ht.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi t₀, isOpen_Ioi, hgt, fun s hs => ⟨hs.1, hs.2.2⟩⟩)

/-- **`w = 1_{U × (t₀, t₁)} (u - k)₊` is in `H¹_par(B_r(c) × (T - r², T])`** when
`t₀ < T < t₁` and `ψ ≤ k` on `(B_r(c) ∩ U) × (t₀, T]`, with the gradient `1_U 1_{u > k} ∇u`
after `t₀` and `0` before. -/
def truncInitPar (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ)
    (hr : 0 < r) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k) :
    PDE.ParH1Function (PDE.euclideanBall c r) (Ioc (T - r ^ 2) T) where
  toFun := truncExt U t₀ t₁ u.toFun k
  grad := truncExtGrad U t₀ t₁ u.toFun u.grad k
  memL2 := by
    rw [← ball_eq_euclideanBall c hr]
    exact memLp_truncExt_init ψ u k hUL.1.measurableSet hψk
  gradMemL2 := memLp_truncExtGrad u k hUL.1.measurableSet _
  sliceWeakGradient := by
    have hJ : Ioc t₀ T ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt hT1⟩
    have h1 := (ae_restrict_iff' measurableSet_Ioc).1
      (ae_hasWeakGradientOn_truncExt hUL hb ψ u hD k hr hJ
        (fun y hy hyB τ hτ => hψk (y, τ) ⟨hy, hτ⟩ hyB))
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioc] with τ hτ hτI
    rw [← ball_eq_euclideanBall c hr]
    by_cases hτJ : t₀ < τ
    · exact hτ ⟨hτJ, hτI.2⟩ ⟨hτJ, hτI.2⟩
    · have h0 : PDE.parSlice (truncExt U t₀ t₁ u.toFun k) τ = 0 := funext fun x =>
        truncExt_eq_zero_of_le _ _ (show (x, τ).2 ≤ t₀ from not_lt.1 hτJ)
      have h0' : PDE.parSlice (truncExtGrad U t₀ t₁ u.toFun u.grad k) τ = 0 := funext fun x =>
        truncExtGrad_eq_zero_of_le _ _ _ (show (x, τ).2 ≤ t₀ from not_lt.1 hτJ)
      rw [h0, h0']
      exact PDE.HasWeakGradientOn.zero
  sliceL2loc := by
    intro t ht K hK hKB
    rw [← ball_eq_euclideanBall c hr] at hKB
    by_cases htt : t₀ < t
    · exact memLp_truncExt_slice ψ u k hd hΛ a hUL hb hu hD hr le_rfl hT1 hψk ⟨htt, ht.2⟩ hK hKB
    · have h0 : PDE.parSlice (truncExt U t₀ t₁ u.toFun k) t = 0 := funext fun x =>
        truncExt_eq_zero_of_le _ _ (show (x, t).2 ≤ t₀ from not_lt.1 htt)
      rw [h0]
      exact MemLp.zero
  weakCont := by
    intro g hg
    rw [← ball_eq_euclideanBall c hr] at hg ⊢
    exact continuousOn_pairing_truncExt_init ψ u k hd hΛ a hUL hb hu hD hM hr ht0T hT1 hψk hg

end Fields

/-! ## The time cutoff after `t₀` and the test functions `φ θ` -/

open PDE.Parabolic.WeakSlice in
/-- `θ(τ) = θ_ρ(τ - t₀ - 4ρ²)` (`timeCutoff`): `0` up to `t₀ + ρ²`, `1` from `t₀ + 3ρ²`. -/
def initCutoff (t₀ ρ τ : ℝ) : ℝ := timeCutoff ρ (τ - (t₀ + 4 * ρ ^ 2))

theorem initCutoff_contDiff (t₀ ρ : ℝ) : ContDiff ℝ 1 (initCutoff t₀ ρ) :=
  (timeCutoff_contDiff ρ).comp (contDiff_id.sub contDiff_const)

theorem initCutoff_nonneg (t₀ ρ τ : ℝ) : 0 ≤ initCutoff t₀ ρ τ := timeCutoff_nonneg _ _

theorem initCutoff_le_one (t₀ ρ τ : ℝ) : initCutoff t₀ ρ τ ≤ 1 := timeCutoff_le_one _ _

theorem initCutoff_eq_zero {t₀ ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ≤ t₀ + ρ ^ 2) :
    initCutoff t₀ ρ τ = 0 :=
  timeCutoff_eq_zero hρ (by linarith)

theorem initCutoff_eq_one {t₀ ρ τ : ℝ} (hρ : 0 < ρ) (hτ : t₀ + 3 * ρ ^ 2 ≤ τ) :
    initCutoff t₀ ρ τ = 1 :=
  timeCutoff_eq_one hρ (by linarith)

open PDE.Parabolic.WeakSlice in
theorem hasDerivAt_initCutoff (t₀ ρ τ : ℝ) : HasDerivAt (initCutoff t₀ ρ)
    (rampDeriv ((τ - (t₀ + 4 * ρ ^ 2) + 3 * ρ ^ 2) / (2 * ρ ^ 2)) / (2 * ρ ^ 2)) τ :=
  (hasDerivAt_timeCutoff ρ (τ - (t₀ + 4 * ρ ^ 2))).comp_sub_const τ (t₀ + 4 * ρ ^ 2)

open PDE.Parabolic.WeakSlice in
theorem abs_deriv_initCutoff_le {M : ℝ} (hM : ∀ y, |rampDeriv y| ≤ M) {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (τ : ℝ) : |deriv (initCutoff t₀ ρ) τ| ≤ M / (2 * ρ ^ 2) := by
  rw [(hasDerivAt_initCutoff t₀ ρ τ).deriv, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ ^ 2)]
  exact div_le_div_of_nonneg_right (hM _) (by positivity)

open PDE.Parabolic.WeakSlice in
theorem deriv_initCutoff_eq_zero {t₀ ρ τ : ℝ} (hρ : 0 < ρ) (hτ : t₀ + 3 * ρ ^ 2 < τ) :
    deriv (initCutoff t₀ ρ) τ = 0 := by
  rw [(hasDerivAt_initCutoff t₀ ρ τ).deriv, rampDeriv_eq_zero_of_notMem, zero_div]
  intro h
  have h2 := h.2
  rw [div_le_one (by positivity)] at h2
  linarith

section Product

variable {φ : Vec d × ℝ → ℝ} {θ : ℝ → ℝ}

theorem hasFDerivAt_mul_snd (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ)
    (z : Vec d × ℝ) :
    HasFDerivAt (fun w => φ w * θ w.2)
      (φ z • ((fderiv ℝ θ z.2).comp (ContinuousLinearMap.snd ℝ (Vec d) ℝ)) +
        θ z.2 • fderiv ℝ φ z) z :=
  (hφ z).hasFDerivAt.mul ((hθ z.2).hasFDerivAt.comp z hasFDerivAt_snd)

theorem parTimeDeriv_mul_snd (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ)
    (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => φ w * θ w.2) z =
      θ z.2 * PDE.parTimeDeriv φ z + φ z * deriv θ z.2 := by
  unfold PDE.parTimeDeriv
  rw [(hasFDerivAt_mul_snd hφ hθ z).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  unfold deriv
  ring

theorem parSpaceGrad_mul_snd (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ)
    (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun w => φ w * θ w.2) z = θ z.2 • PDE.parSpaceGrad φ z := by
  funext i
  simp only [PDE.parSpaceGrad]
  rw [(hasFDerivAt_mul_snd hφ hθ z).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, map_zero,
    mul_zero, zero_add, Pi.smul_apply]
  rfl

theorem vecDot_smul_right (f g : Vec d) (c : ℝ) : PDE.vecDot f (c • g) = c * PDE.vecDot f g := by
  simp only [PDE.vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem truncIntegrand_mul_snd {U : Set (Vec d)} {t₀ t₁ : ℝ} (a : CoefficientField d Λ)
    (u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ) (hφ : Differentiable ℝ φ)
    (hθ : Differentiable ℝ θ) (z : Vec d × ℝ) :
    truncIntegrand a u k (fun w => φ w * θ w.2) z =
      θ z.2 * truncIntegrand a u k φ z - max (u.toFun z - k) 0 * (φ z * deriv θ z.2) := by
  simp only [truncIntegrand, parTimeDeriv_mul_snd hφ hθ, parSpaceGrad_mul_snd hφ hθ,
    vecDot_smul_right]
  ring

end Product

/-! ## `w` is a weak subsolution across `t₀` -/

section Sub

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r T : ℝ}

open PDE.Parabolic.WeakSlice in
/-- **`∫∫_Ω -(u - k)₊ ∂ₜφ + 1_{u > k} a∇u·∇φ ≤ 0` for `φ ≥ 0` supported in
`B_r(c) × (T - r², T)`**, across `t₀`: `trunc_integral_nonpos` for `φ θ`, `θ = initCutoff t₀ ρ`;
the term `∫∫ (u - k)₊ φ θ'` is at most `(3/2) sup|φ| sup|ψ'| |U|^{1/2} ε^{1/2}` once the slices
`∫ η² (u(τ) - k)₊²` are `≤ ε` for `τ ∈ (t₀, t₀ + 3ρ²]` (`tendsto_slice_initial`), and `ρ → 0`. -/
theorem truncInit_integral_nonpos (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ)
    (hr : 0 < r) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφs : ∀ z ∈ tsupport φ, z ∈ ball c r ×ˢ Ioo (T - r ^ 2) T) :
    ∫ z in U ×ˢ Ioo t₀ t₁, truncIntegrand a u k φ z ≤ 0 := by
  have hUm : MeasurableSet U := hUL.1.measurableSet
  have hΩm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUm.prod measurableSet_Ioo
  have hr2 : T - r ^ 2 < T := by have := pow_pos hr 2; linarith
  obtain ⟨s, t, hs, hst, ht, hwin⟩ := exists_time_window hφc.isCompact hr2
    fun z hz => (hφs z hz).2
  have hnz : ∀ z, z ∉ tsupport φ → truncIntegrand a u k φ z = 0 :=
    fun z hz => truncIntegrand_eq_zero a u k hz
  rcases le_or_gt t t₀ with htt | htt
  · refine le_of_eq (setIntegral_eq_zero_of_forall_eq_zero fun z hz => hnz z fun h => ?_)
    have := (hwin z h).2
    linarith [hz.2.1]
  -- the cylinder `D = U × (t₀, t]`
  set D := U ×ˢ Ioc t₀ t with hDdef
  have hDm : MeasurableSet D := hUm.prod measurableSet_Ioc
  have hDsub : Ioc t₀ t ⊆ Ioo t₀ t₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt (ht.trans hT1)⟩
  have := isFiniteMeasure_cyl (U := U) hb (s := t₀) (t := t)
  have hΩD : ∫ z in U ×ˢ Ioo t₀ t₁, truncIntegrand a u k φ z =
      ∫ z in D, truncIntegrand a u k φ z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩm (prod_mono subset_rfl hDsub)
      fun z hz => hnz z fun h => hz.2 ⟨hz.1.1, hz.1.2.1, (hwin z h).2.le⟩
  rw [hΩD]
  -- integrability on `D`
  obtain ⟨Mt, hMt⟩ := exists_bound_parTimeDeriv hφ hφc
  have hpos := integrableOn_posPart_cyl (u := u) (k := k) hb hDsub
  have hV := integrableOn_vecDot_flux (a := a) (u := u) hΛ hb hDsub
    (continuous_parSpaceGrad_apply hφ) (exists_bound_parSpaceGrad hφ hφc)
  have huD : AEMeasurable u.toFun (volume.restrict D) :=
    (memLp_toFun_cyl (u := u) hDsub).aestronglyMeasurable.aemeasurable
  have hTm : AEStronglyMeasurable (truncIntegrand a u k φ) (volume.restrict D) :=
    ((hpos.aestronglyMeasurable.mul (continuous_parTimeDeriv hφ).aestronglyMeasurable).neg).add
      ((measurable_ind_pos.comp_aemeasurable (huD.sub_const k)).aestronglyMeasurable.mul
        hV.aestronglyMeasurable)
  have hTi : IntegrableOn (truncIntegrand a u k φ) D := by
    refine ((hpos.const_mul Mt).add hV.abs).mono' hTm (Eventually.of_forall fun z => ?_)
    have h3 : |PDE.parTimeDeriv φ z| ≤ Mt := by simpa [Real.norm_eq_abs] using hMt z
    simp only [truncIntegrand, Real.norm_eq_abs, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (le_max_right _ _)]
    have h4 := abs_ind_mul_le (u.toFun z - k) (PDE.vecDot (flux a u z) (PDE.parSpaceGrad φ z))
    nlinarith [mul_le_mul_of_nonneg_left h3 (le_max_right (u.toFun z - k) 0)]
  -- bounds for `φ` and `θ'`, and a cutoff `η` equal to one on the spatial support of `φ`
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨Mr, hMr0, hMr⟩ := exists_rampDeriv_bound
  have hK1 : IsCompact (Prod.fst '' tsupport φ) := hφc.isCompact.image continuous_fst
  have hK1B : Prod.fst '' tsupport φ ⊆ ball c r := by
    rintro _ ⟨z, hz, rfl⟩; exact (hφs z hz).1
  obtain ⟨s₁, hs₁0, hs₁r, hK1s⟩ := exists_ball_of_isCompact hK1 hr hK1B
  obtain ⟨η, hη, hηc, hηB, hη01, hη1, hηg⟩ := exists_ball_cutoff' c hs₁0 hs₁r
  have hφη : ∀ z, φ z ^ 2 ≤ Mφ ^ 2 * η z.1 ^ 2 := fun z => by
    by_cases hz : φ z = 0
    · rw [hz, zero_pow two_ne_zero]; positivity
    · have hzK : z.1 ∈ ball c s₁ := hK1s ⟨z, subset_tsupport φ hz, rfl⟩
      rw [hη1 _ hzK, one_pow, mul_one]
      have := hMφ z
      rw [Real.norm_eq_abs] at this
      rw [← sq_abs (φ z)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hdec := tendsto_slice_initial ψ u k hd hΛ a hUL hb hu hD hM ht0T hT1 hψk hη hηc hηB hη01
    hηg
  -- the radii `ρ_n`, `ρ_n² = h_n → 0`
  set hn : ℕ → ℝ := fun n => (t - t₀) / 4 * (1 / ((n : ℝ) + 1)) with hhndef
  have hn0 : ∀ n, 0 < hn n := fun n => mul_pos (by linarith) (by positivity)
  have hn1 : ∀ n, hn n ≤ (t - t₀) / 4 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact mul_le_of_le_one_right (by linarith) h1
  have hnlim : Tendsto hn atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul ((t - t₀) / 4)
    rwa [mul_zero] at h
  set ρ : ℕ → ℝ := fun n => Real.sqrt (hn n) with hρdef
  have hρ0 : ∀ n, 0 < ρ n := fun n => Real.sqrt_pos.2 (hn0 n)
  have hρsq : ∀ n, ρ n ^ 2 = hn n := fun n => Real.sq_sqrt (hn0 n).le
  set θ : ℕ → ℝ → ℝ := fun n => initCutoff t₀ (ρ n) with hθdef
  have hθd : ∀ n, Differentiable ℝ (θ n) := fun n =>
    (initCutoff_contDiff t₀ (ρ n)).differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  -- the inequality at each `n`: `I n ≤ J n`
  set I : ℕ → ℝ := fun n => ∫ z in D, θ n z.2 * truncIntegrand a u k φ z with hIdef
  set J : ℕ → ℝ := fun n => ∫ z in D, max (u.toFun z - k) 0 * (φ z * deriv (θ n) z.2)
    with hJdef
  have hθm : ∀ n, AEStronglyMeasurable (fun z : Vec d × ℝ => θ n z.2) (volume.restrict D) :=
    fun n => ((initCutoff_contDiff t₀ (ρ n)).continuous.comp continuous_snd).aestronglyMeasurable
  have hθ'c : ∀ n, Continuous (deriv (θ n)) := fun n =>
    (initCutoff_contDiff t₀ (ρ n)).continuous_deriv le_rfl
  have hIi : ∀ n, IntegrableOn (fun z => θ n z.2 * truncIntegrand a u k φ z) D := fun n =>
    hTi.norm.mono' ((hθm n).mul hTm) (Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (initCutoff_nonneg _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (initCutoff_le_one _ _ _))
  have hJi : ∀ n, IntegrableOn (fun z => max (u.toFun z - k) 0 * (φ z * deriv (θ n) z.2)) D :=
    fun n => (hpos.const_mul (Mφ * (Mr / (2 * ρ n ^ 2)))).mono'
      (hpos.aestronglyMeasurable.mul ((hφ.continuous.mul
        ((hθ'c n).comp continuous_snd)).aestronglyMeasurable))
      (Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), norm_mul,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |φ z| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ z
        have h2 := abs_deriv_initCutoff_le hMr (t₀ := t₀) (hρ0 n) z.2
        have h3 : |φ z| * |deriv (θ n) z.2| ≤ Mφ * (Mr / (2 * ρ n ^ 2)) :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        nlinarith [le_max_right (u.toFun z - k) 0])
  have hIJ : ∀ n, I n ≤ J n := fun n => by
    set φn : Vec d × ℝ → ℝ := fun w => φ w * θ n w.2 with hφndef
    have hφnc : ContDiff ℝ 1 φn := hφ.mul ((initCutoff_contDiff t₀ (ρ n)).comp contDiff_snd)
    have hφncs : HasCompactSupport φn := hφc.mul_right
    have hφn0 : ∀ z, 0 ≤ φn z := fun z => mul_nonneg (hφ0 z) (initCutoff_nonneg _ _ _)
    have hθs : tsupport (fun w : Vec d × ℝ => θ n w.2) ⊆ {w | t₀ + hn n ≤ w.2} := by
      refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const continuous_snd)
      by_contra hlt
      exact hw (initCutoff_eq_zero (hρ0 n) (by rw [hρsq n]; exact (not_le.1 hlt).le))
    have hφnst : ∀ z ∈ tsupport φn, z.2 ∈ Ioo (t₀ + hn n / 2) t := fun z hz => by
      have h1 := hwin z (tsupport_mul_subset_left hz)
      have h2 : t₀ + hn n ≤ z.2 := hθs (tsupport_mul_subset_right hz)
      exact ⟨by linarith [hn0 n], h1.2⟩
    have hs' : t₀ + hn n / 2 ∈ Ioo t₀ t₁ :=
      ⟨by linarith [hn0 n], by linarith [hn1 n, ht.trans hT1]⟩
    have ht' : t ∈ Ioo t₀ t₁ := ⟨htt, ht.trans hT1⟩
    have hst' : t₀ + hn n / 2 < t := by linarith [hn1 n]
    have hψk' : ∀ z ∈ U ×ˢ Ioc (t₀ + hn n / 2) t, φn z ≠ 0 → ψ.toFun z ≤ k := by
      intro z hz hφz
      have hzs := hφs z (subset_tsupport _ (left_ne_zero_of_mul hφz))
      exact hψk z ⟨hz.1, by linarith [hz.2.1, hn0 n], hz.2.2.trans ht.le⟩ hzs.1
    have key := trunc_integral_nonpos hd hΛ hUL hb ψ hu hD.1 hφnc hφncs hφn0 hs' ht' hst'
      hφnst hψk'
    have hnz' : ∀ z, z ∉ tsupport φn → truncIntegrand a u k φn z = 0 :=
      fun z hz => truncIntegrand_eq_zero a u k hz
    have hDn : ∫ z in D, truncIntegrand a u k φn z =
        ∫ z in U ×ˢ Ioc (t₀ + hn n / 2) t, truncIntegrand a u k φn z :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDm
        (prod_mono subset_rfl (Ioc_subset_Ioc (by linarith [hn0 n]) le_rfl))
        fun z hz => hnz' z fun h => hz.2 ⟨hz.1.1, (hφnst z h).1, hz.1.2.2⟩
    have he : ∀ z, truncIntegrand a u k φn z = θ n z.2 * truncIntegrand a u k φ z -
        max (u.toFun z - k) 0 * (φ z * deriv (θ n) z.2) :=
      truncIntegrand_mul_snd a u k hφd (hθd n)
    have hsub : ∫ z in D, truncIntegrand a u k φn z = I n - J n := by
      rw [integral_congr_ae (Eventually.of_forall he)]
      exact integral_sub (hIi n) (hJi n)
    linarith [hsub ▸ hDn ▸ key]
  -- `I n → ∫_D T`
  have hIlim : Tendsto I atTop (𝓝 (∫ z in D, truncIntegrand a u k φ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖truncIntegrand a u k φ z‖)
      (fun n => (hθm n).mul hTm) hTi.norm (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (initCutoff_nonneg _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (initCutoff_le_one _ _ _)
    · filter_upwards [ae_restrict_mem hDm] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnlim.eventually (ge_mem_nhds (show (0 : ℝ) < (z.2 - t₀) / 3 by
        linarith [hz.2.1]))] with n hnz
      rw [show θ n z.2 = 1 from initCutoff_eq_one (hρ0 n) (by rw [hρsq n]; linarith), one_mul]
  -- `J n ≤ (3/2) Mφ Mr (|U| ε)^{1/2}` eventually
  set Uv : ℝ := (volume U).toReal with hUvdef
  have hUt : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hJbd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      J n ≤ Real.sqrt ((3 / 2 * Mφ * Mr) ^ 2 * (ε * Uv)) := by
    intro ε hε
    obtain ⟨τ₁, hτ₁, hτ₁s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
      (ENNReal.tendsto_nhds_zero.1 hdec (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε))
    filter_upwards [hnlim.eventually (gt_mem_nhds (show (0 : ℝ) < (τ₁ - t₀) / 3 by
      linarith [show t₀ < τ₁ from hτ₁]))] with n hnτ
    set h := hn n with hhdef
    have hh0 : 0 < h := hn0 n
    set D' := U ×ˢ Ioc t₀ (t₀ + 3 * h) with hD'def
    have hD'm : MeasurableSet D' := hUm.prod measurableSet_Ioc
    set A : Vec d × ℝ → ℝ := fun z => max (u.toFun z - k) 0 * (φ z * deriv (θ n) z.2)
      with hAdef
    set B : Vec d × ℝ → ℝ := D'.indicator fun _ => 1 with hBdef
    have hA0 : ∀ z ∈ D, z ∉ D' → A z = 0 := fun z hz hz' => by
      have hlt : t₀ + 3 * ρ n ^ 2 < z.2 := by
        rw [hρsq n]
        by_contra hle
        exact hz' ⟨hz.1, hz.2.1, not_lt.1 hle⟩
      simp only [hAdef, hθdef, deriv_initCutoff_eq_zero (hρ0 n) hlt, mul_zero]
    have hAB : ∫ z in D, A z = ∫ z in D, A z * B z :=
      setIntegral_congr_fun hDm fun z hz => by
        by_cases hz' : z ∈ D'
        · simp only [hBdef, indicator_of_mem hz', mul_one]
        · rw [hA0 z hz hz', zero_mul]
    -- the two `L²` bounds
    set ch : ℝ := (Mφ * (Mr / (2 * h))) ^ 2 with hchdef
    have hAsq : ∀ z ∈ D, A z ^ 2 ≤ D'.indicator
        (fun z => ch * (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2)) z := fun z hz => by
      by_cases hz' : z ∈ D'
      · rw [indicator_of_mem hz']
        have h2 := abs_deriv_initCutoff_le hMr (t₀ := t₀) (hρ0 n) z.2
        rw [hρsq n] at h2
        have h3 : deriv (θ n) z.2 ^ 2 ≤ (Mr / (2 * h)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have h4 := hφη z
        simp only [hAdef, hchdef]
        have h5 : φ z ^ 2 * deriv (θ n) z.2 ^ 2 ≤ Mφ ^ 2 * η z.1 ^ 2 * (Mr / (2 * h)) ^ 2 :=
          mul_le_mul h4 h3 (sq_nonneg _) (by positivity)
        have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (max (u.toFun z - k) 0))
        calc (max (u.toFun z - k) 0 * (φ z * deriv (θ n) z.2)) ^ 2
            = max (u.toFun z - k) 0 ^ 2 * (φ z ^ 2 * deriv (θ n) z.2 ^ 2) := by ring
          _ ≤ _ := h6
          _ = _ := by ring
      · rw [hA0 z hz hz', indicator_of_notMem hz']; norm_num
    have hslice : ∀ τ ∈ Ioc t₀ (t₀ + 3 * h),
        ∫⁻ x in U, ENNReal.ofReal (η x ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2) ≤
          ENNReal.ofReal ε := fun τ hτ =>
      hτ₁s ⟨hτ.1, by linarith [hτ.2]⟩
    have hD'sub : Ioc t₀ (t₀ + 3 * h) ⊆ Ioo t₀ t₁ := fun τ hτ =>
      ⟨hτ.1, by linarith [hτ.2, hn1 n, ht.trans hT1]⟩
    have hmeas : AEMeasurable (fun z => ENNReal.ofReal (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2))
        (volume.restrict D') :=
      (((hη.continuous.comp continuous_fst).pow 2).aemeasurable.mul
        ((((memLp_toFun_cyl (u := u) hD'sub).aestronglyMeasurable.aemeasurable.sub_const
          k).max aemeasurable_const).pow_const 2)).ennreal_ofReal
    have ha : ∫⁻ z in D, ENNReal.ofReal (A z ^ 2) ≤
        ENNReal.ofReal ch * (ENNReal.ofReal ε * ENNReal.ofReal (3 * h)) := by
      calc ∫⁻ z in D, ENNReal.ofReal (A z ^ 2)
          ≤ ∫⁻ z in D, D'.indicator (fun z => ENNReal.ofReal
              (ch * (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2))) z := by
            refine setLIntegral_mono' hDm fun z hz => ?_
            refine (ENNReal.ofReal_le_ofReal (hAsq z hz)).trans (le_of_eq ?_)
            by_cases hz' : z ∈ D'
            · rw [indicator_of_mem hz', indicator_of_mem hz']
            · rw [indicator_of_notMem hz', indicator_of_notMem hz', ENNReal.ofReal_zero]
        _ ≤ ∫⁻ z, D'.indicator (fun z => ENNReal.ofReal
              (ch * (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2))) z := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z in D', ENNReal.ofReal (ch * (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2)) :=
            lintegral_indicator hD'm _
        _ = ENNReal.ofReal ch * ∫⁻ z in D', ENNReal.ofReal
              (η z.1 ^ 2 * max (u.toFun z - k) 0 ^ 2) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun z => ENNReal.ofReal_mul (by positivity)
        _ ≤ _ := by
            gcongr
            rw [lintegral_prod_restrict_eq _ hmeas]
            calc ∫⁻ τ in Ioc t₀ (t₀ + 3 * h), ∫⁻ x in U,
                  ENNReal.ofReal (η (x, τ).1 ^ 2 * max (u.toFun (x, τ) - k) 0 ^ 2)
                ≤ ∫⁻ τ in Ioc t₀ (t₀ + 3 * h), ENNReal.ofReal ε :=
                  setLIntegral_mono' measurableSet_Ioc fun τ hτ => hslice τ hτ
              _ = ENNReal.ofReal ε * ENNReal.ofReal (3 * h) := by
                  rw [setLIntegral_const, Real.volume_Ioc]; ring_nf
    have hbB : ∫⁻ z in D, ENNReal.ofReal (B z ^ 2) ≤ volume U * ENNReal.ofReal (3 * h) := by
      calc ∫⁻ z in D, ENNReal.ofReal (B z ^ 2)
          ≤ ∫⁻ z, D'.indicator (fun _ => (1 : ℝ≥0∞)) z := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => ?_)
            by_cases hz' : z ∈ D'
            · simp [hBdef, indicator_of_mem hz']
            · simp [hBdef, indicator_of_notMem hz']
        _ = volume D' := by rw [lintegral_indicator hD'm, setLIntegral_const, one_mul]
        _ = volume U * ENNReal.ofReal (3 * h) := by
            rw [hD'def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; ring_nf
    have hAm : AEMeasurable A (volume.restrict D) :=
      (hJi n).aestronglyMeasurable.aemeasurable
    have hBm : AEMeasurable B (volume.restrict D) :=
      (aemeasurable_const.indicator hD'm)
    have hCS := abs_integral_mul_le_sqrt hAm hBm ha hbB
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top)
    have hJA : J n = ∫ z in D, A z * B z := hAB
    refine (le_abs_self _).trans ((hJA ▸ hCS).trans (le_of_eq ?_))
    rw [← Real.sqrt_mul (ENNReal.toReal_nonneg)]
    congr 1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity), ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity),
      ← hUvdef, hchdef]
    field_simp
  -- conclusion
  have hle : ∀ ε : ℝ, 0 < ε →
      ∫ z in D, truncIntegrand a u k φ z ≤ Real.sqrt ((3 / 2 * Mφ * Mr) ^ 2 * (ε * Uv)) :=
    fun ε hε => le_of_tendsto hIlim ((hJbd ε hε).mono fun n hn => (hIJ n).trans hn)
  have hF : Tendsto (fun ε : ℝ => Real.sqrt ((3 / 2 * Mφ * Mr) ^ 2 * (ε * Uv))) (𝓝[>] 0)
      (𝓝 0) := by
    have h : Continuous fun ε : ℝ => Real.sqrt ((3 / 2 * Mφ * Mr) ^ 2 * (ε * Uv)) := by
      fun_prop
    have h0 := h.tendsto 0
    simp only [zero_mul, mul_zero, Real.sqrt_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hF (eventually_nhdsWithin_of_forall fun ε hε => hle ε hε)

theorem parWeakIntegrand_truncInitPar (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ)
    (hr : 0 < r) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    (φ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
      (truncInitPar ψ u k hd hΛ a hUL hb hu hD hM hr ht0T hT1 hψk) φ z =
      (U ×ˢ Ioo t₀ t₁).indicator (truncIntegrand a u k φ) z := by
  simp only [PDE.parWeakIntegrand, truncInitPar, truncExt, truncExtGrad]
  by_cases hz : z ∈ U ×ˢ Ioo t₀ t₁
  · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
      vecDot_matVecMul_smul]
    rfl
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, indicator_of_notMem hz]
    simp [PDE.vecDot, PDE.matVecMul]

/-- **`w = 1_{U × (t₀, t₁)} (u - k)₊` is a weak subsolution on `B_r(c) × (T - r², T]`** when
`t₀ < T < t₁` and `ψ ≤ k` on `(B_r(c) ∩ U) × (t₀, T]`. -/
theorem truncInitPar_isParabolicWeakSubsolution (hd : 1 ≤ d) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hM : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ)
    (hr : 0 < r) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k) :
    PDE.IsParabolicWeakSubsolution (fun z : Vec d × ℝ => a z.1) (PDE.euclideanBall c r)
      (Ioc (T - r ^ 2) T) (truncInitPar ψ u k hd hΛ a hUL hb hu hD hM hr ht0T hT1 hψk) := by
  intro φ hφ0
  have hfin : IsFiniteMeasure (volume.restrict (PDE.euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, ← ball_eq_euclideanBall c hr]
    exact ENNReal.mul_ne_top (volume_ball_ne_top' c r) (by simp)
  refine ⟨integrableOn_parWeakIntegrand_par hΛ a _ φ, ?_⟩
  have hφs : ∀ z ∈ tsupport φ.toFun, z ∈ ball c r ×ˢ Ioo (T - r ^ 2) T := fun z hz => by
    have h := φ.tsupport_subset hz
    rw [interior_Ioc, ← ball_eq_euclideanBall c hr] at h
    exact h
  have hUm := hUL.1.measurableSet
  have key := truncInit_integral_nonpos ψ u k hd hΛ a hUL hb hu hD hM hr ht0T hT1 hψk
    φ.contDiff φ.hasCompactSupport hφ0 hφs
  calc ∫ z in PDE.euclideanBall c r ×ˢ Ioc (T - r ^ 2) T,
        PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
          (truncInitPar ψ u k hd hΛ a hUL hb hu hD hM hr ht0T hT1 hψk) φ.toFun z
      = ∫ z, (U ×ˢ Ioo t₀ t₁).indicator (truncIntegrand a u k φ.toFun) z := by
        simp only [parWeakIntegrand_truncInitPar]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have hz' : z ∉ tsupport φ.toFun := fun h => hz (by
          have := hφs z h
          rw [← ball_eq_euclideanBall c hr]
          exact ⟨this.1, this.2.1, this.2.2.le⟩)
        by_cases hzU : z ∈ U ×ˢ Ioo t₀ t₁
        · rw [indicator_of_mem hzU, truncIntegrand_eq_zero a u k hz']
        · rw [indicator_of_notMem hzU]
    _ = ∫ z in U ×ˢ Ioo t₀ t₁, truncIntegrand a u k φ.toFun z :=
        integral_indicator (hUm.prod measurableSet_Ioo)
    _ ≤ 0 := key

end Sub

/-! ## The weak Harnack inequality for the truncations on the cylinders crossing `t₀` -/

section Crossing

open PDE PDE.Parabolic.Rescale

variable {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : ParH1Function U (Ioo t₀ t₁)) (k : ℝ)
  {c : Vec d} {r T : ℝ}

/-- **The crossing case across `t₀`**: `t₀ < T < t₁`, `ψ ≤ k` on `(B_r(c) ∩ U) × (t₀, T]`,
`k ≤ M` and `u ≤ M` a.e. on the part of the cylinder in `Ω = U × (t₀, t₁)`. If
`{z ∈ Ω → u ≤ k}` fills a fraction `η` of the lower window, then
`(M - k) η^{1/p} ≤ C (M - k - (u - k)₊)` a.e. on the part of the upper window in `Ω`: the
weak Harnack inequality for `M - k - w`, `w = truncInitPar`. -/
theorem truncWeakHarnack_initial (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hUL : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hu : IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0))
    (hD : IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
      (fun z => u.grad z - ψ.grad z))
    {Mψ : ℝ} (hMψ : ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ)
    (hr : 0 < r) (ht0T : t₀ < T) (hT1 : T < t₁)
    (hψk : ∀ z ∈ U ×ˢ Ioc t₀ T, z.1 ∈ ball c r → ψ.toFun z ≤ k)
    {p C : ℝ}
    (hWH : ∀ (a : ParCoeffField d) (c : Vec d) (ρ : ℝ), 0 < ρ →
      ∀ (T₀ : ℝ) (I' : Set ℝ), MeasurableSet I' → Ioc (T₀ - ρ ^ 2) T₀ ⊆ I' →
      IsParabolicCoeff 1 Λ a (euclideanBall c ρ) I' →
      ∀ v : ParH1Function (euclideanBall c ρ) I',
      IsParabolicWeakSupersolution a (euclideanBall c ρ) I' v →
      (∀ᵐ z ∂(volume.restrict (euclideanBall c ρ ×ˢ I')), 0 ≤ v.toFun z) →
      ∀ m η : ℝ, ENNReal.ofReal η * volume (lowerWindow c ρ T₀) ≤
          volume (lowerWindow c ρ T₀ ∩ {z | m ≤ v.toFun z}) →
        ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) ≤
          ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
            (volume.restrict (upperWindow c ρ T₀)))
    {M η : ℝ} (hkM : k ≤ M)
    (hM : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)),
      z ∈ U ×ˢ Ioo t₀ t₁ → u.toFun z ≤ M)
    (hη : ENNReal.ofReal η * volume (lowerWindow c r T) ≤
      volume (lowerWindow c r T ∩ {z | z ∈ U ×ˢ Ioo t₀ t₁ → u.toFun z ≤ k})) :
    ∀ᵐ z ∂(volume.restrict (upperWindow c r T)), z ∈ U ×ˢ Ioo t₀ t₁ →
      ENNReal.ofReal (M - k) * ENNReal.ofReal η ^ (1 / p) ≤
        ENNReal.ofReal C * ENNReal.ofReal (M - k - max (u.toFun z - k) 0) := by
  have hV := euclideanBall_isOpen c hr
  have hfin := volume_euclideanBall_prod_ne_top c hr T
  have hVfin := volume_euclideanBall_ne_top c hr
  set w := truncInitPar ψ u k hd hΛ a hUL hb hu hD hMψ hr ht0T hT1 hψk
  have hsup := constSubPar_isParabolicWeakSupersolution hΛ a hV measurableSet_Ioc hfin hVfin
    (M - k) w (truncInitPar_isParabolicWeakSubsolution ψ u k hd hΛ a hUL hb hu hD hMψ hr ht0T
      hT1 hψk)
  have hcoef : IsParabolicCoeff 1 Λ (fun z : Vec d × ℝ => a z.1) (euclideanBall c r)
      (Ioc (T - r ^ 2) T) := by
    have h := isParabolicCoeff_coefficientField a (euclideanBall c r) (Ioc (T - r ^ 2) T)
    rwa [max_eq_left hΛ] at h
  have hv : ∀ z, (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z =
      M - k - truncExt U t₀ t₁ u.toFun k z := fun z => rfl
  have hpos : ∀ᵐ z ∂(volume.restrict (euclideanBall c r ×ˢ Ioc (T - r ^ 2) T)),
      0 ≤ (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z := by
    filter_upwards [hM] with z hz
    rw [hv]
    unfold truncExt
    by_cases hzΩ : z ∈ U ×ˢ Ioo t₀ t₁
    · rw [indicator_of_mem hzΩ]
      have h1 := hz hzΩ
      have : max (u.toFun z - k) 0 ≤ M - k := max_le (by linarith) (by linarith)
      linarith
    · rw [indicator_of_notMem hzΩ]; linarith
  have hη' : ENNReal.ofReal η * volume (lowerWindow c r T) ≤ volume (lowerWindow c r T ∩
      {z | M - k ≤ (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z}) := by
    refine hη.trans (measure_mono fun z hz => ⟨hz.1, ?_⟩)
    change M - k ≤ (constSubPar hV measurableSet_Ioc hfin hVfin (M - k) w).toFun z
    rw [hv]
    unfold truncExt
    by_cases hzΩ : z ∈ U ×ˢ Ioo t₀ t₁
    · rw [indicator_of_mem hzΩ, max_eq_right (by linarith [hz.2 hzΩ])]; linarith
    · rw [indicator_of_notMem hzΩ]; linarith
  filter_upwards [ae_upperWindow_of_weakHarnack hWH _ c hr T hcoef _ hsup hpos (M - k) η hη']
    with z hz hzΩ
  rw [hv] at hz
  unfold truncExt at hz
  rwa [indicator_of_mem hzΩ] at hz

end Crossing

section Cylinders

open PDE PDE.Parabolic.Rescale

/-- **`TruncationWeakHarnack` on every cylinder with top time `z_t < t₁`**, for a bounded and
continuous `ψ`: the cylinders with `t₀ ≤ z_t - ρ²` are `truncationWeakHarnack_inner`; for
`z_t - ρ² < t₀ < z_t` only the alternative `ψ ≤ k` on `Q_ρ(z) ∩ Ω` can hold, and
`truncWeakHarnack_initial` applies; for `z_t ≤ t₀` the half cylinder misses `Ω`. -/
theorem truncationWeakHarnack_cylinders (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : ParH1Function U (Ioo t₀ t₁))
      (a : CoefficientField d Λ), IsLipschitzDomain U → Bornology.IsBounded U →
      ContinuousOn ψ.toFun (U ×ˢ Ioo t₀ t₁) →
      (∃ Mψ : ℝ, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ) →
      IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
        (fun z => u.grad z - ψ.grad z) →
      ∀ z : Vec d × ℝ, ∀ ρ : ℝ, 0 < ρ → z.2 < t₁ → ∀ k M : ℝ,
      (backwardCylinder z.1 z.2 ρ ⊆ U ×ˢ Ioo t₀ t₁ ∨
        ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun w ≤ k) →
      k ≤ M →
      (∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁)), u.toFun w ≤ M) →
      ENNReal.ofReal η * volume (QSH.lowerWindow z ρ) ≤
        volume {w | w ∈ QSH.lowerWindow z ρ ∧ (w ∈ U ×ˢ Ioo t₀ t₁ → u.toFun w ≤ k)} →
      ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁)),
        u.toFun w ≤ M - (M - k) / C := by
  obtain ⟨C₁, hC₁, hin⟩ := truncationWeakHarnack_inner (Λ := Λ) hd hΛ hη
  obtain ⟨p, C, hp, hC, hWH⟩ := weakHarnack_cylinder_measure hd Λ hΛ
  have he0 : 0 < η ^ (1 / p) := Real.rpow_pos_of_pos hη _
  set C₂ := C / η ^ (1 / p) with hC₂def
  have hC₂ : 0 < C₂ := div_pos hC he0
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro U t₀ t₁ ψ u a hUL hb hψc hψb hu hD z ρ hρ hT1 k M halt hkM hM hLW
  -- a larger constant gives a weaker conclusion
  have hmono : ∀ C' : ℝ, 0 < C' → C' ≤ max C₁ C₂ → ∀ y : ℝ, y ≤ M - (M - k) / C' →
      y ≤ M - (M - k) / max C₁ C₂ := fun C' hC' hle y hy => by
    have : (M - k) / max C₁ C₂ ≤ (M - k) / C' :=
      div_le_div_of_nonneg_left (by linarith) hC' hle
    linarith
  by_cases hT0 : t₀ ≤ z.2 - ρ ^ 2
  · filter_upwards [hin ψ u a hUL hb hψc hu hD z ρ hρ hT0 hT1 k M halt hkM hM hLW] with w hw
    exact hmono C₁ hC₁ (le_max_left _ _) _ hw
  rw [not_le] at hT0
  have hρ2 : 0 < ρ / 2 := by positivity
  have hUo : IsOpen U := hUL.1
  have hΩm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUo.measurableSet.prod measurableSet_Ioo
  have hQ2m : MeasurableSet (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁) :=
    ((isOpen_eball z.1 (ρ / 2)).measurableSet.prod measurableSet_Ioo).inter hΩm
  by_cases hzt : z.2 ≤ t₀
  · refine (ae_restrict_iff' hQ2m).2 (Eventually.of_forall fun w hw => ?_)
    obtain ⟨⟨-, -, h2b⟩, -, hwt, -⟩ := hw
    exact absurd (hwt.trans h2b) (not_lt.2 hzt)
  rw [not_le] at hzt
  obtain ⟨Mψ, hMψ⟩ := hψb
  -- only the alternative `ψ ≤ k` can hold
  have hψ : ∀ w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁, ψ.toFun w ≤ k := by
    rcases halt with hsub | hψ
    · exfalso
      have hmem : ((z.1, (z.2 - ρ ^ 2 + t₀) / 2) : Vec d × ℝ) ∈ backwardCylinder z.1 z.2 ρ := by
        refine ⟨?_, by simp only; linarith, by simp only; linarith⟩
        show euclideanNorm (z.1 - z.1) < ρ
        rw [sub_self, euclideanNorm, euclideanSq_zero', Real.sqrt_zero]
        exact hρ
      have := (hsub hmem).2.1
      simp only at this
      linarith
    · exact hψ
  have hψk : ∀ w ∈ U ×ˢ Ioc t₀ z.2, w.1 ∈ ball z.1 ρ → ψ.toFun w ≤ k := by
    intro w hw hwB
    rcases lt_or_eq_of_le hw.2.2 with hlt | heq
    · exact hψ w ⟨⟨hwB, by linarith [hw.2.1], hlt⟩, hw.1, hw.2.1, hlt.trans hT1⟩
    · have hwΩ : w ∈ U ×ˢ Ioo t₀ t₁ := ⟨hw.1, hw.2.1, heq ▸ hT1⟩
      have hca : ContinuousAt ψ.toFun w :=
        hψc.continuousAt ((hUo.prod isOpen_Ioo).mem_nhds hwΩ)
      have hw' : ((w.1, z.2) : Vec d × ℝ) = w := by rw [← heq]
      have ht : Tendsto (fun s : ℝ => ((w.1, s) : Vec d × ℝ)) (𝓝[<] z.2) (𝓝 w) := by
        have h : Tendsto (fun s : ℝ => ((w.1, s) : Vec d × ℝ)) (𝓝 z.2) (𝓝 (w.1, z.2)) :=
          (continuous_const.prodMk continuous_id).tendsto z.2
        rw [hw'] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto (hca.tendsto.comp ht) ?_
      filter_upwards [Ioo_mem_nhdsLT hzt] with s hs
      exact hψ (w.1, s) ⟨⟨hwB, by simp only; linarith [hs.1], hs.2⟩, hw.1, hs.1, hs.2.trans hT1⟩
  have hLWeq : QSH.lowerWindow z ρ = lowerWindow z.1 ρ z.2 := by
    rw [show QSH.lowerWindow z ρ = ball z.1 (ρ / 2) ×ˢ Ioo (z.2 - 3 * ρ ^ 2 / 4) (z.2 - ρ ^ 2 / 2)
      from rfl, ball_eq_euclideanBall z.1 hρ2]
    rfl
  have hη' : ENNReal.ofReal η * volume (lowerWindow z.1 ρ z.2) ≤
      volume (lowerWindow z.1 ρ z.2 ∩ {w | w ∈ U ×ˢ Ioo t₀ t₁ → u.toFun w ≤ k}) := by
    rw [← hLWeq]; exact hLW
  -- `u ≤ M` on the cylinder with the top time
  have hnull : volume ((univ : Set (Vec d)) ×ˢ ({z.2} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hQm : MeasurableSet (backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁) :=
    ((isOpen_eball z.1 ρ).measurableSet.prod measurableSet_Ioo).inter hΩm
  have hMall : ∀ᵐ w ∂volume, w ∈ backwardCylinder z.1 z.2 ρ ∩ U ×ˢ Ioo t₀ t₁ →
      u.toFun w ≤ M := (ae_restrict_iff' hQm).1 hM
  have hMc : ∀ᵐ w ∂(volume.restrict (euclideanBall z.1 ρ ×ˢ Ioc (z.2 - ρ ^ 2) z.2)),
      w ∈ U ×ˢ Ioo t₀ t₁ → u.toFun w ≤ M := by
    refine (ae_restrict_iff' ((euclideanBall_isOpen z.1 hρ).measurableSet.prod
      measurableSet_Ioc)).2 ?_
    filter_upwards [hMall, measure_eq_zero_iff_ae_notMem.1 hnull] with w hw hw0 hwB hwΩ
    have hne : w.2 ≠ z.2 := fun h => hw0 ⟨mem_univ _, h⟩
    refine hw ⟨⟨?_, hwB.2.1, lt_of_le_of_ne hwB.2.2 hne⟩, hwΩ⟩
    rw [ball_eq_euclideanBall z.1 hρ]; exact hwB.1
  -- the half cylinder lies in the upper window
  have hsubU : backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁ ⊆ upperWindow z.1 ρ z.2 :=
    fun w hw => by
      obtain ⟨⟨h1, h2a, h2b⟩, -⟩ := hw
      have h4 : z.2 - (ρ / 2) ^ 2 = z.2 - ρ ^ 2 / 4 := by ring
      rw [h4] at h2a
      refine ⟨?_, h2a, h2b.le⟩
      rw [← ball_eq_euclideanBall z.1 hρ2]; exact h1
  have hM2 : ∀ᵐ w ∂(volume.restrict (backwardCylinder z.1 z.2 (ρ / 2) ∩ U ×ˢ Ioo t₀ t₁)),
      u.toFun w ≤ M :=
    ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (QSH.backwardCylinder_mono hρ2.le (by linarith))) hM
  -- from the `ℝ≥0∞` inequality to the real one
  have key : ∀ y : ℝ, ENNReal.ofReal (M - k) * ENNReal.ofReal η ^ (1 / p) ≤
      ENNReal.ofReal C * ENNReal.ofReal y → M - k = 0 ∨ (M - k) * η ^ (1 / p) / C ≤ y := by
    intro y h
    rw [ENNReal.ofReal_rpow_of_nonneg hη.le (by positivity), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_le_ofReal_iff'] at h
    rcases h with h | h
    · right; rw [div_le_iff₀ hC]; linarith
    · left
      by_contra hne
      have h0 : 0 < M - k := lt_of_le_of_ne (sub_nonneg.2 hkM) (Ne.symm hne)
      have := mul_pos h0 he0
      linarith
  have hfin : M - (M - k) / C₂ = M - (M - k) * η ^ (1 / p) / C := by
    rw [hC₂def, div_div_eq_mul_div]
  have hcore := truncWeakHarnack_initial ψ u k hd hΛ a hUL hb hu hD hMψ hρ hzt hT1 hψk hWH hkM
    hMc hη'
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubU hcore, hM2,
    ae_restrict_mem hQ2m] with w hw hwM hwS
  refine hmono C₂ hC₂ (le_max_right _ _) _ ?_
  rw [hfin]
  rcases key _ (hw hwS.2) with h0 | h1
  · rw [h0, zero_mul, zero_div, sub_zero]; exact hwM
  · linarith [le_max_left (u.toFun w - k) 0]

/-- **`TruncationWeakHarnack` for Proposition E.3**: for every bounded Lipschitz domain `U`, every
`ψ` continuous and bounded on `Ω = U × (t₀, t₁)` and `u` as in E.3, the weak Harnack inequality
for the truncations holds on all cylinders with top time `≤ t₁` (`truncationWeakHarnack_top`
from `truncationWeakHarnack_cylinders` with `η/2`), with a constant `C(d, Λ, η)`. -/
theorem truncationWeakHarnack_holds (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (Vec d)} {t₀ t₁ : ℝ} (ψ u : ParH1Function U (Ioo t₀ t₁))
      (a : CoefficientField d Λ), IsLipschitzDomain U → Bornology.IsBounded U →
      ContinuousOn ψ.toFun (U ×ˢ Ioo t₀ t₁) →
      (∃ Mψ : ℝ, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ.toFun z| ≤ Mψ) →
      IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
        (fun z => u.grad z - ψ.grad z) →
      ∀ ρ₀ : ℝ, TruncationWeakHarnack (U ×ˢ Ioo t₀ t₁) u.toFun ψ.toFun t₁ ρ₀ η C := by
  obtain ⟨C, hC, hcyl⟩ := truncationWeakHarnack_cylinders (Λ := Λ) hd hΛ (half_pos hη)
  refine ⟨C, hC, fun ψ u a hUL hb hψc hψb hu hD ρ₀ => ?_⟩
  intro z hz ρ hρ k M halt hkM hM hLW
  exact truncationWeakHarnack_top hη
    (fun z ρ hρ hz1 k M halt hkM hM hLW => hcyl ψ u a hUL hb hψc hψb hu hD z ρ hρ hz1 k M halt
      hkM hM hLW) z ρ hρ.1 hz k M halt hkM hM hLW

end Cylinders

end E3

end QSH
