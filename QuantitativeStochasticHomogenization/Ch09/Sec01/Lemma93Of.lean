import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Measurable

/-!
# Lemma 9.3 (Localization of `P`) from (9.15)

The assembly of Lemma 9.3 (AKM.txt 21688-21975) from the pieces of `Lemma93Construction`,
`Lemma93Gradient`, `Lemma93Step2`, `Lemma93Step3Grad`, `Lemma93Measurable` and `Lemma93Bump`, with
the estimate (9.15) of Step 1 (AKM.txt 21733-21790) as the hypothesis
`greenLocalization_statement`.

The constants: `ρ = r / (36(d + 1))` is the lattice scale of the construction, so that
`17(d + 1)ρ ⩽ r` (the boxes that matter lie in `B_r(x)`, (9.10)) and `x + 12ρ□₀ ⊆ B_{r−1}(x)`
((9.11)). For `t ⩽ c₀ρ²` the normalized kernel `P_ρ` of the printed proof is used; for larger `t`
the deterministic kernel `φ_R(x − y)` (`bumpKernel`, erratum L93-norm).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **(9.15)**, the estimate of Step 1 of the proof of Lemma 9.3 (AKM.txt 21726-21790), for the
modified fields `a_{rk, 6r}` (equal to `a` on `rk + 12r□₀`) of the lattice points `k` with
`ψ(x − rk) ≠ 0`: for `t ∈ (0, r²]` and every `z`,
`|P(t, x, z) − P_{rk,6r}(t, x, z)| ⩽ C₁ t^{-d/2} exp(−(r² + |x − z|²)/(C₁ t))`, with `C₁(d, Λ)`.
Hypothesis of `lemma_9_3_of`, in the form `abs_green_sub_preLocalizedGreen_le` and
`exists_lintegral_ball_greenGradient_sub_preLocalized_le` consume it. -/
def greenLocalization_statement (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)) →
    (∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x)) →
    (∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
      HasWeakGradient univ (fun z => G a t z y) (fun z => DxG a t z y)) →
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2) →
    Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2.1 p.2.2.2) →
    ∀ (a : CoefficientField d Λ) (r : ℝ) (x : Vec d), 0 < r →
      ∀ k ∈ latticeWindowVec r x, latticePartition r (x - r • latticeShift k) ≠ 0 →
        ∀ s ∈ Ioc (0 : ℝ) (r ^ 2), ∀ z : Vec d,
          |G a s x z - G (modifiedField hΛ (measurableSet_localizationBox r k) a) s x z| ≤
            C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (C₁ * s))

/-! ## The deterministic kernel: measurability -/

/-- A jointly continuous kernel, cut off to `x' ∈ B_s(x)`, is measurable for `m ⊗ Borel`. -/
theorem measurable_indicator_ball_of_continuous {β : Type*} [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [Zero β] (m : MeasurableSpace (CoefficientField d Λ))
    (x : Vec d) (s : ℝ) {F : Vec d → Vec d → β}
    (hF : Continuous (fun q : Vec d × Vec d => F q.1 q.2)) :
    Measurable[m.prod inferInstance] (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
      (ball x s).indicator (fun x' => F x' p.2.2) p.2.1) := by
  have h : (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
      (ball x s).indicator (fun x' => F x' p.2.2) p.2.1) =
      {p : CoefficientField d Λ × (Vec d × Vec d) | p.2.1 ∈ ball x s}.indicator
        (fun p => F p.2.1 p.2.2) := by
    funext p
    by_cases hp : p.2.1 ∈ ball x s
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {p : CoefficientField d Λ ×
        (Vec d × Vec d) | p.2.1 ∈ ball x s} from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ {p : CoefficientField d Λ ×
        (Vec d × Vec d) | p.2.1 ∈ ball x s} from hp)]
  have hsnd : Measurable[m.prod inferInstance]
      (fun p : CoefficientField d Λ × (Vec d × Vec d) => p.2) := @measurable_snd _ _ m _
  rw [h]
  exact (hF.measurable.comp hsnd).indicator
    ((measurable_fst.comp hsnd) (isOpen_ball_l93 x s).measurableSet)

/-- `(x, y) ↦ φ(x − y)` and its `y`-gradient are jointly continuous. -/
theorem continuous_bumpKernel_prod (r : ℝ) :
    Continuous (fun q : Vec d × Vec d => bumpKernel d r q.1 q.2) ∧
      Continuous (fun q : Vec d × Vec d => gradient (bumpKernel d r q.1) q.2) := by
  refine ⟨(contDiff_bumpProfile (bumpScale d r) (n := 0)).continuous.comp
    (continuous_fst.sub continuous_snd), ?_⟩
  have h : (fun q : Vec d × Vec d => gradient (bumpKernel d r q.1) q.2) =
      fun q i => -coordinateDerivative i (bumpProfile (bumpScale d r)) (q.1 - q.2) := by
    funext q i
    exact coordinateDerivative_bumpKernel r q.1 i q.2
  rw [h]
  exact continuous_pi fun i => (continuous_coordinateDerivative
    (contDiff_bumpProfile (bumpScale d r)) i).neg.comp (continuous_fst.sub continuous_snd)

/-! ## The slice bound of `∇_yP` on `B_√t(y)` from (9.9) -/

/-- **(9.9) on `B_√t(y)`** (AKM.txt 21712-21716 and (9.9)): for the Green function `P` of any field,
`∫_{B_√t(y)} |∇_yP(t, x, ·)|² ⩽ |B_√t| (K t^{-1/2-d/2} e^{-|x−y|²/(Kt)})²`, from
`exists_greenGradient_ball_bound` on the balls `B_{√t/8}(z)` and the covering
`lintegral_ball_sqrt_le_of_small`. -/
theorem exists_lintegral_ball_sqrt_greenGradient_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      Measurable (fun p : ℝ × Vec d × Vec d => DyP p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (P t x) (DyP t x)) →
      ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq (DyP t x y')) ≤
          volume (ball y (Real.sqrt t)) * ENNReal.ofReal ((K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-euclideanSq (x - y) / (K * t))) ^ 2) := by
  obtain ⟨K₉, hK₉, h99⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set K₁ := max (2 ^ d * K₉) (10 * Λ) with hK₁def
  have hK₁ : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set K := max ((9 / 8 : ℝ) ^ d * K₁ * Real.exp (2 / K₁)) (2 * K₁) with hKdef
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, hK, fun a P DxP DyP hP hmP hwP t ht0 x y => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  set T := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg ht0.le _
  -- the bound on every ball `B_{√t/8}(z)`
  have hball : ∀ z : Vec d, ∫⁻ y' in ball z (Real.sqrt t / 8),
      ENNReal.ofReal (euclideanSq (DyP t x y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
          (K₁ * T * Real.exp (-((0 : ℝ) ^ 2 + euclideanSq (x - z)) / (K₁ * t))) ^ 2) := by
    intro z
    set R := Real.sqrt t / 8 with hRdef
    have hR : 0 < R := by positivity
    set X := euclideanSq (x - z) with hX
    have hX0 : 0 ≤ X := euclideanSq_nonneg' _
    have hA : 0 ≤ (0 : ℝ) ^ 2 + X := by positivity
    set Y := K₉ * t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) / Real.sqrt t
      with hY
    have hY0 : 0 ≤ Y := by positivity
    have hsub : ball z R ⊆ ball z (Real.sqrt t / 4) := fun w hw =>
      lt_of_lt_of_le hw (show R ≤ Real.sqrt t / 4 by rw [hRdef]; linarith)
    have h9 := h99 a P DxP DyP hP hmP hwP t ht0 x z
    have hVR : volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) =
        2 ^ d * volume.real (ball (0 : Vec d) R) := by
      rw [measureReal_def, measureReal_def,
        show Real.sqrt t / 4 = 2 * R by rw [hRdef]; ring, volume_ball_mul 0 (by norm_num) hR,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hexp : Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) ≤
        Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t)) := by
      refine Real.exp_le_exp.2 ?_
      rw [show -(2 * Λ)⁻¹ * X / (4 * t) = -(X / (8 * Λ * t)) by field_simp; ring_nf,
        show (0 : ℝ) ^ 2 + X = X by ring, neg_div, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hX0 (by positivity : (0 : ℝ) ≤ Λ * t)]
    have hYle : Y ≤ K₉ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t)) := by
      rw [hY, hTdef, rpow_neg_half_sub_eq ht0]
      have : 0 ≤ K₉ * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) := by positivity
      calc K₉ * t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) / Real.sqrt t
          = K₉ * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) := by
            ring
        _ ≤ K₉ * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) *
              Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t)) := mul_le_mul_of_nonneg_left hexp this
    have hfin : 2 ^ d * K₉ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t)) ≤
        K₁ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (K₁ * t)) :=
      gaussian_factor_mono (le_max_left _ _) (by positivity) (le_max_right _ _) hT hA ht0
    calc ∫⁻ y' in ball z R, ENNReal.ofReal (euclideanSq (DyP t x y'))
        ≤ ∫⁻ y' in ball z (Real.sqrt t / 4), ENNReal.ofReal (euclideanSq (DyP t x y')) :=
          lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) * Y ^ 2) := h9
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hVR]
          have hV0 : 0 ≤ volume.real (ball (0 : Vec d) R) := measureReal_nonneg
          have hY2 : Y ^ 2 ≤ (K₉ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t))) ^ 2 :=
            pow_le_pow_left₀ hY0 hYle 2
          have hF2 := pow_le_pow_left₀ (by positivity) hfin 2
          calc 2 ^ d * volume.real (ball (0 : Vec d) R) * Y ^ 2
              ≤ 2 ^ d * volume.real (ball (0 : Vec d) R) *
                  (K₉ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t))) ^ 2 := by gcongr
            _ ≤ (2 ^ d) ^ 2 * volume.real (ball (0 : Vec d) R) *
                  (K₉ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t))) ^ 2 := by
                have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
                gcongr; nlinarith
            _ = volume.real (ball (0 : Vec d) R) *
                  (2 ^ d * K₉ * T * Real.exp (-((0 : ℝ) ^ 2 + X) / (10 * Λ * t))) ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hF2 hV0
  have hf : Measurable fun y' => ENNReal.ofReal (euclideanSq (DyP t x y')) :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp
      (hmP.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have h := lintegral_ball_sqrt_le_of_small hf ht0 x y hK₁ hT fun z _ => hball z
  refine h.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  have hA : 0 ≤ (0 : ℝ) ^ 2 + euclideanSq (x - y) := by
    have := euclideanSq_nonneg' (x - y); positivity
  have hmono := gaussian_factor_mono (K₁ := (9 / 8 : ℝ) ^ d * K₁ * Real.exp (2 / K₁)) (K := K)
    (c := 2 * K₁) (le_max_left _ _) (by positivity) (le_max_right _ _) hT hA ht0
  rw [show (0 : ℝ) ^ 2 + euclideanSq (x - y) = euclideanSq (x - y) by ring] at hmono ⊢
  exact pow_le_pow_left₀ (by positivity) hmono 2

/-! ## Measurability and integrability at a fixed field -/

/-- At a fixed field, `(x, y) ↦ P̃_ρ(t, x, y)` and `(x, y) ↦ ∇_yP̃_ρ(t, x, y)` are measurable (limits
of the finite sums over `cutoffWindow ρ n`). -/
theorem measurable_preLocalizedGreen_prod (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2)) {ρ : ℝ} (hρ : 0 < ρ) (a : CoefficientField d Λ) (t : ℝ) :
    Measurable (fun p : Vec d × Vec d => preLocalizedGreen hΛ G ρ a t p.1 p.2) ∧
      Measurable (fun p : Vec d × Vec d => preLocalizedGreenGrad hΛ G DyG ρ a t p.1 p.2) := by
  have hGk : ∀ b : CoefficientField d Λ, Measurable (fun p : Vec d × Vec d => G b t p.1 p.2) :=
    fun b => hG.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd)))
  have hDk : ∀ b : CoefficientField d Λ, Measurable (fun p : Vec d × Vec d => DyG b t p.1 p.2) :=
    fun b => hD.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd)))
  have hψc : Continuous (latticePartition (d := d) ρ) :=
    (contDiff_latticePartition ρ (n := 0)).continuous
  have hζc : Continuous (latticeCutoff (d := d) ρ) := (contDiff_latticeCutoff ρ (n := 0)).continuous
  have hsc : ∀ k : LatticeIndex d, Continuous (shiftedCutoff ρ k) := fun k =>
    (contDiff_shiftedCutoff ρ k (n := 1)).continuous
  have hgc : ∀ k : LatticeIndex d, Continuous (gradient (shiftedCutoff ρ k)) := fun k =>
    continuous_pi fun i => continuous_coordinateDerivative (contDiff_shiftedCutoff ρ k) i
  have hlim : ∀ (p : Vec d × Vec d) (n : ℕ), ⌈∑ j, |p.2 j|⌉₊ ≤ n → ∀ i, |p.2 i| ≤ (n : ℝ) :=
    fun p n hn i => ((Finset.single_le_sum (f := fun j => |p.2 j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Nat.le_ceil _)).trans (by exact_mod_cast hn)
  refine ⟨measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (p : Vec d × Vec d) =>
        localGreenSum hΛ G ρ (cutoffWindow ρ n) a t p.1 p.2) (fun n => ?_)
      (tendsto_pi_nhds.2 fun p => tendsto_atTop_of_eventually_const (i₀ := ⌈∑ j, |p.2 j|⌉₊)
        fun n hn => by
          simp only [localGreenSum]
          exact (preLocalizedGreen_eq_sum_cutoffWindow hΛ G hρ a t p.1 (hlim p n hn)).symm),
    measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (p : Vec d × Vec d) =>
        localGreenGradSum hΛ G DyG ρ (cutoffWindow ρ n) a t p.1 p.2) (fun n => ?_)
      (tendsto_pi_nhds.2 fun p => tendsto_atTop_of_eventually_const (i₀ := ⌈∑ j, |p.2 j|⌉₊)
        fun n hn => by
          simp only [localGreenGradSum]
          exact (preLocalizedGreenGrad_eq_sum_cutoffWindow hΛ G DyG hρ a t p.1
            (hlim p n hn)).symm)⟩
  · simp only [localGreenSum]
    exact Finset.measurable_sum _ fun k _ =>
      ((hψc.measurable.comp (measurable_fst.sub_const _)).mul
        (hζc.measurable.comp (measurable_snd.sub_const _))).mul (hGk _)
  · simp only [localGreenGradSum]
    exact Finset.measurable_sum _ fun k _ =>
      (hψc.measurable.comp (measurable_fst.sub_const _)).smul
        ((((hsc k).measurable.comp measurable_snd).smul (hDk _)).add
          ((hGk _).smul ((hgc k).measurable.comp measurable_snd)))

/-- `y' ↦ ∇_yP̃_ρ(t, x, y')` is measurable (the second part of
`measurable_preLocalizedGreen_prod` at a fixed `x`). -/
theorem measurable_preLocalizedGreenGrad_right (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2)) {ρ : ℝ} (hρ : 0 < ρ) (a : CoefficientField d Λ) (t : ℝ)
    (x : Vec d) : Measurable fun y' => preLocalizedGreenGrad hΛ G DyG ρ a t x y' := by
  have e : (fun y' => preLocalizedGreenGrad hΛ G DyG ρ a t x y') =
      (fun p : Vec d × Vec d => preLocalizedGreenGrad hΛ G DyG ρ a t p.1 p.2) ∘ Prod.mk x := by
    funext y'
    simp only [Function.comp_apply]
  rw [e]
  exact (measurable_preLocalizedGreen_prod hΛ hG hD hρ a t).2.comp measurable_prodMk_left
/-- `(y, x') ↦ P(t, x', y)` is integrable on `K × ℝ^d` (from (E.7)). -/
theorem integrableOn_green_of_green (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hmG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) {K : Set (Vec d)} (hK : IsCompact K) :
    IntegrableOn (fun p : Vec d × Vec d => G a t p.2 p.1) (K ×ˢ univ) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := exists_abs_green_le_gaussian hE1 hΛ G DxG DyG hG ht
  have hΛ0 : 0 < Λ := by linarith
  have hrestr : (volume.prod volume).restrict (K ×ˢ (univ : Set (Vec d))) =
      (volume.restrict K).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hrestr]
  refine (integrable_gaussian_prod hK C (by positivity : (0 : ℝ) < (2 * Λ)⁻¹ / (4 * t))).mono'
    (hmG.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hC a p.2 p.1

/-- `(y, x') ↦ ∂_{y_i}P(t, x', y)` is integrable on `K × ℝ^d` (from (9.9) on the balls
`B_{√t/4}(z)`). -/
theorem integrableOn_greenGrad_of_green (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hw : ∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x))
    (hmD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2))
    (b : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) (i : Fin d)
    {K : Set (Vec d)} (hK : IsCompact K) :
    IntegrableOn (fun p : Vec d × Vec d => DyG b t p.2 p.1 i) (K ×ˢ univ) (volume.prod volume) := by
  obtain ⟨K₉, hK₉, h99⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hc : (0 : ℝ) < (2 * Λ)⁻¹ / (4 * t) := by positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hρ : (0 : ℝ) < Real.sqrt t / 4 := by positivity
  refine integrableOn_prod_of_ball_sq_le (D := fun x' y => DyG b t x' y i)
    ((measurable_pi_apply i).comp
      (hmD.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))) hρ
    (g := fun w => K₉ * t ^ (-(d : ℝ) / 2) / Real.sqrt t *
      Real.exp (-((2 * Λ)⁻¹ / (4 * t)) * euclideanSq w))
    ((integrable_exp_neg_mul_euclideanSq hc).const_mul _) (fun w => by positivity)
    (fun x' z => ?_) hK
  have h9 := h99 b (G b) (DxG b) (DyG b) (hG b) (hmD.comp (measurable_const.prodMk measurable_id))
    (hw b) t ht x' z
  calc ∫⁻ y in ball z (Real.sqrt t / 4), ENNReal.ofReal (DyG b t x' y i ^ 2)
      ≤ ∫⁻ y in ball z (Real.sqrt t / 4), ENNReal.ofReal (euclideanSq (DyG b t x' y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (sq_apply_le_euclideanSq_l93 _ i)
    _ ≤ _ := h9
    _ = volume (ball z (Real.sqrt t / 4)) * ENNReal.ofReal ((K₉ * t ^ (-(d : ℝ) / 2) /
          Real.sqrt t * Real.exp (-((2 * Λ)⁻¹ / (4 * t)) * euclideanSq (x' - z))) ^ 2) := by
        rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (volume_ball_ne_top' 0 _), volume_ball_eq_of_radius z 0 hρ,
          show -(2 * Λ)⁻¹ * euclideanSq (x' - z) / (4 * t) =
            -((2 * Λ)⁻¹ / (4 * t)) * euclideanSq (x' - z) by ring]
        ring_nf

/-- **`∇N = ∫ (∇_yP̃_ρ − ∇_yP) dx'`** a.e. on a compact `K` (AKM.txt 21962-21966: `∫ ∇_yP dx' = 0`,
the `y`-gradient of `∫ P dx' = 1`). -/
theorem normalizerGrad_ae_eq_integral_sub (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (hG : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a))
    (hw : ∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x))
    (hmG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hmD : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      DyG p.1 p.2.1 p.2.2.1 p.2.2.2))
    {ρ : ℝ} (hρ : 0 < ρ) (a : CoefficientField d Λ) {t : ℝ} (ht : 0 < t) {K : Set (Vec d)}
    (hK : IsCompact K) :
    ∀ᵐ y ∂(volume.restrict K), normalizerGrad hΛ G DyG ρ a t y =
      fun i => ∫ x', (preLocalizedGreenGrad hΛ G DyG ρ a t x' y - DyG a t x' y) i := by
  have hrestr : (volume.prod volume).restrict (K ×ˢ (univ : Set (Vec d))) =
      (volume.restrict K).prod volume := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h0 := integral_greenGrad_ae_eq_zero (hG a) ht (fun x' => hw a t ht x')
    (fun K hK => integrableOn_green_of_green hE1 hΛ G DxG DyG hG hmG a ht hK)
    (fun i K hK => integrableOn_greenGrad_of_green hE1 hΛ G DxG DyG hG hw hmD a ht i hK)
  have h1 : ∀ i : Fin d, ∀ᵐ y ∂(volume.restrict K),
      Integrable (fun x' => preLocalizedGreenGrad hΛ G DyG ρ a t x' y i) := by
    intro i
    have h := integrableOn_preLocalizedGreenGrad_of_green hE1 hΛ G DxG DyG hG hw hmG hmD hρ a ht i
      hK
    rw [IntegrableOn, hrestr] at h
    exact h.prod_right_ae
  have h2 : ∀ i : Fin d, ∀ᵐ y ∂(volume.restrict K),
      Integrable (fun x' => DyG a t x' y i) := by
    intro i
    have h := integrableOn_greenGrad_of_green hE1 hΛ G DxG DyG hG hw hmD a ht i hK
    rw [IntegrableOn, hrestr] at h
    exact h.prod_right_ae
  filter_upwards [ae_restrict_of_ae h0, ae_all_iff.2 h1, ae_all_iff.2 h2] with y h0y h1y h2y
  funext i
  simp only [normalizerGrad, Pi.sub_apply]
  rw [integral_sub (h1y i) (h2y i)]
  have h3 := congrFun h0y i
  simp only [Pi.zero_apply] at h3
  rw [h3, sub_zero]

/-! ## (9.14) for the printed division -/

/-- `2(V u²) + 2(V v²) ⩽ V (2(u + v))²` in `ℝ≥0∞`. -/
theorem two_mul_add_two_mul_le_l93 (V : ℝ≥0∞) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * (V * ENNReal.ofReal (u ^ 2)) + 2 * (V * ENNReal.ofReal (v ^ 2)) ≤
      V * ENNReal.ofReal ((2 * (u + v)) ^ 2) := by
  calc 2 * (V * ENNReal.ofReal (u ^ 2)) + 2 * (V * ENNReal.ofReal (v ^ 2))
      = V * (ENNReal.ofReal (2 * u ^ 2) + ENNReal.ofReal (2 * v ^ 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ring
    _ = V * ENNReal.ofReal (2 * u ^ 2 + 2 * v ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hu hv])) V

/-- **(9.14) for `P_ρ = P̃_ρ / N`** (AKM.txt 21880-21975), in `L²(B_√t(y))`: from (9.19) at `x`
(`a₁`) and at every `x'` (`b(x')`), the slice bound of `∇_yP` (`aₛ`), `|N − 1| ⩽ η ⩽ 1/2`,
`|P̃_ρ(t, x, ·)| ⩽ p` on the ball, and `∇N = ∫ (∇_yP̃_ρ − ∇_yP) dx'`:
`∇P − ∇P_ρ = (∇P − ∇P̃_ρ) − (∇P_ρ − ∇P̃_ρ)`, the second term by (9.21) with
`A = 2(aₛ + a₁)` and `D = ∫ b` (Minkowski). -/
theorem lintegral_greenGrad_sub_localizedGreenGrad_le (hΛ : 1 ≤ Λ)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (ρ : ℝ) (a : CoefficientField d Λ)
    (t : ℝ) (x y : Vec d) {η p a₁ aₛ : ℝ} {b : Vec d → ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hp : 0 ≤ p) (ha₁ : 0 ≤ a₁) (haₛ : 0 ≤ aₛ)
    (hN : ∀ y', |(∫ x', preLocalizedGreen hΛ G ρ a t x' y') - 1| ≤ η)
    (hf : ∀ y' ∈ ball y (Real.sqrt t), |preLocalizedGreen hΛ G ρ a t x y'| ≤ p)
    (hmD : Measurable (fun y' => DyG a t x y'))
    (hmg : Measurable (fun y' => preLocalizedGreenGrad hΛ G DyG ρ a t x y'))
    (hF : Measurable (fun q : Vec d × Vec d =>
      preLocalizedGreenGrad hΛ G DyG ρ a t q.1 q.2 - DyG a t q.1 q.2))
    (hbm : Measurable b) (hb : ∀ x', 0 < b x') (hbi : Integrable b)
    (h919 : ∀ x', ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq
        (preLocalizedGreenGrad hΛ G DyG ρ a t x' y' - DyG a t x' y')) ≤
      volume (ball y (Real.sqrt t)) * ENNReal.ofReal (b x' ^ 2))
    (h919x : ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq
        (DyG a t x y' - preLocalizedGreenGrad hΛ G DyG ρ a t x y')) ≤
      volume (ball y (Real.sqrt t)) * ENNReal.ofReal (a₁ ^ 2))
    (hs : ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq (DyG a t x y')) ≤
      volume (ball y (Real.sqrt t)) * ENNReal.ofReal (aₛ ^ 2))
    (hae : ∀ᵐ y' ∂(volume.restrict (ball y (Real.sqrt t))), normalizerGrad hΛ G DyG ρ a t y' =
      fun i => ∫ x', (preLocalizedGreenGrad hΛ G DyG ρ a t x' y' - DyG a t x' y') i) :
    ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq
        (DyG a t x y' - localizedGreenGrad hΛ G DyG ρ a t x y')) ≤
      volume (ball y (Real.sqrt t)) * ENNReal.ofReal ((2 * (a₁ +
        2 * (2 * η * (2 * (aₛ + a₁)) + 4 * p * ∫ x', b x'))) ^ 2) := by
  set B := ball y (Real.sqrt t) with hBdef
  have hBm : MeasurableSet B := (isOpen_ball_l93 y _).measurableSet
  set g := fun y' => preLocalizedGreenGrad hΛ G DyG ρ a t x y' with hgdef
  set Dn := ∫ x', b x' with hDn
  have hDn0 : 0 ≤ Dn := integral_nonneg fun x' => (hb x').le
  -- `∫_B |∇P̃_ρ|² ⩽ |B| A²`
  have hA : ∫⁻ y' in B, ENNReal.ofReal (euclideanSq (g y')) ≤
      volume B * ENNReal.ofReal ((2 * (aₛ + a₁)) ^ 2) := by
    have h := lintegral_euclideanSq_sub_le (B := B) hmD (fun y' => DyG a t x y' - g y')
    simp only [sub_sub_cancel] at h
    exact h.trans ((add_le_add (mul_le_mul_right hs 2) (mul_le_mul_right h919x 2)).trans
      (two_mul_add_two_mul_le_l93 _ haₛ ha₁))
  -- `∫_B |∇N|² ⩽ |B| D²` (Minkowski)
  have hD : ∫⁻ y' in B, ENNReal.ofReal (euclideanSq (normalizerGrad hΛ G DyG ρ a t y')) ≤
      volume B * ENNReal.ofReal (Dn ^ 2) := by
    have hcongr : ∫⁻ y' in B, ENNReal.ofReal (euclideanSq (normalizerGrad hΛ G DyG ρ a t y')) =
        ∫⁻ y' in B, ENNReal.ofReal (euclideanSq (fun i =>
          ∫ x', (preLocalizedGreenGrad hΛ G DyG ρ a t x' y' - DyG a t x' y') i)) :=
      lintegral_congr_ae (hae.mono fun y' hy' => by dsimp only; rw [hy'])
    rw [hcongr]
    refine (lintegral_euclideanSq_integral_le (F := fun x' y' =>
      preLocalizedGreenGrad hΛ G DyG ρ a t x' y' - DyG a t x' y') hF hbm hb h919).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ fun x' => (hb x').le),
      ENNReal.rpow_two, ← ENNReal.ofReal_pow hDn0]
  have hq := lintegral_quotientGrad_sub_le hBm (g := g)
    (h := normalizerGrad hΛ G DyG ρ a t) (N := fun y' => ∫ x', preLocalizedGreen hΛ G ρ a t x' y')
    (f := fun y' => preLocalizedGreen hΛ G ρ a t x y') hη0 hη hp (by positivity) hDn0
    (fun y' _ => hN y') hf
    (ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp hmg)).aemeasurable
    hA hD
  have hfin := lintegral_euclideanSq_sub_le (B := B) (hmD.sub hmg)
    (fun y' => localizedGreenGrad hΛ G DyG ρ a t x y' - g y')
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at hfin
  refine hfin.trans ((add_le_add (mul_le_mul_right h919x 2) (mul_le_mul_right hq 2)).trans ?_)
  exact two_mul_add_two_mul_le_l93 _ ha₁ (by positivity)

/-! ## Gaussian bookkeeping -/

theorem exp_neg_div_mono_l93 {A c L t : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hcL : c ≤ L) (ht : 0 < t) :
    Real.exp (-A / (c * t)) ≤ Real.exp (-A / (L * t)) := by
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hA (by positivity) (mul_le_mul_of_nonneg_right hcL ht.le)

theorem exp_neg_div_mul_l93 (u v L t : ℝ) :
    Real.exp (-u / (L * t)) * Real.exp (-v / (L * t)) = Real.exp (-(u + v) / (L * t)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- `∫ c e^{-(u + |x' − y|²)/(Kt)} dx' = c (πK)^{d/2} t^{d/2} e^{-u/(Kt)}`, and integrability. -/
theorem integral_gaussian_l93 {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (c u : ℝ) (y : Vec d) :
    Integrable (fun x' : Vec d => c * Real.exp (-(u + euclideanSq (x' - y)) / (K * t))) ∧
      ∫ x' : Vec d, c * Real.exp (-(u + euclideanSq (x' - y)) / (K * t)) =
        c * (Real.pi * K) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) * Real.exp (-u / (K * t)) := by
  have hb : 0 < 1 / (K * t) := by positivity
  have heq : (fun x' : Vec d => c * Real.exp (-(u + euclideanSq (x' - y)) / (K * t))) =
      fun x' => (c * Real.exp (-u / (K * t))) *
        Real.exp (-(1 / (K * t)) * euclideanSq (x' - y)) := by
    funext x'
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  refine ⟨((integrable_exp_neg_mul_euclideanSq hb).comp_sub_right y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x' : Vec d =>
      Real.exp (-(1 / (K * t)) * euclideanSq x')) y, integral_exp_neg_mul_euclideanSq hb,
    one_div, div_inv_eq_mul, ← mul_assoc, Real.mul_rpow (by positivity) ht.le]
  ring

/-- (E.7) in the form `|P(t, x, y)| ⩽ C₀ t^{-d/2} e^{-|x−y|²/(C₀ t)}`, uniformly in the field. -/
theorem exists_abs_green_le_gaussian_const (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        |P t x y| ≤ C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (x - y) / (C₀ * t)) := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  refine ⟨max (Cf (2 * Λ)⁻¹) (8 * Λ), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun a P DxP DyP hP t ht x y => ?_⟩
  have h := (hCf a P DxP DyP hP _ hα t ht x y).1
  rw [show -(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t) =
    -(euclideanSq (x - y) / (8 * Λ * t)) by field_simp; ring_nf, ← neg_div] at h
  exact h.trans (gaussian_factor_mono (le_max_left _ _) (by positivity) (le_max_right _ _)
    (Real.rpow_nonneg ht.le _) (euclideanSq_nonneg' _) ht)

/-- `|p| ⩽ |g| + |g − p|` with the Gaussian bounds of (E.7) and (9.18). -/
theorem abs_le_gaussian_of_sub_l93 {g p C₀ C₁ T X ρ t : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (ht : 0 < t) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hg : |g| ≤ C₀ * T * Real.exp (-X / (C₀ * t)))
    (hgp : |g - p| ≤ (C₀ + C₁) * T * Real.exp (-(ρ ^ 2 + X) / (max (2 * C₀) C₁ * t))) :
    |p| ≤ (2 * C₀ + C₁) * T * Real.exp (-X / (max (2 * C₀) C₁ * t)) := by
  set M := max (2 * C₀) C₁
  have e1 : Real.exp (-X / (C₀ * t)) ≤ Real.exp (-X / (M * t)) :=
    exp_neg_div_mono_l93 hX hC₀ (le_max_of_le_left (by linarith)) ht
  have e2 : Real.exp (-(ρ ^ 2 + X) / (M * t)) ≤ Real.exp (-X / (M * t)) := by
    refine Real.exp_le_exp.2 ?_
    have hMt : 0 < M * t := mul_pos (lt_of_lt_of_le hC₁ (le_max_right _ _)) ht
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ρ]) hMt.le
  have h1 : |p| ≤ |g| + |g - p| := by
    have := abs_sub_abs_le_abs_sub p g
    rw [abs_sub_comm p g] at this
    linarith
  have h2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ C₀ * T)
  have h3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ (C₀ + C₁) * T)
  nlinarith

/-- On `B_√t(y)`: `e^{-|x−y'|²/(Mt)} ⩽ e^{1/M} e^{-|x−y|²/(2Mt)}` (`|x − y'|² ⩾ |x − y|²/2 − t`). -/
theorem exp_le_of_mem_ball_sqrt_l93 {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (x y : Vec d) {y' : Vec d}
    (hy' : y' ∈ ball y (Real.sqrt t)) :
    Real.exp (-euclideanSq (x - y') / (M * t)) ≤
      Real.exp (1 / M) * Real.exp (-euclideanSq (x - y) / (2 * M * t)) := by
  have h1 : euclideanSq (y' - y) < t :=
    (Real.sqrt_lt_sqrt_iff (euclideanSq_nonneg' _)).1 (hy'.trans_eq rfl)
  have h2 := euclideanSq_sub_le_two_mid x y y'
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hMt : 0 < M * t := mul_pos hM ht
  have e : 1 / M + -euclideanSq (x - y) / (2 * M * t) - -euclideanSq (x - y') / (M * t) =
      (2 * t - euclideanSq (x - y) + 2 * euclideanSq (x - y')) / (2 * M * t) := by
    field_simp
    ring
  have hnum : 0 ≤ (2 * t - euclideanSq (x - y) + 2 * euclideanSq (x - y')) / (2 * M * t) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- **(9.12)-(9.14) for the printed division, `t ⩽ c₀ρ²`** (AKM.txt 21838-21975): from (9.15)
(hypothesis, constant `C₁`), (E.7), (9.9) and (9.19): the normalizer is in `[1/2, 3/2]`,
`|P̃_ρ| ⩽ K₀ t^{-d/2}`, and (9.13), (9.14) hold for `P_ρ = P̃_ρ/N` with the factor
`exp(−(ρ² + |x − y|²)/(Kt))`. -/
theorem exists_localizedGreen_estimates (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hd : 0 < d) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ c₀ K₀ K : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 ≤ K₀ ∧ 0 < K ∧
      ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        (∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)) →
        (∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x)) →
        Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
          G p.1 p.2.1 p.2.2.1 p.2.2.2) →
        Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
          DyG p.1 p.2.1 p.2.2.1 p.2.2.2) →
        ∀ (a : CoefficientField d Λ) (ρ : ℝ), 0 < ρ →
        (∀ x : Vec d, ∀ k ∈ latticeWindowVec ρ x, latticePartition ρ (x - ρ • latticeShift k) ≠ 0 →
          ∀ s ∈ Ioc (0 : ℝ) (ρ ^ 2), ∀ z : Vec d,
            |G a s x z - G (modifiedField hΛ (measurableSet_localizationBox ρ k) a) s x z| ≤
              C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(ρ ^ 2 + euclideanSq (x - z)) / (C₁ * s))) →
        ∀ t : ℝ, 0 < t → t ≤ c₀ * ρ ^ 2 →
          (∀ y : Vec d, 1 / 2 ≤ ∫ x', preLocalizedGreen hΛ G ρ a t x' y) ∧
          (∀ x y : Vec d, |preLocalizedGreen hΛ G ρ a t x y| ≤ K₀ * t ^ (-(d : ℝ) / 2)) ∧
          (∀ x y : Vec d, |G a t x y - localizedGreen hΛ G ρ a t x y| ≤
            K * t ^ (-(d : ℝ) / 2) * Real.exp (-(ρ ^ 2 + euclideanSq (x - y)) / (K * t))) ∧
          (∀ x y : Vec d, ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal
              (euclideanSq (DyG a t x y' - localizedGreenGrad hΛ G DyG ρ a t x y')) ≤
            volume (ball y (Real.sqrt t)) * ENNReal.ofReal ((K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-(ρ ^ 2 + euclideanSq (x - y)) / (K * t))) ^ 2)) := by
  obtain ⟨C₀, hC₀, hE7⟩ := exists_abs_green_le_gaussian_const hE1 hΛ
  obtain ⟨Kₛ, hKₛ, hsl⟩ := exists_lintegral_ball_sqrt_greenGradient_le hE1 hΛ
  obtain ⟨K₉, hK₉, h919⟩ := exists_lintegral_ball_greenGradient_sub_preLocalized_le hE1 hΛ hd hC₁
  set M := max (2 * C₀) C₁ with hMdef
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_max_right _ _)
  set Q := (C₀ + C₁) * (Real.pi * M) ^ ((d : ℝ) / 2) with hQdef
  have hQ : 0 ≤ Q := by positivity
  set c₀ := min 1 (1 / (M * (2 * Q + 1))) with hc₀def
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  set L := max (max (2 * M) K₉) Kₛ with hLdef
  have h2ML : 2 * M ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hK₉L : K₉ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hKₛL : Kₛ ≤ L := le_max_right _ _
  have hML : M ≤ L := by linarith
  have hL : 0 < L := hM.trans_le hML
  set P₀ := (2 * C₀ + C₁) * Real.exp (1 / M) * K₉ * (Real.pi * K₉) ^ ((d : ℝ) / 2) with hP₀def
  set KA := C₀ + C₁ + 2 * Q * (2 * C₀ + C₁) with hKAdef
  set KG := 10 * K₉ + 16 * Q * Kₛ + 16 * P₀ with hKGdef
  set K := max (max KA KG) L with hKdef
  have hKAK : KA ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKGK : KG ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hLK : L ≤ K := le_max_right _ _
  refine ⟨c₀, 2 * C₀ + C₁, K, hc₀, min_le_left _ _, by positivity, hL.trans_le hLK, ?_⟩
  intro G DxG DyG hG hw hmG hmD a ρ hρ h915 t ht htc
  have htρ : t ≤ ρ ^ 2 := htc.trans (mul_le_of_le_one_left (sq_nonneg ρ) (min_le_left _ _))
  have htρ' : t * (M * (2 * Q + 1)) ≤ ρ ^ 2 := by
    have h1 : c₀ * ρ ^ 2 ≤ ρ ^ 2 / (M * (2 * Q + 1)) := by
      rw [div_eq_mul_one_div, mul_comm (ρ ^ 2)]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ρ)
    exact (le_div_iff₀ (by positivity)).1 (htc.trans h1)
  set T := t ^ (-(d : ℝ) / 2) with hTdef
  have hT0 : 0 < T := Real.rpow_pos_of_pos ht _
  set T' := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hT'def
  have hT'0 : 0 < T' := Real.rpow_pos_of_pos ht _
  -- pointwise bounds
  have hE7a : ∀ x y : Vec d, |G a t x y| ≤
      C₀ * T * Real.exp (-euclideanSq (x - y) / (C₀ * t)) :=
    fun x y => hE7 a (G a) (DxG a) (DyG a) (hG a) t ht x y
  have hdiff : ∀ x y : Vec d, |G a t x y - preLocalizedGreen hΛ G ρ a t x y| ≤
      (C₀ + C₁) * T * Real.exp (-(ρ ^ 2 + euclideanSq (x - y)) / (M * t)) :=
    fun x y => abs_green_sub_preLocalizedGreen_le hΛ G hρ a ht hC₀ hC₁ (hE7a x y)
      (fun k hk hψ => h915 x k hk hψ t ⟨ht, htρ⟩ y)
  have hPt : ∀ x y : Vec d, |preLocalizedGreen hΛ G ρ a t x y| ≤
      (2 * C₀ + C₁) * T * Real.exp (-euclideanSq (x - y) / (M * t)) :=
    fun x y => abs_le_gaussian_of_sub_l93 hC₀ hC₁ ht hT0.le (euclideanSq_nonneg' _) (hE7a x y)
      (hdiff x y)
  -- the normalizer
  have hmP := measurable_preLocalizedGreen_prod hΛ hmG hmD hρ a t
  have hint : ∀ y : Vec d, Integrable fun x' => preLocalizedGreen hΛ G ρ a t x' y := fun y =>
    (integral_gaussian_l93 hM ht ((2 * C₀ + C₁) * T) 0 y).1.mono'
      (hmP.1.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x' => by rw [Real.norm_eq_abs, zero_add]; exact hPt x' y)
  set η := Q * Real.exp (-ρ ^ 2 / (M * t)) with hηdef
  have hNb : ∀ y : Vec d, |(∫ x', preLocalizedGreen hΛ G ρ a t x' y) - 1| ≤ η := fun y =>
    abs_integral_preLocalizedGreen_sub_one_le hΛ G ρ a (hG a) ht y hM (hint y)
      (fun x' => hdiff x' y)
  have hη0 : 0 ≤ η := by positivity
  have hη : η ≤ 1 / 2 := by
    set e := Real.exp (-(2 * Q + 1)) with hedef
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have h2 : Real.exp (-ρ ^ 2 / (M * t)) ≤ e := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : 2 * Q + 1 + 1 ≤ Real.exp (2 * Q + 1) := Real.add_one_le_exp _
    have h4 : e * Real.exp (2 * Q + 1) = 1 := by rw [hedef, ← Real.exp_add]; simp
    have hQe : Q * e * (2 * Q + 2) ≤ Q := by
      calc Q * e * (2 * Q + 2) ≤ Q * e * Real.exp (2 * Q + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hQ he0)
        _ = Q := by rw [mul_assoc, h4, mul_one]
    have h5 : Q * e ≤ 1 / 2 := by nlinarith [mul_nonneg hQ he0]
    exact (mul_le_mul_of_nonneg_left h2 hQ).trans h5
  have hN : ∀ y : Vec d, 1 / 2 ≤ ∫ x', preLocalizedGreen hΛ G ρ a t x' y := fun y => by
    have := (abs_le.1 ((hNb y).trans hη)).1
    linarith
  refine ⟨hN, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · -- `|P̃_ρ| ⩽ K₀ t^{-d/2}`
    have he : Real.exp (-euclideanSq (x - y) / (M * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (euclideanSq_nonneg' _))
        (by positivity)
    calc |preLocalizedGreen hΛ G ρ a t x y|
        ≤ (2 * C₀ + C₁) * T * Real.exp (-euclideanSq (x - y) / (M * t)) := hPt x y
      _ ≤ (2 * C₀ + C₁) * T * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (2 * C₀ + C₁) * T := mul_one _
  · -- (9.13)
    set X := euclideanSq (x - y) with hX
    have hX0 : 0 ≤ X := euclideanSq_nonneg' _
    set E := Real.exp (-(ρ ^ 2 + X) / (M * t)) with hEdef
    have hEe : Real.exp (-ρ ^ 2 / (M * t)) * Real.exp (-X / (M * t)) = E :=
      exp_neg_div_mul_l93 _ _ _ _
    have hsub := abs_preLocalizedGreen_sub_localizedGreen_le hΛ G ρ a t x y ((hNb y).trans hη)
    have h1 : |preLocalizedGreen hΛ G ρ a t x y - localizedGreen hΛ G ρ a t x y| ≤
        2 * Q * (2 * C₀ + C₁) * T * E := by
      calc |preLocalizedGreen hΛ G ρ a t x y - localizedGreen hΛ G ρ a t x y|
          ≤ 2 * |(∫ x', preLocalizedGreen hΛ G ρ a t x' y) - 1| *
              |preLocalizedGreen hΛ G ρ a t x y| := hsub
        _ ≤ 2 * η * ((2 * C₀ + C₁) * T * Real.exp (-X / (M * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hNb y) (by norm_num)) (hPt x y)
              (abs_nonneg _) (by positivity)
        _ = 2 * Q * (2 * C₀ + C₁) * T * E := by rw [hηdef, ← hEe]; ring
    have h2 := abs_sub_le (G a t x y) (preLocalizedGreen hΛ G ρ a t x y)
      (localizedGreen hΛ G ρ a t x y)
    have h3 : |G a t x y - localizedGreen hΛ G ρ a t x y| ≤ KA * T * E := by
      have h4 := hdiff x y
      calc |G a t x y - localizedGreen hΛ G ρ a t x y|
          ≤ (C₀ + C₁) * T * E + 2 * Q * (2 * C₀ + C₁) * T * E := by linarith
        _ = KA * T * E := by rw [hKAdef]; ring
    exact h3.trans (gaussian_factor_mono hKAK hM (hML.trans hLK) hT0.le
      (add_nonneg (sq_nonneg ρ) hX0) ht)
  · -- (9.14)
    set X := euclideanSq (x - y) with hX
    have hX0 : 0 ≤ X := euclideanSq_nonneg' _
    set E := Real.exp (-(ρ ^ 2 + X) / (L * t)) with hEdef
    set pB := (2 * C₀ + C₁) * Real.exp (1 / M) * T * Real.exp (-X / (2 * M * t)) with hpBdef
    set a₁ := K₉ * T' * Real.exp (-(ρ ^ 2 + X) / (K₉ * t)) with ha₁def
    set aₛ := Kₛ * T' * Real.exp (-X / (Kₛ * t)) with haₛdef
    set bf : Vec d → ℝ := fun x' => K₉ * T' * Real.exp (-(ρ ^ 2 + euclideanSq (x' - y)) / (K₉ * t))
      with hbfdef
    have hpB0 : 0 ≤ pB := by rw [hpBdef]; positivity
    have ha₁0 : 0 ≤ a₁ := by rw [ha₁def]; positivity
    have haₛ0 : 0 ≤ aₛ := by rw [haₛdef]; positivity
    have hA0 : 0 ≤ ρ ^ 2 + X := add_nonneg (sq_nonneg ρ) hX0
    have hBm : MeasurableSet (ball y (Real.sqrt t)) := (isOpen_ball_l93 y _).measurableSet
    have hf : ∀ y' ∈ ball y (Real.sqrt t), |preLocalizedGreen hΛ G ρ a t x y'| ≤ pB := by
      intro y' hy'
      calc |preLocalizedGreen hΛ G ρ a t x y'|
          ≤ (2 * C₀ + C₁) * T * Real.exp (-euclideanSq (x - y') / (M * t)) := hPt x y'
        _ ≤ (2 * C₀ + C₁) * T * (Real.exp (1 / M) * Real.exp (-X / (2 * M * t))) :=
            mul_le_mul_of_nonneg_left (exp_le_of_mem_ball_sqrt_l93 hM ht x y hy') (by positivity)
        _ = pB := by rw [hpBdef]; ring
    have hmDx : Measurable fun y' => DyG a t x y' :=
      hmD.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        measurable_id)))
    have hmg : Measurable fun y' => preLocalizedGreenGrad hΛ G DyG ρ a t x y' :=
      measurable_preLocalizedGreenGrad_right hΛ hmG hmD hρ a t x
    have hF : Measurable fun q : Vec d × Vec d =>
        preLocalizedGreenGrad hΛ G DyG ρ a t q.1 q.2 - DyG a t q.1 q.2 :=
      hmP.2.sub (hmD.comp (measurable_const.prodMk (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd))))
    have hbm : Measurable bf :=
      measurable_const.mul (Real.measurable_exp.comp (((measurable_const.add
        (continuous_euclideanSq.measurable.comp (measurable_id.sub_const y))).neg).div_const _))
    have hb : ∀ x', 0 < bf x' := fun x' => by simp only [hbfdef]; positivity
    have hbint0 : 0 ≤ ∫ x', bf x' := integral_nonneg fun x' => (hb x').le
    have hgauss := integral_gaussian_l93 hK₉ ht (K₉ * T') (ρ ^ 2) y
    have h919' : ∀ x', ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq
        (preLocalizedGreenGrad hΛ G DyG ρ a t x' y' - DyG a t x' y')) ≤
        volume (ball y (Real.sqrt t)) * ENNReal.ofReal (bf x' ^ 2) := fun x' =>
      (le_of_eq (setLIntegral_congr_fun hBm (fun y' _ => by rw [euclideanSq_sub_comm_l93]))).trans
        (h919 G DxG DyG hG hw hmG hmD a ρ x' hρ (h915 x') t ⟨ht, htρ⟩ y)
    have hcpt : IsCompact (Metric.closedBall y (Real.sqrt t)) := isCompact_closedBall _ _
    have hsubK : ball y (Real.sqrt t) ⊆ Metric.closedBall y (Real.sqrt t) := fun y' hy' => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg t)).2 fun i => by
        rw [Real.norm_eq_abs]; exact (abs_apply_le_euclideanNorm_l93 _ i).trans hy'.le
    have hae := ae_restrict_of_ae_restrict_of_subset hsubK
      (normalizerGrad_ae_eq_integral_sub hE1 hΛ G DxG DyG hG hw hmG hmD hρ a ht hcpt)
    have hmain := lintegral_greenGrad_sub_localizedGreenGrad_le hΛ G DyG ρ a t x y
      (η := η) (p := pB) (a₁ := a₁) (aₛ := aₛ) (b := bf) hη0 hη hpB0 ha₁0 haₛ0 hNb hf hmDx hmg hF hbm hb hgauss.1 h919'
      (h919 G DxG DyG hG hw hmG hmD a ρ x hρ (h915 x) t ⟨ht, htρ⟩ y)
      (hsl a (G a) (DxG a) (DyG a) (hG a) (hmD.comp (measurable_const.prodMk measurable_id))
        (hw a) t ht x y) hae
    have hlhs0 : 0 ≤ 2 * (a₁ + 2 * (2 * η * (2 * (aₛ + a₁)) + 4 * pB * ∫ x', bf x')) := by
      have h1 := mul_nonneg hη0 (add_nonneg haₛ0 ha₁0)
      have h2 := mul_nonneg hpB0 hbint0
      linarith
    refine hmain.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hlhs0 ?_ 2)) _)
    -- the real inequality
    have hint_b : ∫ x', bf x' = K₉ * T' * (Real.pi * K₉) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) *
        Real.exp (-ρ ^ 2 / (K₉ * t)) := hgauss.2
    have hTt : T * t ^ ((d : ℝ) / 2) = 1 := by
      rw [hTdef, ← Real.rpow_add ht, show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
    have ha₁E : a₁ ≤ K₉ * T' * E :=
      mul_le_mul_of_nonneg_left (exp_neg_div_mono_l93 hA0 hK₉ hK₉L ht) (by positivity)
    have hηa₁ : η * a₁ ≤ 1 / 2 * (K₉ * T' * E) :=
      mul_le_mul hη ha₁E (by positivity) (by norm_num)
    have hηaₛ : η * aₛ ≤ Q * Kₛ * T' * E := by
      have e1 : Real.exp (-ρ ^ 2 / (M * t)) ≤ Real.exp (-ρ ^ 2 / (L * t)) :=
        exp_neg_div_mono_l93 (sq_nonneg ρ) hM hML ht
      have e2 : Real.exp (-X / (Kₛ * t)) ≤ Real.exp (-X / (L * t)) :=
        exp_neg_div_mono_l93 hX0 hKₛ hKₛL ht
      calc η * aₛ = Q * Kₛ * T' * (Real.exp (-ρ ^ 2 / (M * t)) * Real.exp (-X / (Kₛ * t))) := by
            rw [hηdef, haₛdef]; ring
        _ ≤ Q * Kₛ * T' * (Real.exp (-ρ ^ 2 / (L * t)) * Real.exp (-X / (L * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (by positivity) (by positivity))
              (by positivity)
        _ = Q * Kₛ * T' * E := by rw [exp_neg_div_mul_l93]
    have hpb : pB * ∫ x', bf x' ≤ P₀ * T' * E := by
      have e1 : Real.exp (-X / (2 * M * t)) ≤ Real.exp (-X / (L * t)) :=
        exp_neg_div_mono_l93 hX0 (by positivity) h2ML ht
      have e2 : Real.exp (-ρ ^ 2 / (K₉ * t)) ≤ Real.exp (-ρ ^ 2 / (L * t)) :=
        exp_neg_div_mono_l93 (sq_nonneg ρ) hK₉ hK₉L ht
      calc pB * ∫ x', bf x' = P₀ * T' * (T * t ^ ((d : ℝ) / 2)) *
            (Real.exp (-X / (2 * M * t)) * Real.exp (-ρ ^ 2 / (K₉ * t))) := by
            rw [hint_b, hpBdef, hP₀def]; ring
        _ ≤ P₀ * T' * (T * t ^ ((d : ℝ) / 2)) *
            (Real.exp (-X / (L * t)) * Real.exp (-ρ ^ 2 / (L * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (by positivity) (by positivity))
              (by positivity)
        _ = P₀ * T' * E := by rw [hTt, mul_one, mul_comm (Real.exp _), exp_neg_div_mul_l93]
    have hηaₛ' : 0 ≤ η * aₛ := by positivity
    calc 2 * (a₁ + 2 * (2 * η * (2 * (aₛ + a₁)) + 4 * pB * ∫ x', bf x'))
        = 2 * a₁ + 16 * (η * aₛ) + 16 * (η * a₁) + 16 * (pB * ∫ x', bf x') := by ring
      _ ≤ 2 * (K₉ * T' * E) + 16 * (Q * Kₛ * T' * E) + 16 * (1 / 2 * (K₉ * T' * E)) +
            16 * (P₀ * T' * E) := by linarith
      _ = KG * T' * E := by rw [hKGdef]; ring
      _ ≤ K * T' * Real.exp (-(ρ ^ 2 + X) / (K * t)) :=
          gaussian_factor_mono hKGK hL hLK hT'0.le hA0 ht

/-! ## The assembly -/

/-- From the lattice scale `ρ`, `ρ² = r²/L`, `L ⩾ 1`, to the scale `r` in the Gaussian factor. -/
theorem gaussian_rescale_l93 {K L C T X ρ r t : ℝ} (hK : 0 < K) (hL : 1 ≤ L)
    (hρ : ρ ^ 2 * L = r ^ 2) (hKC : K ≤ C) (hLKC : L * K ≤ C) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (ht : 0 < t) :
    K * T * Real.exp (-(ρ ^ 2 + X) / (K * t)) ≤ C * T * Real.exp (-(r ^ 2 + X) / (C * t)) := by
  have hL0 : 0 < L := by linarith
  have e : Real.exp (-(ρ ^ 2 + X) / (K * t)) ≤ Real.exp (-(r ^ 2 + X) / (L * K * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ X * (L - 1) * (K * t) :=
      mul_nonneg (mul_nonneg hX (by linarith)) (by positivity)
    have h2 : ρ ^ 2 * L * (K * t) = r ^ 2 * (K * t) := by rw [hρ]
    nlinarith [h1, h2]
  calc K * T * Real.exp (-(ρ ^ 2 + X) / (K * t))
      ≤ K * T * Real.exp (-(r ^ 2 + X) / (L * K * t)) :=
        mul_le_mul_of_nonneg_left e (by positivity)
    _ ≤ C * T * Real.exp (-(r ^ 2 + X) / (C * t)) :=
        gaussian_factor_mono hKC (by positivity) hLKC hT (by positivity) ht

/-- `x + 12ρ□₀ ⊆ B_{r−1}(x)` for `ρ = r/(36(d + 1))`, `r ⩾ 2`. -/
theorem cube_subset_ball_l93 {r : ℝ} (hr : 2 ≤ r) (x : Vec d) :
    cube x (12 * (r / (36 * (d + 1)))) ⊆ ball x (r - 1) := by
  intro w hw
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hρ : 0 ≤ r / (36 * (d + 1)) := by positivity
  have hnorm : ‖w - x‖ ≤ 6 * (r / (36 * (d + 1))) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs]
      have := hw i
      simp only [Pi.sub_apply]
      linarith
  show euclideanNorm (w - x) < r - 1
  have h6 : (d : ℝ) * (6 * (r / (36 * (d + 1)))) = r * d / (6 * (d + 1)) := by
    field_simp; ring
  have h7 : r * d / (6 * (d + 1)) < r - 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  calc euclideanNorm (w - x) ≤ d * ‖w - x‖ := euclideanNorm_le_mul_norm _
    _ ≤ d * (6 * (r / (36 * (d + 1)))) := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)
    _ < r - 1 := by rw [h6]; exact h7

theorem lintegral_rpow_two_eq_l93 (U : Set (Vec d)) (F : Vec d → Vec d) :
    ∫⁻ y in U, ENNReal.ofReal (euclideanNorm (F y)) ^ (2 : ℝ) =
      ∫⁻ y in U, ENNReal.ofReal (euclideanSq (F y)) :=
  lintegral_congr fun y => by
    rw [euclideanNorm, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      Real.rpow_two, Real.sq_sqrt (euclideanSq_nonneg' _)]

/-- **Lemma 9.3 (Localization of `P`)**, AKM.txt 21688-21975, from Proposition E.1 and the estimate
(9.15) of Step 1 (`greenLocalization_statement`).

`P_r(t, x, y)` is, with `ρ = r/(36(d + 1))`: for `t ⩽ c r²` the printed normalized kernel
`P̃_ρ(t, x, y) / ∫ P̃_ρ(t, x', y) dx'` of Step 3 (AKM.txt 21838-21858; `ρ` in place of the printed
`r`, the reindexing of AKM.txt 21712-21716), and for `t ∈ (c r², r²]` the deterministic kernel
`φ_R(x − y)` (`bumpKernel`).

ROUTE DEVIATION (erratum L93-norm): the printed normalization is used only for `t ⩽ c r²`, where
`|N − 1| ⩽ 1/2`; for larger `t` the deterministic kernel replaces it (`Lemma93Bump`).

ROUTE DEVIATION (errata 9.16-t, 9.16-t2): Step 1 ((9.15), AKM.txt 21733-21790) uses the Duhamel
formula (9.16) with the time argument `t − s` (the book prints `s`), and the bound after it (AKM.txt
21750-21770) is computed as printed on `s ∈ (0, t/2]`, and on `(t/2, t)` with balls of radius
`√(t − s)/16` and the Hölder gain of the Green function (row 9.16-t2). Here (9.15) enters as the
hypothesis `greenLocalization_statement`. -/
theorem lemma_9_3_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (h915 : ∀ (d : ℕ) (Λ : ℝ) (hΛ : 1 ≤ Λ), greenLocalization_statement d Λ hΛ) :
    lemma_9_3_statement := by
  intro d hd Λ hΛ
  have hd0 : 0 < d := by omega
  obtain ⟨C₁, hC₁, hloc⟩ := h915 d Λ hΛ
  obtain ⟨c₀, K₀, K, hc₀, -, hK₀, hK, hA⟩ :=
    exists_localizedGreen_estimates (hE1 d Λ) hΛ hd0 hC₁
  obtain ⟨C₀, hC₀, hE7⟩ := exists_abs_green_le_gaussian_const (hE1 d Λ) hΛ
  obtain ⟨Kₛ, hKₛ, hsl⟩ := exists_lintegral_ball_sqrt_greenGradient_le (hE1 d Λ) hΛ
  obtain ⟨β, hβ, hbump⟩ := exists_normalizedLqNorm_sub_gradient_bumpKernel_le (d := d)
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  set L : ℝ := (36 * (d + 1)) ^ 2 with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef]
    exact one_le_pow₀ (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have hL0 : L ≠ 0 := (by linarith : (0 : ℝ) < L).ne'
  set c := c₀ / L with hcdef
  have hc : 0 < c := div_pos hc₀ (by linarith)
  set M₀ := max C₀ 1 with hM₀def
  have hM₀ : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Mₛ := max Kₛ 1 with hMₛdef
  have hMₛ : 0 < Mₛ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set CB := C₀ * Real.exp (1 / (c * M₀)) + (5 * (d + 1) / 4) ^ d * Real.exp (2 / (c * M₀))
    with hCBdef
  set CG := 2 * (Kₛ * Real.exp (1 / (c * Mₛ)) + (d + 1) * β * Real.exp (5 / (c * Mₛ)))
    with hCGdef
  set C := max (max (L * K) CB) (max M₀ (max CG Mₛ)) with hCdef
  have hLKC : L * K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hKC : K ≤ C := (le_mul_of_one_le_left hK.le hL).trans hLKC
  have hCBC : CB ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hM₀C : M₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCGC : CG ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMₛC : Mₛ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC0 : 0 < C := hM₀.trans_le hM₀C
  refine ⟨C, fun G DxG DyG hG hw hwx hmG hmD r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  set ρ := r / (36 * (d + 1)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρr : 17 * (d + 1) * ρ ≤ r := by
    rw [hρdef, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr0.le hd1.le]
  have hρL : ρ ^ 2 * L = r ^ 2 := by
    rw [hρdef, hLdef, div_pow, div_mul_cancel₀ _ (by positivity)]
  have hcρ : c * r ^ 2 = c₀ * ρ ^ 2 := by
    calc c * r ^ 2 = c₀ * ρ ^ 2 * (L / L) := by rw [hcdef, ← hρL]; ring
      _ = c₀ * ρ ^ 2 := by rw [div_self hL0, mul_one]
  have hA' := hA G DxG DyG hG hw hmG hmD
  have h915a : ∀ a : CoefficientField d Λ, ∀ x : Vec d, ∀ k ∈ latticeWindowVec ρ x,
      latticePartition ρ (x - ρ • latticeShift k) ≠ 0 →
        ∀ s ∈ Ioc (0 : ℝ) (ρ ^ 2), ∀ z : Vec d,
          |G a s x z - G (modifiedField hΛ (measurableSet_localizationBox ρ k) a) s x z| ≤
            C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(ρ ^ 2 + euclideanSq (x - z)) / (C₁ * s)) :=
    fun a x => hloc G DxG DyG hG hw hwx hmG hmD a ρ x hρ
  have hAt := fun (a : CoefficientField d Λ) (t : ℝ) (ht : 0 < t) (htc : t ≤ c * r ^ 2) =>
    hA' a ρ hρ (h915a a) t ht (htc.trans_eq hcρ)
  refine ⟨fun a t x => if t ≤ c * r ^ 2 then localizedGreen hΛ G ρ a t x else bumpKernel d r x,
    fun a t x => if t ≤ c * r ^ 2 then localizedGreenGrad hΛ G DyG ρ a t x
      else gradient (bumpKernel d r x), ?_⟩
  refine
    { locallyBounded := ?_
      weakGradient := ?_
      measurable := ?_
      support := ?_
      mass := ?_
      approx := ?_
      approxGrad := ?_ }
  · -- `L^∞_loc`
    intro a τ hτ R _
    refine ⟨(2 * K₀ + (5 * (d + 1) / 4) ^ d) * τ ^ (-(d : ℝ) / 2), fun t ht x _ y _ => ?_⟩
    have ht0 : 0 < t := hτ.trans_le ht.1
    have hτt : t ^ (-(d : ℝ) / 2) ≤ τ ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hτ ht.1 (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have hτ0 : 0 ≤ τ ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hτ.le _
    have hB0 : (0 : ℝ) ≤ (5 * (d + 1) / 4) ^ d := by positivity
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      obtain ⟨hN, hP, -⟩ := hAt a t ht0 htc
      have hN0 : 0 < ∫ x', preLocalizedGreen hΛ G ρ a t x' y := by linarith [hN y]
      have hNi : (∫ x', preLocalizedGreen hΛ G ρ a t x' y)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hN0 (by norm_num)]; linarith [hN y]
      calc |localizedGreen hΛ G ρ a t x y|
          = (∫ x', preLocalizedGreen hΛ G ρ a t x' y)⁻¹ *
              |preLocalizedGreen hΛ G ρ a t x y| := by
            rw [localizedGreen, abs_mul, abs_inv, abs_of_pos hN0]
        _ ≤ 2 * (K₀ * t ^ (-(d : ℝ) / 2)) :=
            mul_le_mul hNi (hP x y) (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (K₀ * τ ^ (-(d : ℝ) / 2)) := by gcongr
        _ ≤ (2 * K₀ + (5 * (d + 1) / 4) ^ d) * τ ^ (-(d : ℝ) / 2) := by
            nlinarith [mul_nonneg hB0 hτ0]
    · simp only [htc, ↓reduceIte]
      have h1 := bumpKernel_le_rpow hr ht0 ht.2 x y
      have h0 : 0 ≤ bumpKernel d r x y := bumpProfile_nonneg (bumpScale_pos (by linarith)) _
      rw [abs_of_nonneg h0]
      calc bumpKernel d r x y ≤ (5 * (d + 1) / 4) ^ d * t ^ (-(d : ℝ) / 2) := h1
        _ ≤ (5 * (d + 1) / 4) ^ d * τ ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_left hτt hB0
        _ ≤ (2 * K₀ + (5 * (d + 1) / 4) ^ d) * τ ^ (-(d : ℝ) / 2) := by
            nlinarith [mul_nonneg hK₀ hτ0]
  · -- weak gradient
    intro a t ht x
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      obtain ⟨hN, hP, -⟩ := hAt a t ht.1 htc
      exact hasWeakGradient_localizedGreen hΛ G DyG hρ.ne' a t x (fun b x => hw b t ht.1 x)
        (fun _ hK => integrableOn_preLocalizedGreen_of_green (hE1 d Λ) hΛ G DxG DyG hG hmG hρ a
          ht.1 hK)
        (fun i _ hK => integrableOn_preLocalizedGreenGrad_of_green (hE1 d Λ) hΛ G DxG DyG hG hw
          hmG hmD hρ a ht.1 i hK)
        ⟨K₀ * t ^ (-(d : ℝ) / 2), fun y => hP x y⟩ hN
    · simp only [htc, ↓reduceIte]
      exact hasWeakGradient_bumpKernel r x
  · -- (9.10)
    intro t ht x
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := measurable_localizedGreen hΛ hmG hmD hρ hρr t x
      exact ⟨h1, h2, fun s _ => measurable_indicator_localizedGreen hΛ hmG hmD hρ hρr t x s⟩
    · simp only [htc, ↓reduceIte]
      have hsnd : Measurable[(localSigma (ball x r)).prod inferInstance]
          (fun p : CoefficientField d Λ × Vec d => p.2) :=
        @measurable_snd _ _ (localSigma (ball x r)) _
      exact ⟨(contDiff_bumpKernel r x (n := 0)).continuous.measurable.comp hsnd,
        (continuous_pi fun i => continuous_coordinateDerivative (contDiff_bumpKernel r x) i
          ).measurable.comp hsnd,
        fun s _ => ⟨measurable_indicator_ball_of_continuous _ x s (continuous_bumpKernel_prod r).1,
          measurable_indicator_ball_of_continuous _ x s (continuous_bumpKernel_prod r).2⟩⟩
  · -- (9.11)
    intro a t _ x y hy
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      exact localizedGreen_eq_zero hΛ G hρ a t fun h => hy (cube_subset_ball_l93 hr x h)
    · simp only [htc, ↓reduceIte]
      exact bumpKernel_eq_zero (by linarith) hy
  · -- (9.12)
    intro a t ht y
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      obtain ⟨hN, -⟩ := hAt a t ht.1 htc
      exact integral_localizedGreen hΛ G ρ a t y (ne_of_gt (by linarith [hN y]))
    · simp only [htc, ↓reduceIte]
      exact integral_bumpKernel (by linarith) y
  · -- (9.13)
    intro a t ht x y
    have hX0 : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg' _
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      obtain ⟨-, -, h13, -⟩ := hAt a t ht.1 htc
      exact (h13 x y).trans (gaussian_rescale_l93 hK hL hρL hKC hLKC
        (Real.rpow_nonneg ht.1.le _) hX0 ht.1)
    · simp only [htc, ↓reduceIte]
      have h := abs_sub_bumpKernel_le hr hc hC₀ (not_le.1 htc) ht.2
        (hE7 a (G a) (DxG a) (DyG a) (hG a) t ht.1 x y)
      exact h.trans (gaussian_factor_mono hCBC hM₀ hM₀C (Real.rpow_nonneg ht.1.le _)
        (add_nonneg (sq_nonneg r) hX0) ht.1)
  · -- (9.14)
    intro a t ht x y
    have hX0 : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg' _
    have hT'0 : 0 ≤ t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := Real.rpow_nonneg ht.1.le _
    by_cases htc : t ≤ c * r ^ 2
    · simp only [htc, ↓reduceIte]
      obtain ⟨-, -, -, h14⟩ := hAt a t ht.1 htc
      have hres := gaussian_rescale_l93 hK hL hρL hKC hLKC hT'0 hX0 ht.1
      refine normalizedLqNorm_two_le_of_lintegral_le
        (volume_ball_ne_zero' y (Real.sqrt_pos.2 ht.1)) (volume_ball_ne_top' y _)
        (by positivity) ?_
      refine (le_of_eq (lintegral_rpow_two_eq_l93 _ (fun y' =>
        DyG a t x y' - localizedGreenGrad hΛ G DyG ρ a t x y'))).trans ?_
      exact (h14 x y).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) hres 2)) _)
    · simp only [htc, ↓reduceIte]
      have h := hbump r t c Kₛ hr hc hKₛ (not_le.1 htc) ht.2 x y (DyG a t x)
        (hsl a (G a) (DxG a) (DyG a) (hG a) (hmD.comp (measurable_const.prodMk measurable_id))
          (hw a) t ht.1 x y)
      exact h.trans (ENNReal.ofReal_le_ofReal (gaussian_factor_mono hCGC hMₛ hMₛC hT'0
        (add_nonneg (sq_nonneg r) hX0) ht.1))

end QSH
