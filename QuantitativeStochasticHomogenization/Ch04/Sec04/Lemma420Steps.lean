import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllK
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff

/-!
# Lemma 4.20: the deterministic steps

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.20.

* the layer-cake formula (4.79) for the weight `Ψ_r` of (4.71)
  (`lintegral_expMask_mul_eq_layerCake`);
* the weak gradient on `ℝ^d` of an element of `A_k`, glued from its weak gradients on balls
  (`exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace`);
* the deterministic form of (4.73) (`lemma_4_20_of_doubling`): for `v` with a weak gradient `G`
  on `ℝ^d`, the Caccioppoli bound `∫_{B_R} |G|² ≤ K R^{-2} ∫_{B_{2R}} v²` and the doubling bound
  `∫_{B_S} v² ≤ D (S/R)^N ∫_{B_R} v²` for `r ≤ R ≤ S` (4.74), Steps 1 and 2 of the proof give
  `∫ Ψ_r v² ≤ C r^{-d} ∫_{B_{r/θ}} (Φ((σr)²) ∗ v)²` for `σ ≤ σ₀`, with `σ₀`, `C`, `θ` depending on
  `d`, `K`, `D` and `N` only.

Route deviation (erratum L420-4.82): in Step 2 the inner variable of (4.82) is split at
`|z| = r/(2θ)` (`lintegral_compl_ball_expMask_heatSmooth_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The layer-cake formula (4.79) -/

/-- `∫_c^∞ e^{-t/r} dt / r = e^{-c/r}`. -/
private theorem lintegral_Ioi_exp_neg_div {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (Real.exp (-t / r) / r) =
      ENNReal.ofReal (Real.exp (-c / r)) := by
  have ha : -1 / r < 0 := div_neg_of_neg_of_pos (by norm_num) hr
  have he : (fun t : ℝ => Real.exp (-t / r) / r) = fun t => Real.exp (-1 / r * t) / r := by
    funext t
    congr 2
    ring
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t / r) / r) (Ioi c) := by
    rw [he]
    exact (integrableOn_exp_mul_Ioi ha c).div_const r
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => by positivity), he, integral_div, integral_exp_mul_Ioi ha c]
  congr 1
  field_simp

/-- The weight (4.71) as a superposition of balls:
`Ψ_r(z) = ∫_0^∞ r^{-d} e^{-t/r} 1_{|z| < t} dt / r`. -/
private theorem ofReal_expMask_eq_lintegral {r : ℝ} (hr : 0 < r) (z : Vec d) :
    ENNReal.ofReal (expMask d r z) = ∫⁻ t in Ioi 0, (Ioi (euclideanNorm z)).indicator
      (fun t => ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r))) t := by
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (euclideanNorm_nonneg' z))]
  simp_rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]
  rw [lintegral_const_mul _ ((continuous_exp_neg_div r).measurable.ennreal_ofReal),
    lintegral_Ioi_exp_neg_div hr, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]
  rfl
where
  continuous_exp_neg_div (r : ℝ) : Continuous fun t : ℝ => Real.exp (-t / r) / r := by
    fun_prop

/-- **The layer-cake formula** (4.79): for `F ≥ 0`,
`∫ Ψ_r F = ∫_0^∞ r^{-d} e^{-t/r} (∫_{B_t} F) dt / r`. -/
theorem lintegral_expMask_mul_eq_layerCake {r : ℝ} (hr : 0 < r) {F : Vec d → ℝ≥0∞}
    (hF : AEMeasurable F volume) :
    ∫⁻ z, ENNReal.ofReal (expMask d r z) * F z =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)) *
        ∫⁻ z in ball 0 t, F z := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r))
    with hw
  have hwm : Measurable w := by
    rw [hw]
    exact (by fun_prop : Continuous fun t : ℝ =>
      r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)).measurable.ennreal_ofReal
  have hnorm : Measurable fun z : Vec d => euclideanNorm z :=
    continuous_euclideanNorm_weight.measurable
  have hS : MeasurableSet {p : Vec d × ℝ | euclideanNorm p.1 < p.2} :=
    measurableSet_lt (hnorm.comp measurable_fst) measurable_snd
  have hprod : AEMeasurable (Function.uncurry fun (z : Vec d) (t : ℝ) =>
      (Ioi (euclideanNorm z)).indicator w t * F z)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have e : (Function.uncurry fun (z : Vec d) (t : ℝ) =>
        (Ioi (euclideanNorm z)).indicator w t * F z) =
        fun p => {p : Vec d × ℝ | euclideanNorm p.1 < p.2}.indicator (fun p => w p.2) p *
          F p.1 := by
      funext p
      simp only [Function.uncurry, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [e]
    exact ((hwm.comp measurable_snd).indicator hS).aemeasurable.mul hF.comp_fst
  calc ∫⁻ z, ENNReal.ofReal (expMask d r z) * F z
      = ∫⁻ z, ∫⁻ t in Ioi 0, (Ioi (euclideanNorm z)).indicator w t * F z := by
        refine lintegral_congr fun z => ?_
        rw [ofReal_expMask_eq_lintegral hr z,
          lintegral_mul_const _ (hwm.indicator measurableSet_Ioi)]
    _ = ∫⁻ t in Ioi 0, ∫⁻ z, (Ioi (euclideanNorm z)).indicator w t * F z :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ t in Ioi 0, w t * ∫⁻ z in ball 0 t, F z := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator (measurableSet_ball' 0 t), ← lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        by_cases h : euclideanNorm z < t
        · rw [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (mem_ball_zero_iff'.mpr h)]
        · rw [indicator_of_notMem (fun h' => h (mem_Ioi.mp h')),
            indicator_of_notMem (fun h' => h (mem_ball_zero_iff'.mp h')), zero_mul, mul_zero]

/-! ## The weak gradient of an element of `A_k` on `ℝ^d` -/

/-- An element of `A_k` has a weak gradient on `ℝ^d`: the weak gradients on the balls `B_{n+1}`
agree almost everywhere on their common domains, and are glued along the shells
`n ≤ |x| < n + 1`. -/
theorem exists_hasWeakGradient_univ_of_mem_solutionGrowthSpace {Λ : ℝ}
    {a : CoefficientField d Λ} {k : ℕ} {v : Vec d → ℝ} (hv : v ∈ solutionGrowthSpace a k) :
    ∃ G : Vec d → Vec d, HasWeakGradient Set.univ v G := by
  have hex : ∀ n : ℕ, ∃ g : Vec d → Vec d,
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 ((n : ℝ) + 1)))) ∧
      HasWeakGradient (ball 0 ((n : ℝ) + 1)) v g := fun n => by
    obtain ⟨-, g, hg, hw, -⟩ := hv.1 ((n : ℝ) + 1) (by positivity)
    exact ⟨g, hg, hw⟩
  choose g hgL hgw using hex
  set G : Vec d → Vec d := fun x => g ⌊euclideanNorm x⌋₊ x with hG
  -- `G = g m` almost everywhere on `B_{m+1}`
  have hGm : ∀ m : ℕ, G =ᵐ[volume.restrict (ball 0 ((m : ℝ) + 1))] g m := by
    intro m
    have hnm : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (Vec d)), n ≤ m →
        x ∈ ball (0 : Vec d) ((n : ℝ) + 1) → g n x = g m x := by
      intro n
      by_cases h : n ≤ m
      · have hsub : ball (0 : Vec d) ((n : ℝ) + 1) ⊆ ball 0 ((m : ℝ) + 1) :=
          ball_zero_subset_ball_zero (by exact_mod_cast Nat.add_le_add_right h 1)
        have hae := hasWeakGradient_ae_eq_of_isOpen (isOpen_ball 0 _) (hgw n)
          (hasWeakGradient_mono hsub (hgw m))
        filter_upwards [(ae_restrict_iff' (measurableSet_ball' 0 _)).mp hae] with x hx _ hxn
        exact hx hxn
      · exact Eventually.of_forall fun x h' => absurd h' h
    rw [← ae_all_iff] at hnm
    refine (ae_restrict_iff' (measurableSet_ball' 0 _)).mpr ?_
    filter_upwards [hnm] with x hx hxm
    have hxm' : euclideanNorm x < (m : ℝ) + 1 := mem_ball_zero_iff'.mp hxm
    have h0 := euclideanNorm_nonneg' x
    refine hx _ ?_ (mem_ball_zero_iff'.mpr (Nat.lt_floor_add_one _))
    have := Nat.floor_le h0
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (this.trans_lt hxm'))
  -- local integrability on `ℝ^d` from integrability on the balls `B_{m+1}`
  have hloc : ∀ f : Vec d → ℝ, (∀ m : ℕ, IntegrableOn f (ball 0 ((m : ℝ) + 1))) →
      LocallyIntegrableOn f Set.univ volume := by
    intro f hf
    rw [locallyIntegrableOn_univ]
    intro x
    refine ⟨ball 0 ((⌊euclideanNorm x⌋₊ : ℝ) + 1),
      (isOpen_ball 0 _).mem_nhds (mem_ball_zero_iff'.mpr (Nat.lt_floor_add_one _)), hf _⟩
  have hvi : ∀ m : ℕ, IntegrableOn v (ball 0 ((m : ℝ) + 1)) := fun m => by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ((m : ℝ) + 1))) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 _)
    exact ((hv.1 _ (by positivity)).1).integrable one_le_two
  have hGi : ∀ i, ∀ m : ℕ, IntegrableOn (fun x => G x i) (ball 0 ((m : ℝ) + 1)) := by
    intro i m
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ((m : ℝ) + 1))) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 _)
    refine ((hgL m i).integrable one_le_two).congr ?_
    filter_upwards [hGm m] with x hx
    rw [hx]
  refine ⟨G, fun i => ⟨hloc v hvi, hloc _ (hGi i), fun φ hφ => ?_⟩⟩
  obtain ⟨R, -, hR⟩ := exists_ball_of_isCompact hφ.2.1.isCompact
  set m := ⌈R⌉₊
  have hRm : ball (0 : Vec d) R ⊆ ball 0 ((m : ℝ) + 1) :=
    ball_zero_subset_ball_zero ((Nat.le_ceil R).trans (by linarith))
  have hsupp : tsupport φ ⊆ ball 0 ((m : ℝ) + 1) := hR.trans hRm
  have hball := (hgw m i).2.2 φ ⟨hφ.1, hφ.2.1, hsupp⟩
  have h1 : ∫ x in ball 0 ((m : ℝ) + 1), v x * coordinateDerivative i φ x =
      ∫ x in Set.univ, v x * coordinateDerivative i φ x := by
    rw [Measure.restrict_univ]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hxs : x ∉ tsupport φ := fun h' => hx (hsupp h')
    have hfd : fderiv ℝ φ x = 0 := by
      by_contra hne
      exact hxs (support_fderiv_subset ℝ hne)
    simp [coordinateDerivative, hfd]
  have h2 : ∫ x in ball 0 ((m : ℝ) + 1), g m x i * φ x =
      ∫ x in Set.univ, G x i * φ x := by
    rw [Measure.restrict_univ]
    have e : ∫ x in ball 0 ((m : ℝ) + 1), g m x i * φ x =
        ∫ x in ball 0 ((m : ℝ) + 1), G x i * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hGm m] with x hx
      rw [hx]
    rw [e]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hxs : x ∉ tsupport φ := fun h' => hx (hsupp h')
    simp [image_eq_zero_of_notMem_tsupport hxs]
  rw [← h1, ← h2]
  exact hball

/-! ## Elementary bounds -/

/-- `e^{-t/r} (1 + t/r)^N / r ≤ 2^{N+1} N! e^{1/2} e^{-t/(2r)} / (2r)`, from
`x^N ≤ N! e^x` at `x = (1 + t/r)/2`. -/
private theorem exp_div_mul_pow_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (N : ℕ) :
    Real.exp (-t / r) / r * (1 + t / r) ^ N ≤
      2 ^ (N + 1) * (N.factorial : ℝ) * Real.exp (1 / 2) *
        (Real.exp (-t / (2 * r)) / (2 * r)) := by
  have hx : 0 ≤ (1 + t / r) / 2 := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf] at h
  have e1 : (1 + t / r) ^ N = 2 ^ N * ((1 + t / r) / 2) ^ N := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity)]
  have e2 : Real.exp (-t / r) * Real.exp ((1 + t / r) / 2) =
      Real.exp (1 / 2) * Real.exp (-t / (2 * r)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hE : 0 ≤ Real.exp (-t / r) / r * 2 ^ N := by positivity
  calc Real.exp (-t / r) / r * (1 + t / r) ^ N
      = Real.exp (-t / r) / r * 2 ^ N * ((1 + t / r) / 2) ^ N := by rw [e1]; ring
    _ ≤ Real.exp (-t / r) / r * 2 ^ N * (Real.exp ((1 + t / r) / 2) * N.factorial) := by gcongr
    _ = 2 ^ N * N.factorial / r * (Real.exp (-t / r) * Real.exp ((1 + t / r) / 2)) := by ring
    _ = _ := by
      rw [e2]
      field_simp
      ring

/-- `∫_a^∞ r^{-d} e^{-t/r} D (1 + t/r)^N dt / r ≤ r^{-d} D Q e^{-a/(2r)}`, with
`Q = 2^{N+1} N! e^{1/2}`. -/
private theorem lintegral_Ioi_weight_mul_growth_le {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a)
    {D : ℝ} (hD : 0 ≤ D) (N : ℕ) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)) *
        ENNReal.ofReal (D * (1 + t / r) ^ N) ≤
      ENNReal.ofReal (r ^ (-(d : ℝ)) * D * (2 ^ (N + 1) * (N.factorial : ℝ) * Real.exp (1 / 2)) *
        Real.exp (-a / (2 * r))) := by
  set Q : ℝ := 2 ^ (N + 1) * (N.factorial : ℝ) * Real.exp (1 / 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hr2 : 0 < 2 * r := by positivity
  calc _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal (r ^ (-(d : ℝ)) * D * Q) *
          ENNReal.ofReal (Real.exp (-t / (2 * r)) / (2 * r)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := exp_div_mul_pow_le hr (ha.trans (le_of_lt ht)) N
        have hc : 0 ≤ r ^ (-(d : ℝ)) * D := by positivity
        calc r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r) * (D * (1 + t / r) ^ N)
            = r ^ (-(d : ℝ)) * D * (Real.exp (-t / r) / r * (1 + t / r) ^ N) := by ring
          _ ≤ r ^ (-(d : ℝ)) * D * (Q * (Real.exp (-t / (2 * r)) / (2 * r))) := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop : Continuous fun t : ℝ =>
          Real.exp (-t / (2 * r)) / (2 * r)).measurable.ennreal_ofReal,
          lintegral_Ioi_exp_neg_div hr2 a, ← ENNReal.ofReal_mul (by positivity)]

/-- From `M ≤ A + (3/4) M` and `M < ∞` to `M ≤ 4 A`. -/
private theorem le_four_mul_of_le_add {M A : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : M ≤ A + ENNReal.ofReal (3 / 4) * M) : M ≤ 4 * A := by
  by_cases hA : A = ⊤
  · simp [hA]
  have hB : ENNReal.ofReal (3 / 4) * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) h
  rw [ENNReal.toReal_add hA hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h'
  calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
    _ ≤ ENNReal.ofReal (4 * A.toReal) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 4 * A := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hA, ENNReal.ofReal_ofNat]

/-! ## Weighted integrals from ball integrals -/

/-- The layer-cake formula (4.79) for `∫ Ψ_r g`, `g ≥ 0`. -/
private theorem lintegral_expMask_mul_eq_layerCake' {r : ℝ} (hr : 0 < r) {g : Vec d → ℝ}
    (hg : AEMeasurable g volume) :
    ∫⁻ z, ENNReal.ofReal (expMask d r z * g z) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)) *
        ∫⁻ z in ball 0 t, ENNReal.ofReal (g z) := by
  rw [← lintegral_expMask_mul_eq_layerCake hr hg.ennreal_ofReal]
  exact lintegral_congr fun z => ENNReal.ofReal_mul (expMask_pos hr z).le

/-- `∫_0^∞ r^{-d} e^{-t/r} dt / r = r^{-d}`. -/
private theorem lintegral_Ioi_zero_weight {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)) =
      ENNReal.ofReal (r ^ (-(d : ℝ))) := by
  simp_rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]
  rw [lintegral_const_mul _ (by fun_prop : Continuous fun t : ℝ =>
    Real.exp (-t / r) / r).measurable.ennreal_ofReal, lintegral_Ioi_exp_neg_div hr 0]
  simp

/-- `∫_{B_r} v² ≤ e r^d ∫ Ψ_r v²`: `Ψ_r ≥ e^{-1} r^{-d}` on `B_r`. -/
private theorem ballMass_le_expMask {r : ℝ} (hr : 0 < r) (v : Vec d → ℝ) :
    ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) *
        ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) := by
  calc ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2)
      ≤ ∫⁻ y in ball 0 r, ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (expMask d r y * v y ^ 2) := by
        refine setLIntegral_mono' (measurableSet_ball' 0 r) fun y hy => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy' : euclideanNorm y < r := mem_ball_zero_iff'.mp hy
        have h1 : 1 ≤ Real.exp 1 * r ^ (d : ℝ) * expMask d r y := by
          unfold expMask
          rw [show Real.exp 1 * r ^ (d : ℝ) * (r ^ (-(d : ℝ)) * Real.exp (-euclideanNorm y / r)) =
              Real.exp (1 + -euclideanNorm y / r) * (r ^ (d : ℝ) * r ^ (-(d : ℝ))) by
                rw [Real.exp_add]; ring,
            ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
          refine Real.one_le_exp ?_
          rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hr]
          exact hy'.le
        calc v y ^ 2 = 1 * v y ^ 2 := (one_mul _).symm
          _ ≤ Real.exp 1 * r ^ (d : ℝ) * expMask d r y * v y ^ 2 := by gcongr
          _ = _ := by ring
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (expMask d r y * v y ^ 2) := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Polynomial growth from the doubling bound (4.74): `∫_{B_t} v² ≤ D (1 + t/r)^N ∫_{B_r} v²` for
every `t ≥ 0`. -/
private theorem ballMass_le_growth {r D : ℝ} (hr : 0 < r) (hD : 1 ≤ D) {N : ℕ}
    {v : Vec d → ℝ}
    (hdbl : ∀ R S : ℝ, r ≤ R → R ≤ S → ∫⁻ y in ball 0 S, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (D * (S / R) ^ N) * ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y in ball 0 t, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (D * (1 + t / r) ^ N) * ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) := by
  have htr0 : 0 ≤ t / r := div_nonneg ht hr.le
  have h1 : (1 : ℝ) ≤ D * (1 + t / r) ^ N :=
    one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by linarith))
  rcases le_total t r with htr | hrt
  · calc _ ≤ ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) :=
          lintegral_mono_set (ball_zero_subset_ball_zero htr)
      _ ≤ _ := le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr h1)
  · refine (hdbl r t le_rfl hrt).trans ?_
    gcongr
    linarith

/-- **The tail (4.83)**: `∫_{ℝ^d \ B_ρ} Ψ_r v² ≤ r^{-d} D Q e^{-ρ/(2r)} ∫_{B_r} v²`, by the
layer-cake formula and the polynomial growth. -/
private theorem lintegral_compl_ball_expMask_le {r D : ℝ} (hr : 0 < r) (hD : 1 ≤ D) {N : ℕ}
    {v : Vec d → ℝ} (hv : AEStronglyMeasurable v volume)
    (hdbl : ∀ R S : ℝ, r ≤ R → R ≤ S → ∫⁻ y in ball 0 S, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (D * (S / R) ^ N) * ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ y in (ball 0 ρ)ᶜ, ENNReal.ofReal (expMask d r y * v y ^ 2) ≤
      ENNReal.ofReal (r ^ (-(d : ℝ)) * D * (2 ^ (N + 1) * (N.factorial : ℝ) * Real.exp (1 / 2)) *
        Real.exp (-ρ / (2 * r))) * ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) := by
  set I := ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) with hI
  set F : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (v y ^ 2) with hFdef
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r))
    with hw
  have hF : AEMeasurable ((ball (0 : Vec d) ρ)ᶜ.indicator F) volume :=
    ((hv.aemeasurable.pow_const 2).ennreal_ofReal).indicator (measurableSet_ball' 0 ρ).compl
  have hgm : Measurable fun t : ℝ => w t * ENNReal.ofReal (D * (1 + t / r) ^ N) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)).measurable.ennreal_ofReal).mul
      ((by fun_prop : Continuous fun t : ℝ => D * (1 + t / r) ^ N).measurable.ennreal_ofReal)
  calc ∫⁻ y in (ball 0 ρ)ᶜ, ENNReal.ofReal (expMask d r y * v y ^ 2)
      = ∫⁻ y, ENNReal.ofReal (expMask d r y) * (ball (0 : Vec d) ρ)ᶜ.indicator F y := by
        rw [← lintegral_indicator (measurableSet_ball' 0 ρ).compl]
        refine lintegral_congr fun y => ?_
        by_cases h : y ∈ (ball (0 : Vec d) ρ)ᶜ
        · rw [indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_mul (expMask_pos hr y).le]
        · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    _ = ∫⁻ t in Ioi 0, w t * ∫⁻ y in ball 0 t, (ball (0 : Vec d) ρ)ᶜ.indicator F y :=
        lintegral_expMask_mul_eq_layerCake hr hF
    _ ≤ ∫⁻ t in Ioi 0, (Ioi ρ).indicator
          (fun t => w t * ENNReal.ofReal (D * (1 + t / r) ^ N) * I) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        by_cases htρ : t ∈ Ioi ρ
        · rw [indicator_of_mem htρ, mul_assoc]
          gcongr
          calc ∫⁻ y in ball 0 t, (ball (0 : Vec d) ρ)ᶜ.indicator F y
              ≤ ∫⁻ y in ball 0 t, F y := lintegral_mono fun y => indicator_le_self _ _ y
            _ ≤ _ := ballMass_le_growth hr hD hdbl (le_of_lt ht)
        · rw [indicator_of_notMem htρ]
          have htρ' : t ≤ ρ := not_lt.mp fun h => htρ h
          have h0 : ∀ y,
              (ball (0 : Vec d) t).indicator ((ball (0 : Vec d) ρ)ᶜ.indicator F) y = 0 := by
            intro y
            by_cases hy : y ∈ ball (0 : Vec d) t
            · rw [indicator_of_mem hy, indicator_of_notMem
                (not_not.mpr (ball_zero_subset_ball_zero htρ' hy))]
            · rw [indicator_of_notMem hy]
          rw [← lintegral_indicator (measurableSet_ball' 0 t), lintegral_congr h0, lintegral_zero,
            mul_zero]
    _ = ∫⁻ t in Ioi ρ, w t * ENNReal.ofReal (D * (1 + t / r) ^ N) * I := by
        rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi hρ)]
    _ = (∫⁻ t in Ioi ρ, w t * ENNReal.ofReal (D * (1 + t / r) ^ N)) * I :=
        lintegral_mul_const _ hgm
    _ ≤ _ := by
        gcongr
        exact lintegral_Ioi_weight_mul_growth_le hr hρ (by linarith) N

/-- `∫ Ψ_r v² ≤ r^{-d} D Q ∫_{B_r} v²`. -/
private theorem lintegral_expMask_le_ballMass {r D : ℝ} (hr : 0 < r) (hD : 1 ≤ D) {N : ℕ}
    {v : Vec d → ℝ} (hv : AEStronglyMeasurable v volume)
    (hdbl : ∀ R S : ℝ, r ≤ R → R ≤ S → ∫⁻ y in ball 0 S, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (D * (S / R) ^ N) * ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2)) :
    ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) ≤
      ENNReal.ofReal (r ^ (-(d : ℝ)) * D * (2 ^ (N + 1) * (N.factorial : ℝ) * Real.exp (1 / 2))) *
        ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) := by
  have h := lintegral_compl_ball_expMask_le hr hD hv hdbl (le_refl (0 : ℝ))
  have hb0 : ball (0 : Vec d) 0 = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    exact fun h' => absurd (mem_ball_zero_iff'.mp h') (not_lt.mpr (euclideanNorm_nonneg' y))
  rw [hb0, compl_empty, Measure.restrict_univ] at h
  simpa using h

/-- **Step 1, Caccioppoli and the layer-cake formula**:
`r² ∫ Ψ_r |∇v|² ≤ (1 + e) K D 2^N ∫ Ψ_r v²`. The book's bound
`∫_{B_R} |∇v|² ≤ C r^{-2} ∫_{B_R} v²` is for `R ≥ r`; in the layer-cake integral the balls with
`t < r` are bounded by `B_r` (the term `I r`, at most `e r^d ∫ Ψ_r v²`). -/
private theorem lintegral_expMask_mul_euclideanSq_le {r K D : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hD : 1 ≤ D) {N : ℕ} {v : Vec d → ℝ} {G : Vec d → Vec d} (hv : AEStronglyMeasurable v volume)
    (hG : HasWeakGradient Set.univ v G)
    (hcacc : ∀ R : ℝ, 0 < R → ∫⁻ y in ball 0 R, ENNReal.ofReal (euclideanSq (G y)) ≤
      ENNReal.ofReal (K / R ^ 2) * ∫⁻ y in ball 0 (2 * R), ENNReal.ofReal (v y ^ 2))
    (hdbl : ∀ R S : ℝ, r ≤ R → R ≤ S → ∫⁻ y in ball 0 S, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (D * (S / R) ^ N) * ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2)) :
    ∫⁻ y, ENNReal.ofReal (expMask d r y * euclideanSq (G y)) ≤
      ENNReal.ofReal ((1 + Real.exp 1) * K * D * 2 ^ N / r ^ 2) *
        ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) := by
  have hD0 : 0 ≤ D := by linarith
  set I : ℝ → ℝ≥0∞ := fun t => ∫⁻ y in ball 0 t, ENNReal.ofReal (v y ^ 2) with hI
  set M := ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) with hM
  set c : ℝ := K * D * 2 ^ N / r ^ 2 with hc
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r))
    with hw
  have hwm : Measurable w := (by fun_prop : Continuous fun t : ℝ =>
    r ^ (-(d : ℝ)) * (Real.exp (-t / r) / r)).measurable.ennreal_ofReal
  have hGj : ∀ j, AEStronglyMeasurable (fun y => G y j) volume := fun j =>
    (locallyIntegrableOn_univ.mp (hG j).2.1).aestronglyMeasurable
  have hsq : AEMeasurable (fun y => euclideanSq (G y)) volume := by
    simp only [euclideanSq, dot]
    exact Finset.aemeasurable_fun_sum _ fun j _ => (hGj j).aemeasurable.mul (hGj j).aemeasurable
  have hJ : ∀ t : ℝ, 0 < t → ∫⁻ y in ball 0 t, ENNReal.ofReal (euclideanSq (G y)) ≤
      ENNReal.ofReal c * (I t + I r) := by
    intro t ht
    set m := max t r with hmdef
    have hm : 0 < m := lt_of_lt_of_le ht (le_max_left _ _)
    have hrm : r ≤ m := le_max_right _ _
    calc ∫⁻ y in ball 0 t, ENNReal.ofReal (euclideanSq (G y))
        ≤ ∫⁻ y in ball 0 m, ENNReal.ofReal (euclideanSq (G y)) :=
          lintegral_mono_set (ball_zero_subset_ball_zero (le_max_left _ _))
      _ ≤ ENNReal.ofReal (K / m ^ 2) * I (2 * m) := hcacc m hm
      _ ≤ ENNReal.ofReal (K / m ^ 2) * (ENNReal.ofReal (D * 2 ^ N) * I m) := by
          gcongr
          have h := hdbl m (2 * m) hrm (by linarith)
          rwa [show 2 * m / m = 2 by field_simp] at h
      _ = ENNReal.ofReal (K / m ^ 2 * (D * 2 ^ N)) * I m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal c * (I t + I r) := by
          gcongr ?_ * ?_
          · refine ENNReal.ofReal_le_ofReal ?_
            calc K / m ^ 2 * (D * 2 ^ N) = K * D * 2 ^ N / m ^ 2 := by ring
              _ ≤ K * D * 2 ^ N / r ^ 2 := by gcongr
          · rw [hmdef]
            rcases max_choice t r with h | h
            · rw [h]; exact le_self_add
            · rw [h]; exact le_add_self
  have hw0 := lintegral_Ioi_zero_weight (d := d) hr
  have hIr := ballMass_le_expMask hr v
  calc ∫⁻ y, ENNReal.ofReal (expMask d r y * euclideanSq (G y))
      = ∫⁻ t in Ioi 0, w t * ∫⁻ y in ball 0 t, ENNReal.ofReal (euclideanSq (G y)) :=
        lintegral_expMask_mul_eq_layerCake' hr hsq
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal c * (w t * I t + w t * I r) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        calc w t * ∫⁻ y in ball 0 t, ENNReal.ofReal (euclideanSq (G y))
            ≤ w t * (ENNReal.ofReal c * (I t + I r)) := by gcongr; exact hJ t ht
          _ = _ := by ring
    _ = ENNReal.ofReal c * ((∫⁻ t in Ioi 0, w t * I t) + (∫⁻ t in Ioi 0, w t) * I r) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (hwm.mul_const _).aemeasurable, lintegral_mul_const _ hwm]
    _ = ENNReal.ofReal c * (M + ENNReal.ofReal (r ^ (-(d : ℝ))) * I r) := by
        rw [hw0, hM, lintegral_expMask_mul_eq_layerCake' hr (hv.aemeasurable.pow_const 2)]
    _ ≤ ENNReal.ofReal c * (M + ENNReal.ofReal (Real.exp 1) * M) := by
        refine mul_le_mul_right (add_le_add le_rfl ?_) _
        calc ENNReal.ofReal (r ^ (-(d : ℝ))) * I r
            ≤ ENNReal.ofReal (r ^ (-(d : ℝ))) *
                (ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) * M) := by gcongr
          _ = ENNReal.ofReal (r ^ (-(d : ℝ)) * (Real.exp 1 * r ^ (d : ℝ))) * M := by
              rw [ENNReal.ofReal_mul (p := r ^ (-(d : ℝ))) (by positivity), mul_assoc]
          _ = ENNReal.ofReal (Real.exp 1) * M := by
              congr 2
              rw [mul_left_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
    _ = _ := by
        rw [show (1 + Real.exp 1) * K * D * 2 ^ N / r ^ 2 = c * (1 + Real.exp 1) by
            rw [hc]; ring, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
        ring

/-- **Step 1, (4.78)**: with `w(t) = Φ(t) ∗ v` and `0 < T ≤ r²`,
`∫_0^T ∫ Ψ_r |∇w(t)|² dt ≤ T 2^{d/2} e² ∫ Ψ_r |∇v|²`, from `∇w(t) = Φ(t) ∗ ∇v` and Jensen's
inequality in `L²(Ψ_r)`. -/
private theorem lintegral_heat_gradient_le {r T : ℝ} (hr : 0 < r) (hT : 0 < T) (hTr : T ≤ r ^ 2)
    {v : Vec d → ℝ} {G : Vec d → Vec d} (hG : HasWeakGradient Set.univ v G)
    (hvfin : ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤)
    (hGfin : ∫⁻ y, ENNReal.ofReal (expMask d r y * euclideanSq (G y)) < ⊤) :
    ∫⁻ t in Ioc 0 T, ∫⁻ y, ENNReal.ofReal
        (expMask d r y * ∑ j, coordinateDerivative j (heatSmooth t v) y ^ 2) ≤
      ENNReal.ofReal (T * (2 ^ ((d : ℝ) / 2) * Real.exp 2)) *
        ∫⁻ y, ENNReal.ofReal (expMask d r y * euclideanSq (G y)) := by
  set CJ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hCJ
  set A := ∫⁻ y, ENNReal.ofReal (expMask d r y * euclideanSq (G y)) with hA
  have hGj : ∀ j, AEStronglyMeasurable (fun y => G y j) volume := fun j =>
    (locallyIntegrableOn_univ.mp (hG j).2.1).aestronglyMeasurable
  have hsq : ∀ y, euclideanSq (G y) = ∑ j, G y j ^ 2 := fun y => by
    simp only [euclideanSq, dot, sq]
  have hGjfin : ∀ j, ∫⁻ y, ENNReal.ofReal (expMask d r y * G y j ^ 2) < ⊤ := fun j =>
    lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by
        rw [hsq]
        exact Finset.single_le_sum (f := fun i => G y i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)) (expMask_pos hr y).le)) hGfin
  have hmeas : ∀ (t : ℝ) (j : Fin d), 0 < t → AEMeasurable (fun y => ENNReal.ofReal
      (expMask d r y * heatSmooth t (fun x => G x j) y ^ 2)) volume := fun t j ht =>
    (((continuous_expMask r).mul ((differentiable_heatSmooth ht hr (hGj j)
      (hGjfin j)).continuous.pow 2)).measurable.ennreal_ofReal).aemeasurable
  have hmeas' : ∀ j : Fin d, AEMeasurable (fun y => ENNReal.ofReal
      (expMask d r y * G y j ^ 2)) volume := fun j =>
    ((continuous_expMask r).aemeasurable.mul ((hGj j).aemeasurable.pow_const 2)).ennreal_ofReal
  have hinner : ∀ t ∈ Ioc (0 : ℝ) T, ∫⁻ y, ENNReal.ofReal
      (expMask d r y * ∑ j, coordinateDerivative j (heatSmooth t v) y ^ 2) ≤
        ENNReal.ofReal CJ * A := by
    intro t ht
    have hder : ∀ j y, coordinateDerivative j (heatSmooth t v) y =
        heatSmooth t (fun x => G x j) y := fun j y =>
      coordinateDerivative_heatSmooth_eq_heatSmooth ht.1 hr (hG j) hvfin
        (integrable_euclideanHeatKernel_sub_mul_abs_of_expMask (by linarith [ht.1]) hr (hGj j)
          (hGjfin j)) y
    have htr : t ≤ r ^ 2 := ht.2.trans hTr
    calc _ = ∫⁻ y, ∑ j, ENNReal.ofReal
          (expMask d r y * heatSmooth t (fun x => G x j) y ^ 2) := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
            mul_nonneg (expMask_pos hr y).le (sq_nonneg _)), ← Finset.mul_sum]
          simp only [hder]
      _ = ∑ j, ∫⁻ y, ENNReal.ofReal (expMask d r y * heatSmooth t (fun x => G x j) y ^ 2) :=
          lintegral_finsetSum' _ fun j _ => hmeas t j ht.1
      _ ≤ ∑ j, ENNReal.ofReal CJ * ∫⁻ y, ENNReal.ofReal (expMask d r y * G y j ^ 2) :=
          Finset.sum_le_sum fun j _ =>
            lintegral_expMask_mul_heatSmooth_sq_le ht.1 hr htr (hGj j) (hGjfin j)
      _ = ENNReal.ofReal CJ * A := by
          rw [← Finset.mul_sum, ← lintegral_finsetSum' _ fun j _ => hmeas' j]
          congr 1
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
            mul_nonneg (expMask_pos hr y).le (sq_nonneg _)), ← Finset.mul_sum, hsq]
  calc _ ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal CJ * A := setLIntegral_mono' measurableSet_Ioc hinner
    _ = ENNReal.ofReal CJ * A * ENNReal.ofReal T := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ = _ := by
        rw [ENNReal.ofReal_mul hT.le]
        ring

/-- `(1 + 1/(2θ))^N e^{-1/(32θ²)} ≤ (N+1)! 32^{N+1} θ` for `θ ∈ (0, 1/2]`. -/
private theorem pow_mul_exp_neg_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) (N : ℕ) :
    (1 + 1 / (2 * θ)) ^ N * Real.exp (-(1 / (32 * θ ^ 2))) ≤
      ((N + 1).factorial : ℝ) * 32 ^ (N + 1) * θ := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / θ := ⟨_, rfl⟩
  have hw2 : 2 ≤ w := by rw [hw, le_div_iff₀ hθ0]; linarith
  have hθw : θ * w = 1 := by rw [hw, mul_one_div_cancel hθ0.ne']
  have hx : 1 / (32 * θ ^ 2) = w ^ 2 / 32 := by rw [hw]; ring
  have h2θ : 1 / (2 * θ) = w / 2 := by rw [hw]; ring
  have hF : 0 < ((N + 1).factorial : ℝ) := by positivity
  have hE := Real.pow_div_factorial_le_exp (w ^ 2 / 32) (by positivity) (N + 1)
  rw [div_le_iff₀ hF, div_pow, div_le_iff₀ (by positivity), ← pow_mul] at hE
  have h1 : (1 + 1 / (2 * θ)) ^ N ≤ w ^ N := by
    rw [h2θ]
    exact pow_le_pow_left₀ (by positivity) (by linarith) N
  have h2 : w ^ (N + 1) ≤ w ^ (2 * (N + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : w ^ N = θ * w ^ (N + 1) := by
    rw [pow_succ, ← mul_assoc, mul_comm θ, mul_assoc, hθw, mul_one]
  rw [hx, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  calc (1 + 1 / (2 * θ)) ^ N ≤ w ^ N := h1
    _ = θ * w ^ (N + 1) := h3
    _ ≤ θ * (Real.exp (w ^ 2 / 32) * ((N + 1).factorial : ℝ) * 32 ^ (N + 1)) := by
        gcongr
        exact h2.trans hE
    _ = _ := by ring

/-- ROUTE DEVIATION (erratum L420-4.82): AKM Section 4.4, proof of Lemma 4.20, (4.82) (AKM.txt
lines 9997-10012) bounds `∫_{ℝ^d \ B_{r/θ}} Ψ_r (Φ_{σr} ∗ v)²` by `C ∫_{ℝ^d \ B_{r/θ}} Ψ_r v²`,
with the inner variable `z` restricted to `ℝ^d \ B_{r/θ}`. After the triangle and Hölder
inequalities `z` ranges over all of `ℝ^d` (the heat average at `|y| ≥ r/θ` sees `v` on `B_{r/θ}`;
`v = 1_{B_{r/(2θ)}}` makes the printed right side `0` and the left side positive). Replacement:
split `z` at `|z| = r/(2θ)`. For `|z| ≥ r/(2θ)` the printed bound `Ψ_r(y) ≤ Ψ_r(z) e^{|y-z|/r}`
gives `C ∫_{ℝ^d \ B_{r/(2θ)}} Ψ_r v²`, which (4.83) bounds at `r/(2θ)`. For `|z| < r/(2θ)` the
distance `|y - z| ≥ r/(2θ)` and the Gaussian tail of the heat kernel (Chebyshev's bound from the
moment `∫ Φ(T) e^{|x|/a} ≤ 2^{d/2} e^{2T/a²}` at `a = 8T/ρ`) give
`2^{d/2} e^{-ρ²/(32T)} r^{-d} ∫_{B_{ρ/2}} v²`, which (4.74) and (4.79) bound by a multiple of
`∫ Ψ_r v²`. The subscripts `y,cr` (4.82) and `y,δr` (after (4.83)) are read as `y,σr`.

**Step 2, (4.82)**: for `0 < T ≤ r²` and `ρ > 0`, with `C₂ = 2^{d/2} e⁸`,
`∫_{ℝ^d \ B_ρ} Ψ_r (Φ(T) ∗ v)² ≤ C₂ ∫_{ℝ^d \ B_{ρ/2}} Ψ_r v² + 2^{d/2} e^{-ρ²/(32T)} r^{-d}
∫_{B_{ρ/2}} v²`. -/
private theorem lintegral_compl_ball_expMask_heatSmooth_le {r T ρ : ℝ} (hr : 0 < r)
    (hT : 0 < T) (hTr : T ≤ r ^ 2) (hρ : 0 < ρ) {v : Vec d → ℝ}
    (hv : AEStronglyMeasurable v volume)
    (hvfin : ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤) :
    ∫⁻ y in (ball 0 ρ)ᶜ, ENNReal.ofReal (expMask d r y * heatSmooth T v y ^ 2) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 8) *
          (∫⁻ z in (ball 0 (ρ / 2))ᶜ, ENNReal.ofReal (expMask d r z * v z ^ 2)) +
        ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (-(ρ ^ 2 / (32 * T))) * r ^ (-(d : ℝ))) *
          ∫⁻ z in ball 0 (ρ / 2), ENNReal.ofReal (v z ^ 2) := by
  set C₂ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 8 with hC₂
  set a : ℝ := 8 * T / ρ with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  set C₃ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp (2 * T / a ^ 2) with hC₃
  set c' : ℝ := r ^ (-(d : ℝ)) * Real.exp (-(ρ ^ 2 / (16 * T))) with hc'
  have hc'0 : 0 ≤ c' := by rw [hc']; positivity
  set f : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (expMask d r z * v z ^ 2) with hf
  set g : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (c' * v z ^ 2) with hg
  set H : Vec d → Vec d → ℝ≥0∞ := fun y z =>
    ENNReal.ofReal (expMask d r y * (euclideanHeatKernel T (y - z) * v z ^ 2)) with hH
  set k : Vec d → ℝ := fun x => euclideanHeatKernel T x * Real.exp (euclideanNorm x / (r / 2))
    with hk
  set k' : Vec d → ℝ := fun x => euclideanHeatKernel T x * Real.exp (euclideanNorm x / a)
    with hk'
  have hr2 : 0 < r / 2 := by positivity
  -- the exponential moments of the heat kernel
  have hmom : ∀ z : Vec d, ∫⁻ y, ENNReal.ofReal (k (y - z)) ≤ ENNReal.ofReal C₂ := by
    intro z
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (k x)) z,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel_mul_exp hT hr2)
        (Eventually.of_forall fun x => euclideanHeatKernel_mul_exp_nonneg hT _ x)]
    refine ENNReal.ofReal_le_ofReal ((integral_euclideanHeatKernel_mul_exp_le hT hr2).trans ?_)
    rw [hC₂]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmom' : ∀ z : Vec d, ∫⁻ y, ENNReal.ofReal (k' (y - z)) ≤ ENNReal.ofReal C₃ := by
    intro z
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (k' x)) z,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel_mul_exp hT ha0)
        (Eventually.of_forall fun x => euclideanHeatKernel_mul_exp_nonneg hT _ x)]
    exact ENNReal.ofReal_le_ofReal (integral_euclideanHeatKernel_mul_exp_le hT ha0)
  -- the pointwise kernel bound, split at `|z| = ρ/2`
  have hpt : ∀ y ∈ (ball (0 : Vec d) ρ)ᶜ, ∀ z, H y z ≤
      (ball (0 : Vec d) (ρ / 2))ᶜ.indicator f z * ENNReal.ofReal (k (y - z)) +
        (ball (0 : Vec d) (ρ / 2)).indicator g z * ENNReal.ofReal (k' (y - z)) := by
    intro y hy z
    have hy' : ρ ≤ euclideanNorm y := not_lt.mp fun h => hy (mem_ball_zero_iff'.mpr h)
    have hK := euclideanHeatKernel_nonneg hT.le (y - z)
    have ha' : 0 ≤ euclideanNorm (y - z) := euclideanNorm_nonneg' _
    have hv2 := sq_nonneg (v z)
    by_cases hz : z ∈ (ball (0 : Vec d) (ρ / 2))ᶜ
    · rw [indicator_of_mem hz, indicator_of_notMem (fun h => hz h), zero_mul, add_zero]
      have hΨ := expMask_le_mul_exp hr z y
      rw [euclideanNorm_sub_comm_weight z y] at hΨ
      have hΨz := (expMask_pos hr z).le
      rw [hH, hf, hk, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have he : Real.exp (euclideanNorm (y - z) / r) ≤
          Real.exp (euclideanNorm (y - z) / (r / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_div_eq_mul_div]
        rw [div_le_div_iff_of_pos_right hr]
        linarith
      calc expMask d r y * (euclideanHeatKernel T (y - z) * v z ^ 2)
          ≤ expMask d r z * Real.exp (euclideanNorm (y - z) / r) *
              (euclideanHeatKernel T (y - z) * v z ^ 2) := by gcongr
        _ ≤ expMask d r z * Real.exp (euclideanNorm (y - z) / (r / 2)) *
              (euclideanHeatKernel T (y - z) * v z ^ 2) := by gcongr
        _ = _ := by ring
    · have hz' : z ∈ ball (0 : Vec d) (ρ / 2) := not_not.mp hz
      rw [indicator_of_notMem hz, indicator_of_mem hz', zero_mul, zero_add]
      have hzn : euclideanNorm z < ρ / 2 := mem_ball_zero_iff'.mp hz'
      have hya : ρ / 2 ≤ euclideanNorm (y - z) := by
        have := euclideanNorm_le_add_euclideanNorm_sub y z
        linarith
      have hexp1 : 1 ≤ Real.exp (-(ρ ^ 2 / (16 * T))) *
          Real.exp (euclideanNorm (y - z) / a) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h1 : ρ ^ 2 / (16 * T) ≤ euclideanNorm (y - z) / a := by
          rw [ha, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hT hρ]
        linarith
      rw [hH, hg, hk', ← ENNReal.ofReal_mul (mul_nonneg hc'0 hv2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hP : 0 ≤ r ^ (-(d : ℝ)) * (euclideanHeatKernel T (y - z) * v z ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg hK hv2)
      calc expMask d r y * (euclideanHeatKernel T (y - z) * v z ^ 2)
          ≤ r ^ (-(d : ℝ)) * (euclideanHeatKernel T (y - z) * v z ^ 2) :=
            mul_le_mul_of_nonneg_right (expMask_le_rpow hr y) (mul_nonneg hK hv2)
        _ ≤ r ^ (-(d : ℝ)) * (euclideanHeatKernel T (y - z) * v z ^ 2) *
              (Real.exp (-(ρ ^ 2 / (16 * T))) * Real.exp (euclideanNorm (y - z) / a)) :=
            le_mul_of_one_le_right hP hexp1
        _ = _ := by rw [hc']; ring
  -- Jensen's inequality
  have hJ : ∀ y, ENNReal.ofReal (expMask d r y * heatSmooth T v y ^ 2) ≤ ∫⁻ z, H y z := by
    intro y
    rw [ENNReal.ofReal_mul (expMask_pos hr y).le]
    calc _ ≤ ENNReal.ofReal (expMask d r y) *
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel T (y - z) * v z ^ 2) := by
          gcongr
          exact ofReal_heatSmooth_sq_le hT hr hv hvfin y
      _ = ∫⁻ z, H y z := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ?_
          exact (ENNReal.ofReal_mul (expMask_pos hr y).le).symm
  have hHm : AEMeasurable (Function.uncurry H)
      ((volume.restrict (ball (0 : Vec d) ρ)ᶜ).prod volume) := by
    have h1 : Continuous fun p : Vec d × Vec d =>
        expMask d r p.1 * euclideanHeatKernel T (p.1 - p.2) :=
      ((continuous_expMask r).comp continuous_fst).mul
        ((continuous_euclideanHeatKernel_weight T).comp (continuous_fst.sub continuous_snd))
    have h2 := (h1.aemeasurable (μ := (volume.restrict (ball (0 : Vec d) ρ)ᶜ).prod volume)).mul
      (hv.aemeasurable.comp_snd.pow_const 2)
    refine h2.ennreal_ofReal.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hH, Pi.mul_apply, mul_assoc]
  have hind : AEMeasurable ((ball (0 : Vec d) (ρ / 2))ᶜ.indicator f) volume :=
    (((continuous_expMask r).aemeasurable.mul
      (hv.aemeasurable.pow_const 2)).ennreal_ofReal).indicator
      (measurableSet_ball' 0 _).compl
  have hind' : AEMeasurable ((ball (0 : Vec d) (ρ / 2)).indicator g) volume :=
    (((hv.aemeasurable.pow_const 2).const_mul c').ennreal_ofReal).indicator
      (measurableSet_ball' 0 _)
  have hkm : ∀ z : Vec d, Measurable fun y => ENNReal.ofReal (k (y - z)) := fun z =>
    (((continuous_euclideanHeatKernel_weight T).mul
      (continuous_euclideanNorm_weight.div_const _).rexp).comp
        (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hkm' : ∀ z : Vec d, Measurable fun y => ENNReal.ofReal (k' (y - z)) := fun z =>
    (((continuous_euclideanHeatKernel_weight T).mul
      (continuous_euclideanNorm_weight.div_const _).rexp).comp
        (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hcC : c' * C₃ = 2 ^ ((d : ℝ) / 2) * Real.exp (-(ρ ^ 2 / (32 * T))) * r ^ (-(d : ℝ)) := by
    have he : Real.exp (-(ρ ^ 2 / (16 * T))) * Real.exp (2 * T / a ^ 2) =
        Real.exp (-(ρ ^ 2 / (32 * T))) := by
      rw [← Real.exp_add]
      congr 1
      rw [ha]
      field_simp
      ring
    calc c' * C₃ = 2 ^ ((d : ℝ) / 2) *
          (Real.exp (-(ρ ^ 2 / (16 * T))) * Real.exp (2 * T / a ^ 2)) * r ^ (-(d : ℝ)) := by
          rw [hc', hC₃]; ring
      _ = _ := by rw [he]
  calc ∫⁻ y in (ball 0 ρ)ᶜ, ENNReal.ofReal (expMask d r y * heatSmooth T v y ^ 2)
      ≤ ∫⁻ y in (ball 0 ρ)ᶜ, ∫⁻ z, H y z := lintegral_mono fun y => hJ y
    _ = ∫⁻ z, ∫⁻ y in (ball 0 ρ)ᶜ, H y z := lintegral_lintegral_swap hHm
    _ ≤ ∫⁻ z, ((ball (0 : Vec d) (ρ / 2))ᶜ.indicator f z * ENNReal.ofReal C₂ +
          (ball (0 : Vec d) (ρ / 2)).indicator g z * ENNReal.ofReal C₃) := by
        refine lintegral_mono fun z => ?_
        calc ∫⁻ y in (ball 0 ρ)ᶜ, H y z
            ≤ ∫⁻ y in (ball 0 ρ)ᶜ,
                ((ball (0 : Vec d) (ρ / 2))ᶜ.indicator f z * ENNReal.ofReal (k (y - z)) +
                  (ball (0 : Vec d) (ρ / 2)).indicator g z * ENNReal.ofReal (k' (y - z))) :=
              setLIntegral_mono' (measurableSet_ball' 0 ρ).compl fun y hy => hpt y hy z
          _ ≤ ∫⁻ y, ((ball (0 : Vec d) (ρ / 2))ᶜ.indicator f z * ENNReal.ofReal (k (y - z)) +
                (ball (0 : Vec d) (ρ / 2)).indicator g z * ENNReal.ofReal (k' (y - z))) :=
              setLIntegral_le_lintegral _ _
          _ = (ball (0 : Vec d) (ρ / 2))ᶜ.indicator f z * (∫⁻ y, ENNReal.ofReal (k (y - z))) +
                (ball (0 : Vec d) (ρ / 2)).indicator g z * ∫⁻ y, ENNReal.ofReal (k' (y - z)) := by
              rw [lintegral_add_left ((hkm z).const_mul _), lintegral_const_mul _ (hkm z),
                lintegral_const_mul _ (hkm' z)]
          _ ≤ _ := add_le_add (mul_le_mul_right (hmom z) _) (mul_le_mul_right (hmom' z) _)
    _ = ENNReal.ofReal C₂ * (∫⁻ z in (ball 0 (ρ / 2))ᶜ, f z) +
          ENNReal.ofReal C₃ * ∫⁻ z in ball 0 (ρ / 2), g z := by
        rw [lintegral_add_left' (hind.mul_const _), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator (measurableSet_ball' 0 _).compl,
          lintegral_indicator (measurableSet_ball' 0 _), mul_comm _ (ENNReal.ofReal C₂),
          mul_comm _ (ENNReal.ofReal C₃)]
    _ = _ := by
        congr 1
        rw [hg]
        have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
        simp_rw [ENNReal.ofReal_mul hc'0]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hC₃0, mul_comm C₃, hcC]

/-! ## Lemma 4.20, deterministic form -/

/-- **Lemma 4.20, deterministic form** (proof of Lemma 4.20, Steps 1 and 2). Let `K ≥ 0`, `D ≥ 1`
and `N ∈ ℕ`. There are `σ₀, θ ∈ (0, 1/2]` and `C > 0` depending only on `d`, `K`, `D`, `N` such
that: if `r > 0` and `v` has the weak gradient `G` on `ℝ^d`, with `∫_{B_r} v² < ∞`, the
Caccioppoli bound `∫_{B_R} |G|² ≤ K R^{-2} ∫_{B_{2R}} v²` for `R > 0` and the doubling bound
`∫_{B_S} v² ≤ D (S/R)^N ∫_{B_R} v²` for `r ≤ R ≤ S` (4.74), then `v ∈ L²(Ψ_r)` and, for
`σ ∈ (0, σ₀]`, `∫ Ψ_r v² ≤ C r^{-d} ∫_{B_{r/θ}} (Φ((σr)²) ∗ v)²`. -/
theorem lemma_4_20_of_doubling (K D : ℝ) (hK : 0 ≤ K) (hD : 1 ≤ D) (N : ℕ) :
    ∃ σ₀ C θ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      ∀ r : ℝ, 0 < r → ∀ (v : Vec d → ℝ) (G : Vec d → Vec d), AEStronglyMeasurable v volume →
        HasWeakGradient Set.univ v G →
        ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) < ⊤ →
        (∀ R : ℝ, 0 < R → ∫⁻ y in ball 0 R, ENNReal.ofReal (euclideanSq (G y)) ≤
          ENNReal.ofReal (K / R ^ 2) * ∫⁻ y in ball 0 (2 * R), ENNReal.ofReal (v y ^ 2)) →
        (∀ R S : ℝ, r ≤ R → R ≤ S → ∫⁻ y in ball 0 S, ENNReal.ofReal (v y ^ 2) ≤
          ENNReal.ofReal (D * (S / R) ^ N) * ∫⁻ y in ball 0 R, ENNReal.ofReal (v y ^ 2)) →
        ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤ ∧
        ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
          ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) ≤
            ENNReal.ofReal (C * r ^ (-(d : ℝ))) *
              ∫⁻ y in ball 0 (r / θ), ENNReal.ofReal (heatSmooth ((σ * r) ^ 2) v y ^ 2) := by
  obtain ⟨CL, hCL, h419⟩ := lemma_4_19 (d := d)
  have hD0 : 0 ≤ D := by linarith
  set CJ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hCJ
  set K' : ℝ := (1 + Real.exp 1) * K * D * 2 ^ N with hK'
  set Q : ℝ := 2 ^ (N + 1) * (N.factorial : ℝ) * Real.exp (1 / 2) with hQ
  obtain ⟨C₂, hC₂⟩ : ∃ c : ℝ, c = 2 ^ ((d : ℝ) / 2) * Real.exp 8 := ⟨_, rfl⟩
  set Pg : ℝ := 2 ^ ((d : ℝ) / 2) * D * Real.exp 1 * (((N + 1).factorial : ℝ) * 32 ^ (N + 1))
    with hPg
  set B : ℝ := 4 * C₂ * D * Q * Real.exp 1 + Pg with hB
  have hCJ0 : 0 ≤ CJ := by positivity
  have hK'0 : 0 ≤ K' := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  have hB0 : 0 < B := by
    have : 0 < D := by linarith
    positivity
  have hC₂0' : 0 ≤ C₂ := hC₂0.le
  set X : ℝ := CL * CJ * K' with hX
  have hX0 : 0 ≤ X := by positivity
  set σ₀ : ℝ := min (1 / 2) (1 / (2 * (X + 1))) with hσ₀
  set θ : ℝ := min (1 / 2) (1 / (4 * CL * B)) with hθ
  have hσ₀0 : 0 < σ₀ := lt_min (by norm_num) (by positivity)
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  refine ⟨σ₀, 4 * CL, θ, hσ₀0, min_le_left _ _, by positivity, hθ0, min_le_left _ _, ?_⟩
  intro r hr v G hv hG hIr hcacc hdbl
  have hM' : ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤ :=
    (lintegral_expMask_le_ballMass hr hD hv hdbl).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIr)
  refine ⟨hM', fun σ hσ hσσ₀ => ?_⟩
  set M := ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) with hM
  have hσ1 : σ ≤ 1 := hσσ₀.trans ((min_le_left _ _).trans (by norm_num))
  have hT : 0 < (σ * r) ^ 2 := by positivity
  have hTr : (σ * r) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg r) (pow_le_one₀ hσ.le hσ1)
  -- Step 1
  have hGrad := lintegral_expMask_mul_euclideanSq_le hr hK hD hv hG hcacc hdbl
  have hGfin := hGrad.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM')
  have hE := lintegral_heat_gradient_le hr hT hTr hG hM' hGfin
  have h419' := h419 r σ hr hσ hσ1 v hv hM'
  have hEb : ENNReal.ofReal CL * ∫⁻ t in Ioc 0 ((σ * r) ^ 2), ∫⁻ y, ENNReal.ofReal
        (expMask d r y * ∑ j, coordinateDerivative j (heatSmooth t v) y ^ 2) ≤
      ENNReal.ofReal (1 / 2) * M := by
    calc _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal ((σ * r) ^ 2 * CJ) *
          (ENNReal.ofReal (K' / r ^ 2) * M)) := by
          gcongr
          exact hE.trans (mul_le_mul_right hGrad _)
      _ = ENNReal.ofReal (CL * ((σ * r) ^ 2 * CJ) * (K' / r ^ 2)) * M := by
          rw [ENNReal.ofReal_mul (p := CL * ((σ * r) ^ 2 * CJ)) (by positivity),
            ENNReal.ofReal_mul (p := CL) hCL.le]
          ring
      _ ≤ _ := by
          gcongr
          have e : CL * ((σ * r) ^ 2 * CJ) * (K' / r ^ 2) = X * σ ^ 2 := by
            rw [hX]
            field_simp
          rw [e]
          have hσ' : σ ≤ 1 / (2 * (X + 1)) := hσσ₀.trans (min_le_right _ _)
          calc X * σ ^ 2 ≤ X * σ := by gcongr; nlinarith
            _ ≤ X * (1 / (2 * (X + 1))) := by gcongr
            _ ≤ 1 / 2 := by
                rw [mul_one_div, div_le_iff₀ (by positivity)]
                nlinarith
  -- Step 2
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hρ2 : 0 ≤ r / θ / 2 := by positivity
  have hρr : r / θ / 2 / (2 * r) = 1 / (4 * θ) := by
    field_simp
    ring
  have hexp : Real.exp (-(r / θ / 2) / (2 * r)) ≤ 4 * θ := by
    rw [neg_div, hρr, Real.exp_neg]
    have h1 := Real.add_one_le_exp (1 / (4 * θ))
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (4 * θ)⁻¹ = 1 / (4 * θ) := by rw [one_div]
      _ ≤ _ := by linarith
  have hgauss : Real.exp (-((r / θ) ^ 2 / (32 * (σ * r) ^ 2))) ≤
      Real.exp (-(1 / (32 * θ ^ 2))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (r / θ) ^ 2 * (32 * θ ^ 2) = 32 * (r / θ * θ) ^ 2 := by ring
    rw [e, div_mul_cancel₀ r hθ0.ne']
    nlinarith
  have hq : 1 + r / θ / 2 / r = 1 + 1 / (2 * θ) := by
    field_simp
  have htail_u := lintegral_compl_ball_expMask_heatSmooth_le hr hT hTr
    (show 0 < r / θ by positivity) hv hM'
  rw [← hC₂] at htail_u
  have htail_v := lintegral_compl_ball_expMask_le hr hD hv hdbl hρ2 (N := N)
  have hgrow := ballMass_le_growth hr hD hdbl hρ2 (v := v) (N := N)
  have hIrM := ballMass_le_expMask hr v
  set e₁ : ℝ := Real.exp (-(r / θ / 2) / (2 * r)) with he₁
  set e₂ : ℝ := Real.exp (-((r / θ) ^ 2 / (32 * (σ * r) ^ 2))) with he₂
  have hsmall : C₂ * (r ^ (-(d : ℝ)) * D * Q * e₁) * (Real.exp 1 * r ^ (d : ℝ)) +
      2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ)) * (D * (1 + r / θ / 2 / r) ^ N) *
        (Real.exp 1 * r ^ (d : ℝ)) ≤ 1 / (4 * CL) := by
    have hrr : r ^ (-(d : ℝ)) * r ^ (d : ℝ) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have e : C₂ * (r ^ (-(d : ℝ)) * D * Q * e₁) * (Real.exp 1 * r ^ (d : ℝ)) +
        2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ)) * (D * (1 + r / θ / 2 / r) ^ N) *
          (Real.exp 1 * r ^ (d : ℝ)) =
        C₂ * D * Q * Real.exp 1 * e₁ +
          2 ^ ((d : ℝ) / 2) * D * Real.exp 1 * ((1 + 1 / (2 * θ)) ^ N * e₂) := by
      rw [hq]
      calc _ = (r ^ (-(d : ℝ)) * r ^ (d : ℝ)) * (C₂ * D * Q * Real.exp 1 * e₁ +
            2 ^ ((d : ℝ) / 2) * D * Real.exp 1 * ((1 + 1 / (2 * θ)) ^ N * e₂)) := by ring
        _ = _ := by rw [hrr, one_mul]
    rw [e]
    have hθ' : θ ≤ 1 / (4 * CL * B) := min_le_right _ _
    have hpw : (1 + 1 / (2 * θ)) ^ N * e₂ ≤ ((N + 1).factorial : ℝ) * 32 ^ (N + 1) * θ :=
      (mul_le_mul_of_nonneg_left hgauss (by positivity)).trans
        (pow_mul_exp_neg_le hθ0 hθ2 N)
    calc C₂ * D * Q * Real.exp 1 * e₁ +
          2 ^ ((d : ℝ) / 2) * D * Real.exp 1 * ((1 + 1 / (2 * θ)) ^ N * e₂)
        ≤ C₂ * D * Q * Real.exp 1 * (4 * θ) +
          2 ^ ((d : ℝ) / 2) * D * Real.exp 1 * (((N + 1).factorial : ℝ) * 32 ^ (N + 1) * θ) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp (by positivity))
            (mul_le_mul_of_nonneg_left hpw (by positivity))
      _ = B * θ := by rw [hB, hPg]; ring
      _ ≤ B * (1 / (4 * CL * B)) := by gcongr
      _ = 1 / (4 * CL) := by
          rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
  have hH : ∫⁻ y, ENNReal.ofReal (expMask d r y * heatSmooth ((σ * r) ^ 2) v y ^ 2) ≤
      ENNReal.ofReal (r ^ (-(d : ℝ))) *
          (∫⁻ y in ball 0 (r / θ), ENNReal.ofReal (heatSmooth ((σ * r) ^ 2) v y ^ 2)) +
        ENNReal.ofReal (1 / (4 * CL)) * M := by
    rw [← lintegral_add_compl _ (measurableSet_ball' 0 (r / θ))]
    gcongr ?_ + ?_
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (expMask_le_rpow hr y) (sq_nonneg _))
    · refine htail_u.trans ?_
      calc ENNReal.ofReal C₂ *
              (∫⁻ z in (ball 0 (r / θ / 2))ᶜ, ENNReal.ofReal (expMask d r z * v z ^ 2)) +
            ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ))) *
              ∫⁻ z in ball 0 (r / θ / 2), ENNReal.ofReal (v z ^ 2)
          ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (r ^ (-(d : ℝ)) * D * Q * e₁) *
              (ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) * M)) +
            ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ))) *
              (ENNReal.ofReal (D * (1 + r / θ / 2 / r) ^ N) *
                (ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) * M)) :=
            add_le_add (mul_le_mul_right (htail_v.trans (mul_le_mul_right hIrM _)) _)
              (mul_le_mul_right (hgrow.trans (mul_le_mul_right hIrM _)) _)
        _ = ENNReal.ofReal (C₂ * (r ^ (-(d : ℝ)) * D * Q * e₁) * (Real.exp 1 * r ^ (d : ℝ)) +
              2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ)) * (D * (1 + r / θ / 2 / r) ^ N) *
                (Real.exp 1 * r ^ (d : ℝ))) * M := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := C₂ * (r ^ (-(d : ℝ)) * D * Q * e₁)) (by positivity),
              ENNReal.ofReal_mul (p := C₂) hC₂0.le,
              ENNReal.ofReal_mul (p := 2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ)) *
                (D * (1 + r / θ / 2 / r) ^ N)) (by positivity),
              ENNReal.ofReal_mul (p := 2 ^ ((d : ℝ) / 2) * e₂ * r ^ (-(d : ℝ))) (by positivity)]
            ring
        _ ≤ _ := by gcongr
  set U := ∫⁻ y in ball 0 (r / θ), ENNReal.ofReal (heatSmooth ((σ * r) ^ 2) v y ^ 2) with hU
  have hfinal : M ≤ ENNReal.ofReal (CL * r ^ (-(d : ℝ))) * U + ENNReal.ofReal (3 / 4) * M := by
    calc M ≤ ENNReal.ofReal CL * (∫⁻ y, ENNReal.ofReal
            (expMask d r y * heatSmooth ((σ * r) ^ 2) v y ^ 2)) +
          ENNReal.ofReal CL * ∫⁻ t in Ioc 0 ((σ * r) ^ 2), ∫⁻ y, ENNReal.ofReal
            (expMask d r y * ∑ j, coordinateDerivative j (heatSmooth t v) y ^ 2) := h419'
      _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal (r ^ (-(d : ℝ))) * U +
            ENNReal.ofReal (1 / (4 * CL)) * M) + ENNReal.ofReal (1 / 2) * M := by
          gcongr
      _ = ENNReal.ofReal (CL * r ^ (-(d : ℝ))) * U +
            (ENNReal.ofReal (CL * (1 / (4 * CL))) + ENNReal.ofReal (1 / 2)) * M := by
          rw [ENNReal.ofReal_mul hCL.le, ENNReal.ofReal_mul hCL.le]
          ring
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
            show CL * (1 / (4 * CL)) + 1 / 2 = 3 / 4 by field_simp; ring]
  calc M ≤ 4 * (ENNReal.ofReal (CL * r ^ (-(d : ℝ))) * U) :=
        le_four_mul_of_le_add hM'.ne hfinal
    _ = _ := by
        rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
          ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

end QSH
