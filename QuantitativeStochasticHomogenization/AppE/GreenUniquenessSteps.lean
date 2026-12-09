import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import EllipticRegularity.Parabolic.Nash.LocalHarnackProof
import EllipticRegularity.Parabolic.NashLower.Restrict
import EllipticRegularity.Parabolic.Nash.CauchyDualityProof
import QuantitativeStochasticHomogenization.AppE.LemmaE4
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import EllipticRegularity.Parabolic.Cauchy.Energy.Cutoff
import EllipticRegularity.Parabolic.Energy.Slab
import EllipticRegularity.Parabolic.WeakSlice.Product
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalCoefficientRepresentative

/-!
# Steps for the uniqueness of the parabolic Green function

Library statement `parabolicGreenFunction_unique_statement` (AppE/Statements.lean). Steps:
* A: a Green function is bounded at positive times (`exists_green_le`), by the slice Harnack
  inequality of the elliptic regularity library and the mass (E.4);
* B: on `[ε, T]`, `P(·, ·, y)` is an energy solution of the Cauchy problem in `ℝ^d` with datum
  `P(ε, ·, y)`;
* C: the duality of two Cauchy solutions and the initial traces (E.1).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The value at the centre of a ball of a function continuous there is at most its essential
supremum on the ball. -/
theorem ofReal_le_essSup_euclideanBall {f : Vec d → ℝ} {x : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousAt f x) :
    ENNReal.ofReal (f x) ≤
      essSup (fun x' => ENNReal.ofReal (f x')) (volume.restrict (PDE.euclideanBall x ρ)) := by
  by_contra h
  push Not at h
  obtain ⟨b, hb1, hb2⟩ := exists_between h
  have hc : ContinuousAt (fun x' => ENNReal.ofReal (f x')) x :=
    ENNReal.continuous_ofReal.continuousAt.comp hf
  have hev : ∀ᶠ x' in 𝓝 x, b < ENNReal.ofReal (f x') := hc.eventually (lt_mem_nhds hb2)
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set S := Metric.ball x r ∩ PDE.euclideanBall x ρ with hS
  have hSo : IsOpen S := Metric.isOpen_ball.inter (PDE.isOpen_euclideanBall x ρ)
  have hSne : S.Nonempty := ⟨x, Metric.mem_ball_self hr, PDE.center_mem_euclideanBall x hρ⟩
  have hpos : 0 < volume S := hSo.measure_pos volume hSne
  have hae := ae_le_essSup (f := fun x' => ENNReal.ofReal (f x'))
    (μ := volume.restrict (PDE.euclideanBall x ρ))
  rw [ae_restrict_iff' (PDE.measurableSet_euclideanBall x ρ)] at hae
  have hnull : volume S = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun z hz => ?_) hae
    simp only [Set.mem_ofPred_eq, not_imp, not_le]
    exact ⟨hz.2, hb1.trans (hsub z hz.1)⟩
  exact hpos.ne' hnull

/-- The essential infimum on a set of finite positive measure is at most the average. -/
theorem essInf_le_inv_mul_setLIntegral {f : Vec d → ℝ≥0∞} {B : Set (Vec d)}
    (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤) :
    essInf f (volume.restrict B) ≤ (volume B)⁻¹ * ∫⁻ x in B, f x := by
  have h1 : ∫⁻ _x in B, essInf f (volume.restrict B) ≤ ∫⁻ x in B, f x :=
    lintegral_mono_ae (ae_essInf_le (f := f))
  rw [setLIntegral_const] at h1
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBt)]
  exact h1

/-- `x ↦ P(τ, x, y)` is continuous for `τ > 0`. -/
theorem continuous_green_slice {Λ : ℝ} {a : CoefficientField d Λ}
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ} (hτ : 0 < τ) (y : Vec d) :
    Continuous (fun x => P τ x y) :=
  hP.continuousOn.comp_continuous (f := fun x : Vec d => (τ, x, y))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    (fun _ => ⟨hτ, mem_univ _⟩)

/-- **Step A: the Green function is bounded at positive times.** For `τ ≥ τ₀ > 0`,
`P(τ, x, y) ≤ M(τ₀)`: the slice Harnack inequality of the library at `(x, τ)` and
`(x, τ + τ/2)`, and the mass `∫ P(τ + τ/2, ·, y) = 1` (E.4). -/
theorem exists_green_le (hd : 0 < d) {Λ : ℝ} (a : CoefficientField d Λ)
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ M : ℝ, ∀ τ : ℝ, τ₀ ≤ τ → ∀ x y : Vec d, P τ x y ≤ M := by
  obtain ⟨H, hH2, hHar⟩ :=
    PDE.Ch5NashLocalHarnackProof.result d hd (max Λ 1) (le_max_right _ _)
  set v1 := volume (PDE.euclideanBall (0 : Vec d) 1) with hv1
  have hv1pos : 0 < v1 := PDE.volume_euclideanBall_pos 0 one_pos
  have hv1top : v1 ≠ ⊤ := PDE.volume_euclideanBall_ne_top 0 zero_le_one
  set ρ₀ := Real.sqrt (τ₀ / 2) / 4 with hρ₀def
  have hρ₀ : 0 < ρ₀ := by have := Real.sqrt_pos.2 (half_pos hτ₀); positivity
  have hX0 : ENNReal.ofReal (ρ₀ ^ d) * v1 ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hρ₀ d)).ne' hv1pos.ne'
  refine ⟨H * (ENNReal.ofReal (ρ₀ ^ d) * v1)⁻¹.toReal, fun τ hτ x y => ?_⟩
  have hτ0 : 0 < τ := hτ₀.trans_le hτ
  set θ := τ / 2 with hθ
  have hθ0 : 0 < θ := half_pos hτ0
  set ρ := Real.sqrt θ / 4 with hρdef
  have hρ0 : 0 < ρ := by have := Real.sqrt_pos.2 hθ0; positivity
  have hρ₀ρ : ρ₀ ≤ ρ := by
    have := Real.sqrt_le_sqrt (show τ₀ / 2 ≤ θ by rw [hθ]; linarith)
    rw [hρ₀def, hρdef]; linarith
  set c : Vec d := (1 / 2 : ℝ) • (x + x) with hc
  have hcx : c = x := by
    rw [hc, ← two_smul ℝ x, smul_smul]; norm_num
  set r := Real.sqrt (2 * θ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hρr : ρ ≤ r := by
    have := Real.sqrt_le_sqrt (show θ ≤ 2 * θ by linarith)
    have := Real.sqrt_nonneg θ
    rw [hρdef, hr]; linarith
  set R := PDE.vecEuclideanNorm (c - 0) + r with hR
  have hR0 : 0 < R := by have := PDE.vecEuclideanNorm_nonneg (c - 0); linarith
  have ht₀ : 0 < τ - 3 * θ / 2 := by rw [hθ]; linarith
  have ht₀₁ : τ - 3 * θ / 2 < τ + 5 * θ / 4 := by linarith
  obtain ⟨u0, hagree, hsol⟩ := hP.solves_fst y R hR0 _ _ ht₀ ht₀₁
  have hw := isParabolicWeakSolution_of_isParabolicSolution a hsol
  have hVU : PDE.euclideanBall c r ⊆ ball (0 : Vec d) R := by
    rw [ball_eq_euclideanBall 0 hR0]
    exact PDE.euclideanBall_subset_of_center_norm_add_le hr0 hR0 le_rfl
  have hJI : Ioc (τ - 3 * θ / 2) (τ + 5 * θ / 4) ⊆ Icc (τ - 3 * θ / 2) (τ + 5 * θ / 4) :=
    Ioc_subset_Icc_self
  set u := PDE.Parabolic.NashLower.restrictParH1 hVU hJI u0 with hu_def
  have hu := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict hVU hJI hw
  have ha := isParabolicCoeff_coefficientField a (PDE.euclideanBall c r)
    (Ioc (τ - 3 * θ / 2) (τ + 5 * θ / 4))
  have hmem : ∀ z ∈ PDE.euclideanBall c r ×ˢ Ioc (τ - 3 * θ / 2) (τ + 5 * θ / 4),
      u.toFun z = P z.2 z.1 y := fun z hz => (hagree z ⟨hVU hz.1, hJI hz.2⟩).1
  have hnn : ∀ᵐ w ∂(volume.restrict
      (PDE.euclideanBall c r ×ˢ Ioc (τ - 3 * θ / 2) (τ + 5 * θ / 4))), 0 ≤ u.toFun w := by
    refine ae_restrict_of_forall_mem
      ((PDE.measurableSet_euclideanBall c r).prod measurableSet_Ioc) fun w hw => ?_
    rw [hmem w hw]
    exact hP.nonneg _ (ht₀.trans hw.2.1) _ _
  have hdist : PDE.euclideanSqDist x x ≤ θ / 4 := by
    rw [PDE.euclideanSqDist_self]; positivity
  have key := hHar (fun z => a z.1) τ θ hθ0 x x hdist ha u hu hnn
  have hBsub : PDE.euclideanBall x (Real.sqrt θ / 4) ⊆ PDE.euclideanBall c r := by
    rw [hcx]; exact PDE.euclideanBall_mono hρ0.le hρr
  have hτJ : τ ∈ Ioc (τ - 3 * θ / 2) (τ + 5 * θ / 4) := ⟨by linarith, by linarith⟩
  have hτθJ : τ + θ ∈ Ioc (τ - 3 * θ / 2) (τ + 5 * θ / 4) := ⟨by linarith, by linarith⟩
  have hBm := PDE.measurableSet_euclideanBall x (Real.sqrt θ / 4)
  have hL : essSup (fun x' => ENNReal.ofReal (u.toFun (x', τ)))
      (volume.restrict (PDE.euclideanBall x (Real.sqrt θ / 4))) =
      essSup (fun x' => ENNReal.ofReal (P τ x' y))
      (volume.restrict (PDE.euclideanBall x (Real.sqrt θ / 4))) :=
    essSup_congr_ae (ae_restrict_of_forall_mem hBm fun x' hx' => by
      simp only [hmem (x', τ) ⟨hBsub hx', hτJ⟩])
  have hRi : essInf (fun x' => ENNReal.ofReal (u.toFun (x', τ + θ)))
      (volume.restrict (PDE.euclideanBall x (Real.sqrt θ / 4))) =
      essInf (fun x' => ENNReal.ofReal (P (τ + θ) x' y))
      (volume.restrict (PDE.euclideanBall x (Real.sqrt θ / 4))) :=
    essInf_congr_ae (ae_restrict_of_forall_mem hBm fun x' hx' => by
      simp only [hmem (x', τ + θ) ⟨hBsub hx', hτθJ⟩])
  rw [hL, hRi] at key
  have h1 := ofReal_le_essSup_euclideanBall (f := fun x' => P τ x' y) (x := x) hρ0
    (continuous_green_slice hP hτ0 y).continuousAt
  have hBpos := PDE.volume_euclideanBall_pos x hρ0
  have hBtop := PDE.volume_euclideanBall_ne_top x hρ0.le
  have h2 := essInf_le_inv_mul_setLIntegral (f := fun x' => ENNReal.ofReal (P (τ + θ) x' y))
    hBpos.ne' hBtop
  have h3 : ∫⁻ x' in PDE.euclideanBall x ρ, ENNReal.ofReal (P (τ + θ) x' y) ≤ 1 := by
    calc _ ≤ ∫⁻ x', ENNReal.ofReal (P (τ + θ) x' y) := setLIntegral_le_lintegral _ _
      _ = 1 := by
        rw [← hP.mass_fst (τ + θ) (by positivity) y]
        refine lintegral_congr fun x' => ?_
        rw [abs_of_nonneg (hP.nonneg _ (by positivity) _ _)]
  have hvol : ENNReal.ofReal (ρ₀ ^ d) * v1 ≤ volume (PDE.euclideanBall x ρ) := by
    rw [PDE.volume_euclideanBall_eq_unit_mul_of_pos x hρ0]
    gcongr
  have hfin : ENNReal.ofReal (P τ x y) ≤
      ENNReal.ofReal H * (ENNReal.ofReal (ρ₀ ^ d) * v1)⁻¹ := by
    calc ENNReal.ofReal (P τ x y) ≤ _ := h1
      _ ≤ _ := key
      _ ≤ ENNReal.ofReal H * ((volume (PDE.euclideanBall x ρ))⁻¹ * 1) := by
        gcongr
        exact h2.trans (by gcongr)
      _ ≤ _ := by
        rw [mul_one]
        gcongr
  have hne : ENNReal.ofReal H * (ENNReal.ofReal (ρ₀ ^ d) * v1)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hX0)
  have := (ENNReal.ofReal_le_iff_le_toReal hne).1 hfin
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this


section Slices

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- `x ↦ P(τ, x, y)` is integrable, with integral `1` (E.4). -/
theorem integrable_green_slice (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ}
    (hτ : 0 < τ) (y : Vec d) : Integrable (fun x => P τ x y) := by
  refine ⟨(continuous_green_slice hP hτ y).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => hP.nonneg τ hτ x y)]
  have h := hP.mass_fst τ hτ y
  simp_rw [abs_of_nonneg (hP.nonneg τ hτ _ y)] at h
  rw [h]
  exact ENNReal.one_lt_top

theorem lintegral_green_slice (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ}
    (hτ : 0 < τ) (y : Vec d) : ∫⁻ x, ENNReal.ofReal (P τ x y) = 1 := by
  have h := hP.mass_fst τ hτ y
  simp_rw [abs_of_nonneg (hP.nonneg τ hτ _ y)] at h
  exact h

theorem integral_green_slice (hP : IsParabolicGreenFunction a P DxP DyP) {τ : ℝ}
    (hτ : 0 < τ) (y : Vec d) : ∫ x, P τ x y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hP.nonneg τ hτ x y)
    (continuous_green_slice hP hτ y).aestronglyMeasurable, lintegral_green_slice hP hτ y,
    ENNReal.toReal_one]

/-- A bounded integrable nonnegative function is in `L²`. -/
theorem memLp_two_of_bound {f : Vec d → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM : ∀ x, f x ≤ M) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (hf.const_mul M).mono' (hf.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM x) (hnn x)

end Slices

/-- **An initial trace `δ_y` tested with a bounded continuous function.** If `v(t, ·) ≥ 0` has
mass `1` and `∫ v(t, ·) φ → φ(y)` for every continuous compactly supported `φ`, then the same
holds for every bounded continuous `h`: with a bump `φ` equal to `1` at `y`,
`|∫ v h (1 - φ)| ≤ K ∫ v (1 - φ) = K (1 - ∫ v φ) → 0`. -/
theorem tendsto_integral_mul_of_hasInitialDirac {v : Vec d × ℝ → ℝ} {y : Vec d}
    (hD : HasInitialDirac v y) (hnn : ∀ t : ℝ, 0 < t → ∀ x, 0 ≤ v (x, t))
    (hcont : ∀ t : ℝ, 0 < t → Continuous (fun x => v (x, t)))
    (hmass : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal (v (x, t)) = 1)
    {h : Vec d → ℝ} (hc : Continuous h) {K : ℝ} (hb : ∀ x, |h x| ≤ K) :
    Tendsto (fun t => ∫ x, v (x, t) * h x) (𝓝[>] 0) (𝓝 (h y)) := by
  let φ : ContDiffBump y := ⟨1, 2, one_pos, one_lt_two⟩
  have hφy : φ y = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hint : ∀ t : ℝ, 0 < t → Integrable (fun x => v (x, t)) := by
    intro t ht
    refine ⟨(hcont t ht).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => hnn t ht x), hmass t ht]
    exact ENNReal.one_lt_top
  have hone : ∀ t : ℝ, 0 < t → ∫ x, v (x, t) = 1 := by
    intro t ht
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hnn t ht x)
      (hcont t ht).aestronglyMeasurable, hmass t ht, ENNReal.toReal_one]
  have h1 := hD (fun x => φ x) φ.continuous φ.hasCompactSupport
  have h2 := hD (fun x => h x * φ x) (hc.mul φ.continuous) φ.hasCompactSupport.mul_left
  rw [hφy] at h1
  rw [hφy, mul_one] at h2
  -- the remainder `∫ v h (1 - φ)` tends to `0`
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb y)
  have hrem : Tendsto (fun t => ∫ x, v (x, t) * (h x * (1 - φ x))) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun t => K * (1 - ∫ x, v (x, t) * φ x)) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      simpa using this.const_mul K
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    have hvφ : Integrable (fun x => v (x, t) * φ x) :=
      (hint t ht).mul_bdd φ.continuous.aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one)
    have hmajor : Integrable (fun x => K * (v (x, t) - v (x, t) * φ x)) :=
      ((hint t ht).sub hvφ).const_mul K
    calc ‖∫ x, v (x, t) * (h x * (1 - φ x))‖
        ≤ ∫ x, ‖v (x, t) * (h x * (1 - φ x))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, K * (v (x, t) - v (x, t) * φ x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hmajor
            (Eventually.of_forall fun x => ?_)
          have h1φ : 0 ≤ 1 - φ x := sub_nonneg.2 φ.le_one
          beta_reduce
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hnn t ht x),
            abs_of_nonneg h1φ]
          calc v (x, t) * (|h x| * (1 - φ x)) ≤ v (x, t) * (K * (1 - φ x)) := by
                gcongr
                · exact hnn t ht x
                · exact hb x
            _ = K * (v (x, t) - v (x, t) * φ x) := by ring
      _ = K * (1 - ∫ x, v (x, t) * φ x) := by
          rw [integral_const_mul, integral_sub (hint t ht) hvφ, hone t ht]
  have hsum := h2.add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hvh1 : Integrable (fun x => v (x, t) * (h x * φ x)) :=
    (hint t ht).mul_bdd (hc.mul φ.continuous).aestronglyMeasurable (c := K)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg φ.nonneg]
        calc |h x| * φ x ≤ K * 1 := mul_le_mul (hb x) φ.le_one φ.nonneg hK
          _ = K := mul_one K)
  have hvh2 : Integrable (fun x => v (x, t) * (h x * (1 - φ x))) :=
    (hint t ht).mul_bdd (hc.mul (continuous_const.sub φ.continuous)).aestronglyMeasurable
      (c := K) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 φ.le_one)]
        calc |h x| * (1 - φ x) ≤ K * 1 :=
              mul_le_mul (hb x) (by linarith [φ.nonneg (x := x)]) (sub_nonneg.2 φ.le_one) hK
          _ = K := mul_one K)
  rw [← integral_add hvh1 hvh2]
  congr 1
  funext x
  ring

section Energy

variable {Λ : ℝ} {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- The integrand of the weak formulation vanishes off the support of the test function. -/
theorem parFluxIntegrand_eq_zero_of_notMem_tsupport {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (G : Vec d × ℝ → Vec d) {φ : Vec d × ℝ → ℝ}
    {z : Vec d × ℝ} (hz : z ∉ tsupport φ) :
    -(u.toFun z * PDE.parTimeDeriv φ z) + dot (G z) (PDE.parSpaceGrad φ z) = 0 := by
  have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot]

/-- A weak solution on `U × [t₀, t₁]` is a weak solution on `U × (t₀, t₁)`. -/
theorem isParabolicSolution_Ioo (a : CoefficientField d Λ) {U : Set (Vec d)} {t₀ t₁ : ℝ}
    {u : PDE.ParH1Function U (Icc t₀ t₁)}
    (hu : IsParabolicSolution a U (Icc t₀ t₁) u (fun _ => 0)) :
    IsParabolicSolution a U (Ioo t₀ t₁)
      (PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Icc_self u)
      (fun _ => 0) := by
  intro φ
  have hKS : tsupport φ.toFun ⊆ U ×ˢ Ioo t₀ t₁ := fun z hz => by
    have h := φ.tsupport_subset hz
    rwa [interior_Ioo] at h
  have hφ : tsupport φ.toFun ⊆ U ×ˢ interior (Icc t₀ t₁) := by
    rw [interior_Icc]; exact hKS
  obtain ⟨hI, h0⟩ := hu ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hsub : U ×ˢ Ioo t₀ t₁ ⊆ U ×ˢ Icc t₀ t₁ := prod_mono subset_rfl Ioo_subset_Icc_self
  simp only [PDE.Parabolic.NashLower.restrictParH1_toFun,
    PDE.Parabolic.NashLower.restrictParH1_grad]
  refine ⟨hI.mono_set hsub, ?_⟩
  have key := PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (μ := volume) hsub
    (isClosed_tsupport _).measurableSet hKS
    (F := fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z))
    (fun z hz => parFluxIntegrand_eq_zero_of_notMem_tsupport u
      (fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) hz)
  exact key.trans h0

/-- A point of a full-measure subset of `(a, b)` lies in every nonempty subinterval. -/
theorem exists_mem_of_null_compl {T₀ : Set ℝ} {a b c e : ℝ}
    (hnull : volume (Ioo a b \ T₀) = 0) (hac : a ≤ c) (hce : c < e) (heb : e ≤ b) :
    ∃ s ∈ T₀, c < s ∧ s < e := by
  by_contra h
  push Not at h
  have hsub : Ioo c e ⊆ Ioo a b \ T₀ := fun s hs =>
    ⟨⟨hac.trans_lt hs.1, hs.2.trans_le heb⟩, fun hsT => (h s hsT hs.1).not_gt hs.2⟩
  have h0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- `(x, t) ↦ P(t, x, y)` is continuous at positive times. -/
theorem continuousOn_green_column {a : CoefficientField d Λ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (y : Vec d) :
    ContinuousOn (fun z : Vec d × ℝ => P z.2 z.1 y) (univ ×ˢ Ioi 0) :=
  hP.continuousOn.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).continuousOn
    (fun _ hz => ⟨hz.2, mem_univ _⟩)

/-- The mass of `P(·, ·, y)` on the strip `ℝ^d × (s, t]` is `t - s`. -/
theorem lintegral_green_strip {a : CoefficientField d Λ}
    (hP : IsParabolicGreenFunction a P DxP DyP) {s t : ℝ} (hs : 0 < s) (y : Vec d) :
    ∫⁻ z in (univ : Set (Vec d)) ×ˢ Ioc s t, ENNReal.ofReal (P z.2 z.1 y) =
      ENNReal.ofReal (t - s) := by
  have hm : AEMeasurable (fun z : Vec d × ℝ => ENNReal.ofReal (P z.2 z.1 y))
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Ioc s t)) :=
    (((continuousOn_green_column hP y).mono (prod_mono subset_rfl
      fun τ hτ => hs.trans hτ.1)).aemeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  rw [lintegral_prod_symm _ hm, setLIntegral_congr_fun measurableSet_Ioc
    (fun τ hτ => lintegral_green_slice hP (hs.trans hτ.1) y)]
  simp [Real.volume_Ioc]

end Energy

section EnergyBound

variable {Λ : ℝ} {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **Step B, the energy bound.** For `0 < ε < T` there is `K` with
`∫_ε^T ∫_{B_R} |∇ₓP(t, x, y)|² ≤ K` for every `R ≥ 1`: Lemma E.4 on `B_{3R} × (ε/2, T + 1)` with
the time-independent cutoff of `B_R` in `B_{2R}` (gradient `≤ 32/R`), the bound of Step A
(`P ≤ M` for `t ≥ ε/2`, so `P² ≤ M P`) and the mass (E.4). -/
theorem exists_green_energy_bound (hd : 0 < d) (a : CoefficientField d Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (y : Vec d) :
    ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc ε T, ENNReal.ofReal (euclideanSq (DxP z.2 z.1 y)) ≤
        ENNReal.ofReal K := by
  obtain ⟨M, hM⟩ := exists_green_le hd a hP (half_pos hε)
  have hM0 : 0 ≤ M := (hP.nonneg ε hε 0 y).trans (hM ε (by linarith) 0 y)
  set C : ℝ := 4 * |Λ| / 3 * 1024 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨4 * (M + C * M * (T + 1)), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h3R : 0 < 3 * R := by linarith
  obtain ⟨u0, hag, hsol⟩ := hP.solves_fst y (3 * R) h3R (ε / 2) (T + 1) (half_pos hε)
    (by linarith)
  set u := PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Icc_self u0 with hu_def
  have hu := isParabolicSolution_Ioo a hsol
  set ζc := PDE.Parabolic.Cauchy.Energy.cauchySpatialCutoff (d := d) R hR0 with hζc
  set ψ : Vec d × ℝ → ℝ :=
    (PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff (d := d) (ε / 2) (T + 1) R hR0).toFun
    with hψ
  have hψeq : ∀ z, ψ z = 1 * ζc.toFun z.1 := fun z => rfl
  have hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ => (1 : ℝ) * ζc.toFun z.1)
    exact contDiff_const.mul (ζc.smooth.comp contDiff_fst)
  have hball : ball (0 : Vec d) (3 * R) = PDE.euclideanBall 0 (3 * R) :=
    ball_eq_euclideanBall 0 h3R
  have hbo : IsOpen (ball (0 : Vec d) (3 * R)) := by
    rw [hball]; exact PDE.isOpen_euclideanBall _ _
  have hbm : MeasurableSet (ball (0 : Vec d) (3 * R)) := hbo.measurableSet
  have hfin : volume (ball (0 : Vec d) (3 * R)) ≠ ⊤ := by
    rw [hball]; exact PDE.volume_euclideanBall_ne_top 0 h3R.le
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (3 * R))) :=
    isFiniteMeasure_restrict.2 hfin
  -- the slices of `u` are in `H¹(B_{3R})` for a.e. `t`, so `uψ ∈ H¹₀(B_{3R})`
  have hsl0 := PDE.Parabolic.Energy.ae_slice_memLp hbm u.memL2
  have hsl1 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hbm (u.gradMemL2 i)
  have hspace : ∀ x t, PDE.parSpaceGrad ψ (x, t) = gradient (fun x' => ψ (x', t)) x := by
    intro x t
    have h1 : PDE.parSpaceGrad ψ (x, t) = (fun _ : ℝ => (1 : ℝ)) t • PDE.spaceGradC1 ζc.toFun x :=
      PDE.Parabolic.WeakSlice.parSpaceGrad_prod (θ := fun _ : ℝ => (1 : ℝ))
        contDiff_const (ζc.smooth.of_le (by norm_num)) (x, t)
    rw [h1, one_smul]
    ext i
    simp only [PDE.spaceGradC1, gradient, coordinateDerivative, hψeq, one_mul, unitVector,
      PDE.basisVec]
  have hH : ∀ᵐ t ∂(volume.restrict (Ioo (ε / 2) (T + 1))),
      H01 (ball (0 : Vec d) (3 * R)) (fun x => u.toFun (x, t) * ψ (x, t))
        (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)) := by
    filter_upwards [hsl0, hsl1, u.sliceWeakGradient] with t h0 h1 h2
    have hm0 : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) (3 * R))) :=
      (memLp_indicator_iff_restrict hbm).1 h0
    have hm1 : ∀ i, MemLp (fun x => u.grad (x, t) i) 2
        (volume.restrict (ball (0 : Vec d) (3 * R))) :=
      fun i => (memLp_indicator_iff_restrict hbm).1 (h1 i)
    have hwg : HasWeakGradient (ball (0 : Vec d) (3 * R)) (fun x => u.toFun (x, t))
        (fun x => u.grad (x, t)) :=
      hasWeakGradient_of_pdeHasWeakGradientOn h2
        (IntegrableOn.locallyIntegrableOn (hm0.integrable one_le_two))
        (fun i => IntegrableOn.locallyIntegrableOn ((hm1 i).integrable one_le_two))
    have hηs : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ (x, t)) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => (1 : ℝ) * ζc.toFun x)
      exact contDiff_const.mul ζc.smooth
    have hηc : HasCompactSupport (fun x => ψ (x, t)) := by
      change HasCompactSupport (fun x : Vec d => (1 : ℝ) * ζc.toFun x)
      exact ζc.hasCompactSupport.mul_left
    have hηU : tsupport (fun x => ψ (x, t)) ⊆ ball (0 : Vec d) (3 * R) := by
      change tsupport (fun x : Vec d => (1 : ℝ) * ζc.toFun x) ⊆ _
      refine (tsupport_mul_subset_right).trans (ζc.tsupport_subset.trans ?_)
      rw [hball]
      exact PDE.euclideanBall_mono (by linarith) (by linarith)
    have key := h01_cutoff_mul_of_isOpen hbo hm0 hm1 hwg hηs hηc hηU
    have e1 : (fun x => u.toFun (x, t) * ψ (x, t)) = fun x => ψ (x, t) * u.toFun (x, t) := by
      funext x; ring
    have e2 : (fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • PDE.parSpaceGrad ψ (x, t)) =
        fun x => ψ (x, t) • u.grad (x, t) + u.toFun (x, t) • gradient (fun x' => ψ (x', t)) x := by
      funext x; rw [hspace]
    rw [e1, e2]
    exact key
  obtain ⟨T₀, hT₀sub, hT₀null, hE⟩ := lemma_E_4 d Λ a (3 * R) (ε / 2) (T + 1) u ψ univ hu
    isOpen_univ (subset_univ _) hψsmooth.contDiffOn hH (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨s, hsT, hs1, hs2⟩ := exists_mem_of_null_compl hT₀null (le_refl (ε / 2))
    (by linarith : ε / 2 < ε) (by linarith : ε ≤ T + 1)
  obtain ⟨t, htT, ht1, ht2⟩ := exists_mem_of_null_compl hT₀null (by linarith : ε / 2 ≤ T)
    (by linarith : T < T + 1) le_rfl
  have hst : s ≤ t := by linarith
  have hE' := hE s hsT t htT hst
  -- the values of `u` and of its gradient
  have huP : ∀ x ∈ ball (0 : Vec d) (3 * R), ∀ τ ∈ Icc (ε / 2) (T + 1),
      u.toFun (x, τ) = P τ x y ∧ u.grad (x, τ) = DxP τ x y := fun x hx τ hτ => hag (x, τ) ⟨hx, hτ⟩
  have hPle : ∀ τ, ε / 2 ≤ τ → ∀ x, P τ x y ^ 2 ≤ M * P τ x y := fun τ hτ x => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hM τ hτ x y) (hP.nonneg τ (by linarith) x y)
  have hψ01 : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z =>
    PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_nonneg_le_one (ε / 2) (T + 1) R hR0 z
  -- `½ ∫ (uψ)²(t) ≥ 0`
  have hAt : 0 ≤ ∫ x in ball (0 : Vec d) (3 * R), (u.toFun (x, t) * ψ (x, t)) ^ 2 :=
    setIntegral_nonneg hbm fun x _ => sq_nonneg _
  -- `∫ (uψ)²(s) ≤ M`
  have hAs : ∫ x in ball (0 : Vec d) (3 * R), (u.toFun (x, s) * ψ (x, s)) ^ 2 ≤ M := by
    calc _ ≤ ∫ x in ball (0 : Vec d) (3 * R), M * P s x y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
            ((integrable_green_slice hP (by linarith) y).integrableOn.const_mul M) ?_
          refine (ae_restrict_iff' hbm).2 (Eventually.of_forall fun x hx => ?_)
          show (u.toFun (x, s) * ψ (x, s)) ^ 2 ≤ M * P s x y
          rw [(huP x hx s ⟨by linarith, by linarith⟩).1, mul_pow]
          calc P s x y ^ 2 * ψ (x, s) ^ 2 ≤ P s x y ^ 2 * 1 := by
                gcongr
                exact pow_le_one₀ (hψ01 _).1 (hψ01 _).2
            _ ≤ M * P s x y := by rw [mul_one]; exact hPle s (by linarith) x
      _ ≤ ∫ x, M * P s x y := setIntegral_le_integral
          ((integrable_green_slice hP (by linarith) y).const_mul M)
          (Eventually.of_forall fun x => mul_nonneg hM0 (hP.nonneg s (by linarith) x y))
      _ = M := by rw [integral_const_mul, integral_green_slice hP (by linarith) y, mul_one]
  -- the right side
  have hstrip : ∫ z in (univ : Set (Vec d)) ×ˢ Ioc s t, P z.2 z.1 y = t - s := by
    have hnn : 0 ≤ᵐ[volume.restrict ((univ : Set (Vec d)) ×ˢ Ioc s t)]
        fun z : Vec d × ℝ => P z.2 z.1 y :=
      (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).2
        (Eventually.of_forall fun z hz => hP.nonneg _ (by linarith [hz.2.1]) _ _)
    have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => P z.2 z.1 y)
        (volume.restrict ((univ : Set (Vec d)) ×ˢ Ioc s t)) :=
      ((continuousOn_green_column hP y).mono (prod_mono subset_rfl fun τ hτ =>
        show (0 : ℝ) < τ by linarith [hτ.1])).aestronglyMeasurable
        (MeasurableSet.univ.prod measurableSet_Ioc)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas,
      lintegral_green_strip hP (by linarith) y, ENNReal.toReal_ofReal (by linarith)]
  have hstripI : IntegrableOn (fun z : Vec d × ℝ => P z.2 z.1 y)
      ((univ : Set (Vec d)) ×ˢ Ioc s t) := by
    refine ⟨((continuousOn_green_column hP y).mono (prod_mono subset_rfl fun τ hτ =>
        show (0 : ℝ) < τ by linarith [hτ.1])).aestronglyMeasurable
        (MeasurableSet.univ.prod measurableSet_Ioc), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff'
      (MeasurableSet.univ.prod measurableSet_Ioc)).2
        (Eventually.of_forall fun z hz => hP.nonneg _ (by linarith [hz.2.1]) _ _)),
      lintegral_green_strip hP (by linarith) y]
    exact ENNReal.ofReal_lt_top
  set S := ball (0 : Vec d) (3 * R) ×ˢ Ioc s t with hS
  have hSm : MeasurableSet S := hbm.prod measurableSet_Ioc
  have hB : ∫ z in S, u.toFun z ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ z) +
      ψ z * PDE.parTimeDeriv ψ z) ≤ C * M * (T + 1) := by
    have hg : IntegrableOn (fun z : Vec d × ℝ => C * M * P z.2 z.1 y) S :=
      (hstripI.mono_set (prod_mono (subset_univ _) subset_rfl)).const_mul (C * M)
    have hpt : ∀ z ∈ S, u.toFun z ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ z) +
        ψ z * PDE.parTimeDeriv ψ z) ≤ C * M * P z.2 z.1 y := by
      rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      have hτI : τ ∈ Icc (ε / 2) (T + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have htd : PDE.parTimeDeriv ψ (x, τ) = 0 :=
        PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_timeDeriv_eq_zero _ _ R hR0 x τ
      rw [(huP x hx τ hτI).1, htd, mul_zero, add_zero]
      have hg32 : PDE.vecEuclideanNorm (PDE.parSpaceGrad ψ (x, τ)) ≤ 32 / R :=
        PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_spatialGrad_bound
          (ε / 2) (T + 1) R hR0 x τ
      have hsq : euclideanSq (PDE.parSpaceGrad ψ (x, τ)) ≤ 1024 := by
        rw [euclideanSq_eq_vecNormSq]
        have h0 := PDE.vecEuclideanNorm_nonneg (PDE.parSpaceGrad ψ (x, τ))
        have h1 : PDE.vecNormSq (PDE.parSpaceGrad ψ (x, τ)) =
            PDE.vecEuclideanNorm (PDE.parSpaceGrad ψ (x, τ)) ^ 2 := by
          rw [PDE.vecEuclideanNorm, Real.sq_sqrt (PDE.vecNormSq_nonneg _)]
        have h32 : 32 / R ≤ 32 := div_le_self (by norm_num) hR
        rw [h1]
        nlinarith
      have hsq0 : 0 ≤ euclideanSq (PDE.parSpaceGrad ψ (x, τ)) := by
        rw [euclideanSq_eq_vecNormSq]; exact PDE.vecNormSq_nonneg _
      have hΛ : Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ)) ≤ C := by
        calc Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ))
            ≤ |Λ| / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ)) := by
              gcongr; exact le_abs_self Λ
          _ ≤ |Λ| / (1 - 1 / 4) * 1024 := by gcongr
          _ = C := by rw [hC]; ring
      have hP2 := hPle τ (by linarith [hτ.1]) x
      calc P τ x y ^ 2 * (Λ / (1 - 1 / 4) * euclideanSq (PDE.parSpaceGrad ψ (x, τ)))
          ≤ P τ x y ^ 2 * C := mul_le_mul_of_nonneg_left hΛ (sq_nonneg _)
        _ ≤ M * P τ x y * C := mul_le_mul_of_nonneg_right hP2 hC0
        _ = C * M * P τ x y := by ring
    calc _ ≤ ∫ z in S, C * M * P z.2 z.1 y := by
          by_cases hf : IntegrableOn (fun z => u.toFun z ^ 2 * (Λ / (1 - 1 / 4) *
              euclideanSq (PDE.parSpaceGrad ψ z) + ψ z * PDE.parTimeDeriv ψ z)) S
          · exact setIntegral_mono_on hf hg hSm hpt
          · rw [integral_undef hf]
            exact setIntegral_nonneg hSm fun z hz =>
              mul_nonneg (mul_nonneg hC0 hM0) (hP.nonneg _ (by linarith [hz.2.1]) _ _)
      _ ≤ ∫ z in (univ : Set (Vec d)) ×ˢ Ioc s t, C * M * P z.2 z.1 y :=
          setIntegral_mono_set (hstripI.const_mul (C * M))
            ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).2
              (Eventually.of_forall fun z hz =>
                mul_nonneg (mul_nonneg hC0 hM0) (hP.nonneg _ (by linarith [hz.2.1]) _ _)))
            (Eventually.of_forall (prod_mono (subset_univ _) subset_rfl))
      _ = C * M * (t - s) := by rw [integral_const_mul, hstrip]
      _ ≤ C * M * (T + 1) := by
          gcongr
          linarith
  -- the energy term
  have hGint : IntegrableOn (fun z => euclideanSq (u.grad z) * ψ z ^ 2) S := by
    have hsq : ∀ i, IntegrableOn (fun z => u.grad z i ^ 2) S := fun i =>
      IntegrableOn.mono_set ((memLp_two_iff_integrable_sq (u.gradMemL2 i).aestronglyMeasurable).1
        (u.gradMemL2 i)) (prod_mono subset_rfl fun τ hτ =>
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hsum : IntegrableOn (fun z => euclideanSq (u.grad z)) S := by
      have := integrable_finsetSum (s := Finset.univ) (fun i _ => hsq i)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp [euclideanSq, dot, sq]
    refine hsum.mono' (hsum.aestronglyMeasurable.mul
      ((hψsmooth.continuous.pow 2).aestronglyMeasurable)) (Eventually.of_forall fun z => ?_)
    have h0 : 0 ≤ euclideanSq (u.grad z) := by
      rw [euclideanSq_eq_vecNormSq]; exact PDE.vecNormSq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    calc euclideanSq (u.grad z) * ψ z ^ 2 ≤ euclideanSq (u.grad z) * 1 := by
          gcongr; exact pow_le_one₀ (hψ01 z).1 (hψ01 z).2
      _ = euclideanSq (u.grad z) := mul_one _
  have hG : ∫ z in S, euclideanSq (u.grad z) * ψ z ^ 2 ≤ 4 * (M + C * M * (T + 1)) := by
    linarith
  calc ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc ε T, ENNReal.ofReal (euclideanSq (DxP z.2 z.1 y))
      ≤ ∫⁻ z in ball (0 : Vec d) R ×ˢ Icc ε T,
          ENNReal.ofReal (euclideanSq (u.grad z) * ψ z ^ 2) := by
        refine setLIntegral_mono' ((measurableSet_ball' 0 R).prod measurableSet_Icc) ?_
        rintro ⟨x, τ⟩ ⟨hx, hτ⟩
        have hxe : x ∈ PDE.euclideanBall 0 R := by rwa [← ball_eq_euclideanBall 0 hR0]
        have hx3 : x ∈ ball (0 : Vec d) (3 * R) := by
          rw [hball]; exact PDE.euclideanBall_mono hR0.le (by linarith) hxe
        have h1 : ψ (x, τ) = 1 :=
          PDE.Parabolic.Cauchy.Energy.cauchyParabolicCutoff_eq_one _ _ R hR0 hxe
        rw [(huP x hx3 τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).2, h1, one_pow, mul_one]
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (euclideanSq (u.grad z) * ψ z ^ 2) := by
        refine lintegral_mono_set (prod_mono ?_ ?_)
        · rw [hball, ball_eq_euclideanBall 0 hR0]
          exact PDE.euclideanBall_mono hR0.le (by linarith)
        · intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    _ = ENNReal.ofReal (∫ z in S, euclideanSq (u.grad z) * ψ z ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall fun z =>
          mul_nonneg (by rw [euclideanSq_eq_vecNormSq]; exact PDE.vecNormSq_nonneg _)
            (sq_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hG

end EnergyBound

section Global

variable {Λ : ℝ} {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- A bounded set of `ℝ^d` lies in a ball `B_{n+1}`. -/
theorem exists_nat_subset_ball {s : Set (Vec d)} (hs : Bornology.IsBounded s) :
    ∃ n : ℕ, s ⊆ ball (0 : Vec d) (n + 1) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (d * max R 0)
  refine ⟨n, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_mul_norm x
  have : (d : ℝ) * ‖x‖ ≤ d * max R 0 := mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg d)
  linarith

/-- The balls `B_{n+1}` exhaust `ℝ^d`. -/
theorem iUnion_ball_nat_succ_zero : (⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1)) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (x - 0))
  exact ⟨n, show euclideanNorm (x - 0) < (n : ℝ) + 1 by linarith⟩

/-- The balls `B_r` increase with `r`. -/
theorem ball_zero_mono {r R : ℝ} (h : r ≤ R) : ball (0 : Vec d) r ⊆ ball (0 : Vec d) R :=
  fun _ hp => lt_of_lt_of_le hp h

/-- The mass of `P(·, ·, y)` on `ℝ^d × J` is `|J|` for a measurable `J ⊆ (0, ∞)`. -/
theorem lintegral_green_prod {a : CoefficientField d Λ}
    (hP : IsParabolicGreenFunction a P DxP DyP) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJ0 : J ⊆ Ioi 0) (y : Vec d) :
    ∫⁻ z in (univ : Set (Vec d)) ×ˢ J, ENNReal.ofReal (P z.2 z.1 y) = volume J := by
  have hm : AEMeasurable (fun z : Vec d × ℝ => ENNReal.ofReal (P z.2 z.1 y))
      (volume.restrict ((univ : Set (Vec d)) ×ˢ J)) :=
    (((continuousOn_green_column hP y).mono (prod_mono subset_rfl hJ0)).aemeasurable
      (MeasurableSet.univ.prod hJ)).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  rw [lintegral_prod_symm _ hm, setLIntegral_congr_fun hJ
    (fun τ hτ => lintegral_green_slice hP (hJ0 hτ) y)]
  simp

/-- `P(ε, ·, y) ∈ L²(ℝ^d)`. -/
theorem memLp_green_slice (hd : 0 < d) {a : CoefficientField d Λ}
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε : ℝ} (hε : 0 < ε) (y : Vec d) :
    MemLp (fun x => P ε x y) 2 volume := by
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hε
  exact memLp_two_of_bound (integrable_green_slice hP hε y) (fun x => hP.nonneg ε hε x y)
    (fun x => hM ε le_rfl x y)

/-- `P(·, ·, y) ∈ L²(ℝ^d × [ε, T])`: `P² ≤ M P` (Step A) and the mass. -/
theorem memLp_green_column (hd : 0 < d) {a : CoefficientField d Λ}
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε T : ℝ} (hε : 0 < ε) (y : Vec d) :
    MemLp (fun z : Vec d × ℝ => P z.2 z.1 y) 2
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hε
  have hS : MeasurableSet ((univ : Set (Vec d)) ×ˢ Icc ε T) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hJ0 : Icc ε T ⊆ Ioi 0 := fun τ hτ => show (0 : ℝ) < τ from hε.trans_le hτ.1
  have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => P z.2 z.1 y)
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) :=
    ((continuousOn_green_column hP y).mono (prod_mono subset_rfl hJ0)).aestronglyMeasurable hS
  have hint : Integrable (fun z : Vec d × ℝ => P z.2 z.1 y)
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' hS).2
      (Eventually.of_forall fun z hz => hP.nonneg _ (hε.trans_le hz.2.1) _ _)),
      lintegral_green_prod hP measurableSet_Icc hJ0 y, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hint.const_mul M).mono' (hmeas.pow 2)
    ((ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => ?_))
  have h0 := hP.nonneg _ (hε.trans_le hz.2.1) z.1 y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM _ hz.2.1 _ _) h0

/-- `∇ₓP(·, ·, y) ∈ L²(ℝ^d × [ε, T])`: measurability from the pieces on the balls `B_{n+1}`,
the bound from Step B (`exists_green_energy_bound`) by monotone convergence. -/
theorem memLp_green_grad_column (hd : 0 < d) (a : CoefficientField d Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (y : Vec d) (i : Fin d) :
    MemLp (fun z : Vec d × ℝ => DxP z.2 z.1 y i) 2
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
  have hU : (univ : Set (Vec d)) ×ˢ Icc ε T = ⋃ n : ℕ, ball (0 : Vec d) (n + 1) ×ˢ Icc ε T := by
    rw [← iUnion_prod_const, iUnion_ball_nat_succ_zero]
  have hmeas : AEStronglyMeasurable (fun z : Vec d × ℝ => DxP z.2 z.1 y i)
      (volume.restrict ((univ : Set (Vec d)) ×ˢ Icc ε T)) := by
    rw [hU, aestronglyMeasurable_iUnion_iff]
    intro n
    obtain ⟨u, hag, -⟩ := hP.solves_fst y (n + 1) (by positivity) ε T hε hεT
    refine (u.gradMemL2 i).aestronglyMeasurable.congr ?_
    exact (ae_restrict_iff' ((measurableSet_ball' 0 _).prod measurableSet_Icc)).2
      (Eventually.of_forall fun z hz => by simp only [(hag z hz).2])
  obtain ⟨K, hK⟩ := exists_green_energy_bound hd a hP hε hεT y
  rw [memLp_two_iff_integrable_sq hmeas]
  refine ⟨hmeas.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
  have hdir : Directed (· ⊆ ·) (fun n : ℕ => ball (0 : Vec d) (n + 1) ×ˢ Icc ε T) :=
    Monotone.directed_le fun m n hmn => prod_mono (ball_zero_mono (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith)) subset_rfl
  calc ∫⁻ z in (univ : Set (Vec d)) ×ˢ Icc ε T, ENNReal.ofReal (DxP z.2 z.1 y i ^ 2)
      ≤ ∫⁻ z in (univ : Set (Vec d)) ×ˢ Icc ε T, ENNReal.ofReal (euclideanSq (DxP z.2 z.1 y)) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (sq_apply_le_euclideanSq _ i)
    _ = ⨆ n : ℕ, ∫⁻ z in ball (0 : Vec d) (n + 1) ×ˢ Icc ε T,
          ENNReal.ofReal (euclideanSq (DxP z.2 z.1 y)) := by
        rw [hU, setLIntegral_iUnion_of_directed _ hdir]
    _ ≤ ENNReal.ofReal K := iSup_le fun n => hK _ (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- An integral over `ℝ^d` of a function vanishing off a set `K ⊆ B` is the integral over `B`. -/
theorem integral_univ_eq_setIntegral_of_zero_off {B K : Set (Vec d)} (hK : MeasurableSet K)
    (hKB : K ⊆ B) {F : Vec d → ℝ} (hF : ∀ x, x ∉ K → F x = 0) :
    ∫ x in univ, F x = ∫ x in B, F x :=
  (PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (subset_univ B) hK hKB hF).symm

/-- The slices of `P(·, ·, y)` have the weak gradient `∇ₓP(·, ·, y)` on `ℝ^d` for a.e.
`t ∈ [ε, T]`: on each ball from the pieces, and a test function is supported in a ball. -/
theorem ae_hasWeakGradientOn_green_column (a : CoefficientField d Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (y : Vec d) :
    ∀ᵐ t ∂(volume.restrict (Icc ε T)),
      PDE.HasWeakGradientOn (univ : Set (Vec d))
        (PDE.parSlice (fun z : Vec d × ℝ => P z.2 z.1 y) t)
        (PDE.parSlice (fun z : Vec d × ℝ => DxP z.2 z.1 y) t) := by
  choose u hag _ using fun n : ℕ =>
    hP.solves_fst y ((n : ℝ) + 1) (by positivity) ε T hε hεT
  have hn : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Icc ε T)),
      PDE.HasWeakGradientOn (ball (0 : Vec d) (n + 1)) (PDE.parSlice (u n).toFun t)
        (PDE.parSlice (u n).grad t) := fun n => (u n).sliceWeakGradient
  filter_upwards [ae_all_iff.2 hn, ae_restrict_mem measurableSet_Icc] with t ht htI
  intro i φ hφ hφc _
  obtain ⟨n, hsub⟩ := exists_nat_subset_ball hφc.isCompact.isBounded
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have hval : ∀ x ∈ ball (0 : Vec d) (n + 1),
      (u n).toFun (x, t) = P t x y ∧ (u n).grad (x, t) = DxP t x y :=
    fun x hx => hag n (x, t) ⟨hx, htI⟩
  have h1 := ht n i φ hφ hφc hsub
  have hd0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  rw [integral_univ_eq_setIntegral_of_zero_off hKm hsub (fun x hx => by
      simp [hd0 x hx]),
    integral_univ_eq_setIntegral_of_zero_off hKm hsub (fun x hx => by
      simp only [hφ0 x hx, mul_zero])]
  have e1 : ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice (fun z : Vec d × ℝ => P z.2 z.1 y) t x *
      (fderiv ℝ φ x) (PDE.basisVec i) =
      ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice (u n).toFun t x *
      (fderiv ℝ φ x) (PDE.basisVec i) :=
    setIntegral_congr_fun (measurableSet_ball' 0 _) fun x hx => by
      simp only [PDE.parSlice, (hval x hx).1]
  have e2 : ∫ x in ball (0 : Vec d) (n + 1),
      PDE.parSlice (fun z : Vec d × ℝ => DxP z.2 z.1 y) t x i * φ x =
      ∫ x in ball (0 : Vec d) (n + 1), PDE.parSlice (u n).grad t x i * φ x :=
    setIntegral_congr_fun (measurableSet_ball' 0 _) fun x hx => by
      simp only [PDE.parSlice, (hval x hx).2]
  rw [e1, e2]
  exact h1

/-- **Step B: `P(·, ·, y)` on `ℝ^d × [ε, T]` as a function of `H¹_par`.** -/
def greenColumnParH1 (hd : 0 < d) (a : CoefficientField d Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (y : Vec d) : PDE.ParH1Function (univ : Set (Vec d)) (Icc ε T) where
  toFun z := P z.2 z.1 y
  grad z := DxP z.2 z.1 y
  memL2 := memLp_green_column hd hP hε y
  gradMemL2 i := memLp_green_grad_column hd a hP hε hεT y i
  sliceWeakGradient := ae_hasWeakGradientOn_green_column a hP hε hεT y
  sliceL2loc t ht K hK _ := by
    obtain ⟨M, hM⟩ := exists_green_le hd a hP hε
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact MemLp.of_bound (continuous_green_slice hP (hε.trans_le ht.1) y).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        show ‖P t x y‖ ≤ M
        rw [Real.norm_eq_abs, abs_of_nonneg (hP.nonneg t (hε.trans_le ht.1) x y)]
        exact hM t ht.1 x y)
  weakCont ψ hψ := by
    obtain ⟨M, hM⟩ := exists_green_le hd a hP hε
    obtain ⟨hψ2, K, hK, -, hψ0⟩ := hψ
    have hK2 : MemLp ψ 2 (volume.restrict K) := by
      have h := hψ2.restrict K
      rwa [PDE.volumeOn, Measure.restrict_restrict hK.measurableSet, inter_univ] at h
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hψK : IntegrableOn ψ K := hK2.integrable one_le_two
    have hψint : Integrable ψ :=
      (integrableOn_iff_integrable_of_support_subset fun x hx => by
        by_contra h; exact hx (hψ0 x h)).1 hψK
    simp only [Measure.restrict_univ]
    refine continuousOn_of_dominated (bound := fun x => M * |ψ x|)
      (fun t ht => (continuous_green_slice hP (hε.trans_le ht.1) y).aestronglyMeasurable.mul
        hψint.aestronglyMeasurable)
      (fun t ht => Eventually.of_forall fun x => ?_) (hψint.abs.const_mul M)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP.nonneg t (hε.trans_le ht.1) x y)]
      exact mul_le_mul_of_nonneg_right (hM t ht.1 x y) (abs_nonneg _)
    · have h1 : ContinuousOn (fun t : ℝ => P t x y) (Icc ε T) :=
        hP.continuousOn.comp (f := fun t : ℝ => (t, x, y))
          (continuous_id.prodMk continuous_const).continuousOn
          (fun t (ht : t ∈ Icc ε T) => ⟨show (0 : ℝ) < t from hε.trans_le ht.1, mem_univ _⟩)
      exact h1.mul continuousOn_const

/-- The integrand of the weak formulation of the library vanishes off the support of `φ`. -/
theorem parWeakIntegrand_eq_zero_of_notMem_tsupport (A : PDE.ParCoeffField d) {U : Set (Vec d)}
    {I : Set ℝ} (u : PDE.ParH1Function U I) {φ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hz : z ∉ tsupport φ) : PDE.parWeakIntegrand A u φ z = 0 := by
  have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  simp [PDE.parWeakIntegrand, PDE.parTimeDeriv, PDE.parSpaceGrad, h0, PDE.vecDot]

/-- **Step B: `P(·, ·, y)` solves the Cauchy problem on `ℝ^d × [ε, T]` with datum
`P(ε, ·, y)`**: a test function is supported in some `B_{n+1} × (ε, T)`, where the piece of
(E.1) is a weak solution. -/
theorem isCauchySolution_greenColumn (hd : 0 < d) (a : CoefficientField d Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (y : Vec d) :
    PDE.IsCauchySolution (fun z : Vec d × ℝ => a z.1) ε T (fun x => P ε x y)
      (greenColumnParH1 hd a hP hε hεT y) := by
  refine ⟨fun φ => ?_, Eventually.of_forall fun x => rfl⟩
  have hKc : IsCompact (tsupport φ.toFun) := φ.hasCompactSupport.isCompact
  obtain ⟨n, hsub⟩ := exists_nat_subset_ball (hKc.image continuous_fst).isBounded
  have hsupp : tsupport φ.toFun ⊆ ball (0 : Vec d) (n + 1) ×ˢ interior (Icc ε T) :=
    fun z hz => ⟨hsub ⟨z, hz, rfl⟩, (φ.tsupport_subset hz).2⟩
  obtain ⟨u, hag, hsol⟩ := hP.solves_fst y ((n : ℝ) + 1) (by positivity) ε T hε hεT
  have hw := isParabolicWeakSolution_of_isParabolicSolution a hsol
  obtain ⟨hI, h0⟩ := hw ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hsupp⟩
  have hBm : MeasurableSet (ball (0 : Vec d) (n + 1) ×ˢ Icc ε T) :=
    (measurableSet_ball' 0 _).prod measurableSet_Icc
  have heq : ∀ z ∈ ball (0 : Vec d) (n + 1) ×ˢ Icc ε T,
      PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) u φ.toFun z =
      PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) (greenColumnParH1 hd a hP hε hεT y)
        φ.toFun z := fun z hz => by
    simp only [PDE.parWeakIntegrand, (hag z hz).1, (hag z hz).2]
    rfl
  have hKB : tsupport φ.toFun ⊆ ball (0 : Vec d) (n + 1) ×ˢ Icc ε T :=
    hsupp.trans (prod_mono subset_rfl interior_subset)
  have hI' : IntegrableOn (PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
      (greenColumnParH1 hd a hP hε hεT y) φ.toFun) (ball (0 : Vec d) (n + 1) ×ˢ Icc ε T) :=
    hI.congr_fun heq hBm
  refine ⟨hI'.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz => parWeakIntegrand_eq_zero_of_notMem_tsupport _ _ fun h => hz.2 (hKB h), ?_⟩
  rw [← PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off'
    (prod_mono (subset_univ _) subset_rfl) (isClosed_tsupport _).measurableSet hKB
    (fun z hz => parWeakIntegrand_eq_zero_of_notMem_tsupport _ _ hz),
    ← setIntegral_congr_fun hBm heq]
  exact h0

end Global

section Uniqueness

variable {Λ : ℝ}

/-- **Step C: the duality and the initial traces.** For `d > 0` two Green functions agree at
`t > 0`: the duality of the Cauchy solutions `P'(·, ·, y)` and `P(·, ·, x)` on `[ε, t]` gives
`∫ P(ε, z, x) P'(t, z, y) dz = ∫ P'(ε, z, y) P(t, z, x) dz`, and as `ε ↓ 0` the initial traces
(E.1) give `P'(t, x, y) = P(t, y, x) = P(t, x, y)` (E.3). -/
theorem green_eq_of_pos_dim (hd : 0 < d) (a : CoefficientField d Λ)
    {P P' : ℝ → Vec d → Vec d → ℝ} {DxP DyP DxP' DyP' : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hP' : IsParabolicGreenFunction a P' DxP' DyP')
    {t : ℝ} (ht : 0 < t) (x y : Vec d) : P t x y = P' t x y := by
  have hadj : ∀ c, PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) c = fun z => a z.1 := by
    intro c; funext z; exact a.symmetric z.1
  obtain ⟨M, hM⟩ := exists_green_le hd a hP ht
  obtain ⟨M', hM'⟩ := exists_green_le hd a hP' ht
  have hdual : ∀ ε ∈ Ioo 0 t,
      ∫ z, P ε z x * P' t z y = ∫ z, P' ε z y * P t z x := by
    rintro ε ⟨hε, hεt⟩
    have ha := isParabolicCoeff_coefficientField a univ (Icc ε t)
    have hu := isCauchySolution_greenColumn hd a hP' hε hεt y
    have hw : PDE.IsCauchySolution (PDE.parAdjCoeff (fun z : Vec d × ℝ => a z.1) (ε + t)) ε t
        (fun z => P ε z x) (greenColumnParH1 hd a hP hε hεt x) := by
      rw [hadj]; exact isCauchySolution_greenColumn hd a hP hε hεt x
    exact (PDE.Ch5NashCauchyDualityProof.result d 1 (max Λ 1) _ ε t hεt ha
      (fun z => P' ε z y) (fun z => P ε z x) (memLp_green_slice hd hP' hε y)
      (memLp_green_slice hd hP hε x) _ hu _ hw).2.2
  have hL : Tendsto (fun ε => ∫ z, P ε z x * P' t z y) (𝓝[>] 0) (𝓝 (P' t x y)) :=
    tendsto_integral_mul_of_hasInitialDirac (v := fun z => P z.2 z.1 x) (hP.initial_fst x)
      (fun s hs z => hP.nonneg s hs z x) (fun s hs => continuous_green_slice hP hs x)
      (fun s hs => lintegral_green_slice hP hs x) (continuous_green_slice hP' ht y)
      (K := M') fun z => by
        rw [abs_of_nonneg (hP'.nonneg t ht z y)]; exact hM' t le_rfl z y
  have hR : Tendsto (fun ε => ∫ z, P' ε z y * P t z x) (𝓝[>] 0) (𝓝 (P t y x)) :=
    tendsto_integral_mul_of_hasInitialDirac (v := fun z => P' z.2 z.1 y) (hP'.initial_fst y)
      (fun s hs z => hP'.nonneg s hs z y) (fun s hs => continuous_green_slice hP' hs y)
      (fun s hs => lintegral_green_slice hP' hs y) (continuous_green_slice hP ht x)
      (K := M) fun z => by
        rw [abs_of_nonneg (hP.nonneg t ht z x)]; exact hM t le_rfl z x
  have hL' : Tendsto (fun ε => ∫ z, P' ε z y * P t z x) (𝓝[>] 0) (𝓝 (P' t x y)) :=
    hL.congr' (eventually_of_mem (Ioo_mem_nhdsGT ht) hdual)
  rw [hP.symm t ht x y]
  exact tendsto_nhds_unique hR hL'

/-- In dimension `0`, `ℝ^0` is a point of measure `1`, so the mass (E.4) gives `P = 1`. -/
theorem green_eq_one_of_dim_zero {a : CoefficientField 0 Λ} {P : ℝ → Vec 0 → Vec 0 → ℝ}
    {DxP DyP : ℝ → Vec 0 → Vec 0 → Vec 0} (hP : IsParabolicGreenFunction a P DxP DyP)
    {t : ℝ} (ht : 0 < t) (x y : Vec 0) : P t x y = 1 := by
  have h := hP.mass_fst t ht y
  have hvol : (volume : Measure (Vec 0)) univ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]; simp
  rw [lintegral_unique, hvol, mul_one] at h
  obtain ⟨z, hz⟩ : ∃ z : Vec 0, ENNReal.ofReal |P t z y| = 1 := ⟨_, h⟩
  rw [Subsingleton.elim z x, abs_of_nonneg (hP.nonneg t ht x y), ENNReal.ofReal_eq_one] at hz
  exact hz

end Uniqueness

end QSH
