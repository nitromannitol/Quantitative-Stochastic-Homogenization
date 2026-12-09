import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import EllipticRegularity.Parabolic.Nash.LocalHarnackProof
import EllipticRegularity.Parabolic.NashLower.Restrict
import EllipticRegularity.Parabolic.Nash.CauchyDualityProof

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

end QSH
