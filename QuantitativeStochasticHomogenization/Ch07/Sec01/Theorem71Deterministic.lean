import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76
import QuantitativeStochasticHomogenization.Ch07.Sec01.MaximalMollified

/-!
# Section 7.1: Theorem 7.1, the deterministic forms of (7.4) and (7.5)

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.1, the proof of Theorem 7.1 after Lemma 7.6.

Let `ρ > 0` be 2-Lipschitz, with the Lipschitz estimate of Theorem 3.3 above `ρ`, and let `u` solve
`-∇·(a∇u) = ∇·F` in `B_1`.

* `theorem_7_1_maximal` ((7.4)): Lemma 7.6 (`lemma_7_6`) and the strong `(p/2, p/2)` estimate
  `‖M_ρ(1_{B_1}|F|²)‖_{L̲^{p/2}(B_1)} ≤ C ‖ζ_ρ ∗ 1_{B_1}|F|²‖_{L̲^{p/2}(B_1)}`
  (`exists_normalizedLqNorm_coarsenedMaximalFunction_le`, from Lemma D.4).
* `theorem_7_1_mollified` ((7.5)), for `0 < ε ≤ ρ`: the pointwise bound
  `ζ_ε ∗ f ≤ C M_ε f ≤ C (ρ/ε)^d M_ρ f` with `f = 1_{B_1}|∇u|²`, Hölder's inequality on `B_{1/2}` with
  the exponents `q/2`, `m` and `p/2` (`1/m = 2/q - 2/p`), Lemma 7.6, then `M_ρ ≤ M_ε` (as `ε ≤ ρ`)
  and the strong estimate with the constant scale `ε` for `1_{B_1}|F|²`. Erratum E-g: the Hölder
  step puts the factor `‖(ρ/ε)^d‖_{L̲^m(B_{1/2})}` on both terms of (7.5), not only on the second.
* `theorem_7_1_mollified_two` ((7.5) at `p = q = 2`): by Fubini, `∫ ζ_ε ∗ f = ∫ f`, so
  `‖ζ_ε ∗ 1_{B_1}|∇u|²‖_{L̲¹(B_{1/2})} ≤ C(d) ‖∇u‖²_{L̲²(B_1)}`.

The normalized norms are those of `normalizedLqNorm`; `normalizedLqNorm_mono`,
`normalizedLqNorm_const_mul` and `normalizedLqNorm_mul_le` (Hölder's inequality with three exponents)
are the elementary facts used on them.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts on the normalized norms -/

/-- Monotonicity of `normalizedLqNorm` in the function. -/
theorem normalizedLqNorm_mono {U : Set (Vec d)} {q : ℝ} (hq : 0 < q) {h h' : Vec d → ℝ≥0∞}
    (hh : ∀ x, h x ≤ h' x) : normalizedLqNorm U q h ≤ normalizedLqNorm U q h' := by
  unfold normalizedLqNorm
  exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
    (lintegral_mono fun x => ENNReal.rpow_le_rpow (hh x) hq.le)) (by positivity)

/-- Homogeneity of `normalizedLqNorm`: `‖c h‖_{L̲^q(U)} = c ‖h‖_{L̲^q(U)}` for `c < ∞`. -/
theorem normalizedLqNorm_const_mul {U : Set (Vec d)} {q : ℝ} (hq : 0 < q) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : Vec d → ℝ≥0∞) :
    normalizedLqNorm U q (fun x => c * h x) = c * normalizedLqNorm U q h := by
  unfold normalizedLqNorm
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc), mul_left_comm,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- **Hölder's inequality for the normalized norms**: for `0 < r < s` and `1/r = 1/s + 1/t`,
`‖h k‖_{L̲^r(U)} ≤ ‖h‖_{L̲^s(U)} ‖k‖_{L̲^t(U)}` on a set of finite positive measure. -/
theorem normalizedLqNorm_mul_le {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {r s t : ℝ} (hr : 0 < r) (hrs : r < s) (hrst : 1 / r = 1 / s + 1 / t)
    {h k : Vec d → ℝ≥0∞} (hh : AEMeasurable h (volume.restrict U))
    (hk : AEMeasurable k (volume.restrict U)) :
    normalizedLqNorm U r (fun x => h x * k x) ≤
      normalizedLqNorm U s h * normalizedLqNorm U t k := by
  have hs : 0 < s := hr.trans hrs
  have ht : 0 < t := by
    have h1 : 1 / s < 1 / r := one_div_lt_one_div_of_lt hr hrs
    have h2 : 0 < 1 / t := by linarith
    exact one_div_pos.1 h2
  have ha0 : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hUt
  have hat : (volume U)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hU0
  have hsplit : (volume U)⁻¹ ^ (1 / r) = (volume U)⁻¹ ^ (1 / s) * (volume U)⁻¹ ^ (1 / t) := by
    rw [← ENNReal.rpow_add _ _ ha0 hat, ← hrst]
  have hHold : (∫⁻ x in U, (h x * k x) ^ r) ^ (1 / r) ≤
      (∫⁻ x in U, h x ^ s) ^ (1 / s) * (∫⁻ x in U, k x ^ t) ^ (1 / t) := by
    simpa only [Pi.mul_apply] using
      ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hr hrs hrst (volume.restrict U) hh hk
  unfold normalizedLqNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / s),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / t), hsplit]
  calc (volume U)⁻¹ ^ (1 / s) * (volume U)⁻¹ ^ (1 / t) *
        (∫⁻ x in U, (h x * k x) ^ r) ^ (1 / r)
      ≤ (volume U)⁻¹ ^ (1 / s) * (volume U)⁻¹ ^ (1 / t) *
          ((∫⁻ x in U, h x ^ s) ^ (1 / s) * (∫⁻ x in U, k x ^ t) ^ (1 / t)) :=
        mul_le_mul' le_rfl hHold
    _ = _ := by ring

/-- `a + c b ≤ (1 + c) (a + b)` in `[0, ∞]`. -/
private theorem add_mul_le_one_add_mul (a b c : ℝ≥0∞) : a + c * b ≤ (1 + c) * (a + b) :=
  calc a + c * b ≤ (a + b) + c * (a + b) := add_le_add le_self_add (mul_le_mul' le_rfl le_add_self)
    _ = (1 + c) * (a + b) := by ring

/-- The strong estimate for `1_{B_1}|F|²` with the scale `ρ`, in the form used for (7.4) and (7.5). -/
private theorem normalizedLqNorm_maximal_indicatorSqNorm_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → ∀ F : Vec d → Vec d,
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball (0 : Vec d) 1))) →
      normalizedLqNorm (ball (0 : Vec d) 1) q
          (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F)) ≤
        ENNReal.ofReal C * normalizedLqNorm (ball (0 : Vec d) 1) q
          (fun x => ENNReal.ofReal
            (variableMollifierConv ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x)) := by
  obtain ⟨C, hC, hM⟩ := exists_normalizedLqNorm_coarsenedMaximalFunction_le (d := d) hq
  refine ⟨C, hC, fun ρ hρ0 hρL F hF => hM ρ _ hρ0 hρL (indicatorSqNorm_nonneg _ F) ?_
    (integrable_indicatorSqNorm hF)⟩
  intro y hy
  exact Set.indicator_of_notMem hy _

/-! ## (7.4) -/

/-- ROUTE DEVIATION (erratum E-f): AKM 17209 prints `p ∈ [2, ∞)`; (7.4) at `p = 2` does not hold
with a constant independent of the scale (the example `a = I`, `F = ε^{-d/2} 1_{B_ε} e_1` in
CORRESPONDENCE.md, Section 7.1), and the proof goes through Lemma 7.6, which needs `p > 2`. Here
`p ∈ (2, ∞)`.

Difference of form (forced): the deterministic form of the approved statement, with a positive
2-Lipschitz scale `ρ` above which the Lipschitz estimate holds (`LipschitzEstimateAbove`) in place of
the random scale `εX(·/ε)` and Theorem 3.3.

**Theorem 7.1, (7.4)**, deterministic form: Lemma 7.6 and the strong `(p/2, p/2)` estimate
`‖M_ρ(1_{B_1}|F|²)‖_{L̲^{p/2}(B_1)} ≤ C ‖ζ_ρ ∗ 1_{B_1}|F|²‖_{L̲^{p/2}(B_1)}` (Lemma D.4). -/
theorem theorem_7_1_maximal : theorem_7_1_maximal_statement := by
  intro d Λ CL p hd hΛ hCL hp
  obtain ⟨C₆, hC₆, h76⟩ := lemma_7_6 d Λ CL p hd hΛ hCL hp
  obtain ⟨CM, hCM, hM⟩ := normalizedLqNorm_maximal_indicatorSqNorm_le (d := d)
    (q := p / 2) (by linarith)
  refine ⟨C₆ * (1 + CM), by positivity, ?_⟩
  intro a ρ hρ0 hρL hLip u g F hsol
  set A := (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2
  set B := normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
    (fun x => ENNReal.ofReal
      (variableMollifierConv ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x))
  calc _ ≤ ENNReal.ofReal C₆ * (A + normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F))) :=
        h76 a ρ hρ0 hρL hLip u g F hsol
    _ ≤ ENNReal.ofReal C₆ * (A + ENNReal.ofReal CM * B) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (hM ρ hρ0 hρL F hsol.2.1))
    _ ≤ ENNReal.ofReal C₆ * ((1 + ENNReal.ofReal CM) * (A + B)) :=
        mul_le_mul' le_rfl (add_mul_le_one_add_mul A B _)
    _ = ENNReal.ofReal (C₆ * (1 + CM)) * (A + B) := by
        rw [ENNReal.ofReal_mul hC₆.le, ENNReal.ofReal_add zero_le_one hCM.le, ENNReal.ofReal_one,
          mul_assoc]

/-! ## (7.5) -/

/-- ROUTE DEVIATION (erratum E-g): (7.5) (AKM 17227-17234) is printed with the constant `C` on
`‖∇u^ε‖²_{L̲²(B_1)}` and the random factor on the second term only; the Hölder display of the proof
(AKM 17859-17865) puts the factor `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` on the whole right side of (7.18),
including `‖∇u^ε‖²`. Here the factor `Z = ‖(ρ/ε)^d‖_{L̲^m(B_{1/2})}` multiplies both terms.

Difference of form (forced): the deterministic form of the approved statement, with a positive
2-Lipschitz scale `ρ ≥ ε` above which the Lipschitz estimate holds (`LipschitzEstimateAbove`) in
place of the random scale `εX(·/ε)` and Theorem 3.3.

**Theorem 7.1, (7.5)**, deterministic form, with the factor
`Z = ‖(ρ/ε)^d‖_{L̲^m(B_{1/2})}`, `1/m = 2/q - 2/p`, on both terms. The book's proof: the pointwise
bound `ζ_ε ∗ f ≤ C M_ε f ≤ C (ρ/ε)^d M_ρ f` for `f = 1_{B_1}|∇u|²` and `ε ≤ ρ`, Hölder's inequality on
`B_{1/2}` with the exponents `q/2`, `m`, `p/2`, Lemma 7.6, then `M_ρ ≤ M_ε` and the strong estimate
for `M_ε(1_{B_1}|F|²)` with the constant scale `ε`. -/
theorem theorem_7_1_mollified : theorem_7_1_mollified_statement := by
  intro d Λ CL p q hd hΛ hCL hq hqp
  have hp : 2 < p := lt_of_le_of_lt hq hqp
  have hq0 : 0 < q := by linarith
  have hpq : 0 < p - q := by linarith
  obtain ⟨C₆, hC₆, h76⟩ := lemma_7_6 d Λ CL p hd hΛ hCL hp
  obtain ⟨CM, hCM, hM⟩ := normalizedLqNorm_maximal_indicatorSqNorm_le (d := d)
    (q := p / 2) (by linarith)
  obtain ⟨C₁, hC₁, hζ⟩ := exists_ofReal_mollifierConv_le_coarsenedMaximalFunction (d := d)
  refine ⟨C₁ * C₆ * (1 + CM), by positivity, ?_⟩
  intro a ρ hρ0 hρL hLip ε hε hε2 hερ u g F hsol
  have hcont : Continuous ρ := continuous_of_lipschitz_two hρL
  set fg := indicatorSqNorm (ball (0 : Vec d) 1) g
  set fF := indicatorSqNorm (ball (0 : Vec d) 1) F
  set m : ℝ := p * q / (2 * (p - q)) with hm
  set Z : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal ((ρ x / ε) ^ d) with hZ
  set Mg := coarsenedMaximalFunction ρ fg
  set A := (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2
  set B := normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
    (fun x => ENNReal.ofReal (mollifierConv ε fF x))
  -- the pointwise bound `ζ_ε ∗ f ≤ C M_ε f ≤ C (ρ/ε)^d M_ρ f`
  have hpt : ∀ x, ENNReal.ofReal (mollifierConv ε fg x) ≤ ENNReal.ofReal C₁ * (Z x * Mg x) :=
    fun x => (hζ ε fg hε (indicatorSqNorm_nonneg _ g) x).trans
      (mul_le_mul' le_rfl (coarsenedMaximalFunction_const_le_mul fg ρ x hε (hερ x)))
  -- Hölder's inequality on `B_{1/2}`
  have hr : (0 : ℝ) < q / 2 := by linarith
  have hrm : q / 2 < m := by
    rw [hm, div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hrmt : 1 / (q / 2) = 1 / m + 1 / (p / 2) := by
    rw [hm]
    field_simp
    ring
  have hZm : AEMeasurable Z (volume.restrict (ball (0 : Vec d) (1 / 2))) :=
    (((hcont.div_const ε).pow d).measurable.ennreal_ofReal).aemeasurable
  have hMgm : AEMeasurable Mg (volume.restrict (ball (0 : Vec d) (1 / 2))) :=
    (measurable_coarsenedMaximalFunction hcont fg).aemeasurable
  have hHold := normalizedLqNorm_mul_le (volume_ball_ne_zero' (0 : Vec d) (by norm_num))
    (volume_ball_ne_top' (0 : Vec d) (1 / 2)) hr hrm hrmt hZm hMgm
  -- `M_ρ ≤ M_ε` and the strong estimate with the constant scale `ε`
  have hF : normalizedLqNorm (ball (0 : Vec d) 1) (p / 2) (coarsenedMaximalFunction ρ fF) ≤
      ENNReal.ofReal CM * B := by
    refine (normalizedLqNorm_mono (by linarith) fun x =>
      coarsenedMaximalFunction_anti fF (δ := fun _ => ε) (hερ x)).trans ?_
    refine hM (fun _ => ε) (fun _ => hε) (fun x y => ?_) F hsol.2.1
    rw [sub_self, abs_zero]
    exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  set N := normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m Z
  calc normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (q / 2)
        (fun x => ENNReal.ofReal (mollifierConv ε fg x))
      ≤ normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (q / 2)
          (fun x => ENNReal.ofReal C₁ * (Z x * Mg x)) := normalizedLqNorm_mono hr hpt
    _ = ENNReal.ofReal C₁ * normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (q / 2)
          (fun x => Z x * Mg x) := normalizedLqNorm_const_mul hr ENNReal.ofReal_ne_top _
    _ ≤ ENNReal.ofReal C₁ * (N * normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p / 2) Mg) :=
        mul_le_mul' le_rfl hHold
    _ ≤ ENNReal.ofReal C₁ * (N * (ENNReal.ofReal C₆ * (A + normalizedLqNorm (ball (0 : Vec d) 1)
          (p / 2) (coarsenedMaximalFunction ρ fF)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (h76 a ρ hρ0 hρL hLip u g F hsol))
    _ ≤ ENNReal.ofReal C₁ * (N * (ENNReal.ofReal C₆ * ((1 + ENNReal.ofReal CM) * (A + B)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
          ((add_le_add le_rfl hF).trans (add_mul_le_one_add_mul A B _))))
    _ = ENNReal.ofReal (C₁ * C₆ * (1 + CM)) * N * (A + B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC₁.le,
          ENNReal.ofReal_add zero_le_one hCM.le, ENNReal.ofReal_one]
        ring

/-! ## (7.5) at `p = q = 2` -/

/-- **(7.5) at `p = q = 2`**, by Fubini: `∫ ζ_ε ∗ f = ∫ f` for `f = 1_{B_1}|∇u|² ∈ L¹`, hence
`‖ζ_ε ∗ 1_{B_1}|∇u|²‖_{L̲¹(B_{1/2})} ≤ C(d) ‖∇u‖²_{L̲²(B_1)}` for every `ε > 0` and every
`∇u ∈ L²(B_1; ℝ^d)`, without a random factor and without the equation. -/
theorem theorem_7_1_mollified_two :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ g : Vec d → Vec d,
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball (0 : Vec d) 1))) →
      normalizedLqNorm (ball (0 : Vec d) (1 / 2)) 1
          (fun x => ENNReal.ofReal (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) g) x)) ≤
        ENNReal.ofReal C *
          (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 := by
  have hω₁0 : volume (ball (0 : Vec d) 1) ≠ 0 := volume_ball_ne_zero' 0 one_pos
  have hω₁t : volume (ball (0 : Vec d) 1) ≠ ⊤ := volume_ball_ne_top' 0 1
  have hω₂0 : volume (ball (0 : Vec d) (1 / 2)) ≠ 0 := volume_ball_ne_zero' 0 (by norm_num)
  have hκ0 : (volume (ball (0 : Vec d) (1 / 2)))⁻¹ * volume (ball (0 : Vec d) 1) ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.2 (volume_ball_ne_top' 0 _)) hω₁0
  have hκt : (volume (ball (0 : Vec d) (1 / 2)))⁻¹ * volume (ball (0 : Vec d) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hω₂0) hω₁t
  refine ⟨_, ENNReal.toReal_pos hκ0 hκt, fun ε hε g hg => ?_⟩
  set f := indicatorSqNorm (ball (0 : Vec d) 1) g with hf
  have hf0 : ∀ y, 0 ≤ f y := indicatorSqNorm_nonneg _ g
  have hfi : Integrable f := integrable_indicatorSqNorm hg
  -- `ζ_ε ∗ f` is the convolution of `ζ_ε` and `f`; its integral is `∫ ζ_ε ∫ f = ∫ f`
  have hconv : mollifierConv ε f =
      convolution (scaledMollifier ε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
    rfl
  have hci : Integrable (mollifierConv ε f) := by
    rw [hconv]
    exact (integrable_scaledMollifier hε).integrable_convolution _ hfi
  have hcint : ∫ x, mollifierConv ε f x = ∫ y, f y := by
    rw [hconv, integral_convolution _ (integrable_scaledMollifier hε) hfi,
      integral_scaledMollifier hε]
    simp
  have hc0 : ∀ x, 0 ≤ mollifierConv ε f x := fun x =>
    integral_nonneg fun y => mul_nonneg (scaledMollifier_nonneg hε _) (hf0 y)
  have hI : ∫⁻ x in ball (0 : Vec d) (1 / 2), ENNReal.ofReal (mollifierConv ε f x) ≤
      ∫⁻ y in ball (0 : Vec d) 1, ‖euclideanNorm (g y)‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x in ball (0 : Vec d) (1 / 2), ENNReal.ofReal (mollifierConv ε f x)
        ≤ ∫⁻ x, ENNReal.ofReal (mollifierConv ε f x) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ y, f y) := by
          rw [← hcint, ofReal_integral_eq_lintegral_ofReal hci (Filter.Eventually.of_forall hc0)]
      _ = ∫⁻ y, (ball (0 : Vec d) 1).indicator
            (fun y => ‖euclideanNorm (g y)‖ₑ ^ (2 : ℝ)) y := by
          rw [ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ ball (0 : Vec d) 1
          · have hn : 0 ≤ euclideanNorm (g y) := Real.sqrt_nonneg _
            simp only [hf, indicatorSqNorm, Set.indicator_of_mem hy]
            rw [Real.enorm_of_nonneg hn, ENNReal.ofReal_rpow_of_nonneg hn zero_le_two]
            congr 1
            rw [Real.rpow_two, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg' _)]
          · simp [hf, indicatorSqNorm, Set.indicator_of_notMem hy]
      _ = _ := lintegral_indicator (measurableSet_ball' 0 1) _
  have hX : (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 =
      (volume (ball (0 : Vec d) 1))⁻¹ *
        ∫⁻ y in ball (0 : Vec d) 1, ‖euclideanNorm (g y)‖ₑ ^ (2 : ℝ) := by
    rw [eLpMeanNormOn_two_eq_lintegral (memLp_euclideanNorm_of_coord hg).aestronglyMeasurable,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hn : normalizedLqNorm (ball (0 : Vec d) (1 / 2)) 1
      (fun x => ENNReal.ofReal (mollifierConv ε f x)) =
      (volume (ball (0 : Vec d) (1 / 2)))⁻¹ *
        ∫⁻ x in ball (0 : Vec d) (1 / 2), ENNReal.ofReal (mollifierConv ε f x) := by
    simp only [normalizedLqNorm, ENNReal.rpow_one, div_one]
  rw [hn, hX, ENNReal.ofReal_toReal hκt]
  calc (volume (ball (0 : Vec d) (1 / 2)))⁻¹ *
        ∫⁻ x in ball (0 : Vec d) (1 / 2), ENNReal.ofReal (mollifierConv ε f x)
      ≤ (volume (ball (0 : Vec d) (1 / 2)))⁻¹ *
          ∫⁻ y in ball (0 : Vec d) 1, ‖euclideanNorm (g y)‖ₑ ^ (2 : ℝ) := mul_le_mul' le_rfl hI
    _ = _ := by
        rw [mul_assoc, ← mul_assoc (volume (ball (0 : Vec d) 1)),
          ENNReal.mul_inv_cancel hω₁0 hω₁t, one_mul]

end QSH
