import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma72
import QuantitativeStochasticHomogenization.Ch07.Sec02.GoodLambdaDomain

/-!
# Lemma 7.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, Lemma 7.8: for `p ∈ [2, ∞)`, `q ∈ (p, ∞]`, `A ≥ 1` and `C_U ≥ 1` there are
`δ₀(p, q, A, C_U, d) > 0` and `C(p, q, A, C_U, d) < ∞` such that, for every `δ ∈ (0, δ₀]`, every
open `U` with the doubling condition (7.30) and every `f ∈ L²(U)`, `g ∈ L^p(U)` approximated on
every `B_r(x) ∩ U`, `x ∈ U`, `r < 8 diam U`, as in (7.31)-(7.32), `f ∈ L^p(U)` and
`‖f‖_{L̲^p(U)} ≤ C (‖g‖_{L̲^p(U)} + ‖f‖_{L̲²(U)})` (the normalized form of (7.33),
`lemma_7_8_statement`).

The proof is the book's, which follows the proof of Lemma 7.2 (`lemma_7_2_measurable`) with `U`
in place of the balls. With `G = ε⁻¹ g`, `η = εA + δ` and `ε = p - 2`:

* the good-λ inequality (7.35) (`cz_goodLambda_domain`) and the layer cake formula give, for the
  truncated quantity `Ψ = ∫_U f² (|f| ∧ m)^ε`,
  `Ψ ≤ (M λ₀)^ε ∫_U f² + K (2M)^ε (Ψ + ∫_U |G|^p)` with
  `λ₀ = 8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})` (7.34)
  and `K = 2 C_U³ (2 (M/2)^{2-q} (2A)^q + 6 (2η)²)` (`cz_step_domain`);
* the choice of `M` (large, as `p < q`) and then of `ε` and `δ₀` (small) makes `K (2M)^ε ≤ 1/2`;
  the constants of Lemma 7.2 are reused (`cz_constant_le_half`), with `8^k ≥ C_U³` in place of
  `8^d`. Since `Ψ ≤ m^ε ∫_U f² < ∞`, the term `K (2M)^ε Ψ` is absorbed directly: there is no
  Lemma C.6 iteration, since the estimate is global on `U`. The monotone convergence theorem
  removes the truncation `m` (`setLIntegral_rpow_le_of_goodLambda_domain`). The book absorbs
  `‖f_m‖^p_{L^p(U)}`, `f_m = |f| ∧ m`, which does not bound the `λ`-integral (erratum E-f);
* the term `(∫_U f²) λ₀^ε` contains `‖f‖²_{L̲²(U)} ‖G‖^ε_{L̲²(U)}`, which the last displays of the
  book drop; it is bounded by `(‖f‖_{L̲²(U)} + ‖G‖_{L̲^p(U)})^p`, Young's inequality in the form
  `a² b^ε ≤ (a + b)^{2+ε}`.

This gives `‖f‖_{L̲^p(U)} ≤ C (‖f‖_{L̲²(U)} + ‖g‖_{L̲^p(U)})` with normalized norms, that is
`‖f‖_{L^p(U)} ≤ C ‖g‖_{L^p(U)} + C |U|^{-(p-2)/(2p)} ‖f‖_{L²(U)}` (erratum E1: the exponent
`-(p-2)/p` of (7.33), the printed page (p. 288) agrees, is not invariant under dilations). The hypotheses are used only at radii
`r ≤ D`, `D` the bound of the Euclidean diameter. As in `lemma_7_2_ball`, the functions are
replaced by measurable representatives. The case `p = 2` holds with `C = 1`, and a null `U` (in
particular `U = ∅`) is treated separately (all the norms on `U` vanish).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫_U |h|^s = |U| ‖h‖^s_{L̲^s(U)}` for `U` of positive finite measure. -/
theorem setLIntegral_rpow_eq_volume_mul_eLpMeanNormOn {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {s : ℝ} (hs : 0 < s) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict U)) :
    ∫⁻ x in U, ‖h x‖ₑ ^ s = volume U * PDE.eLpMeanNormOn U (ENNReal.ofReal s) h ^ s := by
  rw [eLpMeanNormOn_rpow_eq hs hh, ← mul_assoc, ENNReal.mul_inv_cancel hU0 hUt, one_mul]

/-- The absorption step: `Ψ ≤ X + c Ψ + c Y` with `c ≤ 1/2` and `Ψ < ∞` gives `Ψ ≤ 2 X + Y`. -/
theorem le_two_mul_add_of_le_add_half {Ψ X Y c : ℝ≥0∞} (hΨ : Ψ ≠ ⊤) (hc : c ≤ 2⁻¹)
    (h : Ψ ≤ X + c * Ψ + c * Y) : Ψ ≤ 2 * X + Y := by
  have h1 : Ψ ≤ X + 2⁻¹ * Ψ + 2⁻¹ * Y := h.trans (by gcongr)
  have h2 : 2 * Ψ ≤ 2 * X + Ψ + Y := by
    calc 2 * Ψ ≤ 2 * (X + 2⁻¹ * Ψ + 2⁻¹ * Y) := by gcongr
      _ = 2 * X + (2 * 2⁻¹) * Ψ + (2 * 2⁻¹) * Y := by ring
      _ = 2 * X + Ψ + Y := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul]
  rw [two_mul, add_right_comm (2 * X) Ψ Y] at h2
  exact ENNReal.le_of_add_le_add_right hΨ h2

/-- Monotone convergence for the truncations `|f| ∧ m`: a bound on `∫_U (|f| ∧ m)^s` uniform in
`m > 0` bounds `∫_U |f|^s`. -/
theorem setLIntegral_enorm_rpow_le_of_min {U : Set (Vec d)} {f : Vec d → ℝ} (hfm : Measurable f)
    {s : ℝ} (hs : 0 < s) {B : ℝ≥0∞}
    (h : ∀ m : ℝ, 0 < m → ∫⁻ x in U, ENNReal.ofReal (min |f x| m ^ s) ≤ B) :
    ∫⁻ x in U, ‖f x‖ₑ ^ s ≤ B := by
  have hmeas : ∀ n : ℕ, Measurable fun x => ENNReal.ofReal (min |f x| ((n : ℝ) + 1) ^ s) :=
    fun n => ENNReal.measurable_ofReal.comp ((hfm.abs.min measurable_const).pow_const _)
  have hmono : Monotone fun (n : ℕ) (x : Vec d) =>
      ENNReal.ofReal (min |f x| ((n : ℝ) + 1) ^ s) := by
    intro n n' hnn' x
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (abs_nonneg _) (by positivity))
      (min_le_min le_rfl (by
        have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
        linarith)) hs.le)
  calc ∫⁻ x in U, ‖f x‖ₑ ^ s
      ≤ ∫⁻ x in U, ⨆ n : ℕ, ENNReal.ofReal (min |f x| ((n : ℝ) + 1) ^ s) := by
        refine lintegral_mono fun x => ?_
        rw [enorm_rpow_eq_ofReal _ hs.le]
        refine le_iSup_of_le (Nat.ceil |f x|) (le_of_eq ?_)
        rw [min_eq_left]
        have := Nat.le_ceil |f x|
        linarith
    _ = ⨆ n : ℕ, ∫⁻ x in U, ENNReal.ofReal (min |f x| ((n : ℝ) + 1) ^ s) :=
        lintegral_iSup hmeas hmono
    _ ≤ B := iSup_le fun n => h _ (by positivity)

/-- ROUTE DEVIATION (erratum E-f): the absorbed quantity `Ψ` in place of `‖f_m‖^p_{L^p(U)}`
(AKM 17975-18012).

**The integrated good-λ inequality on `U` before absorption.** With
`Ψ = ∫_U f² (|f| ∧ m)^ε` and `λ₀ = 8^d C_U⁴ (‖f‖_{L̲²(U)} + ‖G‖_{L̲²(U)})` (7.34),
`Ψ ≤ (M λ₀)^ε ∫_U f² + K (2M)^ε (Ψ + ∫_U |G|^{2+ε})`, `K = 2 C_U³ (2 (M/2)^{2-q} (2A)^q + 6 (2η)²)`.
This is `cz_step` with `U` in place of the balls `B_{sR}` and `B_{tR}`. -/
theorem cz_step_domain {U : Set (Vec d)} (hU : IsOpen U) {D CU q A η M ε m : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) (hCU : 1 ≤ CU)
    (hdoub : IsRelativelyDoubling U CU) (hq : 2 < q) (hA : 0 ≤ A) (hη : 0 ≤ η) (hM : 1 ≤ M)
    (hε : 0 < ε) (hm : 0 < m) {f G : Vec d → ℝ} (hfm : Measurable f) (hGm : Measurable G)
    (hfL2 : MemLp f 2 (volume.restrict U)) (hGL2 : MemLp G 2 (volume.restrict U))
    (happrox : ∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) (ENNReal.ofReal q) h ≤ ENNReal.ofReal A *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f) ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 (f - h) ≤ ENNReal.ofReal η *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f))
    (hfin : ENNReal.ofReal (8 ^ d * CU ^ 4) *
        (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) ≠ ⊤) :
    ∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |f x| m ^ ε) ≤
      (∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal ((M * (ENNReal.ofReal (8 ^ d * CU ^ 4) *
            (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G)).toReal) ^ ε) +
        ENNReal.ofReal (2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) *
            (2 * M) ^ ε) *
          (∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |f x| m ^ ε)) +
        ENNReal.ofReal (2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) *
            (2 * M) ^ ε) *
          ∫⁻ x in U, ‖G x‖ₑ ^ (2 + ε) := by
  set lam₀ := ENNReal.ofReal (8 ^ d * CU ^ 4) *
    (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) with hlam₀
  set K : ℝ := 2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hM0 : 0 < M := by linarith
  set L₀ := M * lam₀.toReal with hL₀def
  have hL₀ : 0 ≤ L₀ := mul_nonneg hM0.le ENNReal.toReal_nonneg
  have hlam₀eq : lam₀ = ENNReal.ofReal lam₀.toReal := (ENNReal.ofReal_toReal hfin).symm
  set V := ∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) with hV
  have hφm : Measurable fun x => min |f x| m := hfm.abs.min measurable_const
  conv_lhs => rw [setLIntegral_mul_ofReal_rpow_eq (hfm.enorm.pow_const (2 : ℝ)) hφm
    (fun x => le_min (abs_nonneg _) hm.le) hε, ← Ioc_union_Ioi_eq_Ioi hL₀,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, mul_add]
  -- the levels below `M λ₀`
  have hP1 : ENNReal.ofReal ε * ∫⁻ τ in Ioc 0 L₀,
      (∫⁻ x in U ∩ {x | τ < min |f x| m}, ‖f x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (τ ^ (ε - 1)) ≤ V * ENNReal.ofReal (L₀ ^ ε) := by
    calc ENNReal.ofReal ε * ∫⁻ τ in Ioc 0 L₀,
          (∫⁻ x in U ∩ {x | τ < min |f x| m}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1))
        ≤ ENNReal.ofReal ε * ∫⁻ τ in Ioc 0 L₀, V * ENNReal.ofReal (τ ^ (ε - 1)) := by
          gcongr with τ
          exact lintegral_mono_set inter_subset_left
      _ = V * (ENNReal.ofReal ε * ∫⁻ τ in Ioc 0 L₀, ENNReal.ofReal (τ ^ (ε - 1))) := by
          have hmeas : Measurable fun τ : ℝ => ENNReal.ofReal (τ ^ (ε - 1)) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [lintegral_const_mul _ hmeas]
          ring
      _ = V * ENNReal.ofReal (L₀ ^ ε) := by rw [ofReal_mul_lintegral_Ioc_rpow hε hL₀]
  -- the levels above `M λ₀`
  have hpt : ∀ τ ∈ Ioi L₀,
      (∫⁻ x in U ∩ {x | τ < min |f x| m}, ‖f x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (τ ^ (ε - 1)) ≤
      ENNReal.ofReal K * ((∫⁻ x in U ∩ {x | τ < min (2 * M * |f x|) m},
          ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (τ ^ (ε - 1))) +
        ENNReal.ofReal K * ((∫⁻ x in U ∩ {x | τ < 2 * M * |G x|},
          ‖G x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (τ ^ (ε - 1))) := by
    intro τ hτ
    have hτpos : 0 < τ := lt_of_le_of_lt hL₀ hτ
    by_cases hτm : τ < m
    · set l := τ / M with hl
      have hlpos : 0 < l := div_pos hτpos hM0
      have hMl : M * l = τ := by rw [hl]; field_simp
      have hset : {x | τ < min |f x| m} = {x | M * l < |f x|} := by
        ext x
        simp only [mem_ofPred_eq, lt_min_iff, hMl]
        exact ⟨fun h => h.1, fun h => ⟨h, hτm⟩⟩
      have hset2 : {x | l / 2 < |f x|} = {x | τ < min (2 * M * |f x|) m} := by
        ext x
        simp only [mem_ofPred_eq, lt_min_iff, hl, div_div, div_lt_iff₀ (by positivity : 0 < M * 2)]
        constructor
        · intro h
          exact ⟨by linarith, hτm⟩
        · intro h
          linarith [h.1]
      have hset3 : {x | l / 2 < |G x|} = {x | τ < 2 * M * |G x|} := by
        ext x
        simp only [mem_ofPred_eq, hl, div_div, div_lt_iff₀ (by positivity : 0 < M * 2)]
        constructor <;> intro h <;> linarith
      have hl₀ : lam₀ < ENNReal.ofReal l := by
        rw [hlam₀eq]
        refine (ENNReal.ofReal_lt_ofReal_iff hlpos).mpr ?_
        rw [hl, lt_div_iff₀ hM0]
        have : M * lam₀.toReal < τ := hτ
        linarith
      have h10 := cz_goodLambda_domain hU hD hdiam hCU hdoub hq hA hη hM hlpos hfm hGm hfL2 hGL2
        happrox hl₀
      rw [hset2, hset3] at h10
      rw [hset]
      calc (∫⁻ x in U ∩ {x | M * l < |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1))
          ≤ (ENNReal.ofReal K *
              ((∫⁻ x in U ∩ {x | τ < min (2 * M * |f x|) m}, ‖f x‖ₑ ^ (2 : ℝ)) +
                ∫⁻ x in U ∩ {x | τ < 2 * M * |G x|}, ‖G x‖ₑ ^ (2 : ℝ))) *
              ENNReal.ofReal (τ ^ (ε - 1)) := by gcongr
        _ = _ := by ring
    · have hempty : U ∩ {x | τ < min |f x| m} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ h
        exact hτm (h.trans_le (min_le_right _ _))
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure, zero_mul]
      exact bot_le
  have hmeas2 : Measurable fun τ : ℝ => ENNReal.ofReal K *
      ((∫⁻ x in U ∩ {x | τ < min (2 * M * |f x|) m}, ‖f x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (τ ^ (ε - 1))) :=
    measurable_const.mul (measurable_setLIntegral_levelSet.mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)))
  have hP2 : ∫⁻ τ in Ioi L₀,
      (∫⁻ x in U ∩ {x | τ < min |f x| m}, ‖f x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (τ ^ (ε - 1)) ≤
      (∫⁻ τ in Ioi 0, ENNReal.ofReal K *
          ((∫⁻ x in U ∩ {x | τ < min (2 * M * |f x|) m}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1)))) +
        ∫⁻ τ in Ioi 0, ENNReal.ofReal K *
          ((∫⁻ x in U ∩ {x | τ < 2 * M * |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1))) := by
    rw [← lintegral_add_left hmeas2]
    exact (setLIntegral_mono' measurableSet_Ioi hpt).trans
      (lintegral_mono_set (Ioi_subset_Ioi hL₀))
  have hf2 := cz_fterm (B := U) (N := 2 * M) (m := m) (c := K) (by linarith) hε hm.le hK0 hfm
  have hg2 := cz_gterm (B := U) (N := 2 * M) (c := K) (by linarith) hε hK0 hGm
  have hfin2 : ENNReal.ofReal ε * ∫⁻ τ in Ioi L₀,
      (∫⁻ x in U ∩ {x | τ < min |f x| m}, ‖f x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (τ ^ (ε - 1)) ≤
      ENNReal.ofReal ε * (∫⁻ τ in Ioi 0, ENNReal.ofReal K *
          ((∫⁻ x in U ∩ {x | τ < min (2 * M * |f x|) m}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1)))) +
        ENNReal.ofReal ε * ∫⁻ τ in Ioi 0, ENNReal.ofReal K *
          ((∫⁻ x in U ∩ {x | τ < 2 * M * |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1))) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hP2 bot_le
  calc _ ≤ V * ENNReal.ofReal (L₀ ^ ε) + (ENNReal.ofReal ε * (∫⁻ τ in Ioi 0, ENNReal.ofReal K *
          ((∫⁻ x in U ∩ {x | τ < min (2 * M * |f x|) m}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1)))) +
        ENNReal.ofReal ε * ∫⁻ τ in Ioi 0, ENNReal.ofReal K *
          ((∫⁻ x in U ∩ {x | τ < 2 * M * |G x|}, ‖G x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (τ ^ (ε - 1)))) := add_le_add hP1 hfin2
    _ ≤ V * ENNReal.ofReal (L₀ ^ ε) +
        (ENNReal.ofReal (K * (2 * M) ^ ε) *
            (∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |f x| m ^ ε)) +
          ENNReal.ofReal (K * (2 * M) ^ ε) * ∫⁻ x in U, ‖G x‖ₑ ^ (2 + ε)) :=
        add_le_add le_rfl (add_le_add hf2 hg2)
    _ = _ := by rw [add_assoc]

/-- **The absorbed estimate on `U`.** If the factor `K (2M)^ε` of `cz_step_domain` is at most
`1/2`, then `∫_U |f|^{2+ε} ≤ 2 (M λ₀)^ε ∫_U f² + ∫_U |G|^{2+ε}`: the truncated quantity
`Ψ = ∫_U f² (|f| ∧ m)^ε` is finite, so it is absorbed, and the monotone convergence theorem
removes the truncation. -/
theorem setLIntegral_rpow_le_of_goodLambda_domain {U : Set (Vec d)} (hU : IsOpen U)
    {D CU q A η M ε : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D)
    (hCU : 1 ≤ CU) (hdoub : IsRelativelyDoubling U CU) (hq : 2 < q) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hM : 1 ≤ M) (hε : 0 < ε)
    (hθ : 2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) * (2 * M) ^ ε ≤ 1 / 2)
    {f G : Vec d → ℝ} (hfm : Measurable f) (hGm : Measurable G)
    (hfL2 : MemLp f 2 (volume.restrict U)) (hGL2 : MemLp G 2 (volume.restrict U))
    (hf2 : ∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) ≠ ⊤)
    (happrox : ∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) (ENNReal.ofReal q) h ≤ ENNReal.ofReal A *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f) ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 (f - h) ≤ ENNReal.ofReal η *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f))
    (hfin : ENNReal.ofReal (8 ^ d * CU ^ 4) *
        (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) ≠ ⊤) :
    ∫⁻ x in U, ‖f x‖ₑ ^ (2 + ε) ≤
      2 * ((∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal ((M * (ENNReal.ofReal (8 ^ d * CU ^ 4) *
            (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G)).toReal) ^ ε)) +
        ∫⁻ x in U, ‖G x‖ₑ ^ (2 + ε) := by
  refine setLIntegral_enorm_rpow_le_of_min hfm (by linarith) fun m hm => ?_
  set Ψ := ∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |f x| m ^ ε) with hΨ
  have hΨne : Ψ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (m ^ ε))
      (ENNReal.mul_ne_top hf2 ENNReal.ofReal_ne_top) ?_
    calc Ψ ≤ ∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (m ^ ε) := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact min_le_right _ _
      _ = _ := lintegral_mul_const _ (hfm.enorm.pow_const _)
  have hstep := cz_step_domain hU hD hdiam hCU hdoub hq hA hη hM hε hm hfm hGm hfL2 hGL2 happrox
    hfin
  have hc : ENNReal.ofReal (2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) *
      (2 * M) ^ ε) ≤ 2⁻¹ := by
    calc _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hθ
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  calc ∫⁻ x in U, ENNReal.ofReal (min |f x| m ^ (2 + ε)) ≤ Ψ := by
        refine lintegral_mono fun x => ?_
        have hmin0 : 0 ≤ min |f x| m := le_min (abs_nonneg _) hm.le
        rw [enorm_rpow_eq_ofReal _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_add' hmin0 (by linarith)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hmin0 (min_le_left _ _)
          (by norm_num)) (Real.rpow_nonneg hmin0 _)
    _ ≤ _ := le_two_mul_add_of_le_add_half hΨne hc hstep

/-- **Lemma 7.8** for measurable `f`, `g` and approximants, `p > 2`, `q < ∞`, on an open `U` of
positive measure, with the hypotheses (7.31)-(7.32) at radii `r ≤ D`. -/
theorem lemma_7_8_measurable {p q A CU : ℝ} (hp : 2 < p) (hpq : p < q) (hA : 1 ≤ A)
    (hCU : 1 ≤ CU) :
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (U : Set (Vec d)) (D : ℝ), IsOpen U → 0 < D → IsRelativelyDoubling U CU →
      (∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) → volume U ≠ 0 →
      ∀ f g : Vec d → ℝ, Measurable f → Measurable g → MemLp f 2 (volume.restrict U) →
      MemLp g (ENNReal.ofReal p) (volume.restrict U) →
      (∀ x ∈ U, ∀ r : ℝ, 0 < r → r ≤ D →
        ∃ h : Vec d → ℝ, Measurable h ∧
          PDE.eLpMeanNormOn (ball x r ∩ U) (ENNReal.ofReal q) h ≤ ENNReal.ofReal A *
            (PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 g +
              PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 f) ∧
          PDE.eLpMeanNormOn (ball x r ∩ U) 2 (f - h) ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 g +
              ENNReal.ofReal δ * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 f) →
      PDE.eLpMeanNormOn U (ENNReal.ofReal p) f ≤
        ENNReal.ofReal C * (PDE.eLpMeanNormOn U 2 f +
          PDE.eLpMeanNormOn U (ENNReal.ofReal p) g) := by
  obtain ⟨ε, hε0, rfl⟩ : ∃ ε : ℝ, 0 < ε ∧ p = 2 + ε := ⟨p - 2, by linarith, by ring⟩
  have hq2 : 2 < q := by linarith
  have hA0 : 0 < A := by linarith
  -- an exponent `k` with `C_U³ ≤ 8^k`, so that the constants of Lemma 7.2 (with `8^k` in place
  -- of `8^d`) apply
  obtain ⟨k, hk⟩ : ∃ k : ℕ, CU ^ 3 ≤ 8 ^ k := by
    refine ⟨Nat.ceil (CU ^ 3), (Nat.le_ceil _).trans ?_⟩
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 7 by norm_num) (Nat.ceil (CU ^ 3))
    have h0 : (0 : ℝ) ≤ (Nat.ceil (CU ^ 3) : ℝ) := Nat.cast_nonneg _
    rw [show (1 + 7 : ℝ) = 8 by norm_num] at h1
    linarith
  set N₀ : ℝ := max 1 ((8 * (2 * 8 ^ k) * (2 * A) ^ q * 4 ^ ε) ^ (1 / (q - (2 + ε)))) with hN₀
  have hN₀1 : 1 ≤ N₀ := le_max_left _ _
  have hqp : 0 < q - (2 + ε) := by linarith
  have hX : 8 * (2 * 8 ^ k) * (2 * A) ^ q * 4 ^ ε ≤ N₀ ^ (q - (2 + ε)) := by
    have h0 : (0 : ℝ) ≤ 8 * (2 * 8 ^ k) * (2 * A) ^ q * 4 ^ ε := by positivity
    calc 8 * (2 * 8 ^ k) * (2 * A) ^ q * 4 ^ ε
        = ((8 * (2 * 8 ^ k) * (2 * A) ^ q * 4 ^ ε) ^ (1 / (q - (2 + ε)))) ^ (q - (2 + ε)) := by
          rw [← Real.rpow_mul h0, one_div_mul_cancel hqp.ne', Real.rpow_one]
      _ ≤ N₀ ^ (q - (2 + ε)) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hqp.le
  set M : ℝ := 2 * N₀ with hMdef
  have hM : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  set η₀ : ℝ := min 1 (1 / (24 * (2 * 8 ^ k) * (2 * M) ^ ε)) with hη₀
  have hη₀0 : 0 < η₀ := lt_min one_pos (by positivity)
  have hη₀1 : η₀ ≤ 1 := min_le_left _ _
  set e : ℝ := η₀ / (4 * A) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    linarith
  have heA : e * A = η₀ / 4 := by
    rw [he]
    field_simp
  set CA : ℝ := 2 * (M * (8 ^ d * CU ^ 4)) ^ ε + 1 with hCA
  have hCA0 : 0 ≤ CA := by positivity
  set C₁ : ℝ := max 1 CA with hC₁
  refine ⟨η₀ / 4, C₁ * e⁻¹, by positivity, by positivity, ?_⟩
  intro δ hδ hδ₀ U D hU hD hdoub hdiam hU0 f g hfm hgm hf hg hhyp
  set η : ℝ := e * A + δ with hη
  have hη0 : 0 ≤ η := by positivity
  have hηη₀ : 2 * η ≤ η₀ := by linarith
  have hθ' : 2 * 8 ^ k * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) * (2 * M) ^ ε ≤ 1 / 2 :=
    cz_constant_le_half (d := k) (A := 2 * A) (η := 2 * η) (by positivity) hN₀1 hX
      (by positivity) (hηη₀.trans hη₀1)
      (hηη₀.trans (min_le_right _ _))
  have hθ : 2 * CU ^ 3 * (2 * (M / 2) ^ (2 - q) * (2 * A) ^ q + 6 * (2 * η) ^ 2) * (2 * M) ^ ε ≤ 1 / 2 :=
    le_trans (by gcongr) hθ'
  -- the function `G = e⁻¹ g`
  set G : Vec d → ℝ := e⁻¹ • g with hG
  have hGm : Measurable G := hgm.const_smul _
  have hgG : g = e • G := by rw [hG, smul_smul, mul_inv_cancel₀ he0.ne', one_smul]
  have hnormG : ∀ (V : Set (Vec d)) (r : ℝ≥0∞),
      PDE.eLpMeanNormOn V r g = ENNReal.ofReal e * PDE.eLpMeanNormOn V r G := by
    intro V r
    rw [hgG, eLpMeanNormOn_const_smul V r he0.le]
  have happrox : ∀ z ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) (ENNReal.ofReal q) h ≤ ENNReal.ofReal A *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f) ∧
        PDE.eLpMeanNormOn (ball z ρ ∩ U) 2 (f - h) ≤ ENNReal.ofReal η *
          (PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G +
            PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 f) := by
    intro z hz ρ hρ hρD
    obtain ⟨h, hhm, h1, h2⟩ := hhyp z hz ρ hρ hρD
    refine ⟨h, hhm, h1.trans ?_, h2.trans ?_⟩
    · rw [hnormG]
      gcongr
      calc ENNReal.ofReal e * PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G
          ≤ 1 * PDE.eLpMeanNormOn (ball z (2 * ρ) ∩ U) 2 G := by
            gcongr
            exact ENNReal.ofReal_le_one.mpr he1
        _ = _ := one_mul _
    · rw [hnormG, ← mul_assoc, ← ENNReal.ofReal_mul hA0.le, hη,
        ENNReal.ofReal_add (by positivity) hδ.le, add_mul, mul_add, mul_add, mul_comm A e]
      exact add_le_add le_self_add le_add_self
  -- norms and volumes
  obtain ⟨z₀, hz₀⟩ := nonempty_of_measure_ne_zero hU0
  have hUt : volume U ≠ ⊤ := by
    rw [← ball_inter_eq_of_diam_le hdiam (by linarith : D < 2 * D) hz₀]
    exact volume_ball_inter_ne_top U z₀ _
  have hfinμ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hGp : MemLp G (ENNReal.ofReal (2 + ε)) (volume.restrict U) := hg.const_smul _
  have hG2 : MemLp G 2 (volume.restrict U) :=
    hGp.mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  have hNf_ne := eLpMeanNormOn_ne_top hU0 hf
  have hNG_ne := eLpMeanNormOn_ne_top hU0 hG2
  have hNGp_ne := eLpMeanNormOn_ne_top hU0 hGp
  obtain ⟨nf, hnf⟩ : ∃ x, x = (PDE.eLpMeanNormOn U 2 f).toReal := ⟨_, rfl⟩
  obtain ⟨nG, hnG⟩ : ∃ x, x = (PDE.eLpMeanNormOn U 2 G).toReal := ⟨_, rfl⟩
  obtain ⟨nGp, hnGp⟩ : ∃ x, x = (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) G).toReal :=
    ⟨_, rfl⟩
  have hnf0 : 0 ≤ nf := hnf ▸ ENNReal.toReal_nonneg
  have hnG0 : 0 ≤ nG := hnG ▸ ENNReal.toReal_nonneg
  have hnGp0 : 0 ≤ nGp := hnGp ▸ ENNReal.toReal_nonneg
  have hNf_eq : PDE.eLpMeanNormOn U 2 f = ENNReal.ofReal nf := by
    rw [hnf, ENNReal.ofReal_toReal hNf_ne]
  have hNGp_eq : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) G = ENNReal.ofReal nGp := by
    rw [hnGp, ENNReal.ofReal_toReal hNGp_ne]
  have hnG_le : nG ≤ nGp := by
    have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
      PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.mpr hU0)
        hUt.lt_top
    rw [hnG, hnGp]
    refine ENNReal.toReal_mono hNGp_ne (eLpNorm_le_eLpNorm_of_exponent_le ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨vU, hvUdef⟩ : ∃ x, x = (volume U).toReal := ⟨_, rfl⟩
  have hvU : 0 < vU := hvUdef ▸ ENNReal.toReal_pos hU0 hUt
  have hvU_eq : volume U = ENNReal.ofReal vU := by
    rw [hvUdef, ENNReal.ofReal_toReal hUt]
  have hf2int : ∫⁻ x in U, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (vU * nf ^ 2) := by
    rw [setLIntegral_rpow_eq_volume_mul_eLpMeanNormOn hU0 hUt two_pos hfm.aestronglyMeasurable,
      ENNReal.ofReal_ofNat, hvU_eq, hNf_eq, ENNReal.ofReal_rpow_of_nonneg hnf0 (by norm_num),
      ← ENNReal.ofReal_mul hvU.le, Real.rpow_two]
  have hGint : ∫⁻ x in U, ‖G x‖ₑ ^ (2 + ε) = ENNReal.ofReal (vU * nGp ^ (2 + ε)) := by
    rw [setLIntegral_rpow_eq_volume_mul_eLpMeanNormOn hU0 hUt (by linarith)
      hGm.aestronglyMeasurable, hvU_eq, hNGp_eq,
      ENNReal.ofReal_rpow_of_nonneg hnGp0 (by linarith), ← ENNReal.ofReal_mul hvU.le]
  have hfin : ENNReal.ofReal (8 ^ d * CU ^ 4) *
      (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hNf_ne, hNG_ne⟩)
  have hmain := setLIntegral_rpow_le_of_goodLambda_domain hU hD hdiam hCU hdoub hq2 hA0.le hη0
    hM hε0 hθ hfm hGm hf hG2 (by rw [hf2int]; exact ENNReal.ofReal_ne_top) happrox hfin
  set L : ℝ := M * (8 ^ d * CU ^ 4 * (nf + nG)) with hL
  have hLeq : M * (ENNReal.ofReal (8 ^ d * CU ^ 4) *
      (PDE.eLpMeanNormOn U 2 f + PDE.eLpMeanNormOn U 2 G)).toReal = L := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add hNf_ne hNG_ne, ← hnf, ← hnG]
  rw [hLeq, hf2int, hGint] at hmain
  have hmain' : ∫⁻ x in U, ‖f x‖ₑ ^ (2 + ε) ≤
      ENNReal.ofReal (vU * (2 * nf ^ 2 * L ^ ε + nGp ^ (2 + ε))) := by
    refine hmain.trans (le_of_eq ?_)
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- the normalized norm
  set S : ℝ := nf + nGp with hS
  have hS0 : 0 ≤ S := by positivity
  have hAS : 2 * nf ^ 2 * L ^ ε + nGp ^ (2 + ε) ≤ CA * S ^ (2 + ε) := by
    have hnfS : nf ≤ S := by linarith
    have hsS : nf + nG ≤ S := by linarith
    have h1 : nf ^ 2 * (nf + nG) ^ ε ≤ S ^ (2 + ε) := by
      rw [Real.rpow_add' hS0 (by linarith), Real.rpow_two]
      exact mul_le_mul (pow_le_pow_left₀ hnf0 hnfS 2)
        (Real.rpow_le_rpow (by positivity) hsS hε0.le) (by positivity) (by positivity)
    have h2 : nGp ^ (2 + ε) ≤ S ^ (2 + ε) :=
      Real.rpow_le_rpow hnGp0 (by linarith) (by linarith)
    have hLε : L ^ ε = (M * (8 ^ d * CU ^ 4)) ^ ε * (nf + nG) ^ ε := by
      rw [hL, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ 2 * (M * (8 ^ d * CU ^ 4)) ^ ε)
    rw [hLε, hCA]
    nlinarith [h3, h2]
  have hpow : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) f ^ (2 + ε) ≤
      ENNReal.ofReal (CA * S ^ (2 + ε)) := by
    rw [eLpMeanNormOn_rpow_eq (by linarith) hfm.aestronglyMeasurable]
    calc (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ (2 + ε)
        ≤ (volume U)⁻¹ * ENNReal.ofReal (vU * (2 * nf ^ 2 * L ^ ε + nGp ^ (2 + ε))) := by
          gcongr
      _ = ENNReal.ofReal (2 * nf ^ 2 * L ^ ε + nGp ^ (2 + ε)) := by
          rw [ENNReal.ofReal_mul hvU.le, ← hvU_eq, ← mul_assoc, ENNReal.inv_mul_cancel hU0 hUt,
            one_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hAS
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / (2 + ε))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hCA0 (by positivity), ← Real.rpow_mul hS0, mul_one_div_cancel (by linarith),
    Real.rpow_one] at hroot
  have hYC : CA ^ (1 / (2 + ε)) ≤ C₁ := by
    calc CA ^ (1 / (2 + ε)) ≤ C₁ ^ (1 / (2 + ε)) :=
          Real.rpow_le_rpow hCA0 (le_max_right _ _) (by positivity)
      _ ≤ C₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _)
          (by rw [div_le_one (by linarith)]; linarith)
      _ = C₁ := Real.rpow_one _
  have hNGp_g : PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) G =
      ENNReal.ofReal e⁻¹ * PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) g := by
    rw [hG, eLpMeanNormOn_const_smul _ _ (inv_nonneg.mpr he0.le)]
  have hei : 1 ≤ e⁻¹ := one_le_inv₀ he0 |>.mpr he1
  calc PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) f
      ≤ ENNReal.ofReal (CA ^ (1 / (2 + ε)) * S) := hroot
    _ ≤ ENNReal.ofReal (C₁ * S) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hYC hS0)
    _ = ENNReal.ofReal C₁ * (PDE.eLpMeanNormOn U 2 f +
          PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) G) := by
        rw [hNf_eq, hNGp_eq, ← ENNReal.ofReal_add hnf0 hnGp0, ← ENNReal.ofReal_mul
          (le_max_of_le_left zero_le_one)]
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal e⁻¹ * PDE.eLpMeanNormOn U 2 f +
          ENNReal.ofReal e⁻¹ * PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) g) := by
        rw [hNGp_g]
        gcongr
        calc PDE.eLpMeanNormOn U 2 f = 1 * PDE.eLpMeanNormOn U 2 f := (one_mul _).symm
          _ ≤ _ := by
              gcongr
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hei
    _ = ENNReal.ofReal (C₁ * e⁻¹) * (PDE.eLpMeanNormOn U 2 f +
          PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + ε)) g) := by
        rw [← mul_add, ← mul_assoc, ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]

/-- ROUTE DEVIATION (erratum E1): (7.33) in the normalized form; the factor `|U|^{-(p-2)/p}` of
AKM 17939-17940, 18007-18008 (the printed page (p. 288) agrees) fails
under dilation, the proof gives `|U|^{-(p-2)/(2p)}` (`lemma_7_8_statement`).
ROUTE DEVIATION (erratum E-f): the absorbed quantity is `Ψ = ∫_U f² (|f| ∧ m)^{p-2}`
(`cz_step_domain`), not `‖f_m‖^p_{L^p(U)}` (AKM 17975-18012).
ROUTE DEVIATION (erratum E-b): the printed equality of (7.12) holds for the `ℓ²` combination
`E = (‖f‖²_{L̲²} + ‖G‖²_{L̲²})^{1/2}`; `E` is defined as such (minimal fix), with the printed
thresholds `λ/2` in (7.35) (`cz_goodLambda_domain`).

**Lemma 7.8** (7.33), in the normalized form `lemma_7_8_statement`: for `p ∈ [2, ∞)`,
`q ∈ (p, ∞]`, `A ≥ 1` and `C_U ≥ 1` there are `δ₀(p, q, A, C_U, d) > 0` and
`C(p, q, A, C_U, d) < ∞` such that for every `δ ∈ (0, δ₀]`, every open `U` with (7.30) and
Euclidean diameter at most `D`, and every `f ∈ L²(U)`, `g ∈ L^p(U)` with (7.31)-(7.32) at every
`x ∈ U` and `r ∈ (0, 8D)`, `f ∈ L^p(U)` and `‖f‖_{L̲^p(U)} ≤ C (‖g‖_{L̲^p(U)} + ‖f‖_{L̲²(U)})`. -/
theorem lemma_7_8 : lemma_7_8_statement := by
  intro d p A CU q hd hp hpq hA hCU
  rcases hp.eq_or_lt with hp2 | hp2
  · -- `p = 2`: the conclusion holds with `C = 1`
    subst hp2
    refine ⟨1, 1, one_pos, one_pos, fun δ _ _ U D _ _ _ f g hf _ _ => ?_⟩
    rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul]
    exact ⟨hf, le_add_self⟩
  obtain ⟨q', hpq', hq'q⟩ : ∃ q' : ℝ, p < q' ∧ ENNReal.ofReal q' ≤ q := by
    by_cases hq : q = ⊤
    · exact ⟨p + 1, by linarith, by rw [hq]; exact le_top⟩
    · refine ⟨q.toReal, ?_, by rw [ENNReal.ofReal_toReal hq]⟩
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hq).mp hpq
  obtain ⟨δ₀, C, hδ₀, hC, hmain⟩ := lemma_7_8_measurable (d := d) hp2 hpq' hA hCU
  refine ⟨δ₀, C, hδ₀, hC, fun δ hδ hδδ₀ U D hU hdoub hdiam f g hf hg hhyp => ?_⟩
  by_cases hU0 : volume U = 0
  · -- a null `U` (for instance `U = ∅`): every norm on `U` vanishes
    have hμ : volume.restrict U = 0 := Measure.restrict_eq_zero.mpr hU0
    have hν : PDE.normalizedVolumeOn U = 0 := by
      rw [PDE.normalizedVolumeOn, PDE.volumeOn, hμ, smul_zero]
    refine ⟨by rw [hμ]; exact memLp_measure_zero, ?_⟩
    rw [PDE.eLpMeanNormOn, hν, eLpNorm_measure_zero]
    exact bot_le
  -- `D > 0`: otherwise `U` has at most one point, hence measure zero
  have hD : 0 < D := by
    by_contra hD'
    have hD : D ≤ 0 := not_lt.mp hD'
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hsub : U.Subsingleton := fun x hx y hy => by
      have h1 := (norm_le_euclideanNorm (x - y)).trans ((hdiam x hx y hy).trans hD)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    exact hU0 (hsub.measure_zero volume)
  obtain ⟨z₀, hz₀⟩ := nonempty_of_measure_ne_zero hU0
  have hUt : volume U ≠ ⊤ := by
    rw [← ball_inter_eq_of_diam_le hdiam (by linarith : D < 2 * D) hz₀]
    exact volume_ball_inter_ne_top U z₀ _
  -- measurable representatives
  set f' := hf.aestronglyMeasurable.mk f with hf'
  set g' := hg.aestronglyMeasurable.mk g with hg'
  have hff' : f =ᵐ[volume.restrict U] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hgg' : g =ᵐ[volume.restrict U] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hF : ∀ {V : Set (Vec d)}, V ⊆ U → ∀ s : ℝ≥0∞,
      PDE.eLpMeanNormOn V s f = PDE.eLpMeanNormOn V s f' :=
    fun hV s => eLpMeanNormOn_congr_of_subset hV hff'
  have hGg : ∀ {V : Set (Vec d)}, V ⊆ U → ∀ s : ℝ≥0∞,
      PDE.eLpMeanNormOn V s g = PDE.eLpMeanNormOn V s g' :=
    fun hV s => eLpMeanNormOn_congr_of_subset hV hgg'
  have hhyp' : ∀ x ∈ U, ∀ r : ℝ, 0 < r → r ≤ D →
      ∃ h : Vec d → ℝ, Measurable h ∧
        PDE.eLpMeanNormOn (ball x r ∩ U) (ENNReal.ofReal q') h ≤ ENNReal.ofReal A *
          (PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 g' +
            PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 f') ∧
        PDE.eLpMeanNormOn (ball x r ∩ U) 2 (f' - h) ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 g' +
            ENNReal.ofReal δ * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 f' := by
    intro x hx r hr hrD
    have hsub : ball x (2 * r) ∩ U ⊆ U := inter_subset_right
    have hsub1 : ball x r ∩ U ⊆ U := inter_subset_right
    obtain ⟨fxr, hmem, h1, h2⟩ := hhyp x hx r hr (by linarith)
    have hfxr : fxr =ᵐ[volume.restrict (ball x r ∩ U)] hmem.aestronglyMeasurable.mk fxr :=
      hmem.aestronglyMeasurable.ae_eq_mk
    refine ⟨hmem.aestronglyMeasurable.mk fxr,
      hmem.aestronglyMeasurable.stronglyMeasurable_mk.measurable, ?_, ?_⟩
    · have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball x r ∩ U)) :=
        PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
          (pos_iff_ne_zero.mpr (volume_ball_inter_ne_zero hU hx hr))
          (volume_ball_inter_ne_top U x r).lt_top
      rw [← eLpMeanNormOn_congr_of_subset subset_rfl hfxr, ← hGg hsub, ← hF hsub, mul_add]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hq'q).trans h1
    · have hae : f' - hmem.aestronglyMeasurable.mk fxr =ᵐ[volume.restrict (ball x r ∩ U)]
          f - fxr := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hff', hfxr] with y hy1 hy2
        simp only [Pi.sub_apply, hy1, hy2]
      rw [eLpMeanNormOn_congr_of_subset subset_rfl hae, ← hGg hsub, ← hF hsub]
      exact h2
  have hmain' := hmain δ hδ hδδ₀ U D hU hD hdoub hdiam hU0 f' g'
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.ae_eq hff') (hg.ae_eq hgg')
    hhyp'
  have hbound : PDE.eLpMeanNormOn U (ENNReal.ofReal p) f ≤
      ENNReal.ofReal C * (PDE.eLpMeanNormOn U (ENNReal.ofReal p) g +
        PDE.eLpMeanNormOn U 2 f) := by
    rw [add_comm (PDE.eLpMeanNormOn U (ENNReal.ofReal p) g), hF subset_rfl, hF subset_rfl,
      hGg subset_rfl]
    exact hmain'
  refine ⟨?_, hbound⟩
  have hfin : PDE.eLpMeanNormOn U (ENNReal.ofReal p) f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨eLpMeanNormOn_ne_top hU0 hg, eLpMeanNormOn_ne_top hU0 hf⟩)) hbound
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top] at hfin
  exact ENNReal.lt_top_of_mul_ne_top_right hfin
    (ENNReal.rpow_pos (ENNReal.inv_pos.2 hUt) (ENNReal.inv_ne_top.2 hU0)).ne'

end QSH
