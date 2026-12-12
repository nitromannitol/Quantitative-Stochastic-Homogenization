import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationCutoff
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Derivative

/-!
# The representation (9.3) of the corrector: removing the cutoff (library, piece P3 of card c80)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595).
b23 in its restated form (b23r, RULING b23-R4): the limit `T → ∞` in probability
(`TendstoInMeasure`) for every `x, s, s'`; the integrability conjuncts almost surely, as before.
Letting `R → ∞` in the cutoff identity (`cutoff_identity_corrector`) gives, for `0 < t₁ < t₂`,

`∫ P(t₂, y, ·) φ - ∫ P(t₁, y, ·) φ = ∫_{(t₁, t₂]} ∫ a(z)e · ∇_zP(t, y, z) dz dt`

(`green_pairing_sub_eq`), i.e. `v(t₂, y) - v(t₁, y) = -∫_{t₁}^{t₂} u_e(t, y) dt` for
`v(t, y) = ∫ P(t, y, z) φ(z) dz`. The terms with `∇χ_R` are at most `(32/R)` times integrals of
`|P||e + ∇φ|` and `|φ||∇P|`, bounded uniformly in `t ∈ [t₁, t₂]` by the Gaussian bounds of `P`
(Proposition E.1), the Gaussian `L²` bound of `e + ∇φ` and the exponential `L²` bounds of `φ` and
`∇P` (`exists_lintegral_expWeight_gradY_le`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-! ## Pointwise bounds and measurability -/

theorem abs_dot_coeff_le (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) (x v w : Vec d) :
    |dot ((a x).mulVec v) w| ≤ Λ * (euclideanNorm v * euclideanNorm w) := by
  have h1 := Lemma914.euclideanNorm_coefficient_mulVec_le hΛ a x v
  calc |dot ((a x).mulVec v) w| ≤ euclideanNorm ((a x).mulVec v) * euclideanNorm w :=
        abs_dot_le_euclideanNorm_mul _ _
    _ ≤ (Λ * euclideanNorm v) * euclideanNorm w :=
        mul_le_mul_of_nonneg_right h1 (euclideanNorm_nonneg_cr w)
    _ = Λ * (euclideanNorm v * euclideanNorm w) := by ring

theorem aestronglyMeasurable_dot_coeff (a : CoefficientField d Λ) {v w : Vec d → Vec d}
    (hv : AEStronglyMeasurable v volume) (hw : AEStronglyMeasurable w volume) :
    AEStronglyMeasurable (fun x => dot ((a x).mulVec (v x)) (w x)) volume :=
  continuous_dot_cr.comp_aestronglyMeasurable
    ((aemeasurable_mulVec a hv.aemeasurable).aestronglyMeasurable.prodMk hw)

/-- A nonnegative function with finite `∫⁻ ofReal` is integrable. -/
theorem integrable_of_lintegral_ofReal {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ z, 0 ≤ f z) (hl : ∫⁻ z, ENNReal.ofReal (f z) < ⊤) : Integrable f :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).2 hl⟩

/-- **`|k| |F|` through the heat-kernel weight.** -/
theorem integrable_abs_mul_norm_of_heat {k : Vec d → ℝ} {F : Vec d → Vec d} (hk : Continuous k)
    (hF : AEStronglyMeasurable F volume) {C : ℝ} (hC : 0 < C)
    (hkb : ∀ z, |k z| ≤ C * Real.exp (-euclideanSq z / C))
    (hw : Integrable (fun z => euclideanHeatKernel C z * euclideanSq (F z))) :
    Integrable (fun z => |k z| * euclideanNorm (F z)) := by
  have h := integrable_mul_of_heatWeight (u := fun z => euclideanNorm (F z))
    (k := fun z => |k z|) (euclideanNorm_continuous.comp_aestronglyMeasurable hF)
    hk.abs.aestronglyMeasurable hC
    (hw.congr (Eventually.of_forall fun z => by simp only [euclideanNorm_sq_cr]))
    (fun z => by rw [abs_abs]; exact hkb z)
  exact h.congr (Eventually.of_forall fun z => mul_comm _ _)

/-- **`|u| |F|` through the exponential weight**: `|u||F| ≤ (e^{-|z|}u² + e^{|z|}|F|²)/2`. -/
theorem integrable_abs_mul_norm_of_exp {u : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : AEStronglyMeasurable u volume) (hF : AEStronglyMeasurable F volume)
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * u z ^ 2) ≤
      ENNReal.ofReal A)
    (hB : ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) * euclideanSq (F z)) ≤
      ENNReal.ofReal B) :
    Integrable (fun z => |u z| * euclideanNorm (F z)) ∧
      ∫ z, |u z| * euclideanNorm (F z) ≤ (A + B) / 2 := by
  have hc1 : Continuous (fun z : Vec d => Real.exp (-euclideanNorm z)) :=
    Real.continuous_exp.comp euclideanNorm_continuous.neg
  have hc2 : Continuous (fun z : Vec d => Real.exp (euclideanNorm z)) :=
    Real.continuous_exp.comp euclideanNorm_continuous
  have hm1 : AEStronglyMeasurable (fun z => Real.exp (-euclideanNorm z) * u z ^ 2) volume :=
    hc1.aestronglyMeasurable.mul (hu.pow 2)
  have hm2 : AEStronglyMeasurable (fun z => Real.exp (euclideanNorm z) * euclideanSq (F z))
      volume :=
    hc2.aestronglyMeasurable.mul (continuous_euclideanSq.comp_aestronglyMeasurable hF)
  have h0₁ : ∀ z, 0 ≤ Real.exp (-euclideanNorm z) * u z ^ 2 := fun z =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h0₂ : ∀ z, 0 ≤ Real.exp (euclideanNorm z) * euclideanSq (F z) := fun z =>
    mul_nonneg (Real.exp_pos _).le (euclideanSq_nonneg_cr _)
  have hI1 := integrable_of_lintegral_ofReal hm1 h0₁ (lt_of_le_of_lt hA ENNReal.ofReal_lt_top)
  have hI2 := integrable_of_lintegral_ofReal hm2 h0₂ (lt_of_le_of_lt hB ENNReal.ofReal_lt_top)
  have hpt : ∀ z, |u z| * euclideanNorm (F z) ≤
      (Real.exp (-euclideanNorm z) * u z ^ 2 +
        Real.exp (euclideanNorm z) * euclideanSq (F z)) / 2 := by
    intro z
    have h := abs_mul_le_young (Real.exp_pos (-euclideanNorm z)) (|u z|) (euclideanNorm (F z))
    rw [abs_mul, abs_abs, abs_of_nonneg (euclideanNorm_nonneg_cr _), sq_abs, euclideanNorm_sq_cr,
      ← Real.exp_neg, neg_neg] at h
    linarith
  have hmeas : AEStronglyMeasurable (fun z => |u z| * euclideanNorm (F z)) volume :=
    (continuous_abs.comp_aestronglyMeasurable hu).mul
      (euclideanNorm_continuous.comp_aestronglyMeasurable hF)
  have hint : Integrable (fun z => |u z| * euclideanNorm (F z)) :=
    ((hI1.add hI2).div_const 2).mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (euclideanNorm_nonneg_cr _))]
      exact hpt z)
  refine ⟨hint, ?_⟩
  have hA' : ∫ z, Real.exp (-euclideanNorm z) * u z ^ 2 ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0₁) hm1]
    exact ENNReal.toReal_le_of_le_ofReal hA0 hA
  have hB' : ∫ z, Real.exp (euclideanNorm z) * euclideanSq (F z) ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0₂) hm2]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hB
  calc ∫ z, |u z| * euclideanNorm (F z)
      ≤ ∫ z, (Real.exp (-euclideanNorm z) * u z ^ 2 +
          Real.exp (euclideanNorm z) * euclideanSq (F z)) / 2 :=
        integral_mono hint ((hI1.add hI2).div_const 2) hpt
    _ = ((∫ z, Real.exp (-euclideanNorm z) * u z ^ 2) +
          ∫ z, Real.exp (euclideanNorm z) * euclideanSq (F z)) / 2 := by
        rw [integral_div, integral_add hI1 hI2]
    _ ≤ (A + B) / 2 := by linarith

/-! ## The flux terms at a fixed time -/

/-- `32/(n+1) → 0`. -/
theorem tendsto_const_div_cast_add_one (c : ℝ) :
    Tendsto (fun n : ℕ => c * (32 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (32 * c)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  field_simp

/-- **The flux terms at a fixed time** (R3b): with `χ_n = χ_{n+1}`,
`Φ_n = ∫ (χ_n a e · D + P a(e + g) · ∇χ_n - φ a D · ∇χ_n) → ∫ a e · D`, and `|Φ_n|` is bounded by
`Λ|e| L₁ + 32Λ ∫ |k||e + g| + 32Λ L₃` when `∫ |D| ≤ L₁`, `|P| ≤ |k|`, `∫ |φ||D| ≤ L₃`. -/
theorem tendsto_flux_cutoff (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ) (e : Vec d)
    {φ : Vec d → ℝ} {g Dt : Vec d → Vec d} {Gt k : Vec d → ℝ}
    (hφm : AEStronglyMeasurable φ volume) (hgm : AEStronglyMeasurable g volume)
    (hDm : AEStronglyMeasurable Dt volume) (hGc : Continuous Gt)
    (hD1 : Integrable (fun x => euclideanNorm (Dt x))) {L₁ L₃ : ℝ}
    (hD1b : ∫ x, euclideanNorm (Dt x) ≤ L₁) (hGk : ∀ z, |Gt z| ≤ |k z|)
    (hK2 : Integrable (fun z => |k z| * euclideanNorm (e + g z)))
    (hφD : Integrable (fun z => |φ z| * euclideanNorm (Dt z)))
    (hφDb : ∫ z, |φ z| * euclideanNorm (Dt z) ≤ L₃) :
    Tendsto (fun n : ℕ => ∫ x,
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x * dot ((a x).mulVec e) (Dt x) +
        Gt x * dot ((a x).mulVec (e + g x))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x) -
        φ x * dot ((a x).mulVec (Dt x))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x)))
      atTop (𝓝 (∫ x, dot ((a x).mulVec e) (Dt x))) ∧
    ∀ n : ℕ, |∫ x,
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x * dot ((a x).mulVec e) (Dt x) +
        Gt x * dot ((a x).mulVec (e + g x))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x) -
        φ x * dot ((a x).mulVec (Dt x))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x))| ≤
      Λ * euclideanNorm e * L₁ + 32 * Λ * (∫ z, |k z| * euclideanNorm (e + g z)) +
        32 * Λ * L₃ := by
  set K₂ := ∫ z, |k z| * euclideanNorm (e + g z) with hK₂
  have hK₂0 : 0 ≤ K₂ := integral_nonneg fun z =>
    mul_nonneg (abs_nonneg _) (euclideanNorm_nonneg_cr _)
  have hL₃0 : 0 ≤ L₃ := (integral_nonneg fun z =>
    mul_nonneg (abs_nonneg _) (euclideanNorm_nonneg_cr _)).trans hφDb
  have he0 := euclideanNorm_nonneg_cr e
  have hegm : AEStronglyMeasurable (fun x => e + g x) volume := aestronglyMeasurable_const.add hgm
  have hdA : AEStronglyMeasurable (fun x => dot ((a x).mulVec e) (Dt x)) volume :=
    aestronglyMeasurable_dot_coeff a (v := fun _ => e) aestronglyMeasurable_const hDm
  have hdAb : ∀ x, |dot ((a x).mulVec e) (Dt x)| ≤ Λ * euclideanNorm e * euclideanNorm (Dt x) :=
    fun x => (abs_dot_coeff_le hΛ0 a x e (Dt x)).trans (le_of_eq (by ring))
  have hAint : Integrable (fun x => dot ((a x).mulVec e) (Dt x)) :=
    (hD1.const_mul (Λ * euclideanNorm e)).mono' hdA (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hdAb x)
  -- per `n`
  have key : ∀ n : ℕ, ∃ A B C : ℝ,
      (∫ x, (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x *
          dot ((a x).mulVec e) (Dt x) +
        Gt x * dot ((a x).mulVec (e + g x))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x) -
        φ x * dot ((a x).mulVec (Dt x))
          (gradient (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) x))) = A + B - C ∧
      A = ∫ x, Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x *
          dot ((a x).mulVec e) (Dt x) ∧
      |A| ≤ Λ * euclideanNorm e * L₁ ∧
      |B| ≤ Λ * K₂ * (32 / ((n : ℝ) + 1)) ∧ |C| ≤ Λ * L₃ * (32 / ((n : ℝ) + 1)) := by
    intro n
    set R : ℝ := (n : ℝ) + 1 with hRdef
    have hR : 0 < R := Nat.cast_add_one_pos n
    set χ := Lemma914.cutoff (d := d) R hR with hχ
    have hχc : Continuous χ := (cutoff_smooth R hR).continuous
    have hdχ : ∀ x, euclideanNorm (gradient χ x) ≤ 32 / R :=
      euclideanNorm_gradient_cutoff_le R hR
    have h32 : 0 ≤ 32 / R := by positivity
    have hdχm : AEStronglyMeasurable (gradient χ) volume :=
      (continuous_gradient_cutoff R hR).aestronglyMeasurable
    -- A
    have hAm : AEStronglyMeasurable (fun x => χ x * dot ((a x).mulVec e) (Dt x)) volume :=
      hχc.aestronglyMeasurable.mul hdA
    have hAb : ∀ x, |χ x * dot ((a x).mulVec e) (Dt x)| ≤
        Λ * euclideanNorm e * euclideanNorm (Dt x) := fun x => by
      rw [abs_mul, abs_of_nonneg (cutoff_nonneg R hR x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one R hR x)).trans (hdAb x)
    have iA : Integrable (fun x => χ x * dot ((a x).mulVec e) (Dt x)) :=
      (hD1.const_mul (Λ * euclideanNorm e)).mono' hAm (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hAb x)
    -- B
    have hBm : AEStronglyMeasurable (fun x => Gt x * dot ((a x).mulVec (e + g x))
        (gradient χ x)) volume :=
      hGc.aestronglyMeasurable.mul (aestronglyMeasurable_dot_coeff a hegm hdχm)
    have hBb : ∀ x, |Gt x * dot ((a x).mulVec (e + g x)) (gradient χ x)| ≤
        Λ * (32 / R) * (|k x| * euclideanNorm (e + g x)) := fun x => by
      rw [abs_mul]
      have h1 := abs_dot_coeff_le hΛ0 a x (e + g x) (gradient χ x)
      have h2 : euclideanNorm (e + g x) * euclideanNorm (gradient χ x) ≤
          euclideanNorm (e + g x) * (32 / R) :=
        mul_le_mul_of_nonneg_left (hdχ x) (euclideanNorm_nonneg_cr _)
      calc |Gt x| * |dot ((a x).mulVec (e + g x)) (gradient χ x)|
          ≤ |k x| * (Λ * (euclideanNorm (e + g x) * (32 / R))) :=
            mul_le_mul (hGk x) (h1.trans (mul_le_mul_of_nonneg_left h2 hΛ0)) (abs_nonneg _)
              (abs_nonneg _)
        _ = Λ * (32 / R) * (|k x| * euclideanNorm (e + g x)) := by ring
    have iB : Integrable (fun x => Gt x * dot ((a x).mulVec (e + g x)) (gradient χ x)) :=
      (hK2.const_mul (Λ * (32 / R))).mono' hBm (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hBb x)
    -- C
    have hCm : AEStronglyMeasurable (fun x => φ x * dot ((a x).mulVec (Dt x))
        (gradient χ x)) volume :=
      hφm.mul (aestronglyMeasurable_dot_coeff a hDm hdχm)
    have hCb : ∀ x, |φ x * dot ((a x).mulVec (Dt x)) (gradient χ x)| ≤
        Λ * (32 / R) * (|φ x| * euclideanNorm (Dt x)) := fun x => by
      rw [abs_mul]
      have h1 := abs_dot_coeff_le hΛ0 a x (Dt x) (gradient χ x)
      have h2 : euclideanNorm (Dt x) * euclideanNorm (gradient χ x) ≤
          euclideanNorm (Dt x) * (32 / R) :=
        mul_le_mul_of_nonneg_left (hdχ x) (euclideanNorm_nonneg_cr _)
      calc |φ x| * |dot ((a x).mulVec (Dt x)) (gradient χ x)|
          ≤ |φ x| * (Λ * (euclideanNorm (Dt x) * (32 / R))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hΛ0))
              (abs_nonneg _)
        _ = Λ * (32 / R) * (|φ x| * euclideanNorm (Dt x)) := by ring
    have iC : Integrable (fun x => φ x * dot ((a x).mulVec (Dt x)) (gradient χ x)) :=
      (hφD.const_mul (Λ * (32 / R))).mono' hCm (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hCb x)
    refine ⟨∫ x, χ x * dot ((a x).mulVec e) (Dt x),
      ∫ x, Gt x * dot ((a x).mulVec (e + g x)) (gradient χ x),
      ∫ x, φ x * dot ((a x).mulVec (Dt x)) (gradient χ x), ?_, rfl, ?_, ?_, ?_⟩
    · have iAB : Integrable (fun x => χ x * dot ((a x).mulVec e) (Dt x) +
          Gt x * dot ((a x).mulVec (e + g x)) (gradient χ x)) := iA.add iB
      rw [integral_sub iAB iC, integral_add iA iB]
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hD1.const_mul (Λ * euclideanNorm e))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hAb x)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hD1b (mul_nonneg hΛ0 he0)
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hK2.const_mul (Λ * (32 / R)))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hBb x)).trans ?_
      rw [integral_const_mul, ← hK₂]
      exact le_of_eq (by ring)
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hφD.const_mul (Λ * (32 / R)))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCb x)).trans ?_
      rw [integral_const_mul]
      calc Λ * (32 / R) * ∫ z, |φ z| * euclideanNorm (Dt z)
          ≤ Λ * (32 / R) * L₃ := mul_le_mul_of_nonneg_left hφDb (mul_nonneg hΛ0 h32)
        _ = Λ * L₃ * (32 / R) := by ring
  choose A B C hABC hA hAb hBb hCb using key
  have h32le : ∀ n : ℕ, 32 / ((n : ℝ) + 1) ≤ 32 := fun n =>
    div_le_self (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  refine ⟨?_, fun n => ?_⟩
  · have hAl : Tendsto A atTop (𝓝 (∫ x, dot ((a x).mulVec e) (Dt x))) := by
      have h := tendsto_integral_of_dominated_convergence
        (F := fun n : ℕ => fun x => Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x *
          dot ((a x).mulVec e) (Dt x)) (f := fun x => dot ((a x).mulVec e) (Dt x))
        (fun x => |dot ((a x).mulVec e) (Dt x)|)
        (fun n => ((cutoff_smooth _ _).continuous.aestronglyMeasurable).mul hdA) hAint.abs
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ _ x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ _ x))
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm x)
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
          have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
          show dot ((a x).mulVec e) (Dt x) =
            Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x * dot ((a x).mulVec e) (Dt x)
          rw [cutoff_eq_one _ _ (by linarith), one_mul])
      exact h.congr fun n => (hA n).symm
    have hBl : Tendsto B atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hBb n)
        (tendsto_const_div_cast_add_one (Λ * K₂))
    have hCl : Tendsto C atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hCb n)
        (tendsto_const_div_cast_add_one (Λ * L₃))
    have h := (hAl.add hBl).sub hCl
    rw [add_zero, sub_zero] at h
    exact h.congr fun n => (hABC n).symm
  · rw [hABC n]
    have h1 := hAb n
    have h2 := (hBb n).trans (mul_le_mul_of_nonneg_left (h32le n) (mul_nonneg hΛ0 hK₂0))
    have h3 := (hCb n).trans (mul_le_mul_of_nonneg_left (h32le n) (mul_nonneg hΛ0 hL₃0))
    calc |A n + B n - C n| = |(A n + B n) + -C n| := by rw [sub_eq_add_neg]
      _ ≤ |A n + B n| + |-C n| := abs_add_le _ _
      _ ≤ |A n| + |B n| + |C n| := by rw [abs_neg]; linarith [abs_add_le (A n) (B n)]
      _ ≤ _ := by nlinarith

/-! ## Removing the cutoff -/

/-- **The pairing of `P(t, y, ·)` with the corrector across a time interval** (R3b): for
`0 < t₁ < t₂`,
`∫ P(t₂, y, ·) φ - ∫ P(t₁, y, ·) φ = ∫_{(t₁, t₂]} ∫ a(z)e · ∇_zP(t, y, z) dz dt`,
for a weak solution `φ` of `∇·a(e + ∇φ) = 0` with `∫ e^{-|z|} φ² < ∞` and
`∫ Φ(s, z)|e + ∇φ(z)|² dz < ∞` for every `s > 0`. -/
theorem green_pairing_sub_eq (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (e : Vec d) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient univ φ g)
    (hloc : ∀ r : ℝ, 0 < r → MemLp φ 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)))
    (hdiv : HasWeakDivergence univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (hφm : AEStronglyMeasurable φ volume)
    (hφw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) < ⊤)
    (hgm : AEStronglyMeasurable g volume)
    (hgw : ∀ s : ℝ, 0 < s →
      Integrable (fun z => euclideanHeatKernel s z * euclideanSq (e + g z)))
    (y : Vec d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) :
    (∫ x, G t₂ y x * φ x) - (∫ x, G t₁ y x * φ x) =
      ∫ t in Ioc t₁ t₂, ∫ x, dot ((a x).mulVec e) (D t y x) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have ht₂ : 0 < t₂ := ht₁.trans h12
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨hCG, hGa, -⟩ := hbd a G DxG D hG hY
  obtain ⟨C₁, hC₁, hL1⟩ := exists_lintegral_greenGradient_le hE1 hΛ
  obtain ⟨M, hM⟩ := exists_lintegral_expWeight_gradY_le hE1 hΛ a hG hm hY y (t₂ := t₂) ht₁
  have hM' : ∀ t ∈ Icc t₁ t₂, ∫⁻ z, ENNReal.ofReal (Real.exp (euclideanNorm z) *
      euclideanSq (D t y z)) ≤ ENNReal.ofReal (max M 0) := fun t ht =>
    (hM t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  set Wφ := (∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2)).toReal with hWφdef
  have hWφ : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * φ z ^ 2) ≤
      ENNReal.ofReal Wφ := le_of_eq (ENNReal.ofReal_toReal hφw.ne).symm
  have hDmeas : ∀ t, Measurable (D t y) := fun t =>
    hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  -- the Gaussian majorant of `P(t, y, ·)` on `[t₁, t₂]`
  set c : ℝ := α / (4 * t₂) with hc
  have hc0 : 0 < c := by positivity
  set k : Vec d → ℝ := fun z => CG * t₁ ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (y - z))
    with hk
  have hk0 : ∀ z, 0 ≤ k z := fun z => by rw [hk]; positivity
  have hGk : ∀ t ∈ Icc t₁ t₂, ∀ z, |G t y z| ≤ |k z| := by
    intro t ht z
    have ht0 : 0 < t := ht₁.trans_le ht.1
    rw [abs_of_nonneg (hk0 z)]
    refine (hGa t ht0 y z).trans ?_
    have hpow : t ^ (-(d : ℝ) / 2) ≤ t₁ ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ht₁ ht.1 (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have hexp : Real.exp (-α * euclideanSq (y - z) / (4 * t)) ≤
        Real.exp (-c * euclideanSq (y - z)) := by
      apply Real.exp_le_exp.2
      have h := div_le_div_of_nonneg_left
        (mul_nonneg hα.le (euclideanSq_nonneg_cr (y - z)))
        (by positivity : 0 < 4 * t) (by linarith [ht.2] : 4 * t ≤ 4 * t₂)
      calc -α * euclideanSq (y - z) / (4 * t) = -(α * euclideanSq (y - z) / (4 * t)) := by ring
        _ ≤ -(α * euclideanSq (y - z) / (4 * t₂)) := neg_le_neg h
        _ = -c * euclideanSq (y - z) := by rw [hc]; ring
    show CG * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (y - z) / (4 * t)) ≤
      CG * t₁ ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (y - z))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hCG) hexp (Real.exp_pos _).le
      (by positivity)
  have hkc : Continuous k := by
    rw [hk]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_euclideanSq.comp (continuous_const.sub continuous_id))))
  obtain ⟨Ck, hCk, hkb⟩ := exists_gaussBound_of_le (k := k) (M := CG * t₁ ^ (-(d : ℝ) / 2))
    (by positivity) hc0 y fun z => by rw [abs_of_nonneg (hk0 z)]
  have hegm : AEStronglyMeasurable (fun x => e + g x) volume := aestronglyMeasurable_const.add hgm
  have hK2 : Integrable (fun z => |k z| * euclideanNorm (e + g z)) :=
    integrable_abs_mul_norm_of_heat hkc hegm hCk hkb (hgw Ck hCk)
  -- the cutoff identities
  have hcut := fun n : ℕ => cutoff_identity_corrector hE1 hΛ a hG hm hY e hw hloc hdiv y ht₁ h12
    (Nat.cast_add_one_pos n)
  -- the slices
  have hslice : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => ∫ x, G t y x *
      (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x * φ x)) atTop
      (𝓝 (∫ x, G t y x * φ x)) := by
    intro t ht
    obtain ⟨C', hC', hb'⟩ := exists_gaussBound_of_le (k := G t y)
      (M := CG * t ^ (-(d : ℝ) / 2)) (c := α / (4 * t)) (by positivity) (by positivity) y
      fun z => (hGa t ht y z).trans (le_of_eq (by
        rw [show -α * euclideanSq (y - z) / (4 * t) = -(α / (4 * t)) * euclideanSq (y - z) by
          ring]))
    have hGc := continuous_green_slice hG ht y
    have hGφ : Integrable (fun x => G t y x * φ x) :=
      (integrable_mul_of_expWeight hφm hφw hGc.aestronglyMeasurable hC' hb').congr
        (Eventually.of_forall fun x => mul_comm _ _)
    refine tendsto_integral_of_dominated_convergence (fun x => |G t y x * φ x|)
      (fun n => hGc.aestronglyMeasurable.mul
        (((cutoff_smooth _ _).continuous.aestronglyMeasurable).mul hφm)) hGφ.abs
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg _ _ x)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ _ x)) (abs_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm x)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      show G t y x * φ x =
        G t y x * (Lemma914.cutoff ((n : ℝ) + 1) (Nat.cast_add_one_pos n) x * φ x)
      rw [cutoff_eq_one _ _ (by linarith), one_mul]
  have hL := (hslice t₂ ht₂).sub (hslice t₁ ht₁)
  -- the time integrals
  have hflux : ∀ t ∈ Ioc t₁ t₂, _ := fun t ht => by
    have ht0 : 0 < t := ht₁.trans ht.1
    have hDt1 : Integrable (fun x => euclideanNorm (D t y x)) :=
      integrable_of_lintegral_ofReal
        (euclideanNorm_continuous.comp_aestronglyMeasurable (hDmeas t).aestronglyMeasurable)
        (fun x => euclideanNorm_nonneg_cr _)
        (lt_of_le_of_lt (hL1 a G DxG D hG hm hY t ht0 y) ENNReal.ofReal_lt_top)
    have hDt1b : ∫ x, euclideanNorm (D t y x) ≤ C₁ / Real.sqrt t₁ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
        euclideanNorm_nonneg_cr _)
        (euclideanNorm_continuous.comp_aestronglyMeasurable (hDmeas t).aestronglyMeasurable)]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((hL1 a G DxG D hG hm hY t ht0 y).trans (ENNReal.ofReal_le_ofReal ?_))
      exact div_le_div_of_nonneg_left hC₁.le (Real.sqrt_pos.2 ht₁)
        (Real.sqrt_le_sqrt ht.1.le)
    obtain ⟨hφD, hφDb⟩ := integrable_abs_mul_norm_of_exp hφm (hDmeas t).aestronglyMeasurable
      ENNReal.toReal_nonneg (le_max_right M 0) hWφ (hM' t ⟨ht.1.le, ht.2⟩)
    exact tendsto_flux_cutoff hΛ0 a e hφm hgm (hDmeas t).aestronglyMeasurable
      (continuous_green_slice hG ht0 y) hDt1 hDt1b (hGk t ⟨ht.1.le, ht.2⟩) hK2 hφD hφDb
  have : IsFiniteMeasure (volume.restrict (Ioc t₁ t₂)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hR := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc t₁ t₂))
    (f := fun t => ∫ x, dot ((a x).mulVec e) (D t y x))
    (fun _ => Λ * euclideanNorm e * (C₁ / Real.sqrt t₁) + 32 * Λ *
      (∫ z, |k z| * euclideanNorm (e + g z)) + 32 * Λ * ((Wφ + max M 0) / 2))
    (fun n => (hcut n).1.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      rw [Real.norm_eq_abs]; exact (hflux t ht).2 n)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hflux t ht).1)
  exact tendsto_nhds_unique (hL.congr fun n => (hcut n).2) hR

end CorrectorRepresentation

end QSH
