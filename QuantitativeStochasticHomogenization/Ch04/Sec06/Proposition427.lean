import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427ExpectationSum
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Step0All
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427HeatSemigroup
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient

/-!
# Proposition 4.27: the assembly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 4.27 (pp. 181–188), `d = 2`: for `s ∈ (0, 2)` there is `C(s, Λ)` such that
`|(φ_e ∗ Φ_r)(0) − (φ_e ∗ Φ_R)(0)| ≤ O_s(C log^{1/2}(R/r))` for `2 ≤ r`, `2r ≤ R`, `e ∈ B₁`
((4.147), `proposition_4_27`; the form `h427` of Lemmas 9.14/9.15 is `proposition_4_27_h427`).

Departure from the printed proof (erratum E-4.27-S6, E-4.154-scale): the proof runs in the metric of `ā`. In a
frame `U ā v = λ ⊙ U v` (`exists_eigenframe`) with `Q = Uᵀ diag(√λ)` (`p427_frameRoot_bounds`),
almost surely
`(φ_e ∗ Φ_r)(0) − (φ_e ∗ Φ_R)(0) = −W_r + W_R + ∫ ā∇H^ā · ∇φ_e` (Step 0 at `r` and `R`,
`p427_step0_forall`, and (4.150^ā), `p427_ae_formula_4_150`), and
`∫ ā∇H^ā · ∇φ_e = Rem + Y_1 + Σ_{k=2}^{k*} Y_k` ((4.159^ā), `p427_step4_random`), with
`Σ Y_k = −Σ (S_k − Y_k) + Σ (S_k − E S_k) + Σ (E S_k − E Y_k) + Σ E Y_k`: (4.163^ā)
(`p427_step7_abs_sub_sum_of_sk`), (4.168^ā) (`p427_step7_sum_of_step2_of_sk`), the part from
(4.163^ā) of the expectations (`p427_step7_expectation_sum_sub_of_sk`) and `|Σ E Y_k| ≤ C`
(`p427_step7_expectation_Y`, from `p427_expectation_heatGrad_bound`), all for one family `S_k`
(`p427_step6_sk_term`).

Step 6 at `k = 1` for `r < 4`: see `proposition_4_27`.
-/

open MeasureTheory
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-! ## The frame root of `ā` -/

private theorem p427_euclideanNorm_diagonal_mulVec_le {f : Fin 2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k, |f k| ≤ c) (v : Vec 2) :
    euclideanNorm (Matrix.diagonal f *ᵥ v) ≤ c * euclideanNorm v := by
  have hsq : ∀ k, f k ^ 2 ≤ c ^ 2 := fun k => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf k) 2
  unfold euclideanNorm
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  simp only [euclideanSq, dot, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  nlinarith [mul_le_mul_of_nonneg_right (hsq 0) (mul_self_nonneg (v 0)),
    mul_le_mul_of_nonneg_right (hsq 1) (mul_self_nonneg (v 1))]

/-- Departure from the printed proof (erratum E-4.27-S6): **the frame root of `ā`**. For an orthonormal frame `U`
and `1 ≤ λ_k ≤ Λ`, `Q = Uᵀ diag(√λ)` satisfies the conditions on `Q` of the Step lemmas with
`K = 4Λ`: `det Q` is a unit with `|det Q| ≥ 1`, `|Qv| ≤ K|v|`, `‖Q⁻¹‖ ≤ K` (for the sup norm)
and `|Q⁻¹v| ≤ |v|`. -/
theorem p427_frameRoot_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Mat 2} (hU : U.transpose * U = 1)
    {lam : Fin 2 → ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) :
    IsUnit (p427FrameRoot U lam).det ∧ 1 ≤ |(p427FrameRoot U lam).det| ∧
      (∀ v, euclideanNorm (p427FrameRoot U lam *ᵥ v) ≤ 4 * Λ * euclideanNorm v) ∧
      ‖p427MulVecCLM (p427FrameRoot U lam)⁻¹‖ ≤ 4 * Λ ∧
      ∀ v, euclideanNorm ((p427FrameRoot U lam)⁻¹ *ᵥ v) ≤ euclideanNorm v := by
  have hl0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have hs1 : ∀ k, 1 ≤ Real.sqrt (lam k) := fun k => by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hlam k).1
  have hdet : 1 ≤ |(p427FrameRoot U lam).det| := by
    rw [p427_abs_det_frameRoot hU, Fin.prod_univ_two]
    exact one_le_mul_of_one_le_of_one_le (hs1 0) (hs1 1)
  have hUt : U.transpose.transpose * U.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hU
  have hinv : ∀ v, euclideanNorm ((p427FrameRoot U lam)⁻¹ *ᵥ v) ≤ euclideanNorm v := fun v => by
    rw [p427FrameRoot_inv hU hl0, ← Matrix.mulVec_mulVec]
    refine (p427_euclideanNorm_diagonal_mulVec_le zero_le_one (fun k => ?_) _).trans
      (le_of_eq (by rw [one_mul, euclideanNorm_mulVec_of_orthogonal hU]))
    rw [abs_of_pos (inv_pos.mpr (one_pos.trans_le (hs1 k)))]
    exact inv_le_one_of_one_le₀ (hs1 k)
  refine ⟨isUnit_iff_ne_zero.mpr fun h => by rw [h, abs_zero] at hdet; linarith, hdet,
    fun v => ?_, ?_, hinv⟩
  · unfold p427FrameRoot
    rw [← Matrix.mulVec_mulVec, euclideanNorm_mulVec_of_orthogonal hUt]
    refine p427_euclideanNorm_diagonal_mulVec_le (by linarith) (fun k => ?_) v
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (lam k) ≤ Real.sqrt (Λ * Λ) :=
          Real.sqrt_le_sqrt ((hlam k).2.trans (le_mul_of_one_le_left (by linarith) hΛ))
      _ = Λ := Real.sqrt_mul_self (by linarith)
      _ ≤ 4 * Λ := by linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    rw [p427MulVecCLM_apply]
    calc ‖(p427FrameRoot U lam)⁻¹ *ᵥ v‖ ≤ euclideanNorm ((p427FrameRoot U lam)⁻¹ *ᵥ v) :=
          (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg _)).2 fun i => by
            rw [Real.norm_eq_abs]
            exact abs_apply_le_euclideanNorm _ i
      _ ≤ euclideanNorm v := hinv v
      _ ≤ (((2 : ℕ) : ℝ) + 1) * ‖v‖ := euclideanNorm_le_dimension_mul_norm v
      _ ≤ 4 * Λ * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          push_cast
          linarith

/-! ## Step 7: the expectations of the `G^ā` terms -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 10: **Step 7, `|Σ_{k=2}^{k*} E Y_k| ≤ C`**
(p. 188, the part of `|Σ E S_k| ≤ C` that is not from (4.163^ā)), with
`Y_k = ∫ η_k^ā ā∇G^ā · ∇φ_e` the `k`-th term of (4.159^ā) for the partition of Step 1
(`η̂ = p427PartProfile`) and `k* = n + 1`, `R ≤ r2^{k*} ≤ 2R`. Proof: by (4.159^ā)
(`p427_step4_random`, `s = 1`), `Σ_{k=2}^{k*} Y_k = ∫ ā∇H^ā · ∇φ_e − Y_1 − Rem` with
`E|Rem| ≤ 2θ`; `|E ∫ ā∇H^ā · ∇φ_e| ≤ C` (`p427_expectation_heatGrad_bound`, the corrector of `S`
moved to that of `S.doubleHalf` by `Corrector.ae_grad_eq`) and `E|Y_1| ≤ 2θ` (`p427_step2_term`).
The print's `C + C exp(−cr)` is proved as `C`. -/
theorem p427_step7_expectation_Y {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 →
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
      ∀ (r R : ℝ) (n : ℕ), 1 ≤ r → r ≤ R → R ≤ r * 2 ^ (n + 1) → r * 2 ^ (n + 1) ≤ 2 * R →
        |∑ k ∈ Finset.range n, ∫ w, (∫ x, p427Cutoff (p427FrameRoot U lam)
            (fun v => p427PartProfile (v / (r * 2 ^ (2 + k)) ^ 2)) x *
          dot (S.homogenized *ᵥ gradient (p427Green (p427FrameRoot U lam)) x)
            ((S.doubleHalf.corrector e).grad w x)) ∂P| ≤ C := by
  obtain ⟨hη, h0, h1, -, -, -, -⟩ := p427PartProfile_props
  have ha : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨θ4, hθ4, h4⟩ := p427_step4_random hΛ le_rfl one_lt_two (4 * Λ)
  obtain ⟨θ2, hθ2, h2⟩ := p427_step2_term hΛ one_pos one_lt_two ha hη h0 h1 (4 * Λ)
  obtain ⟨Cb, hCb, hb⟩ := p427_expectation_heatGrad_bound (d := 2) le_rfl hΛ
  refine ⟨Cb + 2 * θ2 + 2 * θ4, by linarith, ?_⟩
  intro P hP S e he U lam hU hlam hA r R n hr hrR hR1 hR2
  have := hP.1
  obtain ⟨hQu, hQd, hQK, hQiK, -⟩ := p427_frameRoot_bounds hΛ.le hU hlam
  set Yf : ℕ → CoefficientField 2 Λ → ℝ := fun j w => ∫ x, p427Cutoff (p427FrameRoot U lam)
      (fun v => p427PartProfile (v / (r * 2 ^ j) ^ 2)) x *
    dot (S.homogenized *ᵥ gradient (p427Green (p427FrameRoot U lam)) x)
      ((S.doubleHalf.corrector e).grad w x)
  set Zf : CoefficientField 2 Λ → ℝ := fun w => ∫ x, dot (S.homogenized *ᵥ
      gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
        ((S.doubleHalf.corrector e).grad w x)
  -- the terms `Y_j` are integrable and `E|Y_j| ≤ 2θ₂`
  have hY : ∀ j : ℕ, Integrable (Yf j) P ∧ ∫ w, |Yf j w| ∂P ≤ 2 * θ2 := fun j => by
    have hρ : (1 : ℝ) ≤ r * 2 ^ j := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ one_le_two)
    obtain ⟨hi, hle⟩ := p427_aeOsBound_integrable_and_integral_le
      (h2 P hP S e he _ hQu hQd hQK hQiK _ hρ) le_rfl
      (Filter.Eventually.of_forall fun w => abs_nonneg _)
    have hm : Measurable (Yf j) := p427_measurable_integral_dot (S.doubleHalf.corrector e)
      (c := p427Cutoff _ _) (p427_measurable_cutoff _ (hη.comp (contDiff_id.div_const _)))
      (p427_measurable_mulVec_gradient _ _)
    exact ⟨(integrable_norm_iff hm.aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using hi), hle⟩
  -- `E ∫ ā∇H^ā · ∇φ_e`, with the corrector of `S.doubleHalf`
  have hZZ : (fun w => ∫ x, dot (S.homogenized *ᵥ
      gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
        ((S.corrector e).grad w x)) =ᵐ[P] Zf := by
    filter_upwards [Corrector.ae_grad_eq le_rfl hΛ.le hP (S.corrector e)
      (S.doubleHalf.corrector e)] with w hw
    exact integral_congr_ae (hw.mono fun x hx => by simp only [hx])
  obtain ⟨hZi', hEZ⟩ := hb P hP S e he U hU lam hlam S.homogenized hA r R hr hrR
  have hZi : Integrable Zf P := hZi'.congr hZZ
  rw [integral_congr_ae hZZ] at hEZ
  -- the remainder of (4.159^ā)
  set D : CoefficientField 2 Λ → ℝ := fun w =>
    Zf w - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) w
  have hD4 : AEOsBound P (fun w => |D w|) 1 θ4 :=
    h4 P hP S e he U lam hU hlam hA _ rfl hQu hQd hQK hQiK r R (n + 1) hr hrR hR1 hR2
  obtain ⟨-, hDle⟩ := p427_aeOsBound_integrable_and_integral_le hD4 le_rfl
    (Filter.Eventually.of_forall fun w => abs_nonneg _)
  have hDi : Integrable D P := hZi.sub (integrable_finsetSum _ fun k _ => (hY (k + 1)).1)
  have hsum : ∀ w, ∑ k ∈ Finset.range n, Yf (2 + k) w = Zf w - Yf 1 w - D w := fun w => by
    have h := Finset.sum_range_succ' (fun k => Yf (k + 1) w) n
    have h' : ∑ k ∈ Finset.range n, Yf (k + 1 + 1) w = ∑ k ∈ Finset.range n, Yf (2 + k) w :=
      Finset.sum_congr rfl fun k _ => by rw [show k + 1 + 1 = 2 + k by omega]
    have hDw : D w = Zf w - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) w := rfl
    simp only [zero_add] at h
    linarith
  show |∑ k ∈ Finset.range n, ∫ w, Yf (2 + k) w ∂P| ≤ Cb + 2 * θ2 + 2 * θ4
  rw [← integral_finsetSum _ fun k _ => (hY (2 + k)).1,
    integral_congr_ae (Filter.Eventually.of_forall hsum),
    integral_sub (f := fun w => Zf w - Yf 1 w) (hZi.sub (hY 1).1) hDi,
    integral_sub hZi (hY 1).1]
  have hY1 : |∫ w, Yf 1 w ∂P| ≤ 2 * θ2 := abs_integral_le_integral_abs.trans (hY 1).2
  have hD1 : |∫ w, D w ∂P| ≤ 2 * θ4 := abs_integral_le_integral_abs.trans hDle
  rw [abs_le] at hEZ hY1 hD1 ⊢
  constructor <;> linarith [hEZ.1, hEZ.2, hY1.1, hY1.2, hD1.1, hD1.2]

/-! ## The assembly -/

/-- **Proposition 4.27**, (4.147) (`d = 2`): for `s ∈ (0, 2)` there is `C(s, Λ)` such that for
every `e ∈ B₁` and `r, R ∈ [2, ∞)` with `2r ≤ R`,
`|(φ_e ∗ Φ_r)(0) − (φ_e ∗ Φ_R)(0)| ≤ O_s(C log^{1/2}(R/r))`. The statement is
`proposition_4_27_statement_l269`.

Departure from the printed proof (erratum E-4.27-S6, E-4.154-scale): the proof of the module docstring, in the
metric of `ā` (frame `U ā v = λ ⊙ U v`, `Q = Uᵀ diag(√λ)`): Step 0 at `r` and `R`, (4.150^ā),
(4.159^ā), (4.163^ā), (4.168^ā) and the expectations of Step 7 at `s' = max s (3/2) ∈ (1, 2)`,
with `k* = n + 1`, `2^n ≤ R/r < 2^{n+1}` (so `k* ≥ 2`, `R ≤ r2^{k*} ≤ 2R`).
Filled gap: for `r < 4` the printed Step 6 at `k = 1` applies (4.160) and (4.165) at
`T₁ = (r/4)^{2/(1+ε)} < 1`, outside `T ⩾ 1`. Here `S₁` is not formed, for every `r`:
`Y₁ = O_s(C)` by (4.154^ā) for `G` (`p427_step2_term`, `ρ = 2r`) enters the `O_s(C)` of (4.167),
and Steps 6-7 run over `k ∈ {2, …, k*}` (`T_k ⩾ 1` there).
Filled gap: the proof fixes `s ∈ (1, 2)` (p. 182); smaller `s` by monotonicity of `O_s`
(`OsBound.mono_exponent`). -/
theorem proposition_4_27 {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
      ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
        (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z) volume ∧
          Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
        AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
            ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
          s (C * Real.sqrt (Real.log (R / r))) := by
  -- the exponent `s' ∈ (1, 2)` and the partition (`a = 1/16`, `b = 1`, `m = 3`)
  set s' : ℝ := max s (3 / 2)
  have hs'1 : 1 < s' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs'2 : s' < 2 := max_lt hs2 (by norm_num)
  have hss' : s ≤ s' := le_max_left _ _
  obtain ⟨hη, h0, h1, -, -, ham, hbm⟩ := p427PartProfile_props
  have ha : (0 : ℝ) < 1 / 16 := by norm_num
  -- the constants, chosen before the law
  obtain ⟨C0, hC0, hW⟩ := p427_step0_forall Λ s' hΛ (by linarith) hs'2
  obtain ⟨θ4, hθ4, h4⟩ := p427_step4_random hΛ hs'1.le hs'2 (4 * Λ)
  obtain ⟨θ2, hθ2, h2⟩ := p427_step2_term hΛ (by linarith) hs'2 ha hη h0 h1 (4 * Λ)
  obtain ⟨δ, Ck, hδ, -, hCk, Jδ, hJ, hsk⟩ :=
    p427_step6_sk_term hΛ hs'1.le hs'2 ha hη h0 h1 (4 * Λ) 3
  obtain ⟨C7, hC7, h7⟩ := p427_step7_sum_of_step2_of_sk hΛ hs'1 hs'2 ha hη h0 h1 (4 * Λ) 3
    ham hbm hδ hCk hJ hsk
  obtain ⟨CSY, hCSY, hSY⟩ := p427_step7_abs_sub_sum_of_sk hs'1.le hη h0 h1 (4 * Λ) 3 ham hbm
    hδ hCk hJ hsk
  obtain ⟨CE, hCE, hE⟩ := p427_step7_expectation_sum_sub_of_sk hΛ hs'1.le hs'2 ha hη h0 h1
    (4 * Λ) 3 ham hbm hδ hCk hJ hsk
  obtain ⟨CY, hCY, hEY⟩ := p427_step7_expectation_Y hΛ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set θc : ℝ := (CE + CY) / Real.log 2 ^ s'⁻¹
  have hθc0 : 0 < θc := div_pos (by linarith) (Real.rpow_pos_of_pos hl2 _)
  set Θ : ℝ := 2 * C0 + θ4 + θ2 + CSY + 2 * C7 + θc with hΘ
  have hexp : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  have hΘ0 : 0 < Θ := by rw [hΘ]; linarith
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * Θ / Real.sqrt (Real.log 2),
    div_pos (mul_pos (Real.rpow_pos_of_pos hexp _) hΘ0)
      (Real.sqrt_pos.mpr hl2), ?_⟩
  intro P hP S e he r R hr hrR
  have := hP.1
  have he1 : euclideanNorm e ≤ 1 := he.le
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hRr : r ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  refine ⟨((S.corrector e).ae_heatCalculus hΛ.le).mono fun a ha =>
    ⟨ha.2.1 0 r hr0, ha.2.1 0 R hR0⟩, ?_⟩
  -- the frame of `ā` and `k* = n + 1`
  obtain ⟨U, lam, hU, hA, hlam⟩ :=
    exists_eigenframe S.symmetric (S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ))
  obtain ⟨hQu, hQd, hQK, hQiK, hQi⟩ := p427_frameRoot_bounds hΛ.le hU hlam
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := R / r) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hr0]; linarith) one_lt_two
  have hn1' : (2 : ℝ) ^ n * r ≤ R := (le_div_iff₀ hr0).mp hn1
  have hn2' : R < 2 ^ (n + 1) * r := (div_lt_iff₀ hr0).mp hn2
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, zero_add, pow_one] at hn2'
      linarith
    · exact h
  have hRn : R ≤ r * 2 ^ (n + 1) := by linarith
  have hRn2 : r * 2 ^ (n + 1) ≤ 2 * R := by rw [pow_succ]; linarith
  have h2n : (2 : ℝ) ^ (n - 1) * r ≤ R :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le n 1)) hr0.le).trans hn1'
  have hk0 : (2 : ℝ) ^ 3 ≤ r * 2 ^ 2 := by norm_num; linarith
  -- the random terms
  set Yf : ℕ → CoefficientField 2 Λ → ℝ := fun j w => ∫ x, p427Cutoff (p427FrameRoot U lam)
      (fun v => p427PartProfile (v / (r * 2 ^ j) ^ 2)) x *
    dot (S.homogenized *ᵥ gradient (p427Green (p427FrameRoot U lam)) x)
      ((S.doubleHalf.corrector e).grad w x)
  set Zf : CoefficientField 2 Λ → ℝ := fun w => ∫ x, dot (S.homogenized *ᵥ
      gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) x)
        ((S.doubleHalf.corrector e).grad w x)
  set Sf : ℕ → CoefficientField 2 Λ → ℝ := fun k =>
    p427StepS Jδ S.homogenized (p427FrameRoot U lam) p427PartProfile 1 δ 3 e r (2 + k)
  set ES : ℕ → ℝ := fun k => ∫ w, Sf k w ∂P
  set EY : ℕ → ℝ := fun k => ∫ w, Yf (2 + k) w ∂P
  set L : ℝ := Real.sqrt (Real.log (R / r) / Real.log 2) with hL
  have hlog : Real.log 2 ≤ Real.log (R / r) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hr0]; linarith)
  have hL1 : 1 ≤ L := by
    rw [hL, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ((one_le_div hl2).mpr hlog)
  obtain ⟨Xr, hXr, hWr⟩ := hW P hP S e he1 U lam hU hA hlam r hr1
  obtain ⟨XR, hXR, hWR⟩ := hW P hP S e he1 U lam hU hA hlam R (by linarith)
  have h7' := h7 P hP S e he1 _ hQu hQd hQK hQiK hQi r R 2 n hr1 hrR hk0 hn0 h2n
  have hA1 : AEOsBound P Xr s' C0 := hXr.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)
  have hA2 : AEOsBound P XR s' C0 := hXR.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)
  have hA3 : AEOsBound P (fun w => |Zf w - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) w|) s' θ4 :=
    h4 P hP S e he1 U lam hU hlam hA _ rfl hQu hQd hQK hQiK r R (n + 1) hr1 hRr hRn hRn2
  have hA4 : AEOsBound P (fun w => |Yf 1 w|) s' θ2 :=
    h2 P hP S e he1 _ hQu hQd hQK hQiK (r * 2 ^ 1) (by norm_num; linarith)
  have hA5 : AEOsBound P (fun w => ∑ k ∈ Finset.range n, |Sf k w - Yf (2 + k) w|) s' CSY :=
    hSY P hP S e he1 _ hQu hQd hQK hQiK hQi r 2 n hr1 hk0
  have hA6 : AEOsBound P (fun w => max (∑ k ∈ Finset.range n, (Sf k w - ES k)) 0) s'
      (C7 * L) :=
    ⟨(h7'.1.1.max measurable_const).aemeasurable, h7'.1.2.1, h7'.1.2.2.1,
      by simpa only [max_assoc, max_self] using h7'.1.2.2.2⟩
  have hA7 : AEOsBound P (fun w => max (-∑ k ∈ Finset.range n, (Sf k w - ES k)) 0) s'
      (C7 * L) :=
    ⟨(h7'.2.1.max measurable_const).aemeasurable, h7'.2.2.1, h7'.2.2.2.1,
      by simpa only [max_assoc, max_self] using h7'.2.2.2.2⟩
  have hA8 : AEOsBound P (fun _ => CE + CY) s' θc :=
    (osBound_of_le_const measurable_const (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
      (Filter.EventuallyEq.refl _ _)
  have h1s := hs'1.le
  have hT := ((((((hA1.add hA2 h1s).add hA3 h1s).add hA4 h1s).add hA5 h1s).add hA6 h1s).add
    hA7 h1s).add hA8 h1s
  -- almost surely, the decomposition
  have hle : ∀ᵐ a ∂P, |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
      ∫ z, heatKernel 0 R z * (S.corrector e).potential a z| ≤
      Xr a + XR a + |Zf a - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a| + |Yf 1 a| +
        ∑ k ∈ Finset.range n, |Sf k a - Yf (2 + k) a| +
        max (∑ k ∈ Finset.range n, (Sf k a - ES k)) 0 +
        max (-∑ k ∈ Finset.range n, (Sf k a - ES k)) 0 + (CE + CY) := by
    filter_upwards [hWr, hWR, p427_ae_formula_4_150 hΛ.le (S.corrector e) hU hlam hA,
      Corrector.ae_grad_eq le_rfl hΛ.le hP (S.corrector e) (S.doubleHalf.corrector e)]
      with a ha1 ha2 ha3 ha4
    have h150 := ha3 r R hr0 hRr
    have hZ : (∫ y, dot (S.homogenized *ᵥ
        gradient (p427AdaptedHeatPotential (p427FrameRoot U lam) r R) y)
          ((S.corrector e).grad a y)) = Zf a :=
      integral_congr_ae (ha4.mono fun x hx => by simp only [hx])
    have e1 : ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a =
        Yf 1 a + ∑ k ∈ Finset.range n, Yf (2 + k) a := by
      have h' : ∑ k ∈ Finset.range n, Yf (k + 1 + 1) a = ∑ k ∈ Finset.range n, Yf (2 + k) a :=
        Finset.sum_congr rfl fun k _ => by rw [show k + 1 + 1 = 2 + k by omega]
      rw [Finset.sum_range_succ', h', zero_add]
      ring
    have e2 : ∑ k ∈ Finset.range n, Yf (2 + k) a =
        -∑ k ∈ Finset.range n, (Sf k a - Yf (2 + k) a) +
          ∑ k ∈ Finset.range n, (Sf k a - ES k) + ∑ k ∈ Finset.range n, (ES k - EY k) +
          ∑ k ∈ Finset.range n, EY k := by
      simp only [Finset.sum_sub_distrib]
      ring
    have hSY1 := Finset.abs_sum_le_sum_abs (fun k => Sf k a - Yf (2 + k) a) (Finset.range n)
    have hE1 : |∑ k ∈ Finset.range n, (ES k - EY k)| ≤ CE :=
      hE P hP S e he1 _ hQu hQd hQK hQiK hQi r 2 n hr1 hk0
    have hEY1 : |∑ k ∈ Finset.range n, EY k| ≤ CY := hEY P hP S e he1 U lam hU hlam hA r R n hr1
      hRr hRn hRn2
    rw [abs_le] at hE1 hEY1 hSY1 ha1 ha2 ⊢
    have := le_max_left (∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_max_left (-∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_max_right (∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_max_right (-∑ k ∈ Finset.range n, (Sf k a - ES k)) 0
    have := le_abs_self (Zf a - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a)
    have := neg_abs_le (Zf a - ∑ k ∈ Finset.range (n + 1), Yf (k + 1) a)
    have := le_abs_self (Yf 1 a)
    have := neg_abs_le (Yf 1 a)
    constructor <;> linarith [ha1.1, ha2.1, ha1.2.1, ha1.2.2, ha2.2.1, ha2.2.2, hSY1.1, hSY1.2,
      hE1.1, hE1.2, hEY1.1, hEY1.2]
  have hmeas : AEMeasurable (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
      ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|) P :=
    continuous_abs.measurable.comp_aemeasurable
      ((S.corrector e).aemeasurable_heatAverage_sub hΛ.le 0 0 hr0 hR0)
  have hfin := hT.of_le_ae hmeas hle
  -- the constants: `θ ≤ Θ L`, and the exponent `s ≤ s'`
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ c * L := fun c hc => le_mul_of_one_le_right hc hL1
  have hθT : C0 + C0 + θ4 + θ2 + CSY + C7 * L + C7 * L + θc ≤ Θ * L := by
    rw [hΘ, show (2 * C0 + θ4 + θ2 + CSY + 2 * C7 + θc) * L =
      2 * (C0 * L) + θ4 * L + θ2 * L + CSY * L + 2 * (C7 * L) + θc * L by ring]
    linarith [key C0 hC0.le, key θ4 hθ4.le, key θ2 hθ2.le, key CSY hCSY.le, key θc hθc0.le]
  obtain ⟨Y, hXY, hY⟩ := (hfin.mono_scale hθT).exists_osBound
  refine ((hY.mono_exponent hs0 hss').aeOsBound_of_ae_eq hXY).mono_scale (le_of_eq ?_)
  rw [hL, Real.sqrt_div (by linarith) (Real.log 2)]
  ring

/-- **Proposition 4.27 in the form `h427`** of Lemmas 9.14 and 9.15 (`lemma_9_14_of`,
`lemma_9_15_of`, Ch09/Sec02): the body is the text of the statement
(`proposition_4_27`), so this discharges the hypothesis `h427` of Lemma 9.14/9.15. -/
theorem proposition_4_27_h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))) :=
  fun _ hΛ _ hs0 hs2 => proposition_4_27 hΛ hs0 hs2

/-- **Proposition 4.27 for `1 ≤ Λ`**. At unit ellipticity the corrector is almost everywhere
constant, and every heat average of it has that value since the heat kernel has mass one.
The heat averages are integrable and their difference vanishes almost surely. -/
theorem proposition_4_27_of_one_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
      ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
        (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z) volume ∧
          Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
        AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
            ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
          s (C * Real.sqrt (Real.log (R / r))) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S e _ r R hr hR => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    have hR0 : 0 < R := by linarith
    have hscale : 0 < 1 * Real.sqrt (Real.log (R / r)) :=
      mul_pos one_pos (Real.sqrt_pos.2 (Real.log_pos ((lt_div_iff₀ hr0).2 (by linarith))))
    let φ := S.corrector e
    have havg : ∀ᵐ a ∂P, ∃ c : ℝ, ∀ ρ : ℝ, 0 < ρ →
        Integrable (fun z => heatKernel 0 ρ z * φ.potential a z) volume ∧
        (∫ z, heatKernel 0 ρ z * φ.potential a z) = c := by
      filter_upwards [φ.ae_grad_eq_zero_of_unit_ellipticity (by norm_num), φ.weak_gradient]
        with a hzero hweak
      obtain ⟨c, hc⟩ := exists_ae_eq_comp_sub_add_const (by norm_num) hweak
        (hasWeakGradient_const (d := 2) 0) 0 (hzero.mono fun _ hx => hx)
      refine ⟨c, fun ρ hρ => ?_⟩
      have heq : (fun z => heatKernel 0 ρ z * φ.potential a z) =ᵐ[volume]
          (fun z => heatKernel 0 ρ z * c) := hc.mono fun z hz => by simp [hz]
      refine ⟨((integrable_heatKernel 0 hρ).mul_const c).congr heq.symm, ?_⟩
      rw [integral_congr_ae heq, integral_mul_const, integral_heatKernel 0 hρ, one_mul]
    refine ⟨havg.mono fun a ⟨c, hc⟩ => ⟨(hc r hr0).1, (hc R hR0).1⟩, ?_⟩
    have h0 : OsBound P (fun _ => 0) s (1 * Real.sqrt (Real.log (R / r))) := by
      refine ⟨measurable_const, hs0, hscale, ?_⟩
      simp [Real.zero_rpow hs0.ne']
    apply h0.aeOsBound_of_ae_eq
    filter_upwards [havg] with a ⟨c, hc⟩
    rw [(hc r hr0).2, (hc R hR0).2, sub_self, abs_zero]
  · exact proposition_4_27 hΛ hs0 hs2

end QSH
