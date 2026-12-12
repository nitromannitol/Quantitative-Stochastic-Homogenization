import QuantitativeStochasticHomogenization.AppD.HeatSquareWord

/-!
# Appendix D: Proposition D.1 for `α ∈ ℕ`, the second inequality of (D.1)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proposition D.1, (D.1) (AKM.txt 29086-29100); proof, Step 1 (AKM.txt 29765-29793):
`(∫_{ℝ^d} (∫_0^1 (t^{α/2} |(u ∗ Φ(t, ·))(x)|)² dt/t)^{p/2} dx)^{1/p} ⩽ C ‖u‖_{W^{-α,p}(ℝ^d)}`
(`propositionD1_integer_upper`). Printed route (Step 1, AKM.txt 29765-29793); Filled gaps F1
(Remark B.6 at order α on ℝ^d), F2 (heat flow independent of the representation), F3 (term β = 0)
(FILL ROUTE check lc-chk2 d1u: SOUND).
* (a) Remark B.6 at order `α` on `ℝ^d` (`remark_B_6_integer_euclidean`, F1):
  `⟨u, g⟩ = Σ_v ∫ F_v ∂^v g`, `‖F_v‖_{L^p} ⩽ C ‖u‖_{W^{-α,p}}`, `v` over the words of length `⩽ α`;
* (b) `|u ∗ Φ(t, ·)| ⩽ Σ_v |∂^v Φ(t, ·) ∗ F_v|` (`abs_distribHeatFlow_le_of_representation`, F2);
* (c) the square function of each term by Proposition D.2 (`rpow_heatSquareWord_le_of_pos`) and,
  for `v = ∅`, by (D.9) and Lemma D.4 (`rpow_heatSquareWord_nil_le`, F3); the terms are summed with
  `(Σ_{i ⩽ N} a_i)² ⩽ N Σ a_i²` and `(Σ_{i ⩽ N} b_i)^s ⩽ N^s Σ b_i^s`, which only fixes `C`.
If `‖u‖_{W^{-α,p}} = ∞` the inequality is trivial.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `(Σ_{i ⩽ N} b_i)^s ⩽ N^s Σ b_i^s` for `s > 0`. -/
theorem finset_sum_rpow_le_card_rpow_mul {N : ℕ} (b : Fin N → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (∑ i, b i) ^ s ≤ (N : ℝ≥0∞) ^ s * ∑ i, b i ^ s := by
  set X := ∑ i, b i ^ s
  have hb : ∀ i, b i ≤ X ^ s⁻¹ := by
    intro i
    calc b i = (b i ^ s) ^ s⁻¹ := (ENNReal.rpow_rpow_inv hs.ne' (b i)).symm
      _ ≤ X ^ s⁻¹ := by
          gcongr
          exact Finset.single_le_sum (f := fun j => b j ^ s) (fun _ _ => zero_le)
            (Finset.mem_univ i)
  calc (∑ i, b i) ^ s ≤ (∑ _i : Fin N, X ^ s⁻¹) ^ s := by
        gcongr with i
        exact hb i
    _ = (N : ℝ≥0∞) ^ s * X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.rpow_inv_rpow hs.ne']

/-- The word lists of length `0` are empty. -/
theorem ShortWord.list_eq_nil {α : ℕ} (v : ShortWord d α) (hv : (v.1 : ℕ) = 0) : v.list = [] :=
  List.eq_nil_of_length_eq_zero (by simp [ShortWord.list, hv])

/-- **Proposition D.1, the second inequality of (D.1)** (AKM.txt 29086-29100; proof, Step 1,
AKM.txt 29765-29793): printed route (Step 1, AKM.txt 29765-29793); Filled gaps F1 (Remark B.6 at
order α on ℝ^d), F2 (heat flow independent of the representation), F3 (term β = 0) (FILL ROUTE
check lc-chk2 d1u: SOUND). -/
theorem propositionD1_integer_upper : propositionD1_integer_upper_statement d := by
  intro α hα p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨C1, hC1, h1⟩ := rpow_heatSquareWord_le_of_pos (d := d) α hp
  obtain ⟨C0, hC0, h0⟩ := rpow_heatSquareWord_nil_le (d := d) α hα hp
  set N := Fintype.card (ShortWord d α) with hN
  set R := remarkB6IntegerConst d α with hR
  have hR0 : 0 ≤ R := by
    rw [hR]
    unfold remarkB6IntegerConst
    positivity
  set Cw := C0 + C1 with hCw
  set K : ℝ := (N : ℝ) * N * (Cw * R) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + 1, by positivity, fun S f hf => ?_⟩
  set U := negativeIntegerSobolevNormDistrib α p S f with hU
  by_cases hu : U = ⊤
  · rw [hu, ENNReal.mul_top (by simp; linarith)]
    exact le_top
  obtain ⟨F, hFm, hrep, hFn⟩ := remark_B_6_integer_euclidean α hp hf hu
  set ℓ : Fin N → List (Fin d) := fun i => (shortWordEnum d α i).list with hℓ
  set T : Fin N → Vec d → ℝ≥0∞ := fun i x => heatSquareWord α (ℓ i) (F i) x with hT
  -- jointly measurable versions of the terms
  have hHex : ∀ i, ∃ H : ℝ × Vec d → ℝ, Measurable H ∧
      ∀ t, 0 < t → ∀ x, kconv (heatKernelDeriv t (ℓ i)) (F i) x = H (t, x) := fun i =>
    exists_measurable_kconv_heatKernelDeriv (ℓ i) (hFm i).aestronglyMeasurable
  choose H hHm hH using hHex
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (t ^ α / t) :=
    ((measurable_id.pow_const α).div measurable_id).ennreal_ofReal
  have hTeq : ∀ i x, T i x = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
      ENNReal.ofReal (H i (t, x) ^ 2) := by
    intro i x
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hH i t ht.1 x]
  have hTm : ∀ i, Measurable (T i) := by
    intro i
    have h : Measurable fun z : Vec d × ℝ => ENNReal.ofReal (z.2 ^ α / z.2) *
        ENNReal.ofReal (H i (z.2, z.1) ^ 2) :=
      (hw.comp measurable_snd).mul
        (((hHm i).comp (measurable_snd.prodMk measurable_fst)).pow_const 2).ennreal_ofReal
    have hfun : T i = fun x => ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
        ENNReal.ofReal (H i (t, x) ^ 2) := funext (hTeq i)
    rw [hfun]
    exact h.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
  -- the pointwise inner bound: (b) and `(Σ a_i)² ⩽ N Σ a_i²`
  have hinner : ∀ x, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
      ENNReal.ofReal (distribHeatFlow S f t x ^ 2) ≤ (N : ℝ≥0∞) * ∑ i, T i x := by
    intro x
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
          ENNReal.ofReal (distribHeatFlow S f t x ^ 2)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∑ i, (N : ℝ≥0∞) * (ENNReal.ofReal (t ^ α / t) *
            ENNReal.ofReal (kconv (heatKernelDeriv t (ℓ i)) (F i) x ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          have hb := abs_distribHeatFlow_le_of_representation hp hf ℓ hFm hrep ht.1 x
          have hsq : distribHeatFlow S f t x ^ 2 ≤
              (N : ℝ) * ∑ i, kconv (heatKernelDeriv t (ℓ i)) (F i) x ^ 2 := by
            calc distribHeatFlow S f t x ^ 2 = |distribHeatFlow S f t x| ^ 2 := (sq_abs _).symm
              _ ≤ (∑ i, |kconv (heatKernelDeriv t (ℓ i)) (F i) x|) ^ 2 := by
                  gcongr
              _ ≤ (Finset.univ : Finset (Fin N)).card *
                    ∑ i, |kconv (heatKernelDeriv t (ℓ i)) (F i) x| ^ 2 :=
                  sq_sum_le_card_mul_sum_sq
              _ = _ := by
                  rw [Finset.card_univ, Fintype.card_fin]
                  simp only [sq_abs]
          calc ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (distribHeatFlow S f t x ^ 2)
              ≤ ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal
                  ((N : ℝ) * ∑ i, kconv (heatKernelDeriv t (ℓ i)) (F i) x ^ 2) := by
                gcongr
            _ = _ := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, Finset.mul_sum,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
      _ = (N : ℝ≥0∞) * ∑ i, T i x := by
          rw [lintegral_finsetSum' _ fun i _ => ?_, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
            rfl
          · refine (AEMeasurable.const_mul ?_ _)
            have hmT : Measurable fun t : ℝ => ENNReal.ofReal (t ^ α / t) *
                ENNReal.ofReal (H i (t, x) ^ 2) :=
              hw.mul (((hHm i).comp (measurable_id.prodMk measurable_const)).pow_const
                2).ennreal_ofReal
            refine hmT.aemeasurable.congr ?_
            refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
            simp only [hH i t ht.1 x]
  -- each term
  have hY : ∀ i, ∫⁻ x, T i x ^ (p / 2) ≤
      (ENNReal.ofReal (Cw * R) * U) ^ p := by
    intro i
    have hroot : (∫⁻ x, T i x ^ (p / 2)) ^ (1 / p) ≤
        ENNReal.ofReal Cw * eLpNorm (F i) (ENNReal.ofReal p) volume := by
      by_cases hv : ((shortWordEnum d α i).1 : ℕ) = 0
      · have hl : ℓ i = [] := ShortWord.list_eq_nil _ hv
        simp only [hT, hl]
        refine (h0 (F i) (hFm i)).trans ?_
        gcongr
        linarith
      · refine (h1 (shortWordEnum d α i) (Nat.one_le_iff_ne_zero.mpr hv) (F i) (hFm i)).trans ?_
        gcongr
        linarith
    have h2 : ∫⁻ x, T i x ^ (p / 2) ≤
        (ENNReal.ofReal Cw * eLpNorm (F i) (ENNReal.ofReal p) volume) ^ p := by
      calc ∫⁻ x, T i x ^ (p / 2) = ((∫⁻ x, T i x ^ (p / 2)) ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ _ := by gcongr
    refine h2.trans (ENNReal.rpow_le_rpow ?_ hp0.le)
    calc ENNReal.ofReal Cw * eLpNorm (F i) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal Cw * (ENNReal.ofReal R * U) := by gcongr; exact hFn i
      _ = ENNReal.ofReal (Cw * R) * U := by
          rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
  -- assembling
  have hN1 : (1 : ℝ≥0∞) ≤ N := by
    have : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨0, Fin.elim0⟩⟩
    exact_mod_cast this
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hN0 : (N : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hN1).ne'
  set Y := ENNReal.ofReal (Cw * R) * U with hYdef
  have hmain : heatSquareFunctionDistrib α p S f ≤ ENNReal.ofReal K * U := by
    unfold heatSquareFunctionDistrib
    calc (∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
          ENNReal.ofReal (distribHeatFlow S f t x ^ 2)) ^ (p / 2)) ^ (1 / p)
        ≤ (∫⁻ x, ((N : ℝ≥0∞) * ∑ i, T i x) ^ (p / 2)) ^ (1 / p) := by
          gcongr with x
          exact hinner x
      _ ≤ (∫⁻ x, (N : ℝ≥0∞) ^ (p / 2) * ((N : ℝ≥0∞) ^ (p / 2) * ∑ i, T i x ^ (p / 2))) ^
            (1 / p) := by
          gcongr with x
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          gcongr
          exact finset_sum_rpow_le_card_rpow_mul _ (by positivity)
      _ = ((N : ℝ≥0∞) ^ (p / 2) * ((N : ℝ≥0∞) ^ (p / 2) * ∑ i, ∫⁻ x, T i x ^ (p / 2))) ^
            (1 / p) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hNt),
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hNt),
            lintegral_finsetSum _ fun i _ => (hTm i).pow_const _]
      _ ≤ ((N : ℝ≥0∞) ^ (p / 2) * ((N : ℝ≥0∞) ^ (p / 2) * ∑ _i : Fin N, Y ^ p)) ^ (1 / p) := by
          gcongr with i
          exact hY i
      _ = ((N : ℝ≥0∞) ^ p * ((N : ℝ≥0∞) * Y ^ p)) ^ (1 / p) := by
          rw [← mul_assoc, ← ENNReal.rpow_add _ _ hN0 hNt, add_halves, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((N : ℝ≥0∞) ^ p * ((N : ℝ≥0∞) ^ p * Y ^ p)) ^ (1 / p) := by
          gcongr
          calc (N : ℝ≥0∞) = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ (N : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow_of_exponent_le hN1 hp.le
      _ = (N : ℝ≥0∞) * N * Y := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc]
      _ = ENNReal.ofReal K * U := by
          rw [hK, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) * N),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hYdef,
            ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ Cw)]
          ring
  refine hmain.trans ?_
  gcongr
  linarith

/-- The approved statement holds (check). -/
example : propositionD1_integer_upper_statement d := propositionD1_integer_upper

end QSH
