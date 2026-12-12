import QuantitativeStochasticHomogenization.AppD.HeatFlowRepresentation

/-!
# Appendix D: the square function of one term `∂^β Φ(t, ·) ∗ f_β`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, Proof of Proposition D.1 for `α ∈ ℕ`, Step 1, (c) (AKM.txt 29785-29791): for
`f ∈ L^p(ℝ^d)` and a word `v` of length `k ⩽ α`,
`‖(∫_0^1 t^α |∂^v Φ(t, ·) ∗ f|² dt/t)^{1/2}‖_{L^p} ⩽ C ‖f‖_{L^p}`.
* `k ⩾ 1` (`rpow_heatSquareWord_le_of_pos`): `t^α ⩽ t^k` on `(0, 1]` and (D.3) with `α = 0`
  (`heatSquareFunction_lq_le`, which is (D.8)), as printed;
* `k = 0` (`rpow_heatSquareWord_nil_le`): the fill F3, by (D.9) with `k = 0` and Lemma D.4.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The square function of one term, `x ↦ ∫_0^1 t^α |∂^l Φ(t, ·) ∗ F|²(x) dt/t`. -/
def heatSquareWord (α : ℕ) (l : List (Fin d)) (F : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
    ENNReal.ofReal (kconv (heatKernelDeriv t l) F x ^ 2)

/-- For a word `v` of length `k ⩽ α`:
`∫_0^1 t^α |∂^v Φ(t) ∗ F|² dt/t ⩽ ∫_0^∞ t^k |∇^k Φ(t) ∗ F|² dt/t`. -/
theorem heatSquareWord_le_heatGradSq {α : ℕ} (v : ShortWord d α) (F : Vec d → ℝ) (x : Vec d) :
    heatSquareWord α v.list F x ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (v.1 : ℕ) / t) *
      ENNReal.ofReal (heatGradSq v.1 t F x) := by
  unfold heatSquareWord
  refine (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_).trans
    (lintegral_mono_set Ioc_subset_Ioi_self)
  have hk : (v.1 : ℕ) ≤ α := Nat.le_of_lt_succ v.1.2
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one ht.1.le ht.2 hk) ht.1.le
  · unfold heatGradSq ShortWord.list
    exact Finset.single_le_sum (f := fun w : Fin v.1 → Fin d =>
      kconv (heatKernelDeriv t (List.ofFn w)) F x ^ 2) (fun w _ => sq_nonneg _)
      (Finset.mem_univ v.2)

/-- **The terms `1 ⩽ |β| ⩽ α`** (AKM.txt 29785-29791, as printed): `t^α ⩽ t^{|β|}` on `(0, 1]` and
(D.3) with `α = 0` (`heatSquareFunction_lq_le`). -/
theorem rpow_heatSquareWord_le_of_pos (α : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ShortWord d α), 1 ≤ (v.1 : ℕ) → ∀ F : Vec d → ℝ,
      MemLp F (ENNReal.ofReal p) volume →
        (∫⁻ x, heatSquareWord α v.list F x ^ (p / 2)) ^ (1 / p) ≤
          ENNReal.ofReal C * eLpNorm F (ENNReal.ofReal p) volume := by
  have hex : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ k → ∀ f : Vec d → ℝ,
      MemLp f (ENNReal.ofReal p) volume →
        (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (p / 2)) ^ (1 / p) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p)) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨C, hC0, hC⟩ := heatSquareFunction_lq_le (d := d) k hk hp
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hk⟩
  choose C hC0 hC using hex
  have hp0 : 0 < p := by linarith
  refine ⟨∑ k ∈ Finset.range (α + 1), C k, Finset.sum_nonneg fun k _ => hC0 k,
    fun v hv F hF => ?_⟩
  have hCk : C v.1 ≤ ∑ k ∈ Finset.range (α + 1), C k :=
    Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_range.mpr v.1.2)
  have hnorm : (∫⁻ x, ‖F x‖ₑ ^ p) ^ (1 / p) = eLpNorm F (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x, heatSquareWord α v.list F x ^ (p / 2)) ^ (1 / p)
      ≤ (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (v.1 : ℕ) / t) *
          ENNReal.ofReal (heatGradSq v.1 t F x)) ^ (p / 2)) ^ (1 / p) := by
        gcongr with x
        exact heatSquareWord_le_heatGradSq v F x
    _ ≤ ENNReal.ofReal (C v.1) * (∫⁻ x, ‖F x‖ₑ ^ p) ^ (1 / p) := hC v.1 hv F hF
    _ ≤ _ := by
        rw [hnorm]
        gcongr

theorem heatSmooth_neg_appD (t : ℝ) (F : Vec d → ℝ) (x : Vec d) :
    heatSmooth t (fun y => -F y) x = -heatSmooth t F x := by
  unfold heatSmooth
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_neg,
    integral_neg]

theorem maximalFunction_neg_appD (F : Vec d → ℝ) :
    maximalFunction (fun y => -F y) = maximalFunction F := by
  funext x
  simp [maximalFunction]

/-- **The term `β = 0`**.
Filled gap (d1u F3; FILL ROUTE check lc-chk2 d1u: SOUND): AKM.txt 29785-29791 cites Proposition
D.2, but (D.3) requires k > α ⩾ 0 and does not cover the term β = 0. That term is bounded by the
book's tools from the proof of D.2: |Φ(t,·) ∗ F| ⩽ C·MF ((D.9) with k = 0), ∫_0^1 t^{α−1} dt = 1/α
(α ⩾ 1), and Lemma D.4. The terms 1 ⩽ |β| ⩽ α follow the print: t^α ⩽ t^{|β|} on (0, 1] and (D.3)
with α = 0.

Here `t^{α-1} ⩽ 1` on `(0, 1]` is used, so `∫_0^1 t^{α-1} dt = 1/α ⩽ 1` enters as `⩽ 1`. -/
theorem rpow_heatSquareWord_nil_le (α : ℕ) (hα : 1 ≤ α) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → ℝ, MemLp F (ENNReal.ofReal p) volume →
      (∫⁻ x, heatSquareWord α [] F x ^ (p / 2)) ^ (1 / p) ≤
        ENNReal.ofReal C * eLpNorm F (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC0, hC⟩ := ofReal_heatSmooth_le_maximal (d := d)
  have hp0 : 0 < p := by linarith
  refine ⟨C * maximalConstant d (ENNReal.ofReal p), ?_, fun F hF => ?_⟩
  · refine mul_nonneg hC0 ?_
    unfold maximalConstant
    split_ifs
    · norm_num
    · refine mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg (by positivity) ?_) _)
      rw [ENNReal.toReal_ofReal hp0.le]
      linarith
  set M := maximalFunction F with hM
  have hpt : ∀ x, heatSquareWord α [] F x ≤ (ENNReal.ofReal C * M x) ^ 2 := by
    intro x
    unfold heatSquareWord
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
          ENNReal.ofReal (kconv (heatKernelDeriv t []) F x ^ 2)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (ENNReal.ofReal C * M x) ^ 2 := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          have h1 : ENNReal.ofReal (t ^ α / t) ≤ 1 := by
            refine ENNReal.ofReal_le_one.mpr ?_
            rw [div_le_one ht.1]
            calc t ^ α ≤ t ^ 1 := pow_le_pow_of_le_one ht.1.le ht.2 hα
              _ = t := pow_one t
          have h2 : ‖kconv (heatKernelDeriv t []) F x‖ₑ ≤ ENNReal.ofReal C * M x := by
            change ‖heatSmooth t F x‖ₑ ≤ _
            rw [Real.enorm_eq_ofReal_abs, abs_eq_max_neg, ENNReal.ofReal_max]
            refine max_le (hC F hF.aestronglyMeasurable t ht.1 x) ?_
            have h := hC (fun y => -F y) hF.aestronglyMeasurable.neg t ht.1 x
            rwa [heatSmooth_neg_appD, maximalFunction_neg_appD] at h
          rw [ofReal_sq_eq_enorm_sq]
          calc ENNReal.ofReal (t ^ α / t) * ‖kconv (heatKernelDeriv t []) F x‖ₑ ^ 2
              ≤ 1 * (ENNReal.ofReal C * M x) ^ 2 := by gcongr
            _ = _ := one_mul _
      _ = (ENNReal.ofReal C * M x) ^ 2 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hD4 := lemmaD4 (ENNReal.one_lt_ofReal.mpr hp) hF
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top (measurable_maximalFunction F).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at hD4
  simp only [enorm_eq_self] at hD4
  calc (∫⁻ x, heatSquareWord α [] F x ^ (p / 2)) ^ (1 / p)
      ≤ (∫⁻ x, ((ENNReal.ofReal C * M x) ^ 2) ^ (p / 2)) ^ (1 / p) := by
        gcongr with x
        exact hpt x
    _ = (∫⁻ x, ENNReal.ofReal C ^ p * M x ^ p) ^ (1 / p) := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (p / 2) = p by ring, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    _ = ENNReal.ofReal C * (∫⁻ x, M x ^ p) ^ (1 / p) := by
        rw [lintegral_const_mul _ ((measurable_maximalFunction F).pow_const p),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (maximalConstant d (ENNReal.ofReal p)) *
          eLpNorm F (ENNReal.ofReal p) volume) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC0]

end QSH
