import QuantitativeStochasticHomogenization.AppB.TraceScaleSum
import QuantitativeStochasticHomogenization.AppB.TraceMiddleTerm

/-!
# Near pairs: the dyadic shells

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources.

For `t_k = t₀ 2^{-k}`, a pair `x ≠ y` with `|x − y| < t₀` lies in exactly one shell
`t_{k+1} < |x − y| ≤ t_k`, where `enorm_sub_le_coneIncrement` at the scale `k` and `|x − y|^{-s} ≤ t_{k+1}^{-s}` apply.

* `add_add_rpow_le`: `(a + b + c)^q ≤ 2^{q−1} 2^{q−1} (a^q + b^q + c^q)`;
* `exists_mem_dyadic_shell`: the shell index of `0 < δ < t₀`;
* `lintegral_lintegral_near_le`: on a set `Γ` of finite `μH[d − 1]`-measure with
  `μH[d − 1](Γ ∩ cube z (4 t_k)) ≤ M'_k`,
  `∫_Γ ∫_Γ 1_{|x − y| < t₀} |f(x) − f(y)|^q |x − y|^{-s} ≤ 2^{q−1} 2^{q−1} ∑_k t_{k+1}^{-s}
    (2 M'_k ∫_Γ (∑_{j ≥ k} a_j⁺)^q + ∫_Γ ∫_Γ 1_{|x − y| ≤ t_k} |(f)_{Q_k⁺(x)} − (f)_{Q_k⁺(y)}|^q)`.

Distances are those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `(a + b + c)^q ≤ 2^{q−1} 2^{q−1} (a^q + b^q + c^q)` for `q ≥ 1`. -/
theorem add_add_rpow_le (a b c : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (a + b + c) ^ q ≤ 2 ^ (q - 1) * 2 ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by
  have h1 : (1 : ℝ≥0∞) ≤ 2 ^ (q - 1) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (0 : ℝ) ≤ q - 1 by linarith)
  calc (a + b + c) ^ q ≤ 2 ^ (q - 1) * ((a + b) ^ q + c ^ q) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ 2 ^ (q - 1) * (2 ^ (q - 1) * (a ^ q + b ^ q) + 2 ^ (q - 1) * c ^ q) := by
        gcongr
        · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
        · exact le_mul_of_one_le_left' h1
    _ = _ := by ring

/-- **The shell index.** For `0 < δ < t₀` there is `k` with `t₀ 2^{-(k+1)} < δ ≤ t₀ 2^{-k}`. -/
theorem exists_mem_dyadic_shell {t₀ δ : ℝ} (hδ : 0 < δ) (hδt : δ < t₀) :
    ∃ k : ℕ, t₀ * (2⁻¹ : ℝ) ^ (k + 1) < δ ∧ δ ≤ t₀ * (2⁻¹ : ℝ) ^ k := by
  classical
  have ht₀ : 0 < t₀ := hδ.trans hδt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / t₀ by positivity)
    (by norm_num : (2⁻¹ : ℝ) < 1)
  have hN' : t₀ * (2⁻¹ : ℝ) ^ N < δ := by
    have := (lt_div_iff₀ ht₀).1 hN
    linarith
  set P : ℕ → Prop := fun k => δ ≤ t₀ * (2⁻¹ : ℝ) ^ k with hP
  have hP0 : P 0 := by simp only [hP, pow_zero, mul_one]; exact hδt.le
  refine ⟨Nat.findGreatest P N, ?_, Nat.findGreatest_spec (Nat.zero_le N) hP0⟩
  by_cases hk : Nat.findGreatest P N + 1 ≤ N
  · exact not_le.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hk)
  · have : Nat.findGreatest P N = N := le_antisymm (Nat.findGreatest_le N) (by omega)
    have h := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
    rw [this] at h
    exact absurd h (not_le.2 hN')

/-- **The dyadic shells.** On a set `Γ` of finite `μH[d − 1]`-measure with
`μH[d − 1](Γ ∩ cube z (4 t_k)) ≤ M'_k` (`t_k = t₀ 2^{-k}`), for `s ≥ 0`, `q ≥ 1` and a continuous
`f`, the near pairs are bounded by the cone increments and the middle terms. -/
theorem lintegral_lintegral_near_le {Γ : Set (Vec d)} (hΓ : MeasurableSet Γ)
    (hΓfin : μH[(d : ℝ) - 1] Γ ≠ ⊤) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {s : ℝ} (hs : 0 ≤ s) {M' : ℕ → ℝ≥0∞}
    (hM' : ∀ k z, μH[(d : ℝ) - 1] (Γ ∩ cube z (4 * (t₀ * (2⁻¹ : ℝ) ^ k))) ≤ M' k)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} (hf : Continuous f) :
    ∫⁻ x in Γ, ∫⁻ y in Γ, {p : Vec d × Vec d | dist p.1 p.2 < t₀}.indicator
        (fun p => ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y)
        ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
      2 ^ (q - 1) * 2 ^ (q - 1) * ∑' k : ℕ, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
        (2 * (M' k * ∫⁻ x in Γ, (∑' j, coneIncrement Q i L t₀ f x (k + j)) ^ q
          ∂μH[(d : ℝ) - 1]) +
        ∫⁻ x in Γ, ∫⁻ y in Γ, {p : Vec d × Vec d | dist p.1 p.2 ≤ t₀ * (2⁻¹ : ℝ) ^ k}.indicator
          (fun p => ‖coneMean Q i L t₀ f p.1 k - coneMean Q i L t₀ f p.2 k‖ₑ ^ q) (x, y)
          ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1]) := by
  set σ : Measure (Vec d) := (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ with hσ
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.2 hΓfin
  have hq0 : 0 < q := by linarith
  set t : ℕ → ℝ := fun k => t₀ * (2⁻¹ : ℝ) ^ k with ht
  set S : ℕ → Vec d → ℝ≥0∞ := fun k x => ∑' j, coneIncrement Q i L t₀ f x (k + j) with hS
  set D : ℕ → Vec d × Vec d → ℝ≥0∞ :=
    fun k p => ‖coneMean Q i L t₀ f p.1 k - coneMean Q i L t₀ f p.2 k‖ₑ with hD
  set W : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (t (k + 1)) ^ (-s) with hW
  set sh : ℕ → Set (Vec d × Vec d) :=
    fun k => {p | t (k + 1) < dist p.1 p.2} ∩ {p | dist p.1 p.2 ≤ t k} with hsh
  set B : ℕ → Set (Vec d × Vec d) := fun k => {p | dist p.1 p.2 ≤ t k} with hB
  have hSm : ∀ k, Measurable (S k) := fun k =>
    Measurable.tsum fun j => measurable_coneIncrement Q i L t₀ hf (k + j)
  have hDm : ∀ k, Measurable (D k) := fun k =>
    (((measurable_coneMean Q i L t₀ hf k).comp measurable_fst).sub
      ((measurable_coneMean Q i L t₀ hf k).comp measurable_snd)).enorm
  have hshm : ∀ k, MeasurableSet (sh k) := fun k =>
    (measurableSet_lt measurable_const continuous_dist.measurable).inter
      (measurableSet_le continuous_dist.measurable measurable_const)
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_le continuous_dist.measurable measurable_const
  set A : ℕ → Vec d × Vec d → ℝ≥0∞ := fun k => (sh k).indicator fun p => S k p.1 ^ q with hA
  set T : ℕ → Vec d × Vec d → ℝ≥0∞ := fun k p =>
    A k p + (B k).indicator (fun p => D k p ^ q) p + A k p.swap with hT
  have hAm : ∀ k, Measurable (A k) := fun k =>
    (((hSm k).comp measurable_fst).pow_const _).indicator (hshm k)
  have hTm : ∀ k, Measurable (T k) := fun k =>
    ((hAm k).add (((hDm k).pow_const _).indicator (hBm k))).add ((hAm k).comp measurable_swap)
  -- pointwise: the shell of the pair
  have hpt : ∀ p : Vec d × Vec d, {p : Vec d × Vec d | dist p.1 p.2 < t₀}.indicator
      (fun p => ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) p ≤
      2 ^ (q - 1) * 2 ^ (q - 1) * ∑' k, W k * T k p := by
    rintro ⟨x, y⟩
    by_cases hp : dist x y < t₀
    swap
    · rw [indicator_of_notMem (show (x, y) ∉ {p : Vec d × Vec d | dist p.1 p.2 < t₀} from hp)]
      exact bot_le
    rw [indicator_of_mem (show (x, y) ∈ {p : Vec d × Vec d | dist p.1 p.2 < t₀} from hp)]
    by_cases hxy : x = y
    · subst hxy
      simp [ENNReal.zero_rpow_of_pos hq0]
    obtain ⟨k, hk1, hk2⟩ := exists_mem_dyadic_shell (dist_pos.2 hxy) hp
    have hmem : (x, y) ∈ sh k := ⟨hk1, hk2⟩
    have hTk : T k (x, y) = S k x ^ q + D k (x, y) ^ q + S k y ^ q := by
      have hmem' : (x, y).swap ∈ sh k := by
        simp only [Prod.swap_prod_mk]
        exact ⟨show t (k + 1) < dist y x by rw [dist_comm]; exact hk1,
          show dist y x ≤ t k by rw [dist_comm]; exact hk2⟩
      rw [hT]
      dsimp only
      rw [hA]
      dsimp only
      rw [indicator_of_mem hmem, indicator_of_mem hmem', indicator_of_mem hmem.2]
      rfl
    calc ‖f (x, y).1 - f (x, y).2‖ₑ ^ q * ENNReal.ofReal (dist (x, y).1 (x, y).2) ^ (-s)
        ≤ (2 ^ (q - 1) * 2 ^ (q - 1) * T k (x, y)) * W k := by
          gcongr
          · rw [hTk]
            refine le_trans ?_ (add_add_rpow_le _ _ _ hq)
            exact ENNReal.rpow_le_rpow (enorm_sub_le_coneIncrement hQ i L ht₀ hf x y k) hq0.le
          · show _ ≤ ENNReal.ofReal (t (k + 1)) ^ (-s)
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk1.le) hs)
      _ = 2 ^ (q - 1) * 2 ^ (q - 1) * (W k * T k (x, y)) := by ring
      _ ≤ _ := by gcongr; exact ENNReal.le_tsum (f := fun k => W k * T k (x, y)) k
  -- integrate
  have hshell : ∀ k x, ∫⁻ y, A k (x, y) ∂σ ≤ S k x ^ q * M' k := fun k x => by
    calc ∫⁻ y, A k (x, y) ∂σ = ∫⁻ y, (Prod.mk x ⁻¹' sh k).indicator (fun _ => S k x ^ q) y ∂σ :=
          rfl
      _ ≤ S k x ^ q * σ (Prod.mk x ⁻¹' sh k) := lintegral_indicator_const_le _ _
      _ ≤ S k x ^ q * M' k := by
          gcongr
          rw [hσ, Measure.restrict_apply' hΓ, inter_comm]
          refine le_trans (measure_mono (inter_subset_inter_right Γ (show Prod.mk x ⁻¹' sh k ⊆
            cube x (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) from fun y hy l => ?_))) (hM' k x)
          have := (dist_le_pi_dist x y l).trans hy.2
          rw [Real.dist_eq, abs_sub_comm] at this
          have : 0 < t k := by positivity
          have htk : t k = t₀ * (2⁻¹ : ℝ) ^ k := rfl
          show |y l - x l| < 4 * (t₀ * (2⁻¹ : ℝ) ^ k) / 2
          linarith
  have hAint : ∀ k, ∫⁻ p, A k p ∂σ.prod σ ≤ M' k * ∫⁻ x, S k x ^ q ∂σ := fun k => by
    rw [lintegral_prod _ (hAm k).aemeasurable, mul_comm,
      ← lintegral_mul_const _ ((hSm k).pow_const _)]
    exact lintegral_mono fun x => hshell k x
  calc ∫⁻ x, ∫⁻ y, {p : Vec d × Vec d | dist p.1 p.2 < t₀}.indicator
        (fun p => ‖f p.1 - f p.2‖ₑ ^ q * ENNReal.ofReal (dist p.1 p.2) ^ (-s)) (x, y) ∂σ ∂σ
      ≤ ∫⁻ x, ∫⁻ y, 2 ^ (q - 1) * 2 ^ (q - 1) * ∑' k, W k * T k (x, y) ∂σ ∂σ :=
        lintegral_mono fun x => lintegral_mono fun y => hpt (x, y)
    _ = ∫⁻ p, 2 ^ (q - 1) * 2 ^ (q - 1) * ∑' k, W k * T k p ∂σ.prod σ :=
        (lintegral_prod _ ((Measurable.tsum fun k =>
          (hTm k).const_mul _).const_mul _).aemeasurable).symm
    _ = 2 ^ (q - 1) * 2 ^ (q - 1) * ∑' k, W k * ∫⁻ p, T k p ∂σ.prod σ := by
        rw [lintegral_const_mul _ (Measurable.tsum fun k => (hTm k).const_mul _),
          lintegral_tsum fun k => ((hTm k).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun k => lintegral_const_mul _ (hTm k)
    _ ≤ _ := by
        gcongr with k
        rw [hT]
        dsimp only
        rw [lintegral_add_left (f := fun p => A k p + (B k).indicator (fun p => D k p ^ q) p)
          ((hAm k).add (((hDm k).pow_const _).indicator (hBm k))),
          lintegral_add_left (hAm k), lintegral_prod_swap (A k),
          lintegral_prod _ (((hDm k).pow_const _).indicator (hBm k)).aemeasurable]
        have h := hAint k
        calc ∫⁻ p, A k p ∂σ.prod σ + ∫⁻ x, ∫⁻ y, (B k).indicator (fun p => D k p ^ q) (x, y) ∂σ ∂σ +
              ∫⁻ p, A k p ∂σ.prod σ
            ≤ M' k * ∫⁻ x, S k x ^ q ∂σ + ∫⁻ x, ∫⁻ y, (B k).indicator (fun p => D k p ^ q) (x, y)
                ∂σ ∂σ + M' k * ∫⁻ x, S k x ^ q ∂σ := by gcongr
          _ = _ := by ring

end QSH
