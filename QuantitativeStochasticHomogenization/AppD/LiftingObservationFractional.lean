import QuantitativeStochasticHomogenization.AppD.LiftingCutoff

/-!
# Appendix D, the observation of Proposition D.5: the case `α ∉ ℕ` and the full statement

The second conjunct of `liftingObservation_statement` (`α = m + β`, `β ∈ (0, 1)`; AKM.txt
30018-30020) and `liftingObservation : liftingObservation_statement d`.

For `|w| = m`, `[∂_w u]_{β,q}` is bounded through the duality of `LiftingGagliardoDuality` by
`|∫ ∂_w u · TH| = |⟨u, ∂_w TH⟩|` over tests `H` on `ℝ^d × ℝ^d` with `‖H‖_{L^{q'}} ≤ 1`. The
heat-flow Taylor formula (D.21) with `n = k` (`distribPairing_eq_taylor_kernel`) splits this
pairing into:
* the low terms, bounded by `C ‖u‖_{L^q}` (`exists_enorm_integral_low_le`);
* the remainder `∑_o ± ∫ u ∂_{A_o} Ψ_o`, with `|A_o| = k` and `Ψ_o = P ∗ ∂_{B_o} TH`.
  `|∫ u ∂_{A_o} Ψ_o| ≤ C ‖∂_{A_o} u‖_{W^{-(k-m-1+σ),q}} ‖Ψ_o‖_{W^{k-m-1+σ,q'}}`
  (`exists_abs_integral_mul_foldr_le`), with `σ = 1 - β`, and `‖Ψ_o‖ ≤ C ‖H‖_{L^{q'}}`
  (`exists_fractionalSobolevNorm_kconv_taylorKernel_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The tests `Ψ` -/

/-- **The tests `Ψ = P ∗ ∂_B TH`**: `‖Ψ‖_{W^{M+1-β,q'}} ≤ C ‖H‖_{L^{q'}(ℝ^d × ℝ^d)}` for
`|B| + M ≤ 2n + 1`. -/
theorem exists_fractionalSobolevNorm_kconv_taylorKernel_le (hd : 0 < d) {q β : ℝ} (hq : 1 < q)
    (hβ : 0 < β) (hβ1 : β < 1) (n M : ℕ) (B : List (Fin d)) (hB : B.length + M ≤ 2 * n + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Vec d × Vec d → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
      tsupport H ⊆ offDiagonal d →
      fractionalSobolevNorm M (1 - β) (q / (q - 1))
          (kconv (taylorKernel n []) (B.foldr coordinateDerivative (gagliardoDual β q H))) ≤
        ENNReal.ofReal C *
          (∫⁻ r, ‖H r‖ₑ ^ (q / (q - 1)) ∂(volume.prod volume)) ^ (1 / (q / (q - 1))) := by
  set p := q / (q - 1) with hpdef
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hp := hpq.pos
  have hε0 : 0 < min β (1 - β) / 2 := half_pos (lt_min hβ (sub_pos.2 hβ1))
  have hεβ : min β (1 - β) / 2 < β := by linarith [min_le_left β (1 - β)]
  have hεσ : min β (1 - β) / 2 < 1 - β := by linarith [min_le_right β (1 - β)]
  obtain ⟨ca, hca, hA⟩ := exists_lintegral_kconv_gagliardoDual_le hd hpq hβ
    (show β < (β + 1) / 2 by linarith)
  obtain ⟨cb, hcb, hS⟩ := exists_fractionalSeminorm_kconv_gagliardoDual_le hd hpq hβ hε0 hεβ hεσ
  set X := fun H : Vec d × Vec d → ℝ => (∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p)
  have hν : ∀ ν : List (Fin d), ∃ c : ℝ, 0 ≤ c ∧ (ν.length ≤ M → ∀ H : Vec d × Vec d → ℝ,
      ContDiff ℝ ∞ H → HasCompactSupport H → tsupport H ⊆ offDiagonal d →
      eLpNorm (ν.foldr coordinateDerivative (kconv (taylorKernel n [])
          (B.foldr coordinateDerivative (gagliardoDual β q H)))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal c * X H ∧
      fractionalSeminorm (1 - β) p (ν.foldr coordinateDerivative (kconv (taylorKernel n [])
          (B.foldr coordinateDerivative (gagliardoDual β q H)))) ≤ ENNReal.ofReal c * X H) := by
    intro ν
    by_cases hνM : ν.length ≤ M
    swap
    · exact ⟨0, le_rfl, fun h => absurd h hνM⟩
    have hγ : (ν ++ B).reverse.length ≤ 2 * n + 1 := by
      simp only [List.length_reverse, List.length_append]; omega
    obtain ⟨C1, hC1, h1⟩ := exists_lintegral_taylorKernel_translate_le n _ hγ
      (show 0 < (β + 1) / 2 by linarith) (show (β + 1) / 2 < 1 by linarith)
    obtain ⟨C2, hC2, h2⟩ := exists_lintegral_taylorKernel_translate₂_le n _ hγ hε0
      (by linarith)
    refine ⟨ca * C1 + cb * C2, by positivity, fun _ H hH hHc hsupp => ?_⟩
    have hT := contDiff_gagliardoDual β q hH hHc hsupp
    have hTc := hasCompactSupport_gagliardoDual β q hHc
    have hK := integrable_taylorKernel n _ hγ
    have hBs := foldr_coordinateDerivative_smooth hT hTc B
    have heq : ν.foldr coordinateDerivative (kconv (taylorKernel n [])
        (B.foldr coordinateDerivative (gagliardoDual β q H))) =
        kconv (taylorKernel n (ν ++ B).reverse) (gagliardoDual β q H) := by
      rw [foldr_coordinateDerivative_kconv
        (integrable_taylorKernel n [] (by simp)).locallyIntegrable hBs.1 hBs.2,
        ← List.foldr_append]
      funext x
      have hγ' := hγ
      simp only [List.length_reverse, List.length_append] at hγ'
      exact kconv_taylorKernel_foldr n (ν ++ B) (by rw [List.length_append]; omega) hT hTc x
    rw [heq]
    constructor
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top
        (contDiff_kconv hK.locallyIntegrable hT hTc).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp.le]
      exact (hA _ C1 hC1 hK (measurable_taylorKernel n _) h1 H hH hHc hsupp).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hcb hC2])) le_rfl)
    · exact (hS _ C2 hC2 hK (measurable_taylorKernel n _) h2 H hH hHc hsupp).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hca hC1])) le_rfl)
  choose c hc0 hc using hν
  have hs0 : 0 ≤ ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → Fin d, c (List.ofFn w) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => hc0 _
  refine ⟨(∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → Fin d, c (List.ofFn w)) +
    ∑ w : Fin M → Fin d, c (List.ofFn w), add_nonneg hs0 (Finset.sum_nonneg fun w _ => hc0 _),
    fun H hH hHc hsupp => ?_⟩
  rw [ENNReal.ofReal_add hs0 (Finset.sum_nonneg fun w _ => hc0 _), add_mul,
    ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun w _ => hc0 _,
    ENNReal.ofReal_sum_of_nonneg fun w _ => hc0 _, Finset.sum_mul, Finset.sum_mul]
  unfold fractionalSobolevNorm fractionalSobolevSeminorm
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [ENNReal.ofReal_sum_of_nonneg fun w _ => hc0 _, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => (hc (List.ofFn w) ?_ H hH hHc hsupp).1
    rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · exact (hc (List.ofFn w) (by rw [List.length_ofFn]) H hH hHc hsupp).2

/-! ## The pairing with `TH` -/

private theorem ofReal_abs_sum_mul_le {ι : Type*} (s : Finset ι) (c a : ι → ℝ) :
    ENNReal.ofReal |∑ i ∈ s, c i * a i| ≤
      ∑ i ∈ s, ENNReal.ofReal |c i| * ENNReal.ofReal |a i| := by
  calc _ ≤ ENNReal.ofReal (∑ i ∈ s, |c i| * |a i|) := ENNReal.ofReal_le_ofReal
        ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp_rw [abs_mul])))
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]

private theorem le_sum_ofFn {k : ℕ} (f : List (Fin d) → ℝ≥0∞) (A : List (Fin d))
    (hA : A.length = k) : f A ≤ ∑ w : Fin k → Fin d, f (List.ofFn w) := by
  subst hA
  exact (le_of_eq (by rw [List.ofFn_get])).trans (Finset.single_le_sum
    (f := fun w : Fin A.length → Fin d => f (List.ofFn w)) (fun _ _ => zero_le)
    (Finset.mem_univ A.get))

private theorem abs_neg_one_pow_div (j a : ℕ) : |(-1 : ℝ) ^ j / (a : ℝ)| = 1 / a := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]

/-- **The pairing `⟨u, ∂_v TH⟩`**, `|v| = m < k`: bounded by
`C (‖u‖_{L^q} + ∑_{|w| = k} ‖∂_w u‖_{W^{-(k-m-1+σ),q}})` for `‖H‖_{L^{q'}} ≤ 1`, `σ = 1 - β`. -/
theorem exists_abs_distribPairing_gagliardoDual_le (hd : 0 < d) {q β : ℝ} (hq : 1 < q)
    (hβ : 0 < β) (hβ1 : β < 1) {k m : ℕ} (hmk : m < k) (v : List (Fin d)) (hv : v.length = m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal q) volume →
      ∀ H : Vec d × Vec d → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
        tsupport H ⊆ offDiagonal d →
        (∫⁻ r, ‖H r‖ₑ ^ (q / (q - 1)) ∂(volume.prod volume)) ^ (1 / (q / (q - 1))) ≤ 1 →
        ENNReal.ofReal |distribPairing {v} (fun _ => u) (gagliardoDual β q H)| ≤
          ENNReal.ofReal C * (eLpNorm u (ENNReal.ofReal q) volume + ∑ w : Fin k → Fin d,
            negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q (List.ofFn w) u) := by
  set p := q / (q - 1) with hpdef
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hp1 : 1 < p := hpq.lt
  have hBlen : ∀ o : Fin (k + 1) → Fin d,
      ((doubledList o ++ v).drop k).length + (k - m - 1) ≤ 2 * k + 1 := fun o => by
    simp only [List.length_drop, List.length_append, length_doubledList, hv]; omega
  have hAlen : ∀ o : Fin (k + 1) → Fin d, ((doubledList o ++ v).take k).length = k := fun o => by
    simp only [List.length_take, List.length_append, length_doubledList, hv]; omega
  choose CΨ hCΨ0 hCΨ using fun o : Fin (k + 1) → Fin d =>
    exists_fractionalSobolevNorm_kconv_taylorKernel_le hd hq hβ hβ1 k (k - m - 1) _ (hBlen o)
  obtain ⟨C7, hC7, h7⟩ := exists_abs_integral_mul_foldr_le (d := d) (sub_pos.2 hβ1)
    (by linarith) hq (k - m - 1)
  choose cl hcl0 hcl using fun B : List (Fin d) => exists_enorm_integral_low_le hd hpq hβ hβ1 [] B
  set Clow := ∑ j ∈ Finset.range (k + 1), 1 / (j ! : ℝ) *
    ∑ o' : Fin j → Fin d, cl (doubledList o' ++ v).reverse with hClow
  set Chigh := 1 / (k ! : ℝ) * ∑ o : Fin (k + 1) → Fin d, C7 * CΨ o with hChigh
  have hClow0 : 0 ≤ Clow := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun o' _ => hcl0 _)
  have hChigh0 : 0 ≤ Chigh :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun o _ => mul_nonneg hC7 (hCΨ0 o))
  refine ⟨Clow + Chigh, add_nonneg hClow0 hChigh0, fun u hu H hH hHc hsupp hHn => ?_⟩
  set X := eLpNorm u (ENNReal.ofReal q) volume
  set S := ∑ w : Fin k → Fin d,
    negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q (List.ofFn w) u
  have hT := contDiff_gagliardoDual β q hH hHc hsupp
  have hTc := hasCompactSupport_gagliardoDual β q hHc
  rw [distribPairing_eq_taylor_kernel hq hu hT hTc v k k]
  -- the low terms
  have hlow : ∀ j, ENNReal.ofReal |∫ x, distribHeatFlow {v} (fun _ => u) 1 x *
      iterLaplacian j (gagliardoDual β q H) x| ≤
      ENNReal.ofReal (∑ o' : Fin j → Fin d, cl (doubledList o' ++ v).reverse) * X := by
    intro j
    simp only [distribHeatFlow, Finset.sum_singleton]
    rw [integral_kconv_mul_iterLaplacian_eq_sum hq hu hT hTc v (Nat.zero_le _) one_pos le_rfl,
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun o' _ => hcl0 _, Finset.sum_mul]
    refine (ofReal_abs_sum_mul_le _ _ _).trans (Finset.sum_le_sum fun o' _ => ?_)
    rw [abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul, List.take_zero,
      List.drop_zero, ← Real.enorm_eq_ofReal_abs]
    exact (hcl _ u hu H hH hHc hsupp).trans (le_of_le_of_eq (mul_le_mul' le_rfl hHn) (mul_one _))
  -- the remainder
  have hhigh : ∀ o : Fin (k + 1) → Fin d, ENNReal.ofReal |∫ x, u x *
      ((doubledList o ++ v).take k).foldr coordinateDerivative (kconv (taylorKernel k [])
        (((doubledList o ++ v).drop k).foldr coordinateDerivative (gagliardoDual β q H))) x| ≤
      ENNReal.ofReal (C7 * CΨ o) * S := fun o => by
    have hBs := foldr_coordinateDerivative_smooth hT hTc ((doubledList o ++ v).drop k)
    have hN := hCΨ o H hH hHc hsupp
    refine (h7 _ u _ hu (contDiff_kconv (integrable_taylorKernel k [] (by simp)).locallyIntegrable
      hBs.1 hBs.2) (fun m' => (memLp_foldr_kconv_taylorKernel hp1 k hBs.1 hBs.2 m').1)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top hHn)) hN)).trans ?_
    calc _ ≤ ENNReal.ofReal C7 * S * ENNReal.ofReal (CΨ o) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_sum_ofFn (fun l =>
            negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q l u) _ (hAlen o)))
            (hN.trans (le_of_le_of_eq (mul_le_mul' le_rfl hHn) (mul_one _)))
      _ = _ := by rw [ENNReal.ofReal_mul hC7]; ring
  have hL : ENNReal.ofReal |∑ j ∈ Finset.range (k + 1), (-1) ^ j / (j ! : ℝ) *
      ∫ x, distribHeatFlow {v} (fun _ => u) 1 x * iterLaplacian j (gagliardoDual β q H) x| ≤
      ENNReal.ofReal Clow * X := by
    refine (ofReal_abs_sum_mul_le _ _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun j _ =>
      mul_le_mul' le_rfl (hlow j)) ?_)
    rw [hClow, ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun o' _ => hcl0 _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_neg_one_pow_div, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hR : ENNReal.ofReal |(-1) ^ (k + v.length) / (k ! : ℝ) * ∑ o : Fin (k + 1) → Fin d,
      ∫ x, u x * ((doubledList o ++ v).take k).foldr coordinateDerivative
        (kconv (taylorKernel k []) (((doubledList o ++ v).drop k).foldr coordinateDerivative
          (gagliardoDual β q H))) x| ≤ ENNReal.ofReal Chigh * S := by
    rw [Finset.mul_sum]
    refine (ofReal_abs_sum_mul_le _ _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun o _ =>
      mul_le_mul' le_rfl (hhigh o)) ?_)
    calc _ = (∑ o : Fin (k + 1) → Fin d, ENNReal.ofReal (1 / (k ! : ℝ) * (C7 * CΨ o))) * S := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [abs_neg_one_pow_div, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun o _ =>
            mul_nonneg (by positivity) (mul_nonneg hC7 (hCΨ0 o)), hChigh]
          congr 2
          rw [Finset.mul_sum]
  calc _ ≤ ENNReal.ofReal (|∑ j ∈ Finset.range (k + 1), (-1) ^ j / (j ! : ℝ) *
        ∫ x, distribHeatFlow {v} (fun _ => u) 1 x * iterLaplacian j (gagliardoDual β q H) x| +
        |(-1) ^ (k + v.length) / (k ! : ℝ) * ∑ o : Fin (k + 1) → Fin d,
          ∫ x, u x * ((doubledList o ++ v).take k).foldr coordinateDerivative
            (kconv (taylorKernel k []) (((doubledList o ++ v).drop k).foldr
              coordinateDerivative (gagliardoDual β q H))) x|) :=
        ENNReal.ofReal_le_ofReal (abs_sub _ _)
    _ ≤ ENNReal.ofReal Clow * X + ENNReal.ofReal Chigh * S := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact add_le_add hL hR
    _ ≤ _ := by
        rw [ENNReal.ofReal_add hClow0 hChigh0, add_mul, mul_add, mul_add]
        exact add_le_add le_self_add le_add_self

/-! ## The observation -/

/-- **The observation of the proof of Proposition D.5, `α = m + β ∉ ℕ`** (AKM.txt 30018-30020),
the second conjunct of `liftingObservation_statement`.

Filled gap (d5l; FILL ROUTE check lc-chk2 d5l: SOUND): conjunct F (Gagliardo seminorm) by
duality on `ℝ^d × ℝ^d` and a weighted Schur test, the logarithms absorbed by `0 < β < 1`.
The integer part `∑_{j ≤ m} ‖∂_w u‖_{L^q}` is conjunct I (`liftingObservation_integer`) with
`‖∂_w u‖_{W^{-(k-m),q}} ≤ C ‖∂_w u‖_{W^{-(k-m-1+σ),q}}`
(`exists_negativeIntegerSobolevNormDistrib_le_fractional`); for `d = 0` the seminorm vanishes. -/
theorem liftingObservation_fractional :
    ∀ q : ℝ, 1 < q → ∀ k : ℕ, ∀ m : ℕ, ∀ β : ℝ, 0 < β → β < 1 → m < k →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
        IsSobolevFamilyLp q m u G →
        fractionalSobolevFamilyNorm m β q G ≤ ENNReal.ofReal C₀ *
          (eLpNorm u (ENNReal.ofReal q) volume +
            ∑ w : Fin k → Fin d, negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q
              (List.ofFn w) u) := by
  intro q hq k m β hβ hβ1 hmk
  have hq0 : 0 < q := by linarith
  -- the integer part
  have hint : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (u : Vec d → ℝ) (G : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q m u G → integerSobolevFamilyNorm m q G ≤ ENNReal.ofReal C₁ *
        (eLpNorm u (ENNReal.ofReal q) volume + ∑ w : Fin k → Fin d,
          negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q (List.ofFn w) u) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨1, zero_le_one, fun u G hS => ?_⟩
      simp only [integerSobolevFamilyNorm, zero_add, Finset.range_one, Finset.sum_singleton,
        Finset.univ_unique, List.ofFn_zero, hS.nil, ENNReal.ofReal_one, one_mul]
      exact le_self_add
    obtain ⟨C, hC, h⟩ := liftingObservation_integer (d := d) q hq k m hm hmk
    obtain ⟨C', hC', h'⟩ := exists_negativeIntegerSobolevNormDistrib_le_fractional (d := d)
      (k - m - 1) (sub_pos.2 hβ1) (by linarith) hq
    refine ⟨C * (1 + C'), by positivity, fun u G hS => (h u G hS).trans ?_⟩
    rw [show k - m = k - m - 1 + 1 by omega, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_add zero_le_one hC', ENNReal.ofReal_one, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ eLpNorm u (ENNReal.ofReal q) volume + ENNReal.ofReal C' * ∑ w : Fin k → Fin d,
          negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q (List.ofFn w) u := by
          rw [Finset.mul_sum]
          exact add_le_add le_rfl (Finset.sum_le_sum fun w _ => h' _ u)
      _ ≤ _ := by
          rw [add_mul, one_mul]
          exact add_le_add le_self_add (mul_le_mul' le_rfl le_add_self)
  obtain ⟨C₁, hC₁, h₁⟩ := hint
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- `d = 0`: the seminorm vanishes
    subst hd
    refine ⟨C₁, hC₁, fun u G hS => ?_⟩
    unfold fractionalSobolevFamilyNorm fractionalSobolevSeminorm
    simp only [fractionalSeminorm_dim_zero hq0, Finset.sum_const_zero, add_zero]
    exact h₁ u G hS
  -- the seminorm, word by word
  choose Cv hCv0 hCv using fun w : Fin m → Fin d =>
    exists_abs_distribPairing_gagliardoDual_le hd hq hβ hβ1 hmk (List.ofFn w).reverse
      (by rw [List.length_reverse, List.length_ofFn])
  set a := (1 - β) ^ (1 / q) with ha
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.rpow_nonneg (by linarith) _
  refine ⟨C₁ + ∑ w : Fin m → Fin d, a * Cv w,
    add_nonneg hC₁ (Finset.sum_nonneg fun w _ => mul_nonneg ha0 (hCv0 w)), fun u G hS => ?_⟩
  set R := eLpNorm u (ENNReal.ofReal q) volume + ∑ w : Fin k → Fin d,
    negativeFractionalSobolevNormDeriv (k - m - 1) (1 - β) q (List.ofFn w) u
  have hu : MemLp u (ENNReal.ofReal q) volume := hS.nil ▸ hS.memLp [] (Nat.zero_le _)
  rw [ENNReal.ofReal_add hC₁ (Finset.sum_nonneg fun w _ => mul_nonneg ha0 (hCv0 w)), add_mul,
    ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg ha0 (hCv0 w), Finset.sum_mul]
  unfold fractionalSobolevFamilyNorm fractionalSobolevSeminorm
  refine add_le_add (h₁ u G hS) (Finset.sum_le_sum fun w _ => ?_)
  have hGw := hS.memLp (List.ofFn w) (by rw [List.length_ofFn])
  refine (fractionalSeminorm_le_testSup hβ hβ1 hq hGw).trans ?_
  rw [ENNReal.ofReal_mul ha0, mul_assoc]
  refine mul_le_mul' le_rfl (iSup_le fun H => ?_)
  obtain ⟨H, hH, hHc, hsupp, hHn⟩ := H
  have hHn' : (∫⁻ r, ‖H r‖ₑ ^ (q / (q - 1)) ∂(volume.prod volume)) ^ (1 / (q / (q - 1))) ≤ 1 := by
    have hp : 0 < q / (q - 1) := div_pos hq0 (by linarith)
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hH.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hHn
  simp only
  rw [integral_gagliardoQuotient_mul_eq β q (hGw.locallyIntegrable (by
      rw [ENNReal.one_le_ofReal]; exact hq.le)) hH hHc hsupp,
    integral_family_mul_eq_distribPairing hq hS (List.ofFn w) (by rw [List.length_ofFn])
      (contDiff_gagliardoDual β q hH hHc hsupp) (hasCompactSupport_gagliardoDual β q hHc)]
  exact hCv w u hu H hH hHc hsupp hHn'

/-- **The observation of the proof of Proposition D.5** (AKM.txt 30018-30020): both conjuncts of
`liftingObservation_statement`.

Filled gap (d5l; FILL ROUTE check lc-chk2 d5l: SOUND): the observation
`‖u‖_{W^{α,q}} ⩽ C‖u‖_{L^q} + ‖∇^k u‖_{W^{α−k,q}}` (AKM.txt 30018-30020) is stated without proof;
it is part of the heat kernel characterization of Sobolev spaces that the book cites from
Triebel [127] (Theorems 1.8.1, 1.8.3; AKM.txt 29108-29119). Proved here (case `α ∈ ℕ`) with the
book's Appendix D tools instead of Triebel's Fourier-analytic proof: duality over `C_c^∞` tests;
the heat-flow Taylor formula (D.21), whose remainder carries `k` derivatives onto `u`;
Cauchy–Schwarz in time and Hölder in space as in (D.23); Proposition D.1 (second inequality of
(D.1)) for each `∂_w u`, `|w| = k`, on the side of `u`; and (D.3) with `α = 0`, i.e. (D.8), on the
side of the test; conjunct F (Gagliardo seminorm) by duality on `ℝ^d × ℝ^d` and a weighted Schur
test, the logarithms absorbed by `0 < β < 1`.

Route checked by lc-chk2 (batches/d5l-route.md): conjunct I is `liftingObservation_integer`,
conjunct F is `liftingObservation_fractional`. -/
theorem liftingObservation : liftingObservation_statement d :=
  ⟨liftingObservation_integer, liftingObservation_fractional⟩

end QSH
